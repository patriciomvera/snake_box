import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 11879686315) (lf 48934106488855) (lf 3359035)) (node (lf 113811198828687) (lf 12416639155) (lf 1843297) (lf 3187075)) (node (lf 6789122479188201341064) (lf 581699) (lf 68727060930637) (lf 10603749406)) (node (lf 88521223381137) (lf 1941709) (lf 136905574121656) (lf 123157785346106))) (node (node (lf 11208302727) (lf 35737416605713) (lf 48934106603545) (lf 3244363)) (node (lf 3422773267) (lf 136901614297269) (lf 958565) (lf 113259361976336)) (node (lf 12550643867) (lf 98531217785703672605851654) (lf 62129722695761) (lf 12482723875)) (node (lf 1417379) (lf 62127843434573) (lf 16980484285) (lf 15704342592))) (node (node (lf 1812062219) (lf 63225878470707) (lf 136903762043081) (lf 3318163)) (node (lf 99516339658901) (lf 12550758555) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 1288047087694594070) (lf 7047159881) (lf 64329148424243) (lf 12483674170)) (node (lf 127004935774343) (lf 132505178579089) (lf 3293455) (lf 15369617486))) (node (node (lf 43432789811215) (lf 7852204085) (lf 1843413) (lf 3539303)) (node (lf 118208171548823) (lf 139100906021037) (lf 136904835670185) (lf 10469531676)) (node (lf 53328528793625) (lf 129206509478091) (lf 139104664576213) (lf 12214362166)) (node (lf 15637881001) (lf 16309215443) (lf 3309861) (lf 131956428636256)))) (node (node (node (node (lf 1335431) (lf 133057014022256) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 1540279456911376406) (lf 3440961)) (node (lf 82209907429036952849072140) (lf 12282290327) (lf 1585320401054597152) (lf 3391869)) (node (lf 1269787) (lf 696397) (lf 132507057873101) (lf 10604027934)) (node (lf 1008894837821505688) (lf 44535523106831) (lf 1024115) (lf 128655343566906))) (node (node (lf 13355835527) (lf 62126769446929) (lf 66526426882121) (lf 3457359)) (node (lf 12013707411) (lf 136901614182553) (lf 2007269) (lf 131951059927056)) (node (lf 12550627475) (lf 127008023060679) (lf 1657386792527724592) (lf 1335363)) (node (lf 1876137) (lf 62127843434513) (lf 3227907) (lf 16912449600))) (node (node (lf 10403045515) (lf 133603213615283) (lf 123709622493337) (lf 3473761)) (node (lf 17044108140563) (lf 35738222026805) (lf 66528037642343) (lf 126454038577176)) (node (lf 10805829775) (lf 13490512009) (lf 134156727894226) (lf 14362722390)) (node (lf 6715398561535624495238) (lf 8855446076609906966728) (lf 3244315) (lf 136353267253326))) (node (node (lf 96216999387275) (lf 12416622771) (lf 2072789) (lf 3375473)) (node (lf 118209782145171) (lf 851282596235411612) (lf 1925227) (lf 15369207836)) (node (lf 18143888220177) (lf 129206509461643) (lf 139104933028021) (lf 12214640694)) (node (lf 129205167038635) (lf 5973385299) (lf 3227943) (lf 15704342629)))) (node (node (node (node (lf 89070240874630) (lf 138554706460786) (lf 89070240874630) (lf 89070240874630)) (lf 11879702699) (lf 118761685926086) (lf 3547567)) (node (lf 7674638247921714299016) (lf 66524279136309) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 32437673615379) (lf 1876169) (lf 130307900154029) (lf 131951999451166)) (node (lf 811043) (lf 1504245711217672206) (lf 942139) (lf 138550948364346))) (node (node (lf 9740205152083120300038) (lf 132503030833297) (lf 66526963769417) (lf 3277139)) (node (lf 12013756563) (lf 33539064487963) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 33537051025429) (lf 118211393151111) (lf 132506990739664) (lf 1876131)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 3326211) (lf 15435874371))) (node (node (lf 13624369291) (lf 133603213598867) (lf 136903761928345) (lf 3162467)) (node (lf 47832447000599) (lf 68723570860061) (lf 136905372803303) (lf 136349643374616)) (node (lf 720663361889681550) (lf 15638143177) (lf 2007157) (lf 15436464230)) (node (lf 3288670217) (lf 47834460741651) (lf 3440927) (lf 15369683030))) (node (node (lf 113809185431687) (lf 12416622741) (lf 2072733) (lf 3539313)) (node (lf 6715326495144419672198) (lf 1499311) (lf 130307900137643) (lf 136349911810076)) (node (lf 53328528777233) (lf 5436448843) (lf 2039929) (lf 131953610063926)) (node (lf 129205167022219) (lf 1745107) (lf 3309875) (lf 16242221170)))) (node (node (node (lf 2617368583) (lf 96218744414351) (lf 118211594469526) (lf 3293509)) (node (lf 1204243) (lf 66524279136281) (lf 1089999767986790562) (lf 100065222246416)) (node (lf 102814874558611) (lf 56630687948871) (lf 8855504637150434525356) (lf 1425443)) (node (lf 1859747) (lf 114363102445710) (lf 8389566573) (lf 15033172032))) (node (node (lf 110511187435657) (lf 1466419) (lf 136903762043093) (lf 3424599)) (node (lf 46732801187861) (lf 11584825526706189451290) (lf 128108608413863) (lf 100065759117336)) (node (lf 86322065875085) (lf 1035941177416278150) (lf 1990771) (lf 16643981347)) (node (lf 10846928731713944436742) (lf 132506252353743) (lf 3514795) (lf 16643981379))) (node (node (lf 112710479126669) (lf 4094074931) (lf 1728715) (lf 3359079)) (node (lf 47830836371463) (lf 68723839311917) (lf 136904835915945) (lf 11678220316)) (node (lf 35736342749213) (lf 1663051) (lf 112434676543674628493180980) (lf 16644423800)) (node (lf 15637749927) (lf 133605092925651) (lf 3178789) (lf 138552827412566))) (node (node (lf 113810124955787) (lf 1396146674501828646) (lf 15101173917) (lf 3424633)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 1062978719843958954) (lf 11678236702)) (node (lf 53330676293657) (lf 1679563) (lf 1693419987324829752) (lf 12482773050)) (node (lf 3020251149) (lf 16443449557) (lf 3424567) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133056611369066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 47834326425623) (lf 3350935)) (node (lf 7600770206283894702214) (lf 101717107957911) (lf 193520556769360) (lf 3219847)) (node (lf 7969714099905612644488) (lf 614467) (lf 68727060930605) (lf 113260301500446)) (node (lf 123705863938201) (lf 1679501) (lf 136905573990584) (lf 12483076154))) (node (node (lf 13355786375) (lf 62126769446957) (lf 53332287348809) (lf 3342667)) (node (lf 5570256915) (lf 136901614297257) (lf 1876195) (lf 117657408552976)) (node (lf 10671579283) (lf 118211393167559) (lf 62129454063665) (lf 12483584058)) (node (lf 1482915) (lf 53331750412361) (lf 139104597409980) (lf 16107044928))) (node (node (lf 5033287691) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3375457)) (node (lf 117108525703317) (lf 102816351084699) (lf 127558852591782) (lf 117657945423896)) (node (lf 1288047087694594062) (lf 14027399367) (lf 7718199347) (lf 1425472)) (node (lf 127005875364007) (lf 132506252353737) (lf 3522833) (lf 128656685744206))) (node (node (lf 43432789794827) (lf 4094074901) (lf 1843405) (lf 3342697)) (node (lf 118207768879239) (lf 139100906021021) (lf 8855486620552901755048) (lf 113260167282716)) (node (lf 35736342749201) (lf 15772262603) (lf 139104664576181) (lf 113261912113206)) (node (lf 10994736873683535806474) (lf 14430134419) (lf 3326245) (lf 133055940280416)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 1540278906820018198) (lf 3473729)) (node (lf 82209907429036952849072136) (lf 1515577) (lf 15101206689) (lf 3416479)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 132507057873069) (lf 15369224222)) (node (lf 319523) (lf 1504246261309063238) (lf 1024107) (lf 131953878499386))) (node (node (lf 11208417415) (lf 132503030849709) (lf 66526426882073) (lf 3490127)) (node (lf 10403111059) (lf 833265998702641304) (lf 1892455) (lf 133050571571216)) (node (lf 12550627467) (lf 118210990497927) (lf 1657386792259289136) (lf 13825761358)) (node (lf 1482925) (lf 62128917192781) (lf 3260675) (lf 13825065027))) (node (node (lf 11476787339) (lf 133602810945683) (lf 136903762026649) (lf 3490145)) (node (lf 47830433718291) (lf 35738222026797) (lf 62129454243881) (lf 128653061865496)) (node (lf 10671579287) (lf 14564335817) (lf 134156727894194) (lf 15033811040)) (node (lf 8486322021408760414342) (lf 8265082710607389065360) (lf 3391773) (lf 138552290541646))) (node (node (lf 113809185431691) (lf 12685058227) (lf 1745053) (lf 3457393)) (node (lf 118208171532423) (lf 1532087) (lf 7315742819) (lf 126454307012636)) (node (lf 35736342732825) (lf 15772246155) (lf 9150688575524852891828) (lf 15369420854)) (node (lf 129204227498123) (lf 7852433491) (lf 3309863) (lf 15705350250)))) (node (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 972895731106496662) (lf 3178821)) (node (lf 7674638256168252850316) (lf 35737953558569) (lf 133606435250403) (lf 86871082516496)) (node (lf 32437673615371) (lf 1745101) (lf 139104396091597) (lf 133051511095326)) (node (lf 1368227) (lf 114912858300615) (lf 876603) (lf 548928))) (node (node (lf 9740205152083657170950) (lf 132503030800529) (lf 53332287234073) (lf 3293523)) (node (lf 14161240211) (lf 4094124083) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 33537051025421) (lf 127007486173319) (lf 132506990739632) (lf 15704809578)) (node (lf 1368103) (lf 123709085573321) (lf 3350935) (lf 15704342595))) (node (node (lf 13624500363) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3228003)) (node (lf 30238650327059) (lf 35738221977629) (lf 132506789404873) (lf 138548666662936)) (node (lf 1318945) (lf 14564270217) (lf 68727597867123) (lf 15704899690)) (node (lf 7046897705) (lf 63227757748243) (lf 3473695) (lf 128657222615126))) (node (node (lf 96217938927759) (lf 16443187381) (lf 16980386005) (lf 3342709)) (node (lf 7896026202252887867526) (lf 1499295) (lf 129758144512202) (lf 138548935098396)) (node (lf 53330676293661) (lf 7315497035) (lf 1693419988130267224) (lf 133053121708086)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3326259) (lf 16643981413)))) (node (node (node (lf 4764852231) (lf 11745452175) (lf 1777753) (lf 3342661)) (node (lf 1812111379) (lf 66524816023605) (lf 827491) (lf 102264245534736)) (node (lf 10537361555) (lf 47834057990151) (lf 9298226494919463764140) (lf 1425571)) (node (lf 434217) (lf 113813011087502) (lf 8389566525) (lf 827456))) (node (node (lf 1138699) (lf 32439284441139) (lf 119311441764505) (lf 3473751)) (node (lf 86321931657363) (lf 103916399648939) (lf 127008828350631) (lf 102264782405656)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 7852679267) (lf 16912449571)) (node (lf 10847144904496058220550) (lf 132505178595473) (lf 3547567) (lf 16912449603))) (node (node (lf 918828892453707914) (lf 3557187605) (lf 1728667) (lf 3424615)) (node (lf 47832447049751) (lf 68723839311901) (lf 136905372803273) (lf 100066027552796)) (node (lf 53328528793629) (lf 43435877294091) (lf 139104933028083) (lf 16912859260)) (node (lf 12416589993) (lf 118211795902611) (lf 3195173) (lf 15369764960))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 16980385949) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 129207784521898) (lf 100066161770526)) (node (lf 53330676293649) (lf 1712333) (lf 136905641238745) (lf 12482797626)) (node (lf 4094042157) (lf 2007253) (lf 3473719) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 1540279456911474758) (lf 3375425)) (node (lf 7600842263877932630150) (lf 12416639143) (lf 193520556769312) (lf 3244411)) (node (lf 7969822186296669536392) (lf 680003) (lf 110016824868412175078228012) (lf 117658348077086)) (node (lf 123705863938193) (lf 15906480269) (lf 1121530463204868280) (lf 15369453626))) (node (node (lf 10134610055) (lf 35737416572945) (lf 66526963769431) (lf 3359055)) (node (lf 5570453523) (lf 136901614297241) (lf 1908965) (lf 123154966773776)) (node (lf 10671579275) (lf 127007486189767) (lf 1657386792527921232) (lf 524323)) (node (lf 1417385) (lf 62128917192783) (lf 3162371) (lf 16241279040))) (node (node (lf 11476770955) (lf 133602945179827) (lf 136903762043033) (lf 3408225)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 127008761233574) (lf 123155503644696)) (node (lf 1288047087694561294) (lf 14564270279) (lf 134706483716307) (lf 1425475)) (node (lf 127005338427527) (lf 123709085524113) (lf 3424537) (lf 131955220676686))) (node (node (lf 43432789794823) (lf 7852236853) (lf 2072801) (lf 3342701)) (node (lf 118209782161559) (lf 139100905971869) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 53328528793617) (lf 15772278987) (lf 134706483601589) (lf 117659958689846)) (node (lf 129204361732267) (lf 133605092909203) (lf 3162407) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 138554572243056) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 119311441748167) (lf 3506497)) (node (lf 6493974569610265067656) (lf 35737953558581) (lf 123709555343520) (lf 3383707)) (node (lf 17044376608779) (lf 1679561) (lf 139104127639757) (lf 126454441230366)) (node (lf 352291) (lf 1504246261309063182) (lf 1024059) (lf 133053390143546))) (node (node (lf 13355901063) (lf 132503030849705) (lf 66526963769429) (lf 3539279)) (node (lf 12013723795) (lf 1116994424628740264) (lf 57731273252903) (lf 136349106503696)) (node (lf 6862900449933387776138) (lf 127007083520135) (lf 132507057856721) (lf 14362001443)) (node (lf 1876141) (lf 62128917192721) (lf 3285391) (lf 14362001475))) (node (node (lf 13624270987) (lf 133603213631667) (lf 136904298930377) (lf 3514795)) (node (lf 30238650343447) (lf 35738222026781) (lf 66528037642281) (lf 131951596797976)) (node (lf 10671579279) (lf 15638077641) (lf 134156727763122) (lf 1425509)) (node (lf 3288670247) (lf 8855446076609772716176) (lf 3359007) (lf 123159664394326))) (node (node (lf 87420906365063) (lf 16443154611) (lf 2072781) (lf 3482023)) (node (lf 118209782210711) (lf 1532079) (lf 7315742795) (lf 128653330300956)) (node (lf 53328528777241) (lf 1053955576194228362) (lf 9298262528114529304756) (lf 126456051843126)) (node (lf 129205167055019) (lf 5973385237) (lf 3309867) (lf 16107044965)))) (node (node (node (lf 1006706695) (lf 11879702695) (lf 118761685926038) (lf 3227973)) (node (lf 7674638256168252850312) (lf 35737953558553) (lf 1053968771944571042) (lf 10939924496)) (node (lf 10404224881745549475850) (lf 125358554317000) (lf 139104396091565) (lf 136350046027806)) (node (lf 1400995) (lf 114363102478534) (lf 1702428836518248506) (lf 13825065024))) (node (node (lf 84122371432583) (lf 797232803100295312) (lf 66526963769369) (lf 3342675)) (node (lf 14161436819) (lf 4094124059) (lf 1612345298024710182) (lf 10939990040)) (node (lf 10478020867438799962132) (lf 127008023044231) (lf 132506990543024) (lf 16241279011)) (node (lf 56628540153895) (lf 132505178595529) (lf 3449251) (lf 16107044931))) (node (node (lf 86321394720907) (lf 8929043885775664726162) (lf 8265118743802991411352) (lf 3309923)) (node (lf 47830836371475) (lf 68723839311925) (lf 132506789404841) (lf 86871887822876)) (node (lf 18144022470681) (lf 15638012041) (lf 66528306159669) (lf 16107552880)) (node (lf 11879653543) (lf 12470512450370236071954) (lf 3490079) (lf 133055269191766))) (node (node (lf 113810124972175) (lf 1499191) (lf 15101239453) (lf 3252619)) (node (lf 7896026205551422750854) (lf 1433759) (lf 129758144512170) (lf 10603487262)) (node (lf 35736342700049) (lf 5436448781) (lf 1693419988130267192) (lf 136351656640566)) (node (lf 8633913990596238000266) (lf 14295916693) (lf 3424565) (lf 16912449637)))) (node (node (node (lf 4764917767) (lf 792729753094504590) (lf 53332287348821) (lf 3342663)) (node (lf 3422724115) (lf 66524816023593) (lf 860261) (lf 9664200720)) (node (lf 102814874558603) (lf 56630151012359) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 1712209) (lf 1711436585663037500) (lf 1876032))) (node (node (lf 1006739467) (lf 30240126951443) (lf 123709622509769) (lf 3490135)) (node (lf 99516071190675) (lf 12550824107) (lf 127558852821190) (lf 10201071640)) (node (lf 1302559) (lf 1646665) (lf 7852679251) (lf 16912769148)) (node (lf 127005338443943) (lf 132506252353741) (lf 3178761) (lf 117661569302606))) (node (node (lf 1171471) (lf 7852171315) (lf 1663131) (lf 3457383)) (node (lf 87421443301523) (lf 103916399665309) (lf 136905372803241) (lf 102265050841116)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 136905641320661) (lf 102266795671606)) (node (lf 15637815465) (lf 16309199059) (lf 3227941) (lf 126458870415456))) (node (node (lf 113810124955783) (lf 1396146674501730326) (lf 16980222109) (lf 3506553)) (node (lf 101715631349897) (lf 1441187618913386528) (lf 1941613) (lf 102265185058846)) (node (lf 88521357598865) (lf 15906513101) (lf 136905641107641) (lf 113262180548666)) (node (lf 3288702989) (lf 1761367) (lf 3506487) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 1540279456911474710) (lf 3408193)) (node (lf 7600842271574514024582) (lf 12416639127) (lf 193520556703776) (lf 3342715)) (node (lf 7969822190145161576584) (lf 811075) (lf 139104396091627) (lf 123155906297886)) (node (lf 123705863905425) (lf 1695823) (lf 136904768684216) (lf 126456320278586))) (node (node (lf 11208351879) (lf 62126769446953) (lf 53332287348761) (lf 3440975)) (node (lf 10403094675) (lf 136901614280857) (lf 1941733) (lf 15369109520)) (node (lf 12550660251) (lf 113812943986823) (lf 1657386792527921200) (lf 1335360)) (node (lf 1482921) (lf 53331750412305) (lf 3187075) (lf 16643981376))) (node (node (lf 13624254603) (lf 102816485367955) (lf 136904298930389) (lf 3440993)) (node (lf 1237015) (lf 1548349) (lf 1908841) (lf 15369175064)) (node (lf 1288046537603203086) (lf 15638012103) (lf 134706483716275) (lf 13825851470)) (node (lf 127005875298439) (lf 132505178546321) (lf 3522841) (lf 133054732320846))) (node (node (lf 9961376916589078724614) (lf 93091568025198314593337364) (lf 1843357) (lf 3285391)) (node (lf 118208171532435) (lf 139100905906333) (lf 9150666052578913616040) (lf 123155772080156)) (node (lf 53330676293663) (lf 13893197963) (lf 139104933028053) (lf 123157516910646)) (node (lf 102815948431499) (lf 16309182611) (lf 3211559) (lf 138553498501216)))) (node (node (node (node (lf 1335443) (lf 136355683172466) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 118211661586583) (lf 3522881)) (node (lf 7674566190327676371080) (lf 31339772813337) (lf 1859683) (lf 83572547584016)) (node (lf 32437673631771) (lf 1745097) (lf 139104127639725) (lf 128653464518686)) (node (lf 417827) (lf 1504246261309030414) (lf 942187) (lf 136351925076026))) (node (node (lf 13356032135) (lf 132503030849681) (lf 53332287332377) (lf 3162451)) (node (lf 14161207443) (lf 1531963) (lf 1612345848116297798) (lf 138548129792016)) (node (lf 1286173) (lf 127008023109831) (lf 132507057660081) (lf 15033720928)) (node (lf 1876149) (lf 132505178595533) (lf 3293443) (lf 15033172035))) (node (node (lf 11476885643) (lf 133602945163411) (lf 123709622395033) (lf 3539297)) (node (lf 47830836387863) (lf 68723839311931) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 10671546511) (lf 14027399305) (lf 133605831098546) (lf 1876142)) (node (lf 3825606697) (lf 1728595) (lf 3408159) (lf 14362124374))) (node (node (lf 96216999387271) (lf 12685090997) (lf 1679517) (lf 3506545)) (node (lf 118209782145159) (lf 1532063) (lf 130307900334283) (lf 133051376877596)) (node (lf 35736342732817) (lf 1679437) (lf 9298276040562678857908) (lf 128655075131446)) (node (lf 129204361715851) (lf 14564368595) (lf 3277107) (lf 16241279077)))) (node (node (node (lf 1543626759) (lf 11745452199) (lf 118761685827734) (lf 3260741)) (node (lf 7674638256168252833928) (lf 66524816023607) (lf 1089997568963535010) (lf 11678122000)) (node (lf 10671595675) (lf 1630279) (lf 132507057627309) (lf 138549069316126)) (node (lf 1466531) (lf 114363102478478) (lf 2072701) (lf 14362001472))) (node (node (lf 92919001391241) (lf 1080961229026328744) (lf 123709622509781) (lf 3359063)) (node (lf 7748434236364146507923) (lf 3959840795) (lf 128108608643271) (lf 11678187544)) (node (lf 10478020867438799962124) (lf 963883583378350214) (lf 132506722107568) (lf 16241680498)) (node (lf 56628540137479) (lf 114912858284177) (lf 3482023) (lf 16241279043))) (node (node (lf 95118293082253) (lf 3825639475) (lf 9150593986187708924056) (lf 3342691)) (node (lf 30238650327047) (lf 35738221912093) (lf 136904835915977) (lf 10940022812)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 68727597867093) (lf 16241770610)) (node (lf 12416524455) (lf 14430150867) (lf 3522847) (lf 136353804124246))) (node (node (lf 113811198713999) (lf 31339772698647) (lf 16980385997) (lf 3375481)) (node (lf 84626873552489231146975240) (lf 102266796621982) (lf 129758144315562) (lf 10940039198)) (node (lf 53328528744465) (lf 14027432139) (lf 1693419988130136120) (lf 138550679928886)) (node (lf 1417261) (lf 1777877) (lf 3359031) (lf 16913309820)))) (node (node (node (lf 9597689991) (lf 1450033) (lf 66526426882133) (lf 3162443)) (node (lf 5570224147) (lf 66524816023577) (lf 893029) (lf 9664225296)) (node (lf 10537361547) (lf 56630687883271) (lf 1974385) (lf 12215148598)) (node (lf 1384611) (lf 53331750412365) (lf 16980549869) (lf 15435874368))) (node (node (lf 2885787659) (lf 32439284424723) (lf 123709622509721) (lf 3539287)) (node (lf 117108257235091) (lf 12550824091) (lf 127558852821158) (lf 10201096216)) (node (lf 17044242358287) (lf 5973352521) (lf 7852679219) (lf 12215238710)) (node (lf 127005875314855) (lf 123709085556881) (lf 3326217) (lf 123159127523406))) (node (node (lf 17043571204107) (lf 3825639445) (lf 14094516378) (lf 3506535)) (node (lf 118207768879251) (lf 103916399599773) (lf 132506789159081) (lf 10469507100)) (node (lf 35736342749209) (lf 13893214411) (lf 136905641320629) (lf 12214337590)) (node (lf 12416524425) (lf 133604958691475) (lf 3260709) (lf 128657893703776))) (node (node (lf 113811198697607) (lf 1396146124410372118) (lf 1135030265628426396) (lf 3539321)) (node (lf 119307817394313) (lf 1441187618644951072) (lf 62129722712109) (lf 10603724830)) (node (lf 123705863954577) (lf 14027432077) (lf 136905574121688) (lf 117660227125306)) (node (lf 7315267629) (lf 48934106587159) (lf 3522871) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141240ac3e10821 0x8a43a1449f893e 0xe2a40bc6970a0b 0x6442584819874a) (w 0xd2c18a481b8316 0xe6c1a18396903b 0x208640b852a903f 0x1732411c68d0cb1)) (q (w 0x209630285cd8d1a 0x16ec30748278282 0x1832414c2ff0c1f 0x20ae2ea82ff0b72) (w 0x1824416c67b0cf1 0x115a418c575105f 0x124c25e44578696 0x20d622183149067))) (q (q (w 0x19e633c867b0c8d 0x59c24448378912 0x20ee26485729073 0x51441ec5cd0c85) (w 0x21063468642907f 0x20ec25788230ced 0x1a3430048438992 0x186432085e08c03)) (q (w 0x16dc32e4845833a 0x21261b284f2908f 0xe62425c1d909cd 0xddc40e484d804a) (w 0x19a2428c399109f 0xedc18a48538d1a 0x16ec2eb48558762 0x175e18b839a8b77)))) (q (q (q (w 0x1bf242bc3170809 0x105a42cc6f903da 0x21441cd485b81c6 0x2086264882090a3) (w 0x21760b381630d49 0x217e0cb82510021 0x105a430c29704f1 0x1962431c3430696)) (q (w 0xc52432c52510a6 0x219e1a18339075e 0x21a60b080cd0289 0x168a435c26904a5) (w 0x1ea2436c203040a 0x14c2437c79908ca 0x156c2a648718a0e 0x21d626d857e90e7))) (q (q (w 0x183443bc64d0c95 0x18a243dc48710f3 0xf0c246487d8cda 0x18ae326862a90ff) (w 0x121a2dac5b50bf1 0x47c00845f9907a 0x220609087230236 0x42441c87b05f9)) (q (w 0x1c9c00848858e7a 0x1cbe39780108e4f 0xc52391c7230021 0xcbc1ca43b38766) (w 0xece23183b2910f 0x11ce23b84730629 0x168a23bc43b1069 0x6bc25384a905d2))))) (q (q (q (q (w 0xa2c13e4835835a 0xc5439880109113 0x222e34685f68e63 0x1812446c82f0aed) (w 0x16e42fe488f9116 0x18e22dcc5d504fa 0x18e62e885d58cf6 0x1a3431b48918812)) (q (w 0x224e2da85d08c6f 0x189a38fc71f0021 0xa5c3eb48958baa 0xc5244bc7970eca) (w 0x10943ba489988da 0x190a44dc7670eca 0x1a2c344489d8c6e 0x1e6414b87e48d13))) (q (q (w 0x16b42f7489f8ece 0xc2a2d6c5df0486 0x12a42d145df8c26 0x1cf40d848a1894e) (w 0x16cc2f1473d8fee 0x97c42245b3833a 0x156c2c1425f8616 0x211617787788bc7)) (q (w 0x228e25184a90a95 0x1c9a452c87905f9 0x152a453c79500f2 0x124c27a48a98ab6) (w 0x1a3634686249157 0x22be1c788ad8c86 0x174a458c55b0afd 0x211c31d48b390fa)))) (q (q (q (w 0x22de33d8626916b 0x1634389824d0df9 0x1bca45cc7170b12 0x1e3245dc2cf059a) (w 0x1d6a45ec6ef059a 0x51245fc6d905b6 0x1c6c008482b9056 0x1cae39580109183)) (q (w 0x230e25184a90a91 0x1052433c8670a6d 0x14da462c43b07b6 0x14da463c1d503b2) (w 0x19aa464c34b06a2 0x10943ac48cb8b6e 0x134c1ab48cd8e92 0x83427b48cf876a))) (q (q (w 0xdf428e420d8406 0x6ac15648d1894e 0xde41b642ad834a 0x39c00848d388be) (w 0x129c28d48d581d6 0x235e34085a48a37 0x23660ce80030bb2 0x15da46dc4c70ae9)) (q (w 0x48c39348dd886a 0x169c2d2800291bf 0x169e1a1833a8b4b 0x1cba470c02d0731) (w 0x169c1cb48e38246 0xfc423f45a78736 0xa5414b86d091cb 0x239e14b87428da3)))))) (q (q (q (q (q (w 0xed418a48e98e7e 0x23b624784f291d7 0x10d441b829911b9 0x664251849691bb) (w 0x23be1b2839a892f 0x23c6025804d09f5 0x13d2479c4c90af1 0x214c31248f58a0e)) (q (w 0x19ac2db860a8c4b 0x19ae1d6852a8b6f 0x2262429c2970dfd 0x223c13d489988d2) (w 0x37c209488f85f6 0xc8c44c48f788ee 0x23ee1da839891f3 0x18ba47ec4d30a61))) (q (q (w 0x1a0430f462f8d02 0x23fe23083b28c3f 0x20603e80811181 0x1e9a480c36508bd) (w 0xd1419c49038532 0x241e20c8415120b 0x196a484c3e108bd 0xcbc1cd490b8cf6)) (q (w 0x243e2318314921b 0x1062168c2d10dbd 0xc52488c02b005e 0x218c20a891387ee) (w 0xc8c1ca491586f6 0x1e5403e88a6922f 0x14d40ee84e4914f 0x10f418a44e58a62)))) (q (q (q (w 0xcc420c4437886e 0x246e22683149233 0x15fc2c382730ad9 0x2476230890e8adb) (w 0x138a48fc2690555 0x24862bf858303c2 0x42491c36b08bd 0x16d413d46b58d6a)) (q (w 0xc46b8612924b 0x8fc46c48d78616 0xfc420a423f8476 0x67e0cf8010924f) (w 0x1ada494c3c30629 0x1252495c73f052a 0x229424244958946 0x24b6326866e914b))) (q (q (w 0x216a497c3e10829 0xfec2a4485b88ee 0x1d4a499c3dd1263 0xe52491c58f1246) (w 0x109c242493586ca 0x15fc0f08582926f 0x10641a284149273 0x16b62d6819c9277)) (q (w 0x121212ec25d0a7e 0x4240a0893d907a 0xde422f493f9212 0x250e06781409283) (w 0x130a25dc4bb092d 0x5124a2c34d0686 0xbea4a3c27b1126 0x223417d494985b6))))) (q (q (q (q (w 0x252e4568482911b 0x12224a6c4d10a6d 0xc524a7c409113a 0x246a224c44f0892) (w 0xef44944447888e 0x20f641e8488877b 0x43c0a0491b8286 0x10d441b85789253)) (q (w 0xcbc20c48378992 0x144024839692a3 0x254e40b82fe80a3 0x192a4aac50d09e5) (w 0xf843ab492d925a 0xdac27d49578b12 0x256e11c854c92b3 0xe2a4aec1670e85))) (q (q (w 0x1d0a4afc489115a 0x15444ad496182f6 0x9ea4adc57704f6 0x224c13d49638472) (w 0x1d0a4b2c1411127 0x20f40a0496782e6 0x25ae1d2852492d3 0x224606d88910281)) (q (w 0x12fa4b6c9670db1 0x56c36c496f89aa 0x25ce0b086b692e3 0x1d0a4bac58d0e81) (w 0x24434b497782f2 0x25ee496852492f3 0x50230dc61b0615 0x25c6084812112e2)))) (q (q (q (w 0x25ba4bec8e90aed 0x7060d8851d0382 0x160a4b7c0e50d6d 0x21042fb497f90d6) (w 0x59c13d84850bef 0x260639f874311d2 0x15fa432c865095d 0xb3c3a049838a5a)) (q (w 0x5e44a749858e86 0x193431e498781a2 0x26260f8885e8c7b 0xce405683690021) (w 0x25224c5c411082a 0x17fa4c6c64f0c1e 0xb420a45ff8c22 0xe741ca498f8822))) (q (q (w 0xe5c01483949323 0xcc4012839a9327 0xbbc4c249959232 0x263424249978df2) (w 0x1d6c15f8974931b 0x266606d86f8857f 0x11a41fd82bf0a99 0x13bc49942bf88be)) (q (w 0x24b424142bf857e 0xce4208499b8a4a 0x1d437c4339931e 0x264c19d499d8d2e) (w 0xe0418a433b872a 0xafe3a782bf133f 0x267a4d0c0db0281 0xafe3a782bf07ba))))))) (q (q (q (q (q (q (w 0x184a4d1c1870d6d 0x184e18586510d02 0x12ba4d2c3dd0629 0x175420349a78992) (w 0xa042c149a98c8e 0x12fc0eb85869357 0xa042a549ad89b2 0x13640df84be935f)) (q (w 0x185630a830a9363 0x26ce25f802f066d 0xccc26249b5897a 0x12f442584c4936f) (w 0x26e6268857e9097 0x37c4b9c9730df1 0x235638d801111aa 0x1d0a4ddc35909ed))) (q (q (w 0xb044ba49bd9292 0xd8c44c875b09ee 0x1d3c18a82bf1282 0x27061b0833a937f) (w 0x12ba4e1c2eb12e9 0x227424149c5891e 0xc2a4e3c409113b 0xa7c35b46198c32)) (q (w 0x153c136856e9393 0x8e44c049cb8a92 0xa7c0b582fa9303 0x273e33c8572939b) (w 0x12124e8c8e905f5 0x5ec4ce49d382b6 0x37c35b499d82ce 0x275620d8435082a)))) (q (q (q (w 0x50a456c8ad090d 0x18a6314866d0ba6 0x12224ebc061071e 0x4ac22f48af915e) (w 0x262c008897f13b3 0x263c2c180ad050e 0x25fa143c439082a 0xaf405883f71356)) (q (w 0x1be24bfc4f708be 0x36c3a0898b85de 0x19b42fd827b0b1a 0xa04257873f0cba) (w 0x15fc2c184c70516 0x1d1c18c823907ee 0xa1c3a4897f06ca 0x25d2143c7510e36))) (q (q (w 0xb0e27b845f0586 0xafc23482870eb5 0x15742a4848f0a9a 0x252c40c4287937e) (w 0x33c0b0894e8bf7 0x19b606d827a8cbb 0x1d0a4bac3fb137d 0x1be44cb82f313a2)) (q (w 0x265e1fb89be92ff 0xe9443285991085 0x26ae3a887550992 0x13941ce894b0715) (w 0xc6416183591356 0x1d243a887590e9e 0xb0e230874b119a 0x7cc17981ab04a5))))) (q (q (q (q (w 0xaf402780b1025a 0xd9423584f708be 0xb0c234875a9297 0x265c4a587470672) (w 0xa1c4df82bf0e36 0x25d42a4848f0a9a 0x1d444d38754850f 0x23a414f896e8587)) (q (w 0xe744af471b8e86 0x206445b865a9297 0x196232dc7550586 0xe942fd46599082) (w 0xd641b287470632 0x166441d45fb88be 0x120c325864d0cfa 0xc6440c464b9336))) (q (q (w 0x21061b287468c9b 0x24c445bc3630629 0xa1c24984f30e9e 0xcbc2084287857e) (w 0x25be26885309263 0x12524bac0610285 0x64c0e444958332 0x15ae254856a8393)) (q (w 0x95224cc1990931 0x6540f94255832e 0x7d60ca81f483e7 0x94a0e5c1930395) (w 0x12a42b74253832e 0x146625385188adf 0x139a271c4a509c5 0x129c28e44e7894a)))) (q (q (q (w 0x21ae0cb886a8a3b 0x78a040c0790101 0x1274267418d831a 0x1276250855883c7) (w 0x90a1aec30306b9 0x62c0dc4243831e 0xf5618283d48373 0xc820ddc18b0375)) (q (w 0x64424843218602 0x124606f88c48323 0x972267c325119d 0x109c4c3425d8942) (w 0x70600481c08943 0xa2acc5af0005 0x16a400145af8b62 0xe2d580028b53))) (q (q (w 0x6722d5c5d90339 0x17740ce45b18bb6 0x6762f0819c8bb3 0xc2a133c5f504cd) (w 0x1a142ca430b8c2e 0x165634385948bb7 0x17122e5c68b0b95 0x19ec13345c58cf6)) (q (w 0x170e30885c284cf 0x19422e3c6110b8d 0x1a042f245dd8d02 0x16c634185b08bc3) (w 0x17a22f2c6750ca5 0x19d42d445e98cea 0x176633a85d88b53 0xa2fac6750c29)))))) (q (q (q (q (q (w 0x199c18540038cce 0x170632085c08617 0x1562308c6410c65 0x190430c45598c82) (w 0x16fe30185be8c2b 0x16ba2f9c6030be5 0x64c00845af8c06 0x68e0d180108327)) (q (w 0x420ccc1990021 0x65c0084195832a 0x6860d08010832f 0x42301c7290021) (w 0x1cdc00846178dee 0x18ce36b80108c33 0x42320c7330021 0x240d840118d2a))) (q (q (w 0x3600681b08013 0x642007c00f0361 0x12620c8c49b060e 0x63c12e41b18946) (w 0x70625381c084bb 0x269224cc8b5095d 0x1852328c2870e9e 0x2302329c429083e)) (q (w 0x13ca333c3970096 0xd8c4d2467586c6 0x13cc33dc2870e9e 0xa0c43546818926) (w 0x1a0e2c5875a8507 0x1a160068009032d 0x14d2343c2cd05f5 0xa7c17f468b8702)))) (q (q (q (w 0x17c62ac85f08d2b 0x1be236bc5930e81 0x22541c846f793ae 0x152c1f9854e8e53) (w 0x1cce314839087e7 0x146a39bc1430df1 0x146e29885370412 0x22563a784610629)) (q (w 0x22d640b88bf05f9 0x195a462c3d91261 0xf3c42b48cf8b5e 0xbfc417857890af) (w 0x14d4298821f098e 0x3c00488c0905f 0x6cc2614987801a 0xe324d2c4c7132f))) (q (q (w 0x1a0c3a946298c52 0x26ae2c587528d07 0x3be07480ef1181 0xe2a4dfc4631129) (w 0x209417d49d1862e 0x1494312838a93b7 0x27464e884108c4b 0x13ec4eec2050a39)) (q (w 0x2786063841693bf 0x14924f1c0d1080d 0x13446049e589fa 0x27a62c7875293cf) (w 0x10544c780ab1181 0x27b62c4875a93d7 0x23024f7c5890ead 0x230247bc8f701c6))))) (q (q (q (q (w 0x14aa4f8c1250246 0x12ba4f9c2ff0b6e 0x1a5435b49f58632 0x54c0c18743102e) (w 0xa420c4695830a 0x27e6263853093ef 0x22924c3c74f130d 0x87c3a189fb82e6)) (q (w 0x11f416385350db2 0x11f628985a306f6 0x10520e9c1d303c5 0x25dc24241e381c2) (w 0x14ac0e7857493fb 0x134c25e44cd899a 0x722500c32913ff 0xca425e4a0381ca))) (q (q (w 0x28062498a00940b 0x281e1a383430a61 0x282629a834d0a65 0x282e10f82ff0e85) (w 0xe42506c4931395 0xc6e18d8409002e 0x10643a1871b05fd 0x284624984f2941f)) (q (w 0x12762bc82610939 0x284e2b083d90a91 0x16ba24ec49d0ae5 0xe3c1c58043002e) (w 0x283442b8832942b 0xc3418784d30a36 0x102404f83d490af 0x285431a4a17880a)))) (q (q (q (w 0x1014204809f07aa 0xafc2698832813f 0xa1c19e830a9433 0x101450b83cf0c62) (w 0x285e3ab87450e9a 0x15da50dc32d1181 0x20ca0e9c57303a6 0x46c4604a1d862e)) (q (w 0x28862848674943f 0xe3c1c5804306b9 0x3ac07189729447 0x22943a148d591aa) (w 0x25b24b9c21f058e 0x134c3404a2588e2 0x1a5a340c8331432 0x54c022804b011e))) (q (q (w 0x120c24288c1074e 0x191c1a48343065a 0x284427d85d5057e 0xf3c1f38459080a) (w 0x11fa022c3170926 0x2262513c909023e 0x1212514c87109a6 0xa1a515c2fb10f2)) (q (w 0x28b63a78a0d061e 0x134c49d82890985 0xd4420842898652 0x28be14383291066) (w 0xdac186830f144d 0x280a513c3e1050e 0x216c20b84c303aa 0x11b419484d31412)))))))) (q (q (q (q (q (q (q (w 0x756283874f1132 0x281c47bc8f70825 0xdac22c874f1132 0x75424b84f306c6) (w 0xca444c41d58a0e 0x2422518c4111407 0x150c2034a33823e 0x190c2ff863704f6)) (q (w 0x20bc1ce84890c9e 0x1cfc37c80db02ce 0xbac177874311d2 0x1d042c4875b0a0e) (w 0x28d62c787530b22 0x16443a0812b1245 0x28de17587409247 0x265c4304a398b22))) (q (q (w 0x15dc2bc853f098e 0x28e429fc73f11d2 0x20b432785ff0e86 0xe944cbc4830c8e) (w 0x286a51cca350eaa 0xd6422f88990252 0x248c51c83171032 0x1d3c24186430d1a)) (q (w 0x16443a085890eb6 0x286e51a8755074a 0x21dc17788390df1 0x1d0a51cc67d1073) (w 0x1d043ac82eb0a7e 0x101229fc7570b22 0x14fc18b889d913a 0xf3c51c88390bfa)))) (q (q (q (w 0x28d43aa83a51436 0x1d0c3ac8749119a 0x14fe3ab85910e82 0x20b4202853d1075) (w 0x120c32186470c6e 0xc6451a8755074a 0x1d243ac853f0ea2 0x188a29ec757119a)) (q (w 0x17f6511853f942a 0xe741d28a290ea9 0x25dc35b48398e9e 0x814186851c9437) (w 0x124c50884fb057e 0x71c19684c49453 0x28e6249824f1182 0x1145088a191451))) (q (q (w 0x23343a48a2d08b2 0x13141a384be9433 0x1c0d281c89477 0x28e415e825303e6) (w 0x167c50888ab06d6 0x28ec2a7854904da 0x28e6249874f1132 0x131c3aa83a51335)) (q (w 0x2844419868109fa 0x286451c8459008a 0x11629e88cd0e92 0x286606385bb0281) (w 0x268251ec2eb0e7d 0x49c37c815b127a 0x90c13f4a3f8212 0x15dc26682910376))))) (q (q (q (q (w 0x17ac1ea83eb03a6 0x156431a86630bde 0x42c1c485af0006 0x514203831b0812) (w 0x18dc465882d0282 0x191c2dd85ff0d1a 0x121432786430c92 0xbbc37c815b01b6)) (q (w 0x117c1ac836d0076 0x1d14175873f147e 0x1d243ac83870e32 0x14f42558539119a) (w 0xcf423685930e82 0x11c436c874f1132 0x1143a9858b0eb6 0x74e4d484848007))) (q (q (w 0x1d0c37c817301b6 0xf3c175873f05de 0x1d0423886d90006 0x1d4c2c585930eb6) (w 0xe4668749008a 0x123c27789f9095d 0x1d4c143830f1396 0x1163a7875b0b16)) (q (w 0x1d0c0ad82cd1149 0x2824179821f0df2 0xfac41d42918a0e 0x18dc416809f080a) (w 0x120c32186470d1a 0x1d6a18dc319074a 0xa443a9436d9386 0x11c436c8a370b26)))) (q (q (q (w 0xa463a7836d1132 0x1be40b3894b105d 0xe26177874311d2 0x1d643a789cb09de) (w 0xc641ac8287061e 0x1d4418d87550522 0x1d2446685390006 0x117c3a287190eb2)) (q (w 0xc34187847f0242 0x14f42c58753050e 0x1d6c2c687410902 0x133606d898087d7) (w 0x1d0c2f5c2cd13f5 0x1d4c2838a09043e 0x141c1c445ef8b26 0x1c6418d87550632))) (q (q (w 0x1be21c4c7410e8a 0x1cfc177854f099a 0x117c1ac8389092a 0x1b642f78741147e) (w 0x1cfc1f5889908e2 0xc6c3aa874f0522 0x14f429c80030ea2 0x1c643ac8749119a)) (q (w 0x274c37c42918e8a 0xc6e09081270db2 0x1d0c37c81670909 0x1d042ea864705de) (w 0x1214512875b0b1a 0xf3c20285d50c8e 0xc3a883190522 0x6e2001c8cd0e92)))))) (q (q (q (q (q (w 0xcd420b42918bc2 0xfae50384108713 0x1d6c2f785070836 0x13362c987530b1a) (w 0x19cc24f83090939 0x73c13085b30cca 0x14ac41d857903fe 0x192432388cb105a)) (q (w 0x127626484831336 0x56c24fc5f90281 0x31c07086f9021e 0x106c21a84150d6e) (w 0x13343aa83a5093a 0x226423887510db2 0x1d6c3a983e11472 0x16442c685930eae))) (q (q (w 0x133638c874d0e9e 0x1d0c38d8967105d 0xe7443883510826 0x21c2209c507140e) (w 0x283a29ec34b06a2 0x120c327860f12ce 0x282410f8a070826 0x1d6c2c787530a0e)) (q (w 0x265a209c7570b12 0x116427984971072 0x11c436c87590826 0x1d3c44c8507140e) (w 0x163c3a985890eb6 0x1adc21a80030eae 0xc3ac853d03aa 0x1d6c44c858f0ea6)))) (q (q (q (w 0x7563a787570b12 0x16ac2f088e70371 0x12c40ff81cf063a 0x14ac29285790586) (w 0x20ec264853b0aaa 0x1c643a689970ea2 0x20ea0ffc755074a 0xca416187510a76)) (q (w 0x232c41681ff062e 0x190c32486471046 0x1d541d281ff8906 0x104e3a788f6863b) (w 0x104c19589d51181 0xc7420d84350d6e 0x7fc3ab431d9246 0x258a0ffc755074a))) (q (q (w 0x168432782c50bfe 0x1cfc0b984f7090e 0x39438d874303e2 0x216c20b88c1018e) (w 0x279427c44138e9e 0x1d4424b81f10992 0x104c19583291182 0x259c24386491196)) (q (w 0x7fc20d84350d6e 0xc741f1845908b6 0x1b640ea8755074a 0x1d4c44c846d08e2) (w 0x1d5c2c4858f0eb6 0xc26687410e9e 0xd4429841d58eb2 0x13bc50384110696))))) (q (q (q (q (w 0x272c23f81211212 0x1d4c143830d061e 0x12043a7875b0b16 0x14f41f541ff87c2) (w 0xa6413d431d8a0e 0xfae11c824d0e7e 0xfac2a6859f0a61 0x25dc242864f0bfe)) (q (w 0xd2c1a880c70d6e 0x104e20884190886 0x12542a4859f140d 0x14ee1f0831d0652) (w 0x14ec208841b0825 0x1d643a781ff1132 0xa6441b41ff87c2 0x106422188d50d6e))) (q (q (w 0xd6432d83170822 0x11fc24781211212 0xc3418787511396 0x1d4c1438a2f144e) (w 0x1d6c1b6858b0e7e 0xf8424087590e9e 0x28f21b6c755074a 0xfac2a6855111ba)) (q (w 0x1adc327816d0bfe 0x106c22180c70906 0xfae1d284110832 0x266c27684eb0cb5) (w 0xe9438c874d093a 0x104e3aa87510992 0x196c31284eb0ea5 0x4ac484835906d6)))) (q (q (q (w 0x132420989d51182 0xc5c19583290ea2 0x226423886d907d6 0x1d541d2836d0b2e) (w 0x75429c83e103fe 0x1d643a784cd0e82 0x20c417d40038006 0x38c06f88c083ab)) (q (w 0xdb618c840483ff 0x28ec19688c70391 0x1d0a1f5c4930d02 0x22fc4e64413916a) (w 0x13b63a184cd8db2 0x1b643a1816f0825 0x13344d144138d2e 0x1d4229dc7430826))) (q (q (w 0x1a5429d45559066 0x18fc30784ec8a77 0x113c35b80d10812 0xf0c24684670836) (w 0x13b6175873f137e 0x16bc20f863507a9 0x42c204840b00ca 0x268406d8145021a)) (q (w 0x18142e686371316 0x1d1423386d91292 0x23a40a9873f0e32 0xc3a582eb0eb2) (w 0x1d4418c84ed0e86 0x1d641e182eb07d6 0x1d042c587530e92 0x16243ab89bf0b1a))))))) (q (q (q (q (q (q (w 0xfae001874b0eb6 0x1d3c51484591419 0x19fc30784cc89db 0x106c22785790d6e) (w 0x104c2db8820899b 0x13322dbc39d078a 0x16dc246844f1392 0x119c27687510992)) (q (w 0x1d544df830f0eb2 0x1d5c2c587530e86 0xc3a5875b0b12 0x140429244cd87d6) (w 0x155c41d45b78742 0x19542db8653142e 0xc6426482c30322 0x20b446584ed0ea2))) (q (q (w 0x182430586371046 0x1d143a6853b0c0a 0x162c3a987490eb2 0x16243ab89bf061e) (w 0x1d54001874b0eb6 0x1d6a1f5c4cd07d6 0x255c20844cd93de 0x12344df843d0686)) (q (w 0x1d2c1f589bf087a 0x27aa276c75b0006 0x24243a085e18256 0x181441180450b1a) (w 0xca438d89490ea2 0x104420a86d9062e 0x1d6c3ac83e108ce 0x13344df843d0e86)))) (q (q (q (w 0x13b4245815307d6 0xb0a022c0030e96 0x104424783170652 0x1d643a783e11396) (w 0x14ec3028823061e 0x10f427680450eaa 0xfac3ac84cd137e 0xbfa022c0030e96)) (q (w 0x11943a543eb91d2 0xc52001c0450006 0x15b2022c46f08d6 0x1b64235804509ae) (w 0x11ae3a7874302e6 0x13cc27d838113b9 0x288c30f85de8917 0x1d5426d887089db))) (q (q (w 0x72229dc39d074a 0x17be25f84bd005e 0x1be42c882ef0e81 0xa142f745f98eae) (w 0x187e25f89ad0b0e 0x189617f828b0b01 0xf4e1e980d50815 0xc52329c50909e5)) (q (w 0x10e418a465b89b6 0x135c25e46638882 0x19ce26b8a048ccb 0x230419483e30821) (w 0x1d3c1b1836b062a 0x12f41a289b48d03 0x114422583148d2b 0x20861fd856c8e37))))) (q (q (q (q (w 0x20761fb837b1039 0x20be1ac845913a1 0x130a418c1db130d 0xe2419a84d70056) (w 0x1d3c1b18681062a 0x1a0628683148713 0x20e61458a0b1411 0x22d62b482a10b01)) (q (w 0x6ea46ec36312a9 0x16c403281bb8bce 0x88c169814504fa 0xbfc17d80db044e) (w 0x1d3417587430e7e 0x16ec14584ab0e32 0x183c41c87550bfe 0x56c29d84870c9e))) (q (q (w 0x1d3c44c84710db2 0x7fc07845e78006 0xf8c17581f10056 0x28c427b84170986) (w 0x179c3a483890652 0x135c2c3857f0b3e 0x4f43a784691132 0x128439f43898006)) (q (w 0xaa415187430d6e 0x18404686968943 0x14943aa45e780ba 0x261a41cc4c709b6) (w 0x167c27c81e90942 0x20e42bf85870ad2 0x16bc3118a2306e6 0xf4c1ac806300ca)))) (q (q (q (w 0x1d1418c838b071e 0x1a341c487510e32 0x192446586430c6e 0x11c436c815b090e) (w 0x1d4c3a788990a76 0x16c4bc43d38006 0x7a40f8805d00c2 0x31c27c821f028a)) (q (w 0x1d5420b84fd0a56 0xd1c1aa834d1072 0x128600184c709b6 0x62439f85e710d1) (w 0xa8c0ed81df0d6e 0x7c44c3805b0552 0x15a42cf84f903d2 0x20bc250857f0b0e))) (q (q (w 0x1a3446583d30e92 0x193c32186490b76 0x14ec36c815b090e 0x125c44c846d08e2) (w 0x4f43a5874f0712 0x1d4c2c887410bf2 0x1d5c2c4875b0b1e 0x9fc51e43898006)) (q (w 0x150c3a884c30366 0x17fc31b84070632 0x193c32180cf0cba 0x110424186b70e92) (w 0x14ec1a2845106a2 0x1d4c1c4841b1132 0x16442c7875b0e82 0x1d3c3a585f90b12)))))) (q (q (q (q (q (w 0x15b21c4c7570006 0x188a1e9c30f069a 0x11943ad44a18b5e 0xe261c487570b12) (w 0x161a2f3c2a30b0d 0x141c26e853303b6 0xc3c18988948bf3 0x1adc068873e90d3)) (q (w 0x21c244ac2a30552 0x254c3a148e7877a 0xb94173898691ef 0x1a5420682869247) (w 0x252e4198493068a 0x254e14383470821 0x254a4aac9ad0bdd 0x19ec514495387c2))) (q (q (w 0xf9c2a7467b89ae 0x25e63a7889892cf 0x25b24c0c92d090d 0x3340a049239246) (w 0x1d3c1a8889892db 0x268e0ad86f8932f 0x26aa4d4c37b0629 0xc1f08441050e)) (q (w 0x23b425749c38712 0xc64202863b108e 0xf3c1b18a110ea2 0x23b614382bf0ca2) (w 0x106c26383511356 0x27264e187490712 0x197437c81270bf5 0x106c14384510d6e)))) (q (q (q (w 0x19741e7889c8cbb 0x1d2c1d2858d0e82 0x252c3a883190836 0xe1c1c480031392) (w 0x1be232ec9c30e92 0x344067873f05e6 0xa1c44ec4510d6e 0x106c2028409079e)) (q (w 0x157c124854c939b 0x274e20d848293a3 0x1adc2af81790c49 0x8cc2288743130e) (w 0x1a5c15f850b043e 0xe741d385310a6e 0x1754307864713a6 0x19743aa89cd0c7e))) (q (q (w 0xe1c4a587510632 0x1d241c4874b0006 0x1d6c4d589c91386 0x197622089788c4b) (w 0x288a4e1c6250006 0x285404f86230612 0x190c065868d0c6e 0x1d4418c8483138e)) (q (w 0xd4429d86b71296 0x270c3a4897908a2 0xe1c38c874509d2 0xc20d874b0a72) (w 0x198a065c3890c4a 0x36c4c5453b88da 0x8e4126873f04f6 0x22744bc494b8516))))) (q (q (q (q (w 0x252c2a683cf080e 0x193c32185ff0c6e 0x14ec3a4855b0836 0xa9c4c3489d8e9e) (w 0x1adc28a82331387 0x1a5c4bb85310a6e 0xe741d283a70eaa 0x1d0444e8483090a)) (q (w 0x1d2c4cb85810b26 0xe24312855b0836 0x32e06587530006 0x18964c382a71435) (w 0x155618b83190aa9 0x288c20283d10a7d 0x14043468637142e 0x120c4e3899b0c86))) (q (q (w 0xe943a987190e8a 0x5ec0b380668a7f 0x12cc24385c10032 0x64441188770caa) (w 0x16dc43286690cde 0xe3c02184ed0a02 0xe943a2874d0c9a 0xc6429f841d0846)) (q (w 0x1706309819080cf 0x242c33484af0b6e 0x1d0a309c6270d1a 0x108c20e861300ce) (w 0x19ec3a883190a7e 0x14e43a2874d0a3e 0x254c3a484c70eb6 0x270c2c140678ea6)))) (q (q (q (w 0x13dc2a286b703d2 0xafc5108363084e 0x136c32888ed050e 0x254c3a484c709ba) (w 0x14fc03387548a7f 0x16343a0858b0ea6 0x22b440c40678eb6 0x13bc5038755074a)) (q (w 0x2354484854f06b2 0x10544f5885f062e 0x289c4c782870822 0xd7229fc74b07c2) (w 0x5c18483d10942 0xe3c04f84050086 0x190c34686371032 0x5e1d28483138e))) (q (q (w 0xe40c080570119 0x1d0c40b8987117e 0x16742c3821f0552 0x14a42bf85510abe) (w 0x192432288cb0d12 0x59c4c544a18eb6 0x194425084868c27 0x1741b785010c26)) (q (w 0xe943a6838f09da 0x1adc3a1841d0846 0x14e42aa8017084e 0x14fc3a487450e32) (w 0x162c3a9858d0e82 0x32c3a580670eb6 0x121a00bc0030712 0x5c43e86490c26))))))))) (q (q (q (q (q (q (q (q (w 0x16343a083a50e86 0x26ea00bc74b0eb6 0x261c1c5850b03d2 0x271c32188950d1a) (w 0x142c41844a18906 0x1bda322c5310a6e 0x1a5c177810902f6 0x151c1038231058a)) (q (w 0x142c0f484f50a66 0x1adc1548743130e 0x19141ce84a1084e 0x1d542bf85870abe) (w 0x14fc3a48555002e 0x16343a0858b0ea6 0x1d2c06580670eb6 0x161a00bc0030712))) (q (q (w 0x21ec17d40678516 0x128614582c71246 0x1b6429281731301 0x12842d1847109fa) (w 0x24e43a583a50e86 0x156c2bf84c70b06 0xc00b83890196 0x14fe28a85a28943)) (q (w 0x156c2bf84db12f1 0x193626d88988a8f 0x15fc3a784a10eaa 0xe2406580170ab6) (w 0x9a44c340178006 0x123c27c854b03d2 0x208c1c584af06b2 0x232c4f240cb8d1a)))) (q (q (q (w 0x2524302860b0196 0x11342c1828b0e86 0xc00b8389137e 0x123c27c40cb82a6) (w 0x208c1c584af06b2 0x61c49544a18d1a 0x18143a184131292 0x19be36c81530eb6)) (q (w 0x244338860f0825 0x824107805d1072 0x1a34250838f09fa 0x261c0f482eb0cde) (w 0x131c3ad80cb0abe 0xc6424684e106aa 0x135c3a889530e92 0x11341a684670db2))) (q (q (w 0x5c0018389137e 0x6421088d68197 0x102425980410216 0x18dc4118943028a) (w 0x24aa250c0cf0b9a 0x1284302894905d6 0x61c3a186f90d6e 0xe841d4869702fe)) (q (w 0x119c18c86d90196 0x254c246874902a6 0x162c2c687530e82 0x131c26b834d0ea2) (w 0xcf438c87450e9a 0x5c1c489bf089a 0x19ca065c75b0006 0x1784484466f8926))))) (q (q (q (q (w 0x2524302868d105e 0x1b6424681530e86 0xf8440a84670686 0x178614589bf089a) (w 0x99a30fc4930c3d 0x6e42d780b9047a 0x12d426580190bb2 0x17942f48191095e)) (q (w 0x288c27686210c46 0x1a242ce85010a06 0x22fc4a486070c12 0x54c23386d90e86) (w 0x1c643a2874d091a 0x15fc2a8833d0a72 0x208c30f87510516 0x1a341c5838f0086))) (q (q (w 0x1d042f087490aaa 0x26fc22685870b1a 0x162c3a98003002e 0x2e61c480cb0eb6) (w 0xf1434b80611315 0x1554346838f0172 0x16343a085e10e92 0x5c4df844d0b0e)) (q (w 0x1d6c2c587530006 0x1b6205cc3890196 0x12340a98467137a 0x119c20941b98516) (w 0x2e430281b9078a 0x26fc22680cb0b0e 0x2e600b875b0006 0x644020810b119d)))) (q (q (q (w 0x12bc0a281410032 0x105418b80c70966 0x6e629c83e1102a 0x6e43a485550941) (w 0x208c344859d0a42 0x252430286070b9a 0x1be435b8743117e 0x119c0bf81870db2)) (q (w 0xea4246869702a6 0x1d4405c839d0742 0xa2c2c587530c3e 0x32c2bf85870aa2) (w 0xcf438c87450e9a 0x5c1c489bf089a 0x26aa05cc75b0006 0x15fc2c3855f0c8a))) (q (q (w 0x2e43aa83bd09b6 0x26fc22688690e9e 0x1d6c00180170712 0x1d0a001c01708ca) (w 0x2e61cb8017933a 0x32e225831506c2 0xe5426884b70915 0x32a0dcc3650676)) (q (w 0x53439b40cb88a2 0x10141e7845f0212 0x193c32185bb0c6e 0x5c11ec05d090a) (w 0x1d1c1ca8397062e 0x1d2420d82678006 0xe541a2833a8713 0x17404087368827)))))) (q (q (q (q (q (w 0x1d1c1b283888897 0x114444c43898006 0x1d5c1c489e88943 0x1d2c3a7865d103a) (w 0x27c439b4389899a 0x10141e7845f0212 0xe5c4c9831700ba 0x8140f944b5872a)) (q (w 0xcc442684168997 0x1c403588c0899b 0x140621389fc80e3 0x1894491850f0b45) (w 0x5e00b83988a07 0x1be40b2883f090d 0x174038814f0d2e 0xd941ca839b073a))) (q (q (w 0x148606380030e8e 0xcbc1f1841713d2 0x1d1c3ab87491262 0x20842bf45558006) (w 0xe5419289790372 0x22220dcc3650e9e 0x1be40d9858701b6 0xbbc4a284d70e7e)) (q (w 0x1d6c3a0897905d6 0x16763ab85890b22 0x175a2ecc42713c5 0x16722ebc40b00ba) (w 0xff40dc864f0bfe 0x1d2c00187470aaa 0xa140e4459d8712 0xe6c2c3802703ae)))) (q (q (q (w 0xa16192894509ae 0x25e42ce846b090d 0xd940dc839d050a 0x15541fe80030e8e) (w 0x1d5c4f4874b0712 0xf8c160845e8373 0xe5c02588c103e6 0xfec18a4285899a)) (q (w 0x1d3c46883d31306 0xd342bf42c186fa 0xb0444c859f07a7 0x13ec10282850583) (w 0x27a43a7836509e6 0x1d5c00187470e92 0x15fc2cf856c850b 0xcec1ca830f068e))) (q (q (w 0xb0424b836509e6 0xd9427984fb040a 0xff44f484970e9e 0x1d1c0dc8497050a) (w 0x6e61c487570006 0x221c26689e70731 0x51437c4285865e 0xa1405784168583)) (q (w 0xb02142c931065e 0xb0602e80c7029e 0xe5a1c4c8d5082d 0xda427d846b8096) (w 0x105c1f185208aab 0xc3a3832f1262 0xd9447c83948adb 0x104405785208b3b))))) (q (q (q (q (w 0x207444c832310c6 0x1d3c4f7875b0b3a 0xe52290c0030e8e 0x99c3a4459d864a) (w 0x5140a686f884cf 0x1741e7840308be 0xa7c14e80328807 0x187417f808b0b7e)) (q (w 0x7419087430a0a 0x258411e8403080e 0xedc1cd869700ba 0x18dc4bc833d064a) (w 0x190c30785bb0b86 0x99c1ce84830c9e 0x1d6c3a487550956 0x1d1c1b288cd13de))) (q (q (w 0x1d2c0dc87590006 0x1d44d1823c803b 0xe541cb8697062e 0x266c36c839d075a) (w 0x132427984fd08e2 0x1d6c00e8751092e 0x14843a488cd13de 0x6e43ac874b0eaa)) (q (w 0x76001874706ca 0xebc1fb847708ad 0x1d2c3a788870ada 0xce001874706ca) (w 0x125c279850713d9 0xd943ab81b90066 0xce00e80030e8e 0xcc3a488cd1469)))) (q (q (q (w 0x6e43ac874b003a 0x7fc35b401d8eae 0xce20d8435082e 0x2da045c3610ca5) (w 0x19e424240b7817e 0xd9c23b8388817f 0x1adc3a7839506be 0x744f441b992ee)) (q (w 0x141c424401d8eae 0x88c11385b283ff 0x99e2a0827a847b 0x1d0a190c0db0289) (w 0x4ac46043898c26 0x255c48489950252 0x23da201c58d0e82 0x17ec2a285850516))) (q (q (w 0xd341db847f0242 0xdec40e8651061e 0x1d2c3a784b50916 0xd9451487510eaa) (w 0x1d241c480030e8e 0x16343a083650806 0x190c30785bb0c6e 0x1d1c3ad874b0c9e)) (q (w 0xa1a201c01d0006 0xf7c18a44578646 0xc9446082870a0b 0x1d02290c74f0666) (w 0x12142c685418712 0x100e3ad874b0806 0x1ada2a2c2eb1309 0xa164bb8285088a))))))) (q (q (q (q (q (q (w 0x1d643ad84031355 0x14ec4a9857e8807 0xf4a29dc55b0e9e 0xd943a784b5103a) (w 0x1a5c1db80b887a7 0x25e41b283d312c2 0x16ec31b853b0e92 0x1d1c2ad864f0c86)) (q (w 0x24e428140b98006 0xe7435b80cb0b06 0x2e4242848312ee 0x156c00187470e9e) (w 0x10e416088508173 0xcbc3a7893112a2 0x111446283148197 0x1a5c35b83b1076e))) (q (q (w 0x1d3c4b08977050a 0xf4c1f080ca87a7 0x32e32785bb0e96 0x12541e9c3e10a91) (w 0x156c00187470196 0x743ac84030172 0x83c04740cb8e96 0xd541f285a300e2)) (q (w 0x24842a486251246 0x12542c1857f1272 0x1adc1428697088a 0x54c4bb839d075a) (w 0x1d3c06584850906 0x156c3aa80030e8e 0x743ac84030172 0x21442c140cb8e96)))) (q (q (q (w 0x1742a684691296 0x10240a283cf062e 0x1cfc37c80db080e 0x164c3a082eb05de) (w 0x2e43a9855b0e9e 0x18dc32785ff0b76 0x83e00187470c86 0x83c142c5930a81)) (q (w 0x244a107c0b90ea6 0xa14242443986f2 0x1d4c0658749041e 0x1d2c3ac84030172) (w 0x25dc49f40b9803a 0x3b435b83670df2 0xc3a380e501de 0xe7424140cb818e))) (q (q (w 0xd9451440e58372 0x1d6c00187471356 0x287c23f40ed803a 0x117c186830f144e) (w 0xf841b28287132a 0xc3a389ab01df 0x285a107c01d0eb6 0xe741d58395062e)) (q (w 0x20ec2cc85571336 0x190c3238637105a 0x1c2201c3650992 0xe5c34b850387ce) (w 0xc6c1ce83ad08be 0x16343a084030906 0x14e4001874706ca 0x1d244d587510eaa))))) (q (q (q (q (w 0x1d2c3ad80ed041e 0x256a076c0b9003a 0x191c2ff882d11d2 0x121218dc73f0c9e) (w 0x31c065831b01ca 0x1d2c19783e112a2 0xc3a3801d0172 0x20cc1a683948197)) (q (w 0xd9446e8651064a 0x266418d40e58926 0x217c126807d0e7e 0x25f218dc0030e8e) (w 0x100e2a682eb0aa2 0x1d04323882d0636 0x131c335453b8b26 0x9c34b88170986))) (q (q (w 0x14ec1f388c100e2 0x16ec25a839906ce 0x192446586370c9e 0x164c3a087430c26) (w 0x1d1c07287530c86 0x26942bc44b58006 0x93439f88e910c2 0x1b6229dc7430472)) (q (w 0x11c404488a50266 0x1c42258697102e 0x1d0c309839b00ba 0x71c40b83ea8113) (w 0xc544608945076e 0xf74044837706ce 0xe7429d840307ce 0x16ec307874f096a)))) (q (q (q (w 0x20b432785ff0b86 0x1d043a186130c8e 0x1d1c07287530b26 0xc9444c40898006) (w 0x1d1c3a780890267 0x11c436c40898006 0x1d603a86f902b6 0x1a5c03a81330731)) (q (w 0x1214241839d075a 0x1d3c06587490112 0x1d543a580030e8e 0x22600e80ed0172) (w 0xd9418b89910939 0x123c24a82c309d2 0x20b441d85510a92 0x1d3432186471046))) (q (q (w 0x1d443aa85390e32 0xe7447c81b88197 0x1d3c06584850906 0xc3a383e10b2e) (w 0x16ac13b82908267 0x13ac27f81cf0962 0x1d3424e85250a56 0x1a5a0dcc4c90e32)) (q (w 0xe741d6839900e2 0x98418b831f0372 0x20ec2bc8407080a 0x232c41683cf07ce) (w 0x191c06586371046 0xc3a386430c92 0x1d543a884c90a72 0xd942c987528197)))))) (q (q (q (q (q (w 0x1d41c483970e82 0x120c1ce83ad0d2e 0xc3a380cb090a 0x4cc3a485970eaa) (w 0x1d2c05c80ed0112 0xf3c2eb4075803a 0x25c4309845f028a 0x1cfc37c874301b6)) (q (w 0xd943a482eb05de 0x16343a9874101de 0x190c2dd86370b16 0x1d6c00187470c9e) (w 0xe5a044c74b003a 0x2e603888c106d2 0x1042065c55d0a91 0xc9c05c40ed88ae))) (q (q (w 0x2e603883b70732 0x194206ec0dd0205 0x1c405c83970762 0x4a422f407186ca) (w 0x258424340ef87ce 0x3bc0388697075a 0x1d542c6874106ca 0x1d2c00e875b0112)) (q (w 0x1d6c4d580030e8e 0xd1c1a6893480e3 0x1d1c3a780e51242 0x1c42ad857f0006) (w 0x1d6403a841b003a 0x39626b88988113 0x1d420d857f0e9e 0x1d6400e80710ab6)))) (q (q (q (w 0x152422c83948267 0x248424a8347069a 0x156c2bf80890266 0x1d1c3a7875900e2) (w 0x1d420d801d0006 0x1d3c47c88148113 0x2242b888cd00e2 0xc3a380750836)) (q (w 0xe52038c01d0e96 0x26ac1b08287081a 0x1d3c3318441075e 0xa1a03ac0030e8e) (w 0xc9418a808987de 0x1d3c24988330116 0x1344099c58b0ea6 0x1c400e80030e8e))) (q (q (w 0xebc47541b98eb6 0xd941fb8413038f 0x1d40dc858b0ea6 0x1d1c038801d0e9e) (w 0x199a03ac75b0006 0xc5427b83af099a 0xf941ec874f057e 0xed448b41b981da)) (q (w 0x1d6c4ab80ec84c3 0xc3a3801d1356 0x187a13bc0750eb6 0xc344e0429189a2) (w 0x161c2af8644857f 0x136c32842c38afe 0xb0e14882bf0586 0xb0c1d783b50ca1))))) (q (q (q (q (w 0x1522161c0030e8e 0xb0c4d5431f87ba 0x1c400e807504ee 0x168a03ac7590eb6) (w 0x144c4bb853512e6 0x111433186b7075e 0x244a13bc41b0e9e 0x20a432742c38a7a)) (q (w 0x25dc280874306ef 0x160410f86b70516 0xe2626d88c908a2 0x106c3a7847d1225) (w 0x9dc3a483890ab6 0x151c00187470ab6 0x743a5875900ea 0x9c262407580e2))) (q (q (w 0xf6414342779182 0x1a0a1c4c74f062a 0xec62b883ef145a 0xec422984d30265) (w 0xc3a38071003a 0x1d42b8820f0eb6 0x26ac00188408267 0xc3a381330826)) (q (w 0x114a099c20f0eb6 0x4cc1da89ab0112 0x1d1c038801d041e 0x1d6c03a85710006) (w 0x6e41b083888113 0xe644f383948267 0x4cc1da8323099a 0x1d1c4d580ed07ca)))) (q (q (q (w 0xe62076c75b0006 0xc5429083df04ee 0x1d3c249808b0aaa 0xd9419d4133850e) (w 0x1942099c1330373 0xc3a38133075e 0x83e13582528267 0x4ce3ad81331355)) (q (w 0x87c39f854505f9 0xc9c204886701b6 0x1d1c3a78317068e 0x26aa13bc30f0006) (w 0x25fc13b8287926a 0x1d6c3a788570e86 0x183c0018747076a 0x121432186370c9e))) (q (q (w 0x15c446687490ae2 0x37213bc0ed0266 0x8cc4c386f9017a 0x281c433850b12ba) (w 0x2e40038017068e 0x54c1da830f0e9e 0x25dc35b8039099e 0xe6205cc9610d2e)) (q (w 0x12541a389cb0a06 0xe426780b90a36 0x25844bb86970d6e 0xed4187830d0e9e) (w 0x224076813304ee 0x1d1c038801d0e96 0x22603a85710006 0x16ec16083e11275)))))))) (q (q (q (q (q (q (q (w 0x13401984850c9e 0xed41918399072a 0xce001874712f2 0x2e600189350e8d) (w 0x23042b1824b0a99 0x14544638027130e 0x2f626985310986 0x12542a7831b0dad)) (q (w 0xe641ca804d017a 0x1d4c0018747076a 0x37617586d6817b 0x20437c80db0e7e) (w 0x2f41e783e7080e 0x18dc1cc80b90ea6 0x25e41da84850c86 0xcc3a48571119a))) (q (q (w 0x23a205cc0030e8e 0x1d4c10f82ff01ba 0xd1c193887110ce 0x183c3a180b9064a) (w 0xcc46684850c9e 0xed418785710e9e 0xce001874712f2 0x1d4a00bc3b5002d)) (q (w 0x5c1a38871050a 0x2244bc83b50066 0xc3a3807100ea 0x122200bc01d0e96) (w 0x122200ec525125a 0xccc1cd4033884a 0x2cc055895080e3 0x2264e7848880eb)))) (q (q (q (w 0xc5205cc3250cc9 0xd1414340bd86fa 0xc3a388690766 0x5c4df875b0e9e) (w 0xf3c2ea840a81bb 0x36c190845f0ba2 0x17437c80510e92 0x20446083170646)) (q (w 0x264c1ca83970e7e 0x1d041b282eb01de 0x54c2c5858d0ea6 0x21a41d980dd091a) (w 0x1d6c3a780030e8e 0x5c4f68757137e 0xf8419184108007 0x5c23280028103))) (q (q (w 0x5e2b485828007 0xc5406ec3810a61 0x3be0c884ae81db 0x64a099c4931095) (w 0x117a015c02b015e 0x7bc27b427786b2 0xdd41f6825e850b 0x4dc09a81cf03fa)) (q (w 0x7f621f8416839f 0x13ea12fc29f0ee9 0xd9c1cb42878926 0xc6e1b283968583) (w 0x1dba191c58d0eb9 0xa7c515433b8b16 0x44c2d7429f886a 0x11d418a43898222))))) (q (q (q (q (w 0x3438f439588f2 0xec6004876b001e 0x1ae41dbc1790ebd 0x100e10a84c287d7) (w 0xfe61fc83ef0a91 0xfe209fc13f129d 0x1ec1cd444b8926 0x115e29c84ba88a7)) (q (w 0xec223ec3f7121d 0x7640e543b18ed6 0x12c6264864a893b 0x12d6508849313bd) (w 0x1a5425dc3510629 0x259a266c4930896 0x152a267c71f10be 0x1c7a275c2490abe))) (q (q (w 0x149227fc0ab00a2 0x18ac1d0838b06e6 0xdce41186690cbe 0xae208802b082d) (w 0x26a21d0c0ad032d 0x94a280c45f07e2 0x140e2a7854904da 0x153a28dc3e10a9d)) (q (w 0x14861f0854904da 0xf8429082530a9d 0x15064a089128a77 0x12f426281d90391) (w 0x151e09288e28a8b 0x132e27d84cb09e5 0x155e20a893b0a81 0x14022b6c3490205)))) (q (q (q (w 0x16661cd83970686 0x13ea2dfc3290629 0xdec1e645c386ca 0x175e19784c2879b) (w 0x106420a80291209 0xd8c1c084f88bc3 0x9c01484c48bcb 0x105419485408bd3)) (q (w 0xca420b45418832 0x1400580f28bf7 0xc9e19388fa81e7 0x14c2309c4d1097d) (w 0x143c342461d89b6 0x9a425282bd09ea 0x160c49c857f10d6 0xaf422c84fa8c4b))) (q (q (w 0x19162ad85490a96 0x21ac0d784bb0b01 0x189432284bb84a6 0x156c2a58549016a) (w 0x13e415d82528c4b 0x14342d1837904d6 0x143c17085a284d7 0x21ac13484a50d0a)) (q (w 0xaee2c189390afe 0x9ac15d83f90c49 0x156c2a58549016a 0x76c29b851c84d7) (w 0xd442c082ab034a 0x129c38d8315109e 0xaf427584f509f6 0x152405a826b0976)))))) (q (q (q (q (q (w 0x203215dc3f90a96 0x1f2a15ec78b0b1a 0xea44eb43f98b1a 0x18962c687a88977) (w 0x15542a2840d066d 0x19d2206c00503de 0xe3a15dc2bb0702 0xea429546458632)) (q (w 0x761d2801c8a57 0x1a72324c0db080d 0x5963cc86ff02ca 0x192e3c0858d0fcd) (w 0x251a328c50b09e9 0x11642a4465381b6 0x1a1443581e909f6 0x129449c858304d2))) (q (q (w 0x152405a82bb0afe 0xe941c642bb8a96 0x1996029848a8cbb 0x1862333c5590bd9) (w 0x18663f8800d0012 0x1e1400680090e45 0x3430b466b801e 0x1c2c007870b0012)) (q (w 0x15ae1fd856a8ce7 0x24006800f0e4d 0xe9c24346758f3a 0x2fe05f85768cf3) (w 0x131233dca3b066d 0xc643cb46838926 0x124c25f46898f3e 0x79428784f48d2b)))) (q (q (q (w 0xe9c1d687c48d2f 0x1b5e1de85368d6f 0x15f620a857d0a99 0x14ca36cc68d0719) (w 0xf9448346f78a0e 0x1cde2ad85a28e33 0x23404a837f00b5 0xdfe1c08518812b)) (q (w 0x271a28cc1ed09f5 0xdfc2d14741884e 0xefc1e2831486ff 0xd3429683c88e97) (w 0x81433943c986fa 0x1d360f286508a5b 0x231a3a7c3a5090d 0x137c25f84bd0686))) (q (q (w 0x8c4119867289bf 0x1d4e01c81028ea3 0x1c4a3aac4d10a65 0xdec1e547598b22) (w 0x1d6e23481c68797 0xc5240bc5070b45 0x26bc15d4821878e 0x163437e48298926)) (q (w 0xd441a28832905f 0x94c00584ca9063 0x19cc41cc1bf037a 0x15242a7855f1312) (w 0x199430b48418926 0x103430b4665816a 0x157c33981bf07ce 0x179442086650a96))))) (q (q (q (q (w 0x1434288837d0926 0x112c18a83611422 0x19942a541bf8e16 0x6fc25f440d8a92) (w 0x2844286840d0af6 0x112c18a808b06c2 0xc9419984930e16 0x10364d68672837f)) (q (w 0x15522bdc4930abe 0xda4508849306fa 0x9144d886728ccb 0xda433284b504d6) (w 0x152c4dc80b50c2e 0xccc24981bf0af6 0x185c1b08504837f 0x6fc10281eb1422))) (q (q (w 0x6fe19283330e16 0xda418a83df0c2d 0x1c2c0df84fb0bca 0x6fe19283330926) (w 0x210433984d9097d 0x17941b08a110a22 0x15242ae855f062a 0xccc249870b037e)) (q (w 0x155430b41bf864a 0xdf428689cb07ce 0x1c2c18983611422 0x20e425f43df8926) (w 0x8144c4867309aa 0x124c50884fb096a 0x144649983148a0b 0xccc19281bf07be)))) (q (q (q (w 0xcda0dfc4930e16 0x6f451d83338a82 0x124c385867303e6 0xcca1efc053037e) (w 0x6940f285ef068e 0x93c05880ad07be 0x1c2c00380b50496 0x94a127c1bf0926)) (q (w 0x15242b285611172 0xcb41b1831507ba 0x124c385824f0c2e 0xd8c288424f80a6) (w 0x217c19684930e16 0x185a127c053049e 0x185a1efc33507ca 0xfcc45b832d07ce))) (q (q (w 0x1c2c029824f0a9e 0xdac30b424f8926 0x167c4e5451187ce 0xcb428885418a92) (w 0x93c27a870b061e 0x2b419945558926 0x139a199c0070162 0x7044da81a50ca2)) (q (w 0x15841998617066a 0xdac1ee85490aca 0xc541f984f5037e 0x1c2c12785e50aaa) (w 0x1594282424f8926 0xfcc1ec8a130a92 0x272a199c4930626 0xcd41ef83330d02))))))) (q (q (q (q (w 0x93c50884930e16 0x15942b081c08667 0xc4e18983dd0a92 0x188420f84290be9) (w 0x1a3431b8a23080a 0x1a4c1d485250cd2 0x272c0ee83cf0122 0xdf4286871109ce)) (q (w 0xc541b78a21070a 0x131c2f480230626 0x1c2c38289b5066e 0xc5c27487090e02) (w 0x13f438a81bf0e06 0x93c27d8a11040a 0x13c19941dd8926 0x93c27d81dd1212))) (q (q (w 0x163438b41dd8926 0xcce0f786f88627 0xe16249824f09f6 0xe1430b83e70a81) (w 0x28440ee830f065a 0x776249870b049e 0x284427d82050819 0x124c1a2832d0a22)) (q (w 0x14b2127c1dd0abe 0x26d42f28a1109b2 0xf7c1278315116e 0x15740df84930e16) (w 0x21020dfc1dd0abe 0x19cc26c84bf005e 0x7742498a11040a 0x1c2c18a85e506c6)))) (w 0x124c0ee855f0aba 0x49f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1139547609419415733),(14,34156139369260888915304480),(21,972895730300936330),(25,12987052816778589241376),(34,15302459549),(40,114363102093451),(51,136904768684089),(56,1040445326933213319),(58,1040449725315375251),(64,1094493471136932041),(68,36574286156395326617550880),(69,1085496717980852429),(74,435806883542358030672054009992),(79,465561775529080436816030842123767861755938),(91,64383048328715367900954771),(92,1121523315976560841),(94,1067478470241165512),(95,4464634536726706454560),(101,1121529913046376658),(110,132506722107597),(114,1139547610560651492),(118,8892375604000108183752),(119,108211921663782136115421254),(121,963870386017198219),(153,614091710584585833374241325254),(159,1967611635298214628990811881299983),(178,1008893187613786145),(198,1342130966025822218),(200,194621209395299),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,16242262243),(220,8671005660219488985288),(221,1765467131706925062),(223,4969792062786667197171128752750622),(224,623993417178057513059625566343),(227,1085492868750647503),(228,819750800968704134),(229,1035927981128999046),(231,25942769221037435847080815516898551768567796441114),(233,3579064714901120614422),(234,36574286156377732552261664),(238,74962366992199751054901278),(241,972895731106177177),(249,837765199746654346),(250,1053944578930204810),(254,1013428126947156118),(255,1139543212648317135),(262,129206173802669),(263,851282596369686674),(286,123616834470152191827386402),(287,16616688732438838669006218255830958086),(289,11289920815357093109778),(295,4969792062786667192668081632821278),(297,837769598330101906),(298,1089971177462849682),(302,4316799350066922192914),(303,9150404751430072582169),(304,1085485721589465289),(307,93696068076206599713513494),(309,9335174031210683580598),(315,14094123083),(321,837771247530205330),(322,1062978718233125003),(323,1094503917571096746),(324,8892371093253520957623),(328,75264598474127207284015278),(335,4464548950739721125913),(342,136351858475181),(349,9187577560622870315190),(350,138554572750960),(351,8671005660219488985293),(352,114363101986955),(353,9335137998015148269772),(360,702630265642000443),(389,14794739153262386675778),(393,138549068783646),(397,129206576603278),(398,9335137998014275797193),(399,134156727894229),(400,10551929453568162258958),(401,102266796220470),(403,1085481323139809415),(409,1058439931280580638),(412,8486475169637500305608),(413,128655075287094),(430,1486246156249423882),(438,12618036865563303231567),(441,13245271208861257801798),(443,1589806406348177440),(447,9335151511563211866284),(452,123615100291544634567647238),(458,125359426699421),(464,98416425255046),(472,819754099772031030),(473,1026944424327389391),(475,819708462119526425),(478,1085492869623087313),(484,1067481219825541326),(485,1008921229322158224),(486,1080987069898621072),(489,134156727894231),(490,1522279351851835410),(501,819738701575143457),(505,133605831123122),(508,138552290164795),(513,1044962120431968431),(521,8486479672687237652682),(539,1026944424662982860),(540,125358889853128),(547,1121521666642092236),(548,1026944424662892697),(549,1094503917571219669),(553,932356186829086859),(555,124807925784691),(565,936862535503929483),(569,139103523578056),(571,1026940026482163865),(574,125359426838728),(581,1135039063265132746),(584,118211795427475),(586,15705358563),(587,16242229475),(588,1544791853705740358),(590,1049465169229701254),(591,3579028655864109285398),(592,1139547610224992409),(600,37783396483986388673036368),(602,76171292834334579537576138),(605,34155069304946488477171729),(613,8670987639222433071242),(614,601709892008019875145216278732),(615,73450582312183234219262006),(623,1085494518957547689),(625,1080992019110232232),(626,74962293209726508034818248),(627,1117024664621220008),(629,1121529913046163637),(630,55497419007051623021921723318199173186),(639,62871780391747587306209334),(640,1026935627563204762),(641,8966135548799832473746),(648,73450914461674498262351902),(652,1058470170803527855),(653,133605831139506),(654,1135039063399170220),(656,133605831139509),(661,13577312602188029493265),(669,8966135551548611543186),(670,1139543212648243401),(671,1139544862318100653),(674,8523413684433464967302),(675,1008893738108371040),(683,1026938926634582166),(684,14942159955973048975366),(693,136355885498548),(694,65289410746611903719719060),(695,1135043461982617780),(702,75264598357019869989716118),(714,1837536825339363386),(716,1026934528051200142),(718,1040445877025063113),(722,14351864145614343323654),(723,8486466158039661658246),(724,14647012050793696149510),(725,14315123789751604543522),(726,2312442300355490579888528234397714),(727,15089733908562725388294),(728,14499591230488700059682),(729,15089887040847405711394),(730,3449143),(731,13577366650333038239821),(732,1292563883072208918),(733,3547423),(735,8523422700980582056135),(736,282282369181081207639739269186),(737,129207784562858),(738,3449113),(739,3547417),(741,3416349),(742,3383583),(746,3449175),(747,1044962121573064870),(748,12618009843415447429145),(749,1783493629810917434),(750,3187043),(751,14315123807345938333762),(752,8486470663288824971407),(753,1139547611231617208),(754,129207784546474),(755,1121523865061089449),(756,127008760782983),(757,3579064702804949336093),(759,8560329705972183711912),(760,11326598117525976858630),(761,3350835),(763,2892087),(764,9335174030111171870889),(765,1040450275608436886),(766,55497418957532510145617503549334413330),(767,3547447),(768,3383611),(769,80273610948675),(775,3547457),(776,3318099),(777,1121528813870399654),(778,14942313105852063088706),(779,711649014735487006),(780,8929034874177625145458),(781,15052993570294320398402),(782,1121528814205796553),(783,75264598447103960252350638),(786,16911958075),(788,24181431311140196295327758),(789,3514703),(791,3187027),(793,702641815480746012),(795,3383639),(796,2810143),(798,3514711),(800,1053922586415644778),(802,12322888959833724805134),(804,12617969311018801094687),(805,138553499009120),(806,1139547611097538788),(808,1085496717980573866),(809,26296202859679909463449614),(812,2941281),(813,9187564044325960188108),(814,12322934001327489499150),(817,1121521666105204940),(819,11031450212346624032774),(821,8412553066109837049914),(822,11437373169657520209951),(823,9187573052624927908041),(825,810742502202261534),(826,98967590600768),(828,1585320400450224145),(829,69823804974949734867583110),(833,1094503917571063974),(834,8412526043962317013138),(835,11806208973589243494429),(836,1035945567341568064),(837,132505111470256),(838,3383631),(842,1094503917638443174),(843,1139539913509036205),(858,684627416971264024),(859,1080977166776803345),(872,1116976274834137143),(875,8892375604000980631728),(876,1860030631871332366),(891,1139543212648366256),(908,73450730012249808406995078),(909,1121521666105114777),(911,819735405792378934),(913,837749804301860922),(915,80273610948672),(916,1544778107864006670),(917,927821796849270862),(919,1008886590141939808),(920,7822338331537795268742),(921,23879015370781403396653070),(923,1139547611231781052),(926,1135006073687965820),(928,3579060207452397182998),(933,1026944424327389329),(934,1085496717980590253),(935,1585329197751590944),(936,8892141388778314014750),(937,65289410570967669760229521),(938,1121528814205984944),(940,133051510644766),(941,1139543212178415823),(1034,133605160050886),(1035,1139544862318485692),(1036,12322934001327489499206),(1037,196819561537571),(1038,15302598865),(1039,113813011112078),(1040,8892357580805304320145),(1041,3383655),(1042,2629919),(1043,1445673074652561430),(1044,9187577560622870356153),(1045,19647110820264355939139598),(1046,3449209),(1047,102265185607710),(1048,1094503917571219657),(1049,1094503917638443206),(1050,139103590367388),(1051,299615645461932312132019552281),(1053,13872496542763753201752),(1054,1292586425275514912),(1055,1589788262728384526),(1057,36574286196931022469922886),(1058,10670833722),(1059,3481959),(1064,8412692695292820635790),(1065,711635265403674654),(1066,1026937277300465809),(1068,1058439931279917086),(1069,8412683683694915035271),(1070,1008885485730537503),(1071,1094477525801844870),(1075,596757225119620152176533700742),(1077,837771247731761298),(1078,139104596893867),(1079,8322285632),(1080,1139543212648366288),(1081,1139547611231568050),(1082,1121530463808848073),(1083,3514721),(1084,2892097),(1085,176478126473248),(1086,3481935),(1087,1085491219751575712),(1088,86322065752122),(1089,3579028674007997480992),(1090,1134987379708313724),(1091,1040449725382910154),(1093,3383607),(1094,36574286084320138514333728),(1095,19647258430258388293386262),(1096,26599578080272879938953242),(1097,1292563883072307222),(1099,1117010367546572857),(1100,16980410568),(1101,9150593984536427307062),(1103,1117015865104793657),(1104,16980418748),(1105,16309330098),(1107,716152614697943104),(1108,1139547611231699122),(1109,1094504467595583658),(1110,184174707867680),(1111,29319698112943135964528654),(1112,1139547611231748312),(1113,2744607),(1114,1139547610493149365),(1115,1058471270986375368),(1117,1134992872366907451),(1118,8929061886975671803965),(1121,16309330130),(1123,132505111175335),(1124,132505715417264),(1129,1053957775351300234),(1131,2028448957264014187361744988487686),(1132,2028404384168011861222355525255174),(1133,1693481561117065272),(1134,139103993348301),(1135,716157562165182528),(1136,936862532081139847),(1138,1135030265561317532),(1139,76473450479742294387597524),(1143,129206509420686),(1144,129207784038539),(1145,13872496541113814548536),(1146,1139543212648317098),(1150,1085497268072218825),(1151,125359426773199),(1152,129206710821018),(1153,1116927895785627673),(1156,133605092835482),(1157,3449191),(1158,1040449725315760270),(1160,118211594215559),(1161,125358889861320),(1162,1026938926635032726),(1164,968389382498336903),(1165,29319698112917294823981070),(1166,15302664392),(1167,833265998635532440),(1168,75264635363109006095352008),(1170,1896046233139953686),(1171,118761685950614),(1172,10551803340134145040406),(1174,3023201),(1175,133605160050838),(1176,1040450275608510671),(1177,16309305557),(1178,129206576603334),(1179,1585320400987095065),(1180,136905573990569),(1181,118211594494102),(1182,157786428866592),(1184,14094540954),(1185,10551929440923711389721),(1186,127007620407462),(1188,11806479192865420607517),(1190,1121528813870252208),(1191,29319698144468883111936022),(1192,1040449725517127830),(1194,75264192600716640590938286),(1196,129207784259723),(1199,29319698112943136233275424),(1201,1396214294534086678),(1202,16926990841650492131721238),(1204,29319698112917294823981078),(1205,13577312604388730871887),(1206,10551785325735635533849),(1207,1121528814205984976),(1210,10551893412126692425745),(1213,1589832798117363792),(1220,8966176068551625236614),(1222,37782510927659966457446429),(1223,118761685926023),(1225,114363102478471),(1231,130307430449352),(1232,10551929453568162258970),(1235,13208413754460270772294),(1238,1121523315976634537),(1240,1121523315976364201),(1241,70126220951341723301773511),(1242,8560329705974331457736),(1243,1040455772629418119),(1244,1121530463808970968),(1250,1612413468148555846),(1253,76171477315282266889027794),(1256,1121529911972421813),(1260,115462278439051),(1261,1292568831210225696),(1264,118761685827607),(1273,34155991687204313848217632),(1274,13208337187768711700559),(1275,968389378673074311),(1279,1085494518957547718),(1280,8966203116541158547657),(1281,1139537714620326087),(1283,132506990485703),(1284,132506990485680),(1286,623996742166823858302160109778),(1288,1094504467595583690),(1290,8296332496021207130562548075782162),(1292,1950141653927059482),(1294,1094503917638443079),(1296,132506923581645),(1301,3579064702805016510496),(1305,1094492920508293259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93c196885f105d 0x1c5c24981bf0a9e 0x124c275882e837f 0x132c22588b6849f) (w 0x94c14082f10b06 0x124c2a4854b016a 0xe1412682ba870b 0x2d430b832d049e)) (q (w 0x1c5c0df85490a96 0x6fe0ee84930e16 0x19cc287886d1155 0x9ac2a582451362) (w 0x2562126c4930ab6 0x77412681bf03d6 0x9144d886730926 0x2552127c49303ba))) (q (q (w 0xc541a284d705da 0x157c12989890bca 0x14249870b0aba 0x77412681bf0016) (w 0x124c12782bb049e 0x144427d424f83ba 0x77412681bf000a 0xccc249824f0a9e)) (q (w 0x6fe0ee824d037e 0x77628484d30629 0x774273830d0969 0x152c1f9855f0ac6) (w 0x28442a28673048a 0x1402981ef03d6 0x124c26281d90e16 0x7ca0f5c1bf1066)))) (q (q (q (w 0x2d41248617038a 0x2162122c5490a96 0x9142b187170b1a 0x6fc24984c50356) (w 0x79437c41eb83d6 0x13140ec81eb0ce6 0x7ae0df88330926 0x152437c81c50a21)) (q (w 0x76428786730ac6 0x13ec0df8833098a 0x91624981eb09ea 0x6ac0e182ed04a5) (w 0xc3c2b7854b0df2 0x20cc26281d909ce 0x179428e81ab037e 0x124c0f584f5048a))) (q (q (w 0xc542ae831e8387 0x17940df883309ae 0x70c385849303d6 0x70c49981dc8387) (w 0x13d40df88330e16 0xfca0e1c49303d6 0x19440ee86730496 0x20cc26281d90e16)) (q (w 0x124c0f584f5037e 0x157409942458386 0x135c18a4133861e 0x19cc28781331396) (w 0x1c2c05a824b0a92 0x6fc41984c503b2 0x124c0f585e509ea 0x15ba099c2450386))))) (q (q (q (q (w 0x14720e1c6730a1e 0x135c0e181ab0ac6 0x4cc2a583f3062a 0x7ac27a85e5048a) (w 0x6fc41984c503b2 0x1bf2099c70b0926 0x10ac35d41bf8626 0xd1c19c41c38f1e)) (q (w 0x10943d341eb8822 0xc34224887e848b 0x4ce09987128493 0x161a125c15512d9) (w 0x1c1a126c411068e 0x93e42e869302f6 0x123215dc04700b5 0xe942444313886e))) (q (q (w 0xb340b98882863f 0xcce21e847c865b 0x1a120b2c24f02c9 0xed430e4385801e) (w 0x77625381dc87bf 0x272a126c4410499 0x5e414f440d9186 0x107e3c2866a853f)) (q (w 0x10a61f9856f0a95 0x4b2215c02513ed 0x1b5a21ec005000e 0x124c4d9447d845e) (w 0xd942cc44d99066 0xbc25c849c89d7 0x1f2c1d386ae805f 0x12942538532893b)))) (q (q (q (w 0x1f2c18c88008973 0x14360b686de8a0b 0x13d4279805303e5 0x1a941d487be8a23) (w 0x13d42f2851c8a4b 0x1ff4264880e8a5b 0x150633d84c48a67 0x6622aac56b0a7d)) (q (w 0x128c004800d001e 0x15ae26485748ac3 0x263a038c07f00e1 0x42c2d7456f87c2) (w 0xdac4ec457b821a 0x10641a289128beb 0xcd42614621882a 0xc6404f4651892a))) (q (q (w 0xa841518560813f 0x13c02989088ccb 0x3400786b48cd7 0x19ce36380090d8e) (w 0x3c00680090c81 0x240ca467b8fd6 0x243954681801e 0x1a163e0800f001a)) (q (w 0x1e2235ac55b0b01 0x1b0a363c5910b1e 0x1a3a37cc0db019a 0x1dfa395c17102da) (w 0x1fae35d86fd019e 0x1be435c80cf0ec9 0x460068010905f 0x14da30cc00f0c31)))))) (q (q (q (q (q (w 0xf842ab48398776 0xd1c1a888149083 0xd0c1a588149093 0x65c1b381ea9097) (w 0x20542a684b7015a 0x10e41fd89330ade 0x21044848849062a 0x9f225bc3e11282)) (q (w 0x57c17d484d81b6 0x16443f1484f852a 0x216623886e490af 0x217625484a50afd) (w 0x94a11bc1db046d 0xaa4342485f8016 0x16343bf4861854e 0x2196456838a90c7))) (q (q (w 0x132a0e2c1c5136d 0x16443ea486986ca 0x1ae03582c090ff 0x13da160c04f0259) (w 0x13da444c50906c2 0x1d2a44ac50906c6 0x1124246847588ea 0x1a8c372889d88f2)) (q (w 0x59c0b181590f9a 0x57c36187d102a6 0x14ae114852a8d47 0x1232452c1b304fd) (w 0x35c2d248ad8e96 0x22e61d68486916f 0x22fe43184710fb1 0x1f4a460c55111b5)))) (q (q (q (w 0x282444c47d38b26 0x173415b8140918b 0x174415989249197 0x181442742b38282) (w 0xb34087824b0b9a 0x232e465827a919b 0xf41f6837511ad 0x121c24280d301ae)) (q (w 0x24a40a18137026a 0x18342e685cb10ee 0xf608786050c0e 0xa2c44b84510b05) (w 0x226419e803d05f6 0x1f443e787ad0f9a 0xb3438287650e5a 0x1f3209ac4650f2e))) (q (q (w 0x1cb43e787ad007a 0x20b42ba834108ca 0x225c44682fb0c12 0x4d42a8855b0fae) (w 0x1c1443187d90eca 0x1dfc45f86e5059a 0x2334361403d8f2e 0xf43cb87050dca)) (q (w 0xf63b2877f117e 0x9e209ac87f0efd 0xf43ea42798366 0xf63b2877f0482) (w 0x63406980d70ccd 0x164c0fc803f1252 0x18042e582b9026e 0x43c30286070b9a))))) (q (q (q (q (w 0x156c2508582807f 0xa2c44b887f0fa2 0x1b5a06bc79705f6 0xfc06b413789b6) (w 0x1cb43d684710dca 0x216201fc7050eca 0xfe3cb803f059a 0x11c437282cd111d)) (q (w 0xfc361882f052a 0x1f643b2877f007a 0x1a8c382879710c6 0xf617a87970e0a) (w 0xe5a01fc59f0afd 0x20da06bc81f079a 0x23244cf41f9874a 0x34c45b42418a6a))) (q (q (w 0xdd628388c48683 0x9aa01ec03d0e91 0x141c29a43cd8926 0x1286417870487db) (w 0x16aa120c3f70481 0xf9c12945758682 0x13c2cc46078a92 0x13da333c4fb11e2)) (q (w 0x196a361c2010412 0x145e29a85370a2e 0x145c1e0c3c11041 0x9cc13785a28a2f) (w 0x196e178803c8b47 0x1d2236bc7d30efd 0xd442c1465b8cb6 0x1cb61e388fc8dcb)))) (q (q (q (w 0x14da174c47105d1 0xbea3b2c4d3078e 0xa5c36d47cd852e 0x17c62f882428f9f) (w 0x1e8219dc33b0eed 0xc843af47d18b16 0x2a605481048fa7 0x4162d485c90229)) (q (w 0x45618083050815 0x17260c780a10be1 0x26822f8c22505fd 0x19223ebc0db1126) (w 0x109424247d98c6e 0x1a841d286a89043 0xd4422a46a98d6e 0x11562c1858107ee))) (q (q (w 0x1c3a35bc2330a6d 0x1ae241bc7170b16 0x1af212fc6d104be 0x1aca368c6d11206) (w 0x21661fe882f01a2 0x160a340c00d0d01 0xe12431c569054e 0x1fc2119c2310466)) (q (w 0x163c3e3487f9186 0x1fc430c458f8f86 0x1ab414b86988c33 0x1d3c496896a9127) (w 0x22de2c68776912f 0x22fe21282971455 0x161a12ec0a504b9 0x3c00848c589a2))))))) (q (q (q (q (q (q (w 0x9b41c240118012 0xfe61fc877c919b 0x1e32467c5910f8d 0xb9c39b48d18b12) (w 0xc0c39948d58a1e 0x15404748d78602 0x238e3a7877091b7 0x23a60b9817b0d21)) (q (w 0x27e3468637013d 0x23ae14b84250af1 0x1d3a476c1731319 0x1f3c378487990f2) (w 0x1d8c14b87c88f9f 0x1b8e0b986e291ef 0x1de247cc15b0dbd 0x16443bc48fb8b1a))) (q (q (w 0x107c2c9867a91fb 0x1e342c988028cf7 0x164c3e148038d8e 0x15ac3c747c38efa) (w 0x20122b5c7870f16 0x1bf2402c78f0b26 0x1e22387c70f0b26 0x162c3c847898b1a)) (q (w 0x164c3b749038b26 0x163439e49058eba 0x1634408473d883e 0x23443c849078b22) (w 0x5e43d148d1920e 0x58435e46cd8d9a 0x5e4359490f82ce 0x56c358491382ce)))) (q (q (q (w 0x5b436a416182c2 0x1fea0b0c1610d66 0x10d43c7416d8632 0x1de42c987a0922f) (w 0x249615080169247 0x1a42008c6a70021 0x1cae39586b102ee 0x1e2248bc9170d75)) (q (w 0xe1445447899206 0x144628385109257 0x201e4818789100d 0x1fe63c385930ff1) (w 0x1b62496c58d1025 0x105a36cc643074e 0x109c3bf432f865e 0x230c420493f8d76))) (q (q (w 0x1e22461c3e1024a 0x129425b47898b2e 0x216613a8858896f 0x4da2aac1ab0aa9) (w 0x60444e4137861e 0x219e25c8866913b 0x145a0c7c18f047d 0x124c2a4423f835a)) (q (w 0x92618882488a2f 0x8fa120c4b90481 0xe9c1c642318462 0x251e1028680847f) (w 0x252e3c383190ef9 0x1aac4a9c5910d35 0x1b3c2c886ba92ab 0x1b2c2c986ba92af))))) (q (q (q (q (w 0x256e06789288d97 0x19124aec1551251 0x4543d649618752 0x1dfc212878092cf) (w 0x13dc10983968eff 0x118c21b83388427 0x10dc493496b87c2 0x1df21dfc3bf0e96)) (q (w 0x1d6437e48cf919e 0x107c2c886188eb3 0x215e42b8780883f 0x249e40485910f15) (w 0x1e3a4b6c5910f1d 0x164c3ef477f8efe 0x6524b9c78112e3 0x65429649778156))) (q (q (w 0x243c48986fe8a5b 0x5de0bb869c92f3 0x25f63bc81790d75 0x74a4bfc2f10005) (w 0x1e924c0c45f079e 0x5dc35e49838b22 0x261623886de82ef 0x4024c3c4710da9)) (q (w 0x1bfa080c0bb0302 0x24f40a148f991f2 0x25660f78958927b 0x1b524c4c5910ef9) (w 0x23e44c5c17302ce 0x1c9c0b3861691f3 0x26462368476931b 0x242029c05308d5)))) (q (q (q (w 0xa742f8446b806e 0x23d41018554853b 0x23d421442038a22 0x6640ca81a3032e) (w 0x1aac23586ce8aab 0x17c6344879488d7 0x1416282858d1295 0x2ce05880b30a9d)) (q (w 0x1a260bd81790d1d 0x1de24a5c1730c65 0x5c434e49839306 0x1aa0b8c8e90dbe) (w 0x3a4420406b8776 0x26561fa810281d3 0x265e25284a70a61 0x722250c8590941))) (q (q (w 0xd5c46382150042 0x216626985370986 0x1a424ccc16f0d1d 0x1ac24cdc16b02ea) (w 0x68429649999332 0x267630786868a5b 0xc6a296c1990a59 0x16fc40a41498292)) (q (w 0x24e448f854a933f 0xd0c208491f8b06 0x41c13880c49347 0x266c4cc40c58206) (w 0x2666368875e84e3 0x1a460b181590d21 0x1e863ef81670f41 0x1b7c35e81550dfd)))))) (q (q (q (q (q (w 0x266e0af86b08fbf 0x269642780cd104d 0x26e236cc6d9090d 0x5d435249a98abe) (w 0x1a2a344c6890d8a 0xde4361868b86f6 0x179e26e85e686f3 0x2482141c0ad0505)) (q (w 0x5644cd492190ba 0xf140c3848c9337 0xcae195885a830f 0x1c1a298c37b0a61) (w 0x23e43cc86e702b2 0x16e62dc814090b7 0x40a4d5c22f0ec9 0x28224d7c0bb01be))) (q (q (w 0xe9438849b18a0e 0xa6c2d549b38e06 0x26de2ad88288537 0x26ee16689db1251) (w 0x5de34481770f31 0xbfa371c6e30f29 0xe9436649bd84be 0x1acc0b586d48d9b)) (q (w 0xce23efc7df1336 0x12321f8c3f107ee 0x20aa1e2c3c502fe 0x1a4a415c0610452) (w 0x1efa4cdc6d502de 0x59c37d49bf8dc6 0x158449549c18ece 0x266e348899a9257)))) (q (q (q (w 0x87c02e81b30439 0x17fc17f814504fa 0x1bea4e1c60f0b76 0x1012250c82f0942) (w 0xa0443544998932 0x142c3618534905f 0x5fe0bf86ae90d7 0x1c0a31cc6390815)) (q (w 0x271e3de87630ca6 0x221a4e4c0610289 0xbd4001435f86be 0x10bc219861a9397) (w 0x9ce13982aa885f 0xbfa219c8b30cb9 0x43c0a1487b90f6 0x159e2b389b89167))) (q (q (w 0x8264b782091299 0x32407c809b0281 0x273623888d08137 0x1c4c0b986ef05de) (w 0x207404b49cf82ce 0x273c3d249d38206 0x5bc0c386aa939f 0x11ec23986ef089e)) (q (w 0x1e944e787e30fe2 0x275e23386ee93ab 0x1e944e787e302de 0xbbc46849d98d56) (w 0x227437781590e26 0x27544e787e30fe2 0x275a389c9d90f4a 0x1e9438986cf02d6))))) (q (q (q (q (w 0x512389c9cf0fc6 0xe9445749cf8b76 0xd2c1a28934915f 0x4a405788d293ab) (w 0x276644c87a893af 0x51a36cc3a70db1 0x43c3eb41478c72 0x81c105809693b7)) (q (w 0xaa41538680812f 0xf7c26d803e8d03 0x266201fc85d1132 0x17e40d8425f84be) (w 0x6c626e88b1135a 0x14543aa822b0e8d 0x26e42b481b10d0a 0x144c05c873087bf))) (q (q (w 0x1584007800d0012 0xf7c0e3820912de 0x159c0d884a90ad2 0x1a1c37340099372) (w 0x220a006c7990f02 0x12e4163817b043e 0x1e743ed88a10d4e 0xe741dd83b90eb6)) (q (w 0x1cac34487988173 0xf7e326857e8363 0x7a447a45138f82 0x1f1c2c8877d0b1e) (w 0x1a14289855b092e 0x2401f85e7124a 0x14fc170825283d3 0x152c4318861016a)))) (q (q (q (w 0x178c2ad891f0a92 0x1d1a05ac03f03d2 0x1f1c2c8877d03da 0xf7a170c26b11ea) (w 0x1f0417084970ab6 0x7a6004803f03d2 0x7a424a80b50b1d 0x1d1a004c009007e)) (q (w 0x2d63e1803f85da 0x143c436845909f1 0x9ac15081e10d0a 0x178c458855b0a92) (w 0x164401f877c83d3 0xfe05a81e90f8e 0x1d8c38182390cd9 0xbc417a854d0f7a))) (q (q (w 0x181422c888b1092 0xb1c2b082f9041a 0xa2c2ad87370b46 0x26fc17f42e183c2) (w 0x19c4307846508e2 0x1e5417084fd0a4e 0x2602170c4c70516 0x57c3de87bf084e)) (q (w 0x2124232845b0df2 0xbd4360854d0e06 0x199443082690ec6 0x156c28784ef0ac2) (w 0x271a17cc1e1092e 0x1cc178854d0472 0x24422c884900ba 0x82c1068465137e)))))))) (q (q (q (q (q (q (q (w 0x1cdc2d1856111aa 0x87c11486a105f2 0xd541a6874705c2 0x156c14581e11242) (w 0xfc24b85e31162 0x243e28795016a 0xfe24981e88013 0x1f1c2c882ed0ef9)) (q (w 0xbb43e1403f807e 0x394458403f807e 0x2401f8746816b 0xfe0af89a48013) (w 0x3964da83430979 0x250a0f0c8f70f29 0xeec29a41e982be 0xb861768002841b))) (q (q (w 0x1a8c32d82ef0e09 0x9241ca42f98f2e 0xbfc29184888493 0x20b430286430af2) (w 0x161a1efc5d10b9a 0x178a139c57f04e6 0x207c44c44bd8e36 0x61e227818689f3)) (q (w 0x15a41bf447388e6 0x7b447a437f8356 0x60e0c182488a27 0x1d22120c81d0481) (w 0x1bea01ec03d05da 0x16443b94249828a 0x149e4d3879e8a2b 0x108e20e84230c35)))) (q (q (q (w 0x97c3ba88f30ed9 0x159e2c8875c8a7f 0x17f22c7c99d0c9d 0x27c202830907a2) (w 0x190c2c9868d0c6e 0x236204fc3190912 0x74400a81fb04c6 0x3ec17f809b01f2)) (q (w 0xf0c48e4015828a 0x884112829a8137 0x10e207dc2fd05f6 0x7461cb8399068a) (w 0xbea110c1590d0d 0x209c17d4015802a 0x1e3c14b8778844b 0xa6e480880684c7))) (q (q (w 0x1e021e1c90f0f31 0x13c40fa43d18b26 0x7d610e8053040a 0x102420583e907a9) (w 0x122623287e2840b 0x1f8a278c46511a1 0xe7419645e78e9e 0x1f8c19286ef126a)) (q (w 0x1fc4278889908e2 0x11c4408432d8f1a 0xb3e3c688bd059e 0x7d22fcc2c90339) (w 0x8341cb8399005e 0xbc411780771072 0x1fc444c402f8776 0x26c4269840283eb))))) (q (q (q (q (w 0x7d2106c507140e 0x11c437741f59362 0x1d5c10688988733 0x200c3c689070fe2) (w 0x241c0fa8802841b 0x84428841f58f1a 0x125c47a81f50402 0x200c3c68907041a)) (q (w 0x18c2ba814083eb 0xb2c16482930403 0xbf417f838d056a 0x19a430785bb0d1a) (w 0x1222106c5290ce2 0x1f1c106838d874a 0x1dcc1ac836509fa 0x84417884fb09ea))) (q (q (w 0x1edc39a821f0eae 0x272c3ac87130fde 0x200c0fa88090f4a 0x241a1ddc78d120e) (w 0x27821c6c7c7071a 0xc5c3ea827d0882 0xe2c18c84ad1132 0x222c34687fd0a66)) (q (w 0xbfc2638605097e 0x100e38987f113e6 0x5c2c384e1083d 0x1b3c407871b1132) (w 0x100c1458295052e 0x13f427a81e5042e 0x1fbc3db8735041a 0x23740fa88090fe2)))) (q (q (q (w 0xbc43b989071006 0x272c3ac87a50eae 0xd02106c78d0e26 0x8040a1440380c6) (w 0xad416582c90526 0x183c2dd82fd05fe 0x13cc27e85290ce2 0x1dcc1c6820d06b2)) (q (w 0x1edc39a875705e2 0x272c3ac87130fde 0x200c0fa88090f4a 0x622100c7c70f1a) (w 0x16c04980910072 0x86c23284711132 0xeec46e89cb0fe2 0x241c401869712b2))) (q (q (w 0x12444da405b8f1a 0x64c0e5831509ce 0x8401c8619002e 0x24423580ff01fa) (w 0x18a402e821d0126 0xaec087803f0d9e 0x1c4c3f886ef117a 0x1a5c4ac87c70776)) (q (w 0xe3402d84fb06b2 0x241c46e82f10ee6 0x1aac3c689cb0eb2 0x8043ab88030452) (w 0x11c43d281f51012 0x127a010c78d120e 0x104408787d501b6 0x11643f186ef0686)))))) (q (q (q (q (q (w 0x119440e84711132 0x1d641ce87130fe2 0x1e3448389cb0042 0x121c299897a80b7) (w 0x1f8c1e489450afe 0x119440e88990b3e 0x13ec279821709fa 0x1fc413a82f700b6)) (q (w 0x7d440487131396 0xe743c689071006 0xbc43ab40218042 0x199a010c0210ee6) (w 0x86c27c405b86ca 0xd9427d805b0996 0x1e3448387f10042 0x1fc427c40219006))) (q (q (w 0x1aac114832c8127 0x1e34483809300ee 0x125c0fa88090f4a 0x1d5c40183650042) (w 0xae42f6818c8043 0x194069818f0ab2 0x18040a1814100c6 0xb3c3d240938b9a)) (q (w 0x3f6087839881a7 0x121c08780930c85 0x11c43f186ef074a 0x1edc39a80d308ca) (w 0x1dcc48385930fde 0x1d5c113822305e2 0x7d440480210f8e 0x1c4c4e587590f4a)))) (q (q (q (w 0x11cc2f340938f1a 0x173443b89750d56 0xfc302860d0d9e 0x3f438987f105fa) (w 0xbc43b9809301a6 0x202401087c70eae 0x241c3ac87a503ea 0x1d4a010c78d1396)) (q (w 0x59c3bc40938302 0x3f61b2881e81a7 0x4ea07fc30d0655 0x18e419041818232) (w 0x1704257418d81b6 0x211c1c783a3073e 0x239422f418f90fa 0x7d611583848327))) (q (q (w 0x1b14383815f0785 0x16bc211420192f2 0x1aa429287e0841b 0x7b60f684f4842f) (w 0x1e4437988b30e2d 0x1e1c2c688008527 0xaee42e88ac8573 0xb3e21380d10811)) (q (w 0x1ea2195c0b10329 0x200a196c6910fa2 0x8bc29b438d85c2 0x19b42a186488733) (w 0x1be03780028747 0x251a1ddc07f0005 0x25c43bf43c3894e 0xf262b8865b084a))))) (q (q (q (q (w 0x1252235c9370019 0xf742a644899406 0x12b6238885a8923 0xf421e4c4650791) (w 0xf4649187a102ce 0x1f6225fc465100d 0xf4438744cb879e 0x1b742c986ec87a3)) (q (w 0x13e60b9892289cf 0x13e4288c47109cd 0x12fe25f8973100e 0x216a292c46512e5) (w 0x55c34e452985de 0x14ce4cd86df0dfe 0x12fc23884650a51 0x1ea40b387e68a53))) (q (q (w 0x15222a1c7a10b16 0xc4409b45498ab6 0x5560aa895a826f 0x9022bac00b13ad) (w 0x265c27242418972 0xfc618783f08973 0x20aa07fc31101fd 0x61c19644e582c6)) (q (w 0x228c233891d0fbe 0xbbc41b8543071a 0x1252196c529097e 0xf8428d8419066a) (w 0x26840a0803d018e 0x12fe196897f071a 0x201a294c4450add 0x9742bb454385c2)))) (q (q (q (w 0x12144b9425d880e 0x106c05a45c188ca 0x18dc32185c0816b 0x74e21281d28b83) (w 0x179e3f485930f05 0x17b63d985930ef5 0x14922fec425017d 0x150c19683cf03a6)) (q (w 0x24144e5870f01b6 0xff41e441d392fe 0x96446c43c98a86 0x28c020801b0316) (w 0x192420481fb039a 0x2684190827d04f6 0x16ec2ff863705fe 0x15dc33f86770c1e))) (q (q (w 0x15342a883c9111a 0xcb41c6829703a6 0x36c49185ed0bce 0x25fc48289cb0e1e) (w 0x36c2e084068037 0x153424a83cf016a 0x2014454855b1146 0xe34482870f0036)) (q (w 0x272c2a1832d12fe 0x10cc0a2401b85c2 0x62e42986fa816b 0xb4c02080190b91) (w 0xc844d0884d0cda 0x183c2dd85ff05f6 0x15441f0854c8033 0xf433b857703a7))))))) (q (q (q (q (q (q (w 0x7ee1c6897f0036 0xf41c684950a35 0x106212cc97f0036 0x31c12c83e11406) (w 0xcb40fd85cd0282 0x6c01e88a30a86 0x6620fdc38d12fe 0x31c420812b0252)) (q (w 0x223212cc4bf0282 0xf419682cd03a6 0x74e1c6897f0036 0x20521e4c3350331) (w 0x228c2a1851b0912 0xe344bf801b007a 0x7ee0fd841b0867 0x150c12f89910865))) (q (q (w 0x25fc00d803d1146 0x185a244c571071a 0x210420c812b066a 0x40dd44bf87c2) (w 0x9ec0e685ad0b62 0x1c2437a85ff04fa 0x210409484be8003 0xbbc37d8001018e)) (q (w 0xf22000c4ab0a72 0x230c42084190246 0x2742d641bb87c2 0x9ec36581cd01f2) (w 0x6ec06380e104fa 0x24142f3870f0e42 0x171c2ff82ff0002 0x19fc16982d70c1e)))) (q (q (q (w 0x15440e98577111a 0x10cc2a684950836 0xcb429c83e10a36 0x25fc00d803d1146) (w 0x624481fb071a 0x2762a182ef0a21 0x1b6a0ddc5110a85 0x6ec23886d504b2)) (q (w 0x15442bb867f0b76 0x146c219854d0836 0x228c2a1832d07c2 0xe344bf801b007a) (w 0x6000809d0912 0x11dc04ec25f017d 0x165c196846d10de 0x42b888a30a86))) (q (q (w 0x15342a884330836 0x25fc00d803d07c2 0xa6405f4001871a 0x21cc17088048377) (w 0x25fc00d803d07c2 0x40e6c38d0a86 0x207c05e83968003 0x1e6409882fa817b)) (q (w 0x1b1430785c701f2 0x15dc05f867f0dce 0x106c23881cd065a 0x150c2328841018e) (w 0x4244a088a308ee 0x15342a884330002 0x25fc00d803d07c2 0x21cc23b825f071a))))) (q (q (q (q (w 0x4241f084331282 0x6c01e88a30002 0x61c6897f0a86 0x6e4118505095d) (w 0x7ca07cc97d0f01 0x264281413190be 0x62e0c58714839b 0x202a0e9c2630eb9)) (q (w 0x7ee3b887a3052e 0x26ba080c0df0201 0x8a443d425988ee 0x7e614c81f884c7) (w 0x22ec36e82db0f21 0x7d611681f48533 0x13ea116c8ff1269 0x237a16dc4f30786))) (q (q (w 0x5b43e2432d824a 0xf0e28a875c82db 0x6bc0d481ad083d 0x10ce23688d08793) (w 0xc1d182f50eb1 0x193c32185ff0c6e 0x255c07c831f052a 0x1c6c09a88570f16)) (q (w 0x10cc33184470586 0xf24468838d0ef2 0xf0c01085910836 0x10cc18a43a392fe) (w 0xe8c46783f713aa 0x25f21d1c3c9071a 0x249c44b87130b22 0xd341a38935119e)))) (q (q (q (w 0x226440b84fd10ae 0x9bc2d18465098e 0xe3443180170afe 0x23442b483a30792) (w 0x9be0b98778802f 0x10ce1e4889911a1 0x125c20f86970005 0xe3421984d709c2)) (q (w 0x1d02219c01711a2 0x794001448981a2 0x7961c68017083e 0x2554239874f10ad) (w 0x36c4e184e50c9e 0x2344261802b026a 0x215a015c1590792 0x18b44aa881908e6))) (q (q (w 0x4d406d89c309ca 0x56401583170652 0xbd43ac82730ef2 0x842c886dd0006) (w 0x10cc49389cd0746 0xdac1ac83c91132 0x79427b8365119e 0x234400b841f0a1e)) (q (w 0x13d2015c3c3071a 0x143c01581e5092e 0x23441c68017083e 0xe8c2c3897f0516) (w 0x17432e40178866 0xc321868d043a 0xd641b288cf0e9e 0x119442b838d09ee)))))) (q (q (q (q (q (w 0xeb4131402b91a2 0x7bc0c48094826b 0xe3400182f50436 0x5e409a8955139a) (w 0x260c232885712ae 0x215c0bc802b11a2 0x260c4ab88d108ca 0x249c1d1857f0b3e)) (q (w 0xaa40eb828b0866 0x5c0d281df03b6 0xe8c219858711a2 0x183c03382fe802f) (w 0x215c47484870c9e 0x239c1ce83c1043e 0xc3c26d861d1412 0x5c28389831132))) (q (q (w 0x23441e483a3139a 0x87c1204017871a 0x24dc327860f05fe 0x25cc36586d702f2) (w 0xb0c22884411246 0x1ad423288b10516 0x136c188830d002e 0x19e285873c8057)) (q (w 0x4dc2c3861d03b6 0xc4418684470136 0x256015880709b6 0xa04dc3230eed) (w 0x4d60ed873d0456 0x4de344862501f1 0xc0efc2f5037d 0xae20f7c06103cb)))) (q (q (q (w 0x7bc322838f143a 0x7be24386430d1a 0x201c00b849d0f96 0x4d42c3421b8d5e) (w 0xc3c4ea81c70a6e 0x8ae40384db0622 0x934208813510cd 0xf84331898f0cde)) (q (w 0xc44187830d002e 0x1cf2126c80709b6 0xc3c11883c70d6e 0xe9c0f7426389b6) (w 0x86c2c6869b0efa 0x28220f7c807002e 0x161c09a82a900ce 0x196c0f781370e36))) (q (q (w 0xc44186822b049a 0x98c325880709b6 0x802033c02b012a 0x18dc32184851396) (w 0x153428283cf080a 0x2754134864b0cb6 0x106c228844d0882 0x157c2bf85811052)) (q (w 0x136c015880700ce 0x37423f402b802e 0x2474022881d07ee 0x19e0d7855f0afe) (w 0x1cf40d684390d85 0x19c2c0824103b6 0x3b2033c017100e 0x19c25483f7103a))))) (q (q (q (q (w 0x11fc1c0853080cf 0x15fc48e80450aba 0x19e00b806710ba 0x157c18a83790e79) (w 0x129440380170aba 0x1af204ac06709ba 0x181432182ff126e 0x196c0a8801b02a6)) (q (w 0x19ac079804f0096 0x1a0411a82f700d6 0x123c332821103e6 0xde45108895043e) (w 0xae426e84c70d16 0x129448e864b09a2 0xac00b880700ce 0xe2c371406b8516))) (q (q (w 0x7d400140dd890e 0x18ac06e839d0a6a 0xd6425786430cbe 0x24040c985050036) (w 0x1054058850b007a 0x9a4140882f070a 0x32c2a6848f0506 0x160c035831507ba)) (q (w 0xae402284dd098e 0x129448e864b09a2 0x5c403809500ce 0x141424c406b8056) (w 0x25041e7865b0572 0x7cc029866b009e 0x288444a848f0422 0x10e440e83150d86)))) (q (q (q (w 0x1ac20d83f70482 0x19c26384a509a2 0x19e0158017100e 0x1ae23888351131) (w 0x1582015c02b00ce 0x19e2a4887304d2 0x18f420589cb0941 0x25618c84af0cbe)) (q (w 0x1f743758173112d 0x123c04a87fb0f3e 0xa84153800904d6 0x196c49a83cf1256) (w 0x135c1a6834700ce 0x178c49c84c71092 0xc4400b855b1162 0x1b040688980812b))) (q (q (w 0x32e4df87bf0ec6 0x37624286cd0905 0x1e64362816b0019 0x183c32180dd0dce) (w 0x1b22076c63f0c6e 0xdb4203876d01a2 0x32e22d80cb01da 0x22d403383cf08b2)) (q (w 0x11940158017034e 0x2c441740678516 0x32a076c87308be 0x9ac27780ed079e) (w 0xa2c033892b0546 0xd444ea865b08aa 0x106c41884510882 0x156c015850f012a))))))))) (q (q (q (q (q (q (q (q (w 0x13f40358311002e 0xa04482406788ca 0x24dc32186370bb2 0xf8431040958002) (w 0xa0c04a865b0197 0x1ac18680010622 0x11944b984e709f2 0x25600b873700ce)) (q (w 0x156c35a884908a9 0x9e448240ed88ca 0xd142ff82810986 0x135c49b88b10c9e) (w 0x152431084950cb6 0xa2c1418095079e 0xc3418886cb01da 0x13e4000823900d6))) (q (q (w 0x19c232897309ce 0x152204ac0170e6e 0x94c26b83e7092a 0x114425e82a51162) (w 0x19c000837f012a 0x1ac188830d0056 0x19e23880170e6e 0x2562d085a305d1)) (q (w 0x1b9c0aa82f30e0d 0x173443b84850f02 0x113420d86050c1a 0x1022076c4410cb6) (w 0x1e542f883a5013e 0x26dc4ea86370f3e 0x248c3bc87250c86 0x3423587a30f26)))) (q (q (q (w 0x5c29c80ed05f6 0x196c226841b0516 0x25c0d8400d8882 0x28ac36240ed82a6) (w 0xaac076800d0d7a 0xd4c04a81a505ce 0x106c228834b089a 0xa2c163806b0056)) (q (w 0x3603385a10b46 0x156c49c897f0555 0x3403385a10b46 0x19642574095802e) (w 0x123c00485f10e9e 0x248c3cf826b126a 0x131c2cb87a310de 0x63a076c0171162))) (q (q (w 0x1ed43fd816d00ba 0x85c1d280910fda 0x3ce27489350012 0x5c00084950c0d) (w 0x121c20e80f2826b 0x27d43ee40f3890a 0x1834411887701e6 0x3b417d86050c16)) (q (w 0x119445884c70a72 0x5c135848f0cb6 0x1a92004c9350012 0x5c4373879902de) (w 0x240a9809701db 0x212404a82a5026a 0xa2c163802b08ca 0xd541a3834d09ae))))) (q (q (q (q (w 0x82c10382e71162 0x156c00689391256 0x1ac18885a10b46 0x196a004c067002e) (w 0xd442f1400d81b6 0x5c03580090d6a 0x1b4c2c686ba8013 0x109c06e879480cf)) (q (w 0x1d8a035c93702f2 0xbcc1ac87711032 0xf3c0df811708be 0xb3c2048405019e) (w 0x1ac321868d0c6e 0xac240842708fe 0x24d4282830f061a 0x196c1a38807069a))) (q (q (w 0x19c00b84d71092 0xf3c0e6406b8012 0x5c29c840b040a 0x2541b989c4812b) (w 0x6fa04ac6110c2a 0x8141e280a31342 0x177c1d4862f0d36 0xdcc2dd862b09da)) (q (w 0x64425786610cbe 0x1e2c3be80950caa 0x240c00b85390f06 0x25e205809b067a) (w 0x25741d4817f037d 0xdcc2dd862b09da 0x64425786610cbe 0x1f2c37980950caa)))) (q (q (q (w 0x25c2c687f5101a 0x14e44b384090842 0x54c19e8903002e 0x25e32d809b01a2) (w 0x122c11c84590a9d 0x195c2d9828f04f6 0x123c24d8191036a 0x211c40d84af0966)) (q (w 0x25c31f863b0bfe 0x5c29c809b01a2 0x196c48188070056 0x6fa04bc00908ce) (w 0x25a051c0cf05e6 0x1ac325848d12fe 0xae41a884c700ce 0x201c1a689350a0a))) (q (q (w 0x135c424865b068e 0x1b942af873d03ee 0x1ae2708009002e 0x20343e583730615) (w 0x17cc121858d0fea 0x29410286310c6a 0x17fc426827f04ae 0x102c20483e90cc2)) (q (w 0x25e06d865f0c7a 0x674146823b04f5 0x20343e587a9012a 0x10241f4809b0b1a) (w 0x61c32540a58816 0x14ac276869b074a 0x1e2c3be87790b6e 0xcf448180a50f22)))))) (q (q (q (q (q (w 0x296205840907d2 0x3463fa858d0f05 0x17fc31581b50149 0x198432f80970cd2) (w 0x19540c884af0036 0x20343e5801b812a 0x240c00b85390e76 0xfa415c833d01a2)) (q (w 0x36c282840b0812 0x6c3be40958136 0x2542c687210f16 0x102c4b3840907d2) (w 0x34448180170a72 0x36c28282b9067a 0x2a200dc65b0136 0x1164281854f015a))) (q (q (w 0x211c257848f05b6 0x272c0df801b0c76 0x1cf40fb806b12fe 0x196c28286e50abe) (w 0x138442482b9126a 0x135c1a6834706aa 0xac00b84c706a2 0x1e5200dc009100e)) (q (w 0x2052035c7a3074a 0x20cc282865b0882 0x2564038017062e 0x161a04bc36b1465) (w 0xe9415e40a58036 0x19c325865b0912 0x294228844d0882 0xfe400d80950056)))) (q (q (q (w 0x28c20440a58012 0x19c32d86430c6e 0x106c228844101ba 0x254015864b0b0e) (w 0x29404d83f90036 0x111c2c340958012 0x2544ea85868147 0xc34188801b0146)) (q (w 0x13da00dc009100e 0x94c28e82f30582 0x138c05881a7034a 0xf741fd85850a9a) (w 0x11424983150326 0x2561b2848b0946 0xf8448489770829 0xafc27b899300a6))) (q (q (w 0x124c04a838106f6 0x24f2029c3650916 0x14b409181bf02c2 0x1114484810900a2) (w 0x744209899300ba 0x114029841b103a 0xd9424584a30926 0x6c403802b002e)) (q (w 0x1052029c0090c96 0x19c32d83e1088a 0x127c01f80c701b6 0x216c3d4810f0532) (w 0xbc417a809b037e 0xaf41d280170006 0x163437983f90c96 0x6c2c687f7008a))))) (q (q (q (q (w 0x25600480530056 0x1de2051c9490ef1 0x1940a240a58532 0x43408583410ab2) (w 0x127c20181428153 0xa340ce85ab0152 0x88c00182f10136 0xa6417e82fb044e)) (q (w 0x1c841d280d10ef2 0x16ec30786dd0ef6 0xfe4325874f0c9e 0x9bc15e89cb037e) (w 0x2543c280450dba 0x24015864b00a6 0xe740dc40538036 0x21dc3a784870f96))) (q (q (w 0x5cc14c82fb0c1a 0x153414186210f52 0x11fc1ee83fb0a2e 0xac15e8807002e) (w 0xa2c32580450de6 0x243fb891d00a6 0x2ac058857c812b 0xf8433589090a5a)) (q (w 0x28440dc899309ee 0x183c34387a88153 0xa2c2c6874f0c9e 0x3740b987a881bb) (w 0xe041bd80a907f2 0x192c029809506c6 0x5c022891d0de6 0x1fdc01582bd100e)))) (q (q (q (w 0x79204ac0090b1a 0x2a632587a902ce 0x26c06482a500cd 0x18c03283410ab2) (w 0x16ac0ef8143093e 0xb241658227033a 0xbec17f8003056a 0x163439d87bb01a2)) (q (w 0x16ec30783a50516 0x2a43d4874f0c9e 0xac325858d057a 0x241fc80950036) (w 0x26c11c89da8193 0xbc42a78153037e 0x196c22c848d05ea 0x124c25a80e50c3e))) (q (q (w 0xac00b899f09ae 0xc3c18687f7100e 0x254226801b0516 0x2406484670de6) (w 0xaec35740dd8b1a 0x196a079c15302ae 0x4d618b8505102a 0x1ea40338299007d)) (q (w 0x3cc25d86af030e 0xaf44e581bf021e 0x1bcc1fc830f0056 0x37409a858d08ce) (w 0x2404a80c9089a 0x25fc04d40c9802e 0x882064c0090192 0x6fc14987a9104a))))))) (q (q (q (q (q (q (w 0x1bcc24681530292 0x16343fb84670766 0x275400d828b061e 0xd9404a881f00ba) (w 0x37600488070192 0x44c06c83ab0419 0x51424384850222 0x18342e688770286)) (q (w 0x1dc35740f38c0a 0x1ea417f80030452 0x1cec3dd80d101e6 0x196c02e828b0b1a) (w 0xa6c1f3888481e7 0x6fc08b807d00f2 0x192c23f80a901e6 0x275440f808101ba))) (q (q (w 0xc3c00d80c906ca 0x5c2c68095061a 0xac00482bd100e 0x193c30780a280f3) (w 0x1fac41f8936812b 0x9dc05a40a98cb6 0x2044c783f91102 0x31c220801707c2)) (q (w 0x5c05483e10c42 0x6fc069802b057a 0x114237864b1396 0x2403380790f0a) (w 0x264082849e8153 0x31c1d2806300ca 0x18844c783f90e46 0x11041f08081012e)))) (q (q (q (w 0xac15e8807002e 0x6fc069877b0e42 0x11bc097864b1396 0x2403c8785008a) (w 0x250c02080148193 0x193c30785bb0b8e 0x196c3f5893f126e 0x34403380a90192)) (q (w 0x34c145877b0e42 0x272c3bc864b037e 0x5603c800900a6 0xb5411380a10b59) (w 0x17fc17d82ff04f6 0xe7418d40418c1e 0x2863a784870efa 0x193c2dd80410281))) (q (q (w 0x32432d80db0142 0x201c00b853900ba 0xa2c3c8872101a2 0x1de432581bf01a6) (w 0x1e401582bd1396 0x1cf40fb82a50136 0x5415380090552 0x31c065404180a6)) (q (w 0x2a619081450cb6 0xc3be80770d35 0x190c3a788b90142 0x26c02080a90b9a) (w 0x5c2378015054a 0x1e1401582bd100e 0x14c4e581bf01a6 0x5600480790c96))))) (q (q (q (q (w 0x1e44020c6050145 0x272c0df80d30516 0x1b74004864b00a6 0x2422051c079002a) (w 0xc84054865b06c6 0x1faa064c1430212 0x32e420809b054a 0x51408480c70192)) (q (w 0x1e1440380170286 0x14c4e581bf01a6 0x173400480790c96 0x25405040a38146) (w 0x5436e80a300ba 0xa2c4e581bf01a6 0xaf4403864b00a6 0x2403c87910056))) (q (q (w 0x16f401880f6802b 0x17242d2819b04b6 0x334125827b0216 0xbc40c3809b00ce) (w 0x18c03280030d36 0x171407e83f900c2 0x181430485cd1116 0x14e402e87791292)) (q (w 0x1dec3908807002e 0xae0df833d0f22 0x2a408480c70195 0x6fc00b8143028a) (w 0x1b7400d828b0056 0x1e1448e846308ce 0x5e0048079002a 0x1e4400b85cd0081)))) (q (q (q (w 0x6c14584670dba 0x1e140048015123a 0x1de2004c9cb00f2 0x54c15d869b02de) (w 0x118422386dd0012 0x1e1400a846708c6 0x87c2f5400980f2 0x1b742c686f2802b)) (q (w 0xd40be8102802f 0xae19f81ce8037 0x602018c1871239 0x11d418940418176) (w 0x5643ce405388f2 0x24e203cc70b0dd2 0x121204ac92b0ab6 0xbf417d84870056))) (q (q (w 0x17342e586050c86 0x1c62015c2cd0b9e 0x124c05940a1800e 0x244414481c88147) (w 0x130c463821507c2 0xc5419484d31192 0x2a6450881d08da 0x1ac436281730d79)) (q (w 0x32e0b586e68193 0x3461fb89d50629 0x34e06f80e30e4d 0x229c1f381231201) (w 0x141c39640dd8f2a 0x19741c887a30be2 0x8c404a40f3870e 0x1ac3d3800913a2)))))) (q (q (q (q (q (w 0x121424388210836 0x1a74079868d0c86 0xe1c1fe879d0db2 0xf84215832c812b) (w 0x86404240f39212 0x124c02584c50bd2 0xc5c07985f1050e 0x1634422404b870e)) (q (w 0x3b423887a9010b 0x1a34321848701e7 0xe9c02e804b071e 0x1b62025c7990d3a) (w 0x1a74025835901e6 0xa025c79900ba 0x12e06e804b00e6 0x12c240808510dd))) (q (q (w 0x106c40a87968097 0x174c43e891b0c8a 0xf8421540738286 0xe9c037869c810b) (w 0x12c37f805d00e6 0xa434187950f3e 0xdb2039c3bb004e 0x188c211835d0e52)) (q (w 0xdb4004824481bb 0xe7c32286270baa 0x1de41c4811301ba 0x1e6c0c6875f05d6) (w 0x121206ec7250f26 0x16ec321814507fe 0xd641c8862d0d1a 0x42406e83cf08be)))) (q (q (q (w 0x4c274805d00e6 0x1e7c3cb804b0dfe 0x1a0c04285f10f2a 0x4e1dd80270052) (w 0x1de42dd82eb0fa5 0x21bc1c8858d0c5a 0x1e5c02e845f06b2 0x16344374073810a)) (q (w 0x6343af82eb0ef2 0xbac233843c81bb 0x1cc08488910ebe 0x1bfc02e80dd079e) (w 0x3ce3cc80850f2e 0x177c26385dd01dd 0xdc419f891d06ae 0x242c43e8645073a))) (q (q (w 0x4242e885d30e66 0xffc1f48073028a 0x13a429c805d079e 0x7c3c9879b0f3a) (w 0x1e643cf87970dfe 0x17c400980f30836 0x12c1dd8795010a 0x37401380290d06)) (q (w 0x1741dd85f10026 0x2143cb804b0dfe 0x4e01380290d06 0x24743ef844f0189) (w 0x54c3ce846108ce 0x9c0378164804f 0x9400f804b0026 0x46c3934013800e))))) (q (q (q (q (w 0xbb447d401f8092 0x1be0098387010e 0x11c43d489010f2a 0x7c025845f009a) (w 0x1a4001401f8026 0x1a602e818d02ca 0x17c4034897f0ebd 0x1a625583fd0dfe)) (q (w 0x1a4039c07b0005 0xf3c1f3872708ce 0x7e0258013003e 0xd7443e83710c89) (w 0x43c45987330ba6 0x37601c891c80d3 0x1a4299885b004e 0x36435e85af0c46))) (q (q (w 0x51c06380cf01aa 0x1c943c9879d021e 0x1f7a013c6df0dfe 0x634299885b0062) (w 0x9c3bc82eb0ebe 0xf3c03987950be2 0x2c01d804d08be 0x1bfc3ce84e900ba)) (q (w 0x7c25583fd0096 0x226447c8094804f 0x1bc3d4886f08d2 0x240422f879506b2) (w 0x174013872707ce 0x7c02580130f3a 0x21bc41087a6804f 0x1734321858d0012)))) (q (q (q (w 0x1a63bc803b9166 0x118c22480dd0205 0x1a40a9885b0fbe 0x1bfc3ce805d0106) (w 0x15b448e40698dbe 0x1f7c11684630892 0xec3ce815310b6 0x29c055877900d2)) (q (w 0x9c02487270252 0x4c02e801f0dbe 0x189200fc04b0dfe 0x1de445586750a1e) (w 0x9b41288219037a 0x145c2a78541010e 0x1c9c1f380a31202 0x7c3cf849311e2))) (q (q (w 0x7e025801307fa 0x1c9c05680a31081 0x1e7424988f10a36 0x9e00f87970026) (w 0x17842c689d513b1 0x4a40558779125e 0x4c3ce80490e4e 0x9c00f879707c2)) (q (w 0x10d44bc80be804f 0x16343d3825f10de 0x15343bc80090aa2 0xe8417680e90d7a) (w 0x134043872701a6 0x9c42089091202 0x12c00f879707c2 0x114a009c0130f3a)))))))) (q (q (q (q (q (q (w 0x20c418a401f86d2 0x212c1e540278896 0x13ac022843c8077 0xfbc0814049861e) (w 0x1a601288e08097 0x12a037c3e10719 0x6b433d404b87ea 0x170c32040738352)) (q (w 0x20e0cc87230b26 0xa12043c6370809 0x2ac480409586d2 0x84c0f940a7815e) (w 0xd84284886b0a6a 0xce2067c3af1112 0x61402940dd9346 0x86176802080a7))) (q (q (w 0x1022074c05b10d1 0x1d5a077c319084a 0x134407240218042 0x1fc1cd40e58412) (w 0x1d0a03fc3650662 0xfec24840f385e2 0x3f6425891c81ef 0x416170846500cd)) (q (w 0x4462498a210999 0x82089c6830041 0x11c4033411b84d6 0x1b1448980c905de) (w 0x4a628d80208193 0x1d8a064c0c90d79 0x1f2209ac69900c2 0x233209bc6ad00c2)))) (q (q (q (w 0x1844b041458952 0x2860508020828f 0x14cc03c84730c49 0xc20a4c85b0fbe) (w 0x14cc03cc7df00f2 0x5243bc415590b6 0x1a4c0af868e8293 0x5d40b186b282bf)) (q (w 0x149c3d1415f82be 0x1e2c4d3878682c3 0x28342b2851682db 0x5d6455802082e3) (w 0x820bec3e10041 0x152c010417f8ac6 0x6162a680208303 0x9520c3c4930041))) (q (q (w 0x156c010418f8a72 0x64e1ec80208323 0x820cdc3dd0041 0xf94010419d87ce) (w 0x6a61288020834b 0x125a0d6c9090041 0x24cc01041b18a72 0x6f620680208373)) (q (w 0x820e4ca0d0041 0x20cc01041cd9402 0x77e1f98020839f 0x820f2c2910041) (w 0x205401041ef9422 0x206040802083e7 0x820fac53b0041 0x12d401041f78a42))))) (q (q (q (q (w 0x8262678020840f 0x82105c4290041 0x15bc010420d89b2 0x8561e980208427) (w 0x8210bc5030041 0x12dc01042198cd6 0x88642580208437 0x82111c8410041)) (q (w 0xf34010422b9092 0x8c61438020845b 0x234211ac5170041 0x25ac010423b8a72) (w 0x91646180208487 0x80a125c53910ad 0x155401042038a72 0x94629c8758849b))) (q (q (w 0x82059c0b30041 0x267c01042559352 0x96e29c84f084af 0xe3212fc6950041) (w 0x14a401042638a72 0x9ae451802084d3 0x82136c5391399 0x14e41e44097812e)) (q (w 0x2a6054802084df 0x82051c0a30041 0x4c0104027804e 0x9ce49780208027) (w 0x8201dc03b0041 0x3dc0104085810a 0x3f607e802081ef 0x82088c1110041)))) (q (q (q (w 0x5f4469402182e2 0x9de0b5875e82e3 0x1d9a13cc4730d31 0x9dc36d427f88ca) (w 0x1ae41db876708f6 0x5bc13c876684ef 0x9dc3af876b02e6 0x9dc23886da84ef)) (q (w 0x9e6233876684ef 0x1a640b580310d71 0x1d7c0b9876702de 0x26a140c76b0db6) (w 0x22743af89c105de 0x9de14082770ed6 0x23404783c1046d 0x8de0588184811b))) (q (q (w 0xa043af817b04f1 0x1d9c1f582770d32 0x9dc233828084ef 0x9e6176873e84ef) (w 0x1de436e81730f01 0xa0650389fe82e7 0x15120eac29703a9 0x32a141c0050b7e)) (q (w 0x14343cc40cb82f2 0x1194065c0c90196 0x1194256428588e2 0x123c2a88214850f) (w 0xc5c3b689a71076 0xa263b581f304ae 0xa2401384770a7d 0x11b40be831d0ee2)))))) (q (q (q (q (q (w 0x208c3b5889908d2 0x1214323882d0c86 0x88a144c77504ee 0x7d409480b3015a) (w 0x1dd404e87668167 0x106c23b8663086e 0x1dac10a855104ee 0x2760be8941092a)) (q (w 0x1dc434c82330121 0x21943b583a5074e 0x119419d409184ee 0x13402380910ece) (w 0x1c7c18b83490ec6 0x27410981f30102 0x250418a83590442 0x7dc0be81b9035a))) (q (q (w 0x125405981290352 0x1c7c2fa80478ed6 0x2504331821304ae 0x2cc09481a902fa) (w 0x62404740918ed6 0x106448c8023026a 0x5040a180c700ba 0x49c2e686fb04ee)) (q (w 0x9a420d84850c86 0x8241bd83830426 0x424090812b08fe 0x5f413b81bd0122) (w 0x6e4240876b0166 0x193c50c86208047 0x1d9c011848508da 0x1bec109841b0666)))) (q (q (q (w 0x9dc09581270412 0x8e3b580b302fa 0x106c2608289008d 0x86c1098911005a) (w 0x11943b3876b0446 0x5f40dc8091037a 0x17d414180468123 0x2504048871f05da)) (q (w 0x2cc09481a902fa 0x8a023c1b90ed6 0x26a011c0470212 0x1dac44c804784f2) (w 0x66448886508123 0xbd439f409d8256 0x2740b8800501e2 0x4bc23f82890aea))) (q (q (w 0xccc3b383f70046 0x1104221822b0836 0x5f4048830d0c42 0x12c43b6409d8ed6) (w 0x1ddc2c5876f004e 0xe9404e86db08e2 0x106c3b183330ece 0x11043ba876b061a)) (q (w 0xa24482409d8122 0x106c19987670136 0x2743b580910882 0x543af40918ee2) (w 0x106c08b86db0482 0x563b583330ece 0x31c310846d0135 0x42400a86fb0282))))) (q (q (q (q (w 0x121432785bb02fa 0x9dc3b583330ece 0x26f200ac75d0836 0x11dc120875f043e) (w 0x5f400a89410cc6 0x1d9c242864f0c1e 0x106c13b876b0666 0x92200ac2790122)) (q (w 0x88c0cc80c701ce 0x16ec011845d06ce 0xccc3b384850c9e 0x5420d82770ed6) (w 0x1bea048c08500ba 0x1440a181990246 0x21404881ad0212 0x207401181d100ba))) (q (q (w 0x1d9c242864f0b76 0x106c13b876b0666 0x127c37d4015802a 0x1c7c27f8125073a) (w 0x1d9c48080a70212 0x204498891d092a 0x8c0be876b04ee 0x5413980c70426)) (q (w 0x21c44718766810b 0x190c2c6877708ca 0x1bec36d89290b9a 0x17d409280970eba) (w 0x84c13b80ab0e3e 0x7ac3b18273018e 0x214011818701ba 0x10ba048c17d002a)))) (q (q (w 0xe7c03280630b5e 0x190c1c58391090a 0x2762e985cd10fa 0x24a436d84710135) (w 0x27439f82ed0eba 0x9dc3b0871d0ed2 0x7cc3b180c7062e 0x1ae404c8359010a)) (w 0x66407386fb01be 0x2440d6836b0046 0x21600a821304e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(1,174),(4,2039994),(6,963872578529910807),(7,1026919682631073939),(8,810742502202146832),(9,129202213765184),(10,977399328854130742),(11,138550948626460),(12,589388002770738417019819339684221330645021),(13,65287861012938631364616327),(14,34156139369260888915304480),(15,1058459725174530187),(16,623996741871657937073822146674),(17,1017931725500465206),(19,8671010171516301705330),(21,47688082829924539403196348378600677402),(23,1085481322133446801),(24,125359426314385),(25,12987052816778589241376),(29,8265109733854554488946),(30,14362787926),(31,2398346975798534291481),(32,56826413324833400894414988),(34,15302459549),(35,16912924726),(36,581900735095092085853867065479),(37,7859263322892843270280),(40,114363102093451),(41,1026944424528289937),(45,1058471271925932171),(51,138550948593688),(52,114363102060679),(53,1080977166776803392),(55,15705235667),(56,1040445326933483655),(57,128658229903540),(58,1040449725315375251),(60,1013396788047126561),(63,1058464123825021063),(64,972895730905194610),(65,7637789809514732667014),(66,8670938088626583248950),(67,1860035030454779974),(68,36574286156395326617550880),(69,1085496717980852429),(70,37887298208796485687032933137626792072),(73,65289410557456870878118033),(74,1062978718568669323),(75,1058464120469282930),(77,138550948839478),(79,1271282688770091462077457424766480533688680471),(80,8486470661086043594866),(81,1058472916428152946),(82,1135009371148230714),(84,626470506182407361891413753970),(89,8412733229337324994674),(90,279803768244540444497489870862),(91,64383048328715367900954771),(92,139104395862223),(94,8744783628215493673102),(95,4464634536726706454560),(98,534854175943384603354314457224),(100,123155503128600),(101,123155772538913),(103,8892389103253648261258),(104,1058471271321952460),(105,968358042658750528),(107,8855446075510126411918),(110,8486475169637500330190),(114,75264524642109967228846253),(116,8670996659617236730030),(118,123155772473377),(119,103367622153040725921095702),(121,1499200),(123,14295646322),(124,1008908581313396769),(125,7870367244415686452791706793541649),(126,1026944424528715890),(127,118210990121095),(128,64986551913254707258335368),(130,15100739608),(136,596758131850878354045619781746),(137,1058472919313989746),(138,188022327369750),(141,9335174026812032729202),(148,124259243802738),(152,56221766037669437796352171),(153,1058472916629209118),(155,9150512881256066441231),(159,1967611635298214628990811881299983),(162,134702188298408),(163,100949475365900790123454481),(164,837756402579013665),(170,10604478497),(175,711652313672458273),(176,108207716328559133046915136),(178,123155906691105),(182,886437612163849164542370693178),(185,1008908581581832225),(186,1062978720179241074),(187,123155504037921),(190,14430134386),(191,139104664068210),(192,134155586650226),(193,1085492869622636697),(194,134154512908402),(195,129208120270962),(197,1116992773749678110),(198,26297162157928485549760526),(199,819754100241612915),(200,139104933027954),(201,118211795902578),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14295916658),(206,14161174642),(207,92918531571846),(208,95117554827398),(209,99515601338502),(210,118211661160562),(214,118211057238130),(216,15436898419),(220,15168348274),(221,36574286124865179208646681),(222,9298276030116244635762),(223,138550948642846),(224,623993417178057513059625566343),(225,9150422813659485626426),(226,1040455772629491847),(227,1085492868750647503),(228,623996741871657937073956601970),(229,1035927981128999046),(230,8892389116448459006066),(231,1058473471284658290),(233,1116994974383554617),(234,36574286156377732552253472),(238,8892398125847945208020),(239,124259109585010),(240,1117005969499996217),(241,972895731106177177),(242,75264524660127114651353202),(244,10551929459065653248025),(245,8597218685024632193230),(246,1062978719843836079),(247,1062978720179503218),(249,118761685827698),(252,299615645461932311582196629529),(253,1117024661197946937),(254,1013428126947156118),(255,1139543212648317135),(256,123155906756641),(257,626472622171607639805522198643),(258,103375628089502813068115986),(259,76171182131349938308202610),(261,9298276030114096889970),(262,71032952232058840738758770),(263,851282596369686674),(265,118761685311602),(266,134155586953330),(267,8338874179505261527154),(268,118208976740466),(269,128107534303346),(272,118211527385202),(273,1026938922876452978),(274,19647258430245742634549270),(278,9335174026812368273522),(280,1058472919582457970),(282,1099007517198532722),(283,1098993768202395762),(285,16912957555),(286,123616834470152191827386402),(287,12322861933837510909966),(289,69521647356566916585554034),(290,968361341126533234),(293,123157785501792),(294,74962293205176722878677106),(295,1008893187613794337),(296,102265185525790),(297,837769598330101906),(298,9187564043225642999922),(300,564565645203929936007949082760),(301,15101018227),(302,511841506800300719987525046715560516452374),(303,1058473471284396146),(304,1085485721589465289),(305,1917043),(307,93696068076206599713513494),(309,15369388146),(310,12483534963),(311,15369453683),(312,702645114417717281),(313,118761685434482),(315,12214255649),(319,139100435513398),(320,1085497268072366281),(322,16979787809),(323,16979836961),(332,1135009371148263485),(334,11806461178465904492561),(335,544988885588344857),(342,136351858475181),(345,151046518514938761147261861910),(350,138554572750960),(360,702630265642000443),(368,187),(380,14362001441),(397,129206576603278),(398,9335137998014275797193),(399,12987016787981637378080),(400,10551929453568162258958),(403,1085481323139809415),(405,806238351946498182),(407,1040450275608486038),(409,125359426838743),(413,138554170064950),(416,117570471175457090184601610),(430,1486246156249423882),(431,1040449725382910157),(442,1139543212648333488),(443,1589806406348177440),(450,1026919683100868776),(458,125359426699421),(460,1085495067505189009),(464,98416425255046),(472,819754099772031030),(478,1085492869623087313),(479,8412728725739240865937),(480,1085492868750647441),(488,1053965470590550049),(490,1522279351851835410),(495,710614156725252678529719926816),(502,1139543212648169648),(504,126458267345102),(508,138552291049550),(553,932356186829086859),(555,124807925784691),(569,1139536065151049873),(571,1026940026482163865),(574,72846340947976033335107729),(581,1135039063265132746),(586,15705358563),(591,3579028655864109285398),(604,9150670557827942711496),(613,15237960912789815353375),(623,1085494518957547689),(627,128655343976476),(629,1058471270650429582),(640,1026935627563204762),(642,9298194954326089850951),(649,9335137998015013806255),(652,1058470170803527855),(654,1135039063399170220),(665,86871888756769),(670,1139543212648243401),(674,8523413684433464967302),(675,1008893738108371040),(683,1026938926634582166),(684,14942159955973048975366),(691,102266796138550),(693,931005871798895159290219675704),(701,123615100178952994481725446),(711,13023694082454073901085),(714,1837536825339363386),(716,1026934528051200142),(718,1040445877025063113),(722,14351864145614343323654),(723,8486466158039661658246),(724,14647012050793696149510),(725,14315123789751604543522),(726,2312442300355490579888528234397714),(730,3449143),(732,16926990787607296603275286),(733,3547423),(742,3383583),(746,3449175),(747,1044962121573064870),(749,1783493629810917434),(754,129207784546474),(758,15704997955),(759,8560329705972183711912),(760,1035945575864393792),(763,2892087),(764,1000285777286429109445917474850),(765,1040450275608436886),(766,4464634536726639345696),(767,3547447),(769,80273610948675),(775,3547457),(777,1121528813870399654),(781,15052993570294320398402),(784,1026938926634991766),(786,16911958075),(788,24181431311140196295327758),(789,3514703),(793,702641815480746012),(795,3383639),(805,138553499009120),(809,26296202859679909463449614),(813,14362820694),(822,11437373169657520209951),(825,810742502202212376),(828,1585320400450224145),(838,3383631),(840,702640711069343775),(865,129206173704365),(867,15704998003),(872,136349642858551),(891,1139543212648366256),(903,128655343992862),(913,837749804301860922),(915,80273610948672),(918,1085497268072161425),(919,1008886590141939808),(933,1026944424327389329),(934,1085496717980590253),(935,1585329197751590944),(936,8892141388778314014750),(946,1085494517279621265),(959,9150593984536695742522),(964,15704998013),(998,11806461178467179749408),(999,9150404801458388541468),(1003,26296202859679909463449626),(1007,86871888822305),(1020,128658297012326),(1026,136355146842232),(1027,16913350842),(1035,1139544862318485692),(1036,12322934001327489499206),(1038,15302598865),(1039,113813011112078),(1040,1585333595798167584),(1041,3383655),(1042,2629919),(1046,3449209),(1054,1292586425275514912),(1057,36574286196931022469922886),(1059,3481959),(1062,11437373169657520111647),(1063,11806208974138932191257),(1064,8412692695292820635790),(1066,1026937277300465809),(1068,72846304000435343800713398),(1069,123155906789409),(1080,1139543212648366288),(1082,1121530463808848073),(1083,3514721),(1084,1445717609303105568),(1086,3481935),(1087,15369650290),(1091,1040449725382910154),(1093,3383607),(1095,19647258430258388293386262),(1096,26599578080272879938953242),(1097,9150404794861318774800),(1100,16980410568),(1101,9150593984536427307062),(1103,1117015865104793657),(1106,1396207697397170198),(1111,34155733468823776454246414),(1115,138550679396406),(1116,1585329197751205905),(1119,36573585103541737923993632),(1120,1693488165703065656),(1122,1121528813870317752),(1123,132505111175335),(1125,1022632166377712273343293677590),(1131,2914887322415409610766),(1133,62870046285209169762017416),(1141,113643491624268673533354039),(1142,4612122915974116999197),(1143,129206509420686),(1150,12483190848),(1151,125359426773199),(1152,129206710821018),(1154,128655344189494),(1158,1040449725315760270),(1162,1026938926635032726),(1163,9150422813660022513722),(1165,29319698112917294823981070),(1166,15302664392),(1169,15704997952),(1172,10551803340134145040406),(1174,138555109081147),(1176,1040450275608510671),(1178,129206576603334),(1181,118211594494102),(1184,14094540954),(1189,47153494035810483368894497),(1190,1121528813870252208),(1191,29319698144468883111936022),(1192,1040449725517127830),(1193,102264246001680),(1196,129207784300683),(1199,29319698112943136233275424),(1201,1396214294534086678),(1202,16926990841650492131721238),(1203,188030850195478),(1204,29319698112917294823981078),(1206,136351925076083),(1209,128657894359136),(1215,183),(1218,16979066908),(1219,139098824359964),(1220,113262180851790),(1221,711654509541597217),(1222,5829828728713110102049),(1226,65289853522512868277403784),(1232,10551929453568162258970),(1235,13208413754460270772294),(1237,1085494517279613073),(1241,8855364983771751915550),(1245,19647221536757595215470614),(1252,10551893412126692392977),(1253,159),(1255,1950076232918024206),(1257,4624825192889087474409777593942152),(1258,129207180583113),(1283,132506990485703),(1290,8296332496021207130562548075782162),(1296,132506923581645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2143b38465008d 0xca444c833a808f 0x540f98023092a 0x226a00ac0470ed6) (w 0x1c7404f80238012 0x5401e82770ec2 0x11e1d284810eba 0x46c321889b010d)) (q (w 0xc2410383d50e9e 0x188c31a835d06de 0xe3c50a83590086 0x9dc3b0871d1032) (w 0x12042748015007a 0x10e0c383a50a3e 0x1a343218023063d 0x9dc023876d0086))) (q (q (w 0xec2011c481002a 0x184c07288c503ae 0x9dc410404384aa 0xc52023c015007a) (w 0x288428384690502 0xc3c1064085830e 0x2142b981bd098e 0x10141e782350aa2)) (q (w 0x190c3238637105a 0x10c3ba889b008e 0xf43b581870222 0x10e2408387002a) (w 0x22640c8853d10e9 0x1a64117873e808f 0x27c1ce83a707da 0x1db404d80471136)))) (q (q (q (w 0x120401187710086 0x1dac13b87610e3a 0x5401e80d50eba 0x1d7423288b68047) (w 0x8d2011c0230ece 0x13f42a881ef08b2 0x1d9c1d2801d0112 0x26c116877508ca)) (q (w 0x131c20082770ee2 0xf418c876d039e 0x760118317002a 0x514003874d0a89) (w 0x66c0ef8235042e 0x7451084d3062a 0x61c08981cf03b2 0x8c18b83190eda))) (q (q (w 0x7600a803d0ed6 0x1c8a011c94b0e4d 0x1ea2021c123024a 0x22fa023c29905a2) (w 0x7b400140878b36 0x94a044c4a70946 0x9ac43f819d12fe 0x2260d7808904de)) (q (w 0x2240d782e100e5 0x1cba044c47300e7 0x11641cd4091931a 0x3d4012802d805a) (w 0x29204ec97f015e 0x7c0014047808e 0x6540cc84fa803f 0x23bc1b28025003e))))) (q (q (q (q (w 0x7e04e840f015e 0x7e00f806f0139 0x7c0a5814f0b31 0xbbc041406f80e6) (w 0x20e00f80af032a 0x7c041807d0059 0x7c1b3806e803f 0xb60398314803f)) (q (w 0x2452037c07308ed 0x1cc44c407d80e6 0x27603983bc8107 0x722052c07310a1) (w 0x1cc00740a780e6 0x2be039881c801f 0x155a022c0730089 0x1cc28040e580e6))) (q (q (w 0x3d6039859881e3 0x1d2a088c0730709 0x1cc47f411b80e6 0x4be03981c6824f) (w 0x88a09ac0730c41 0x1cc1df414580e6 0x53e03982428297 0x24720b8c07308f9)) (q (w 0x1cc1ca418980e6 0x6a603983c08323 0x60a0d7c07313a5 0x1cc42a418380e6) (w 0x16e039805a837b 0x13aa05ec0730179 0x1cc02941c780e6 0x9e039802680a7)))) (q (q (q (w 0x3a20e4c07306e9 0x1cc02440e980e6 0x34603980d08093 0x3f2018c0730061) (w 0x1cc01040fd80e6 0x236039808c8043 0x2ca0e7c07304b1 0x1cc19940b380e6)) (q (w 0x1ce039808483a3 0x2160ac80db1375 0x75e3d680db12cd 0x7e498801f065d) (w 0x13a40ecc2ed0bd9 0xac433641df8006 0x7a614a884f03d2 0x59c4d082b105f5))) (q (q (w 0x19b437081830f5e 0x1e4c0f486bf010a 0x1bc1d7835e810b 0xbb43bd41e9803e) (w 0x18fc2dd892903db 0x235a0f7c0db022a 0x55c176877b021e 0x26ac0c4415780c2)) (q (w 0x119c37081570d3e 0x15442a9823483eb 0x7743dd81d507ae 0x14d41f687b9098e) (w 0x77c3d9894d0a6e 0x7de063849e83ab 0x6a421d83d7082a 0xfc35f81d5073a)))))) (q (q (q (q (q (w 0x8bc0ad8793059a 0x1b84176877b021e 0x55c34f81f50f5e 0x56c0f787ad0dc2) (w 0x55e0fa87af0dc2 0x56e176858d0ef5 0xa5c17f821f0391 0x844136817483ab)) (q (w 0x56c3dd85070392 0x55c0ef87b305da 0xa5c46287b882af 0x16ec2ff80850516) (w 0x36c08a863f0c1e 0x2163c9801f0f5a 0x9b40c3808b004d 0x77c3d982af010a))) (q (q (w 0x22e0f681570f56 0x1afc44881e90f59 0x214166803f0836 0x564176877b021e) (w 0xc043c9808b0dc2 0xb201fc1570f56 0x734510821507f6 0xfc3a24085830e)) (q (w 0xfc1778700807f 0x1ecc0c380b28117 0x456045827503be 0xa0451081b90059) (w 0x55e0ef87b3030e 0xcdc12f8393118d 0x151411884d509be 0x82c0e081310222)))) (q (q (q (w 0x142c2848507030e 0x17bc0cd81dc8223 0x79408881a70042 0x55c2838509004e) (w 0xfc380827505ea 0x22c0ef87b3030e 0x1dea010c591022a 0x1eea010c0210116)) (q (w 0x984022403f8b12 0x4240e3408b86ca 0xc040c6814100ba 0x4ba088c0db060a) (w 0xd9418d85a70092 0x58c3c9411585da 0x44408a80770d3e 0x36c4b3863f0b76))) (q (q (w 0x1eb401082f50e02 0x131c1cc869e8223 0xe2c2578061073a 0x18ec43e88470722) (w 0xc0c18080db12ce 0x843d887ad060e 0x4c62c687ba822b 0x55e37b815b0f75)) (q (w 0x1eac08a82f50e01 0x4bc01d41118222 0x11a4438822f013a 0x1dec2c687bb02ae) (w 0x131c04ec11105da 0x4240fb807c822b 0xee448087af049e 0xbe1ce8701005e))))) (q (q (q (q (w 0x106c3d7816712bd 0xbc3d580dd029e 0xc0c180817d0442 0xbe1ce87930e02) (w 0x33c09680ab0269 0x5f4045890100a2 0x1f600487b880a3 0x208c20d86770af2)) (q (w 0x14404e84af03d6 0xbb408a802f02fa 0xc1c180811105ea 0x1644017c0210f62) (w 0x1dec289803e80a3 0x8401781b100a2 0xbe2c8877a8043 0x1d12010c0210e89))) (q (q (w 0xa5c3c9403f85da 0xfc00440518f72 0x1d140ec802100a2 0x14623287ae8043) (w 0xc141808405084a 0x2064028408b8f5a 0x20c4ea808080a3 0x2040418130813b)) (q (w 0x2063a282ed0ef6 0x1f2055c03f0bd9 0x2c40c285511086 0x1ed43d883070602) (w 0x20401f841b0042 0x2ac0d28901034a 0x25403f8602807f 0x2ac068803f0702)))) (q (q (q (w 0x1d1201fc7450102 0xbb4004407d85ea 0x18ec42389a70f72 0xfc03e870103ae) (w 0x1ec43a283070602 0x146201fc0210f6a 0xbc3a2826306ca 0x142017c03f0362)) (q (w 0x1eec4d3865f0c56 0x1dec004858d0f72 0x1ec418383030602 0xbc3d580210f6a) (w 0x7b2017c74505da 0x14201fc7450b22 0x2402028c3030602 0x180c03ec0a3033a))) (q (q (w 0x21f402887ab038a 0x2cc4ac808b0c76 0x242c687b90f76 0x9d40c382ed0ef6) (w 0x7643a280210f6a 0x863a2802f007e 0xbe0c382ed0165 0x86010897f0ec1)) (q (w 0xfe00f80af110d 0x4f423380790d21 0x1e60d4853480a3 0x1ea203fc2e10475) (w 0x119c3f3408182ce 0x59c02887e68117 0x2561f180e480a3 0x6b2055c4650f01))))))) (q (q (q (q (q (q (w 0xf6c05b40cf86ca 0x1a740ae86fe816f 0x22e2068c15f0d7a 0x1bca06ec17b06ee) (w 0x1ea40b581790116 0x97c46081808117 0x8e40d98001030e 0x16d4416827b04fa)) (q (w 0x4ac04188068223 0x10640588335032e 0x40be81451276 0xb401385fa8163) (w 0xcd40be8418822b 0x4540c98414825b 0xcac0944027804e 0x9c2f28219028a))) (q (q (w 0x159a013c187025a 0x20843f0411585e2 0x24ec041412988ca 0x4c606f8134825b) (w 0x4d63e688250641 0x15620a7c0210b51 0x8430d41578042 0x57601085a482b7)) (q (w 0xd020afc0210af5 0x8404f41638042 0x660108018813f 0x9ca010c0210055) (w 0x207c041402b83a2 0x1b1a0bac07b06ce 0x243417681b100b6 0x8720bcc07b06ce)))) (q (q (q (w 0x6ac0e5851d0a5e 0x13dc07b8253034e 0x6241bd849508fe 0x47c0ba81790166) (w 0x207c0058005009e 0xd9c48682ed072e 0xd9c07a897f00f6 0x5d440340f780f6)) (q (w 0x20c28e411f8256 0xdf410e852f0d86 0x16c27b823108ae 0xe5c229881f023e) (w 0x13c1b3807b0b4e 0x1ec07a80f7000a 0x1c5a002c00306ce 0x1ea2027c7e70102))) (q (q (w 0x15da028c71700a2 0x1bf202dc29704ce 0x20f203dc77902ce 0x6ec35d4081884a) (w 0x1bca07bc78f122e 0x105208fc6af02d2 0x20a062c0c5132a 0x8da095c1f30652)) (q (w 0x9b40a24175834a 0x53417781fd01da 0xa6075806d0052 0xa40a8811701d9) (w 0x622076c15301d6 0x24156414d81fe 0x3140258139011a 0x1c0f1801b020e))))) (q (q (q (q (w 0x534076803502a2 0xa417982ef05ea 0x23a00dc15301d6 0x6c037837b0706) (w 0xa40a680ed006a 0x9c058401b82a6 0x6c142807e8053 0x2360e8848c8097)) (q (w 0x45c065408f8296 0x54c0368151011e 0x5da036c01b01d6 0x6c025806d0056) (w 0x3fc022401b81d6 0x23400d820110b6 0x1ec3c0402b82a6 0x5940c885328097))) (q (q (w 0x1b6015834f0036 0xd410080530fbd 0x34201ac01b00da 0x6c029c7df00a6) (w 0x10fc23380c480db 0x1c0a9806d01c6 0x11bc0164007806a 0x38c08180c301fe)) (q (w 0x216c100803502a6 0xac057801b000e 0x6e1438050800f 0xae07381230129) (w 0x3f408d8589023d 0x4140a9848d08c2 0x384233846503a2 0x1644059403581ca)))) (q (q (q (w 0x49417980430332 0xd60158007006a 0x5f400385910085 0xc40084043806a) (w 0x67c0b7816b0ce6 0x1c31981a30342 0xd0c07840118056 0x5440268417091a)) (q (w 0x232018c0e1087e 0xc413880518236 0x1a72008c1530022 0xc4082816900a2) (w 0x1c00886df0e4e 0x10c23381530056 0x151a008c03507ae 0x282011c1170046))) (q (q (w 0x14c100403181be 0x11c404540358022 0x32406580f90b1a 0x9140114035806a) (w 0x384003802b028a 0x16440b94023806a 0x46008802304da 0x44011c46702a9)) (q (w 0x12c2c6801a8057 0x46008802b0037 0xe4110804d11b5 0x250409880450122) (w 0x54c090817d035a 0x59442d8201000e 0xb7409d402b8022 0x63c16240358182)))))) (q (q (q (q (q (w 0x4740f3803985d6 0x15c16f80410122 0x4400381530356 0xac0b2885b0402) (w 0x4401a80388083 0xb8c03f403982a6 0x474005802b0072 0x2e008820110b6)) (q (w 0x4400581f104c5 0x76c0d7400b8056 0xd400780370202 0x24408c80df0176) (w 0x4400381530016 0x1040b2885b0402 0x3c12380b68017 0x2ec0498037005a))) (q (q (w 0x1bc0e7811901be 0x2c02a80590122 0x80442d81650082 0x119c008800702a6) (w 0x1e00882ef02aa 0x2e0cc826d0165 0x15442ff89630309 0x3e24285fd0c9e)) (q (w 0x191a008c4710dcd 0x17fc465402b8222 0x101a016c64f0c86 0x20b42da85d500b6) (w 0xde3238820806b 0x3e00784cb0c85 0xe60bf82e5102d 0x1d8a020c22f00f1)))) (q (q (q (w 0x1f2200ec0db003a 0x2722021c74f1042 0x56a022c3a70102 0x9c32d404b885a) (w 0x1d8a013c0c701b6 0x1363ca87c903aa 0x3ec14e82cb0bf1 0x1f5a028c15d02ae)) (q (w 0xad43e64053852e 0xf7c08881410c12 0x92c33c895280ab 0x1cb404140579312) (w 0x9d408a800280b3 0x183443b805680b7 0x1e3c3ae823b03aa 0x16202bc59100b6))) (q (q (w 0x15e02b823b0a0e 0x5743278065139d 0x434085874f02c6 0xd6c218804a80b3) (w 0x58c03186291236 0x8f42d58059093e 0xbfc16b82d3044e 0x9b436e88790f9a)) (q (w 0x12e4bf875d03a6 0xe943c787210f06 0x15c3c5877d0f02 0x44401b40578b22) (w 0x25fc3ae81d3003a 0x1e3c02b80850cb6 0xac01940378f02 0x74c32d80270057))))) (q (q (q (q (w 0xc178802f0eba 0x1e0401b878b074a 0x2682017c0570f1e 0x18242e887cd056a) (w 0x16614b8111006f 0x25fc00e892d0136 0x15c03980850cb6 0x11c4378405b805e)) (q (w 0x24b41d2849f021e 0xb409440639016 0x2cc32d877103f6 0x1f3436d406d830e) (w 0x43c15a860f08e2 0xe9418f89690c9e 0x196c031842500da 0xc7a036c1870166))) (q (q (w 0x26c15e8297005a 0x74031842500da 0x16c4bf80b30cb6 0xb60178057030e) (w 0x9c08880370cb5 0x25fc3b3889f0166 0x61c017802d0fca 0x1cc1fc402d80ae)) (q (w 0x196c2128054805f 0x1d8c0f080b3004e 0x1efc01787c512fe 0x61c016877d0f92) (w 0x36c01a402d80ae 0x109441086470ace 0x92c1b2803f0cb6 0xbe016897f12da)))) (q (q (q (w 0x3a40e2807d0329 0x1401781870462 0x23f4016c02d06ca 0xd60398624805f) (w 0xde0168779005e 0x44a01fc02d01e5 0xc5c15b85ff114a 0xcc4a789690c9e)) (q (w 0x2cc013865b084a 0xbc0c3803f0ebe 0x1e9c3bc803700d6 0x1c9a013c02d0f32) (w 0x3a407a80710146 0x1401781870026 0x9e016802706ca 0x1164053402d84b6))) (q (q (w 0x11940c384610916 0x1f340888608805f 0xdc2338046806f 0xfe3c7875d03a6) (w 0x11c04d8297006d 0x119401f8467125a 0x61c059865b003a 0xde013802d12fe)) (q (w 0xd940c481270b39 0x1de201bc027006e 0xdc013802f006a 0x11943124027805a) (w 0x11c42c6804e805b 0x6a01ac85b005f 0x4f40118027027a 0x10c405401b804e)))))))) (q (q (q (q (q (q (q (w 0x6c13140239042 0xde00d8804804f 0xca411080a910b1 0x2b4107808308d2) (w 0xfe40380010052 0x1a6c11787650105 0x196c06d8045100e 0x6c3be875d007e)) (q (w 0xfe013897f006e 0x8e4063810f12c9 0x11c4000802909ce 0x10e4038015052e) (w 0x2414022c0db00b1 0xfc021c0430cb6 0x25fc00d8027006e 0x13e0a2865a807f))) (q (q (w 0x25fc09e803f05ed 0x4aa01fc01b12e6 0x31c08840558836 0x15418f80290c8e) (w 0xaa02ac1d30eba 0xe9402a865b01b6 0x1df43ae81d30f16 0xfc4bf8037004e)) (q (w 0x25fc01b80270086 0x25cc00d88070036 0x6c09e83d10036 0x9419380828057) (w 0x9600280290742 0xc941da80a510b1 0x194c02e808308d2 0x411c80250cb6)))) (q (q (q (w 0x25fc00d875d03a6 0x196a014c0270056 0x24140008045004a 0xac01b801b0052) (w 0x6c403802712fe 0x6641ce8068804b 0x106c084807512d2 0x2082014c0c7003e)) (q (w 0x3e06d8425001e 0x6cc24285f704f9 0x31c014821b0bae 0x5f420d829712a2) (w 0x14059801f002a 0x25fc00d8904803f 0x148c33b88ea8053 0x19b417f80331116))) (q (q (w 0x44411c86090c8e 0xa5c022878b0002 0x7c32d802901b6 0xdc4bf802b0036) (w 0x6c4b98025004e 0x7e09e801b07a2 0x119400f801b1245 0x80a00fc01b100e)) (q (w 0x98c00f81b1022a 0x1a6c030823e804b 0x181434681c9045e 0x1df43c7878103aa) (w 0x13cc1ac8203004a 0x164400f81b10a0e 0x6c40ff402584c6 0x961318025003e))))) (q (q (q (q (w 0x25b43be83a50095 0x943c587210f06 0x1a6c11480dc804f 0x74c23480bd00ee) (w 0x3a41b284f312fe 0x940d8878b004e 0x98c1258591003e 0x9647e825b0476)) (q (w 0x5405981d50929 0x462328010804f 0x1e2c0a780650169 0x33c18e85db0efa) (w 0x25fc059849509d2 0x1e0436e810d0216 0x11c404180c706b2 0x5f40a281ad08ca))) (q (q (w 0xa63c887210212 0x10941d2813f115d 0x1e3c00780aa8057 0x25fc0e9875d0cb6) (w 0x9400f87910052 0x31c06d804e801f 0x1f3c36d8029911e 0x26c14b80288067)) (q (w 0x25fc01984711026 0x3c08782b7056a 0x1f32007c0250212 0xd1c25c402990f2) (w 0xde02f80508067 0xce283803310e1 0x89201fc22f0391 0xc7425c40438566)))) (q (q (q (w 0xc7404140458a0e 0x13e0be812c8097 0x1bc2025c17d0095 0x11c444f80218042) (w 0x196c06d804308ca 0x9400781430096 0x20143c787390fe6 0xa025c97f0eea)) (q (w 0x11a402581370082 0x12e1c388050a0e 0x743b680ef04fd 0x17442ea838703aa) (w 0x173430280270cb6 0x3ba028c01f004a 0x1fe4482897301b6 0x9c32d805108ca))) (q (q (w 0x17442e685d50c0a 0x112028c025003e 0x5f4232803b8076 0x7c00e865b007e) (w 0x32022c387004a 0x3624a89050166 0x1440a08003008a 0x3c012801f0096)) (q (w 0xcc49a404592fe 0x20143e480338172 0xce019804c8097 0x4482823900a5) (w 0x12c013865b0066 0xc6a013c01f004a 0x13c32d801d0172 0x1740068033818e)))))) (q (q (q (q (q (w 0x18142e681410286 0x9400f8045004e 0x4b2006c97f001e 0x1160a08027818e) (w 0x1f943a7864f0b76 0x12e232817d1016 0x10c3c0874f0f15 0x1194321804f018e)) (q (w 0x112026c015052e 0x5f4025804d0b9a 0x22401187e4808b 0x10c0a386d11126) (w 0x1ffc3c7880b0eea 0xe1c006897f003e 0x173432185d310fa 0x1fea011c00f0282))) (q (q (w 0x12e21280ef063e 0x1e043b3889f0085 0x190c011804b08ca 0x5042e885cd0baa) (w 0xe1c022865b003a 0x944bf800f003e 0x11c40104023801a 0x11943f287390fe6)) (q (w 0x1f2404e865b1342 0x10a010c78f0eea 0x27414b877d004e 0x10a00ac17d002a) (w 0x1d8c3be81e1003a 0x99411e401d804a 0x16542b587cd05fe 0x1c843ae81d30f16)))) (q (q (q (w 0x18142e8882d0f06 0x20843b340278b9a 0x5042e6864308ca 0x11414b8042808b) (w 0x9400f8141004e 0x1240de402789d2 0xdc18d85a70d32 0x183c2dd814300ba)) (q (w 0x11943b388210c9e 0x3543ae87690e3a 0xd9401380d901b6 0x8400a865b003a) (w 0x25fc007801f0046 0x36006813d004a 0x8e414b87d70cb5 0x201400089050166))) (q (q (w 0x163c00b4001892a 0x1bc3f3846f090a 0x1b4c139841b087e 0x31c06d80cd0cb6) (w 0x204c3bb82970086 0x25fc000800d0f22 0x6012801f001e 0x2e07180310015)) (q (w 0x19c07b859b053d 0x165c3c0847f0016 0x1a6a005c75d0f1e 0xc4e4816d02e2) (w 0xc5c30285cd1046 0x74402381f30f9a 0x1df41f8800b08ce 0x1254063836b019e))))) (q (q (q (q (w 0x86c0d68941091e 0x7c0be80b3028a 0x1e3c01280010b2e 0x2e084897f0eba) (w 0x1e043bf8087017d 0x18d2006c65b0f1e 0x14140db820502be 0x18fc44581c7109a)) (q (w 0x42c00c860500ba 0x11c36e87cd026a 0x36c006878908ce 0x165c084800b0cb6) (w 0x1e3c39080250002 0x74c3ae801f0f0e 0x84c126400b92fe 0x15dc2b580990836))) (q (q (w 0x6d441680970b5a 0x11c16a82d90b36 0x8942dc89650ba2 0x1e0c00085970282) (w 0x1d743c3878f0e42 0x2cc24a800b03a6 0x3e00f897f004a 0x1e04476846f0db9)) (q (w 0x1aec20d843f00de 0x3c06380cd04e6 0x74c3ae8001004a 0x60c0e1400f92fe) (w 0x20b42ea825d0ad6 0x11c16c859b036a 0x1f5c11285b90ba2 0x196c00680db1342)))) (q (q (q (w 0x1d740e9800b001e 0x42cb878f0f0e 0x42c6801f12fe 0x2e0be803a8003) (w 0x363bc810f1309 0x196c005804105ed 0x5042e885d501de 0x11a4006897f0066)) (q (w 0x4f42c687a90a0e 0x7c3cf87a70ef2 0x1e543cc80250026 0x17c4015400d8002) (w 0x19a007c7950cb6 0x11c43af80d303f2 0x3c4bf8145012e 0x1de4084810f0dbe))) (q (q (w 0x582007c7950f3e 0x2cc20c848f062e 0xc0a082f1018e 0x193c32185bb1046) (w 0x94007817d0e9e 0x1e9c00f87950f46 0x27c4b440158002 0x5432d4017884a)) (q (w 0x1e8c035800f002e 0x1c940128795001a 0x7c3cf87a70ef2 0x1c9a006c0010f32) (w 0x1241fd85a702ea 0x4c0e38365000a 0x4bc0de80d6800b 0x4f41b2831b000a))))))) (q (q (q (q (w 0x4012800d0026 0xb43bc4005803e 0x449180050002 0x564008864a8003) (w 0x554233800102ce 0x1de2002c001027a 0x1409e8149005e 0x119c0a4400d8002)) (q (w 0x3409e8001000a 0x141c50389348003 0xa002c0b90106 0x1c17c4003807e) (w 0x21dc01a8820800f 0x27401e88eb0cfa 0x1bfc38386fd04ea 0x1c44128870d0992))) (q (q (w 0x120a006c0010e2a 0x13242bc867d10ee 0xa41668986801f 0x26cc0078425000e) (w 0x1bf4388800d0e06 0x1bfc38687150e0e 0x1e13a80010316 0x1e2006c00104a1)) (q (w 0x262c0b280390ea2 0x3e28386ff0e0e 0xc00588210079 0x75430688770e0e) (w 0x340028469001e 0x1c5437f8275000e 0x272c00081bf0002 0xc23281be8007)))) (q (w 0xe00489cb0002 0x164400d89cb0df9 0x272c09940058006 0x2400280030036) (w 0xc000870e8007 0x1bea001c0091396 0x272c000800312fe 0x2e10012)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h95 h96 h97 h109 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),Z2179,Z3589⟩,⟨Z346,(R u95 Z1368 95),Z2435,Z3866⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2767,Z3967⟩,⟨Z814,(R u110 (R u98 Z1948 98) 110),(R (R Z3119 u123 123) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z117 65),Z1196,Z2227,Z3665⟩,⟨(R u1 Z423 1),Z1424,(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨(R u109 Z654 109),Z1769,Z2871,Z3985⟩,⟨(R u82 Z902 82),Z2014,(R u110 Z3223 110),(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1248,Z2257,Z3756⟩,⟨Z497,(R u95 Z1487 95),(R Z2644 u123 123),Z3928⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),Z2922,(R Z4018 u23 23)⟩,⟨Z953,Z2053,Z3388,Z4107⟩⟩,⟨⟨Z309,(R u18 Z1303 18),(R u110 (R u109 Z2356 109) 110),Z3792⟩,⟨Z545,Z1535,Z2693,Z3947⟩,⟨Z784,Z1881,Z2997,Z4036⟩,⟨(R u82 Z1011 82),(R u109 Z2102 109),Z3495,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z377,(R u95 Z1384 95),(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z618,(R u34 Z1723 34),Z2782,Z3973⟩,⟨(R Z826 u96 96),Z1965,(R u63 (R u61 Z3125 61) 63),Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1202,Z2231,Z3684⟩,⟨(R u65 Z440 65),Z1440,(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨(R u109 Z663 109),Z1780,(R (R Z2883 u55 55) u64 64),Z3991⟩,⟨(R u82 Z909 82),Z2021,Z3321,(R Z4078 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1268,Z2262,Z3761⟩,⟨Z513,Z1501,Z2652,Z3934⟩,⟨(R u95 Z758 95),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),(R Z4023 u23 23)⟩,⟨Z964,Z2058,Z3445,Z4112⟩⟩,⟨⟨Z329,(R u82 Z1316 82),(R u110 (R u109 Z2361 109) 110),Z3826⟩,⟨Z554,(R Z1547 u96 96),Z2700,Z3954⟩,⟨Z788,Z1894,Z3004,Z4042⟩,⟨Z1058,(R u34 Z2119 34),Z3501,Z4143⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4166,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u95 Z1157 95),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨Z402,Z1398,Z2513,Z3896⟩,⟨Z630,(R u98 Z1737 98),Z2789,Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4064⟩⟩,⟨⟨(R Z164 u2 2),Z1224,Z2240,Z3703⟩,⟨(R u65 Z449 65),Z1453,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z677,Z1790,(R (R Z2906 u119 119) u128 128),Z4004⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,Z3327,Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1280,Z2269,Z3765⟩,⟨Z522,Z1510,Z2678,Z3938⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),Z2965,(R Z4028 u23 23)⟩,⟨(R u18 Z982 18),Z2068,Z3463,Z4117⟩⟩,⟨⟨Z333,(R u82 Z1328 82),(R u110 (R u109 Z2365 109) 110),Z3832⟩,⟨Z559,(R u127 (R u95 Z1597 95) 127),Z2736,Z3959⟩,⟨Z792,(R u34 Z1906 34),Z3071,Z4046⟩,⟨Z1069,(R u110 (R u98 Z2148 98) 110),Z3560,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1167,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z406,Z1404,(R Z2539 u97 97),Z3901⟩,⟨Z650,Z1763,Z2802,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),(R u61 Z3182 61),(R Z4070 u96 96)⟩⟩,⟨⟨Z185,Z1235,Z2252,Z3719⟩,⟨Z478,(R Z1468 u31 31),Z2630,Z3923⟩,⟨Z702,(R Z1795 u97 97),Z2912,Z4013⟩,⟨(R Z938 u23 23),Z2045,Z3337,Z4099⟩⟩,⟨⟨Z288,(R u18 Z1293 18),(R u110 (R u109 Z2307 109) 110),Z3784⟩,⟨Z530,Z1515,Z2682,(R Z3943 u23 23)⟩,⟨Z780,Z1852,Z2990,(R Z4032 u23 23)⟩,⟨(R u82 Z1000 82),Z2093,Z3488,Z4123⟩⟩,⟨⟨Z341,(R (R Z1363 u31 31) u59 59),(R u110 Z2370 110),Z3860⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),(R Z2751 u125 125),(R Z3963 u23 23)⟩,⟨Z796,(R u110 (R u98 Z1936 98) 110),(R (R Z3096 u59 59) u64 64),(R Z4050 u96 96)⟩,⟨(R u18 Z1082 18),(R u98 Z2157 98),Z3575,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4159,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2185,Z3613⟩,⟨Z348,Z1370,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3868⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2768,Z3969⟩,⟨Z816,(R u110 (R u98 Z1949 98) 110),(R (R Z3120 u123 123) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z118 65),Z1197,Z2228,Z3670⟩,⟨(R u1 Z424 1),Z1429,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u109 Z657 109),Z1777,Z2878,Z3986⟩,⟨(R u82 Z903 82),Z2016,(R (R Z3225 u125 125) u128 128),(R Z4075 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1260,Z2258,Z3758⟩,⟨Z498,Z1490,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),(R u61 Z2931 61),(R (R Z4019 u23 23) u96 96)⟩,⟨Z961,Z2054,Z3399,Z4109⟩⟩,⟨⟨Z315,(R u18 Z1305 18),(R u110 (R u109 Z2357 109) 110),Z3800⟩,⟨Z547,Z1536,Z2696,Z3949⟩,⟨Z785,(R u109 Z1886 109),Z2998,Z4038⟩,⟨(R Z1046 u23 23),(R u109 Z2103 109),Z3496,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨Z378,Z1394,(R u110 Z2476 110),Z3875⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2783,Z3974⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3126 61) 63),Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1212,Z2233,Z3686⟩,⟨(R u65 Z443 65),(R Z1441 u96 96),Z2594,Z3915⟩,⟨(R u109 Z664 109),Z1781,(R (R Z2884 u55 55) u64 64),Z3994⟩,⟨(R u82 Z910 82),Z2025,Z3323,Z4079⟩⟩,⟨⟨(R u65 Z232 65),Z1271,Z2265,Z3762⟩,⟨Z516,Z1502,Z2654,Z3935⟩,⟨(R u95 Z762 95),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z4025 u23 23)⟩,⟨Z967,Z2059,Z3452,Z4113⟩⟩,⟨⟨Z330,(R u82 Z1319 82),(R u110 (R u109 Z2362 109) 110),Z3829⟩,⟨Z556,(R u127 (R u95 Z1592 95) 127),(R u61 Z2705 61),Z3955⟩,⟨Z789,(R u109 Z1898 109),Z3015,Z4043⟩,⟨Z1059,(R u34 Z2125 34),Z3505,Z4144⟩⟩⟩,⟨⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1158,(R Z2218 u111 111),Z3632⟩,⟨Z403,Z1399,Z2525,Z3897⟩,⟨Z632,(R u98 Z1739 98),Z2793,Z3978⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,(R u63 (R u61 Z3139 61) 63),(R Z4065 u96 96)⟩⟩,⟨⟨(R Z165 u2 2),Z1227,Z2241,Z3704⟩,⟨(R u65 Z450 65),(R u61 Z1454 61),(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨Z679,Z1791,(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨Z917,Z2042,Z3328,Z4093⟩⟩,⟨⟨(R u65 Z239 65),Z1282,Z2270,Z3769⟩,⟨Z524,Z1512,Z2679,Z3939⟩,⟨Z777,(R u98 Z1840 98),Z2966,(R Z4029 u23 23)⟩,⟨(R u18 Z985 18),Z2080,Z3464,Z4119⟩⟩,⟨⟨Z334,(R u82 Z1329 82),(R u110 Z2367 110),Z3849⟩,⟨Z562,(R u127 (R u95 Z1598 95) 127),(R (R Z2747 u119 119) u125 125),Z3960⟩,⟨Z793,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4047⟩,⟨Z1070,(R u98 Z2151 98),Z3561,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u95 Z1169 95),Z2223,Z3641⟩,⟨(R u1 Z411 1),Z1407,(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨(R u109 Z651 109),Z1764,Z2804,(R Z3982 u23 23)⟩,⟨(R u18 Z891 18),(R (R Z2010 u111 111) u119 119),(R u61 Z3184 61),(R Z4071 u96 96)⟩⟩,⟨⟨Z194,Z1236,Z2253,Z3721⟩,⟨Z486,Z1478,Z2636,Z3924⟩,⟨Z718,(R Z1796 u97 97),(R u61 Z2917 61),Z4015⟩,⟨(R Z940 u23 23),Z2047,Z3339,Z4101⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1296 18),(R u110 (R u109 Z2309 109) 110),Z3787⟩,⟨Z531,Z1516,Z2690,Z3944⟩,⟨Z781,Z1856,Z2992,(R Z4033 u23 23)⟩,⟨(R u82 Z1007 82),Z2094,Z3489,Z4134⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),(R u110 Z2371 110),Z3861⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨Z797,(R u110 (R u98 Z1942 98) 110),Z3111,Z4051⟩,⟨(R u18 Z1087 18),(R u110 (R u98 Z2160 98) 110),Z3577,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨Z349,(R u95 Z1372 95),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3869⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2778,Z3970⟩,⟨Z818,(R u98 Z1950 98),(R Z3121 u123 123),Z4058⟩⟩,⟨⟨(R u65 Z125 65),Z1199,Z2229,Z3680⟩,⟨(R u1 Z426 1),Z1430,(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨(R u109 Z659 109),Z1778,(R (R Z2880 u55 55) u64 64),(R Z3987 u96 96)⟩,⟨(R u82 Z906 82),Z2019,Z3317,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),Z1265,Z2259,Z3759⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z2946,(R Z4020 u23 23)⟩,⟨Z962,Z2055,Z3434,Z4110⟩⟩,⟨⟨Z318,(R u18 Z1306 18),(R u110 (R u109 Z2358 109) 110),Z3817⟩,⟨Z548,Z1545,Z2697,Z3950⟩,⟨Z786,(R u109 Z1892 109),Z3001,Z4039⟩,⟨Z1053,Z2106,Z3498,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z2198,Z3618⟩,⟨Z400,Z1395,(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨Z620,(R u98 Z1735 98),Z2787,Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4062⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2235,Z3688⟩,⟨(R u65 Z446 65),(R Z1442 u96 96),Z2604,Z3916⟩,⟨Z665,Z1782,Z2897,Z3995⟩,⟨(R u82 Z912 82),Z2031,Z3324,Z4081⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2266,Z3763⟩,⟨Z518,Z1503,Z2665,Z3936⟩,⟨(R u95 Z764 95),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z4026 u23 23)⟩,⟨(R u18 Z971 18),Z2063,Z3460,Z4115⟩⟩,⟨⟨Z331,(R u82 Z1323 82),(R u110 (R u109 Z2363 109) 110),Z3830⟩,⟨Z557,(R u127 (R u95 Z1594 95) 127),(R u61 Z2708 61),Z3956⟩,⟨Z790,(R Z1901 u97 97),Z3016,Z4044⟩,⟨Z1064,(R u34 Z2132 34),Z3524,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 Z1160 95),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z404,Z1400,(R Z2537 u97 97),Z3899⟩,⟨(R Z643 u45 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2794,Z3979⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),(R u61 (R Z3149 u45 45) 61),(R Z4067 u96 96)⟩⟩,⟨⟨Z172,(R Z1229 u96 96),Z2242,Z3706⟩,⟨(R u65 Z452 65),(R u61 Z1457 61),(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨(R Z694 u46 46),Z1792,(R (R Z2909 u119 119) u128 128),Z4011⟩,⟨Z926,Z2043,Z3333,Z4095⟩⟩,⟨⟨Z275,Z1285,Z2271,Z3773⟩,⟨Z525,Z1513,Z2680,Z3940⟩,⟨Z778,(R u98 Z1841 98),Z2969,(R Z4030 u23 23)⟩,⟨(R u82 Z997 82),(R Z2089 u45 45),Z3465,Z4121⟩⟩,⟨⟨Z335,Z1341,(R u110 Z2368 110),Z3854⟩,⟨Z564,(R u127 (R u95 Z1599 95) 127),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨Z794,(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64),Z4048⟩,⟨Z1074,(R u98 Z2152 98),Z3566,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1178 u119 119),Z2224,Z3651⟩,⟨(R u1 Z414 1),Z1412,(R u34 (R u18 Z2557 18) 34),(R Z3903 u96 96)⟩,⟨Z652,Z1765,Z2805,Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,(R (R Z3203 u46 46) u64 64),(R Z4072 u96 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1238,Z2254,Z3722⟩,⟨Z488,(R u95 Z1484 95),(R (R Z2641 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨Z724,Z1799,(R u61 Z2918 61),Z4016⟩,⟨Z950,Z2051,Z3351,Z4103⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R u110 (R u109 Z2311 109) 110),Z3789⟩,⟨Z539,Z1532,Z2691,Z3945⟩,⟨Z782,(R Z1877 u45 45),Z2994,Z4034⟩,⟨(R u82 Z1009 82),(R u109 Z2096 109),Z3491,Z4135⟩⟩,⟨⟨Z344,(R (R Z1366 u31 31) u59 59),(R u110 Z2375 110),Z3863⟩,⟨Z608,(R (R Z1630 u31 31) u64 64),Z2753,Z3965⟩,⟨Z808,(R u98 Z1943 98),Z3113,Z4053⟩,⟨(R u18 Z1088 18),Z2170,Z3578,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨Z352,(R u95 Z1373 95),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3872⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2781,Z3972⟩,⟨Z821,Z1958,(R (R Z3122 u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z126 65),Z1200,Z2230,Z3683⟩,⟨(R u65 Z437 65),Z1436,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨(R u109 Z660 109),Z1779,(R (R Z2881 u55 55) u64 64),(R Z3988 u96 96)⟩,⟨(R u82 Z907 82),Z2020,Z3318,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1267,Z2261,Z3760⟩,⟨Z512,Z1500,Z2647,Z3933⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z2947,(R Z4022 u23 23)⟩,⟨Z963,Z2056,Z3439,Z4111⟩⟩,⟨⟨(R Z321 u23 23),Z1311,(R u110 (R u109 Z2359 109) 110),Z3823⟩,⟨Z551,Z1546,Z2699,Z3952⟩,⟨Z787,(R u109 Z1893 109),Z3003,Z4041⟩,⟨Z1057,(R u109 Z2109 109),Z3500,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),Z2211,Z3619⟩,⟨Z401,Z1397,Z2488,Z3895⟩,⟨Z621,(R u98 Z1736 98),Z2788,Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3135 61) 63),Z4063⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2236,Z3697⟩,⟨(R u65 Z447 65),Z1447,(R (R Z2615 u55 55) u59 59),Z3917⟩,⟨Z671,Z1789,Z2901,Z4000⟩,⟨(R u82 Z914 82),Z2040,Z3325,Z4085⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2267,Z3764⟩,⟨Z519,Z1504,Z2670,Z3937⟩,⟨(R u95 Z767 95),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),(R Z4027 u23 23)⟩,⟨(R u18 Z981 18),Z2064,Z3462,Z4116⟩⟩,⟨⟨Z332,(R u82 Z1325 82),(R u110 (R u109 Z2364 109) 110),Z3831⟩,⟨Z558,(R u127 (R u95 Z1595 95) 127),Z2732,Z3958⟩,⟨Z791,Z1905,Z3017,Z4045⟩,⟨Z1065,(R u98 Z2145 98),Z3559,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 Z1166 95),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z405,Z1401,(R Z2538 u97 97),(R Z3900 u23 23)⟩,⟨(R u109 Z648 109),Z1746,Z2795,Z3980⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2008 u111 111) u119 119),Z3177,(R Z4068 u96 96)⟩⟩,⟨⟨Z184,(R Z1230 u96 96),Z2250,Z3716⟩,⟨Z455,(R u61 Z1466 61),Z2623,(R Z3922 u23 23)⟩,⟨(R Z695 u46 46),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),Z4012⟩,⟨Z937,Z2044,Z3335,Z4097⟩⟩,⟨⟨Z287,(R u18 Z1290 18),Z2275,Z3774⟩,⟨Z529,Z1514,Z2681,Z3942⟩,⟨Z779,Z1850,Z2977,(R Z4031 u23 23)⟩,⟨(R u82 Z998 82),(R u109 Z2091 109),Z3467,Z4122⟩⟩,⟨⟨Z336,Z1349,(R u110 Z2369 110),Z3858⟩,⟨Z586,(R (R u95 Z1600 95) u96 96),(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨Z795,(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64),Z4049⟩,⟨Z1076,(R u110 (R u98 Z2154 98) 110),Z3572,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1182,Z2226,Z3661⟩,⟨(R u1 Z421 1),Z1413,(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨(R u109 Z653 109),Z1766,Z2859,Z3984⟩,⟨(R u82 Z901 82),Z2013,(R u110 Z3220 110),(R Z4073 u96 96)⟩⟩,⟨⟨(R u1 Z200 1),Z1247,Z2256,Z3724⟩,⟨Z489,(R u95 Z1485 95),(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨Z735,(R u34 Z1810 34),(R u61 Z2919 61),(R Z4017 u23 23)⟩,⟨Z952,Z2052,Z3359,Z4105⟩⟩,⟨⟨Z302,(R u18 Z1302 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3791⟩,⟨Z542,Z1534,Z2692,(R Z3946 u96 96)⟩,⟨Z783,(R u109 Z1880 109),Z2995,(R Z4035 u96 96)⟩,⟨(R u82 Z1010 82),Z2100,Z3493,Z4136⟩⟩,⟨⟨Z345,(R (R Z1367 u31 31) u59 59),(R u110 Z2381 110),Z3864⟩,⟨Z609,(R (R Z1631 u31 31) u64 64),Z2757,(R Z3966 u96 96)⟩,⟨Z812,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z4054⟩,⟨(R u18 Z1089 18),Z2174,Z3579,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
