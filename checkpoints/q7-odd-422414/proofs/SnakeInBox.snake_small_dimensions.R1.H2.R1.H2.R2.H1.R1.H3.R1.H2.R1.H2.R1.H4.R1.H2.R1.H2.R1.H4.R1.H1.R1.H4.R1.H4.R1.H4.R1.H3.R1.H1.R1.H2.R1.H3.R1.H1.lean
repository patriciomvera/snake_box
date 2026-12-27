import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539315) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 138555109113976) (lf 11879653543) (lf 11879653543)) (lf 99135754527527676485877768) (lf 9150634525732254580904)) (node (node (lf 43433863553039) (lf 102265050841116) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 1080978823225868432) (lf 134706483716307)) (node (node (lf 118209782161559) (lf 11677491246) (lf 118209782161559) (lf 118209782161559)) (lf 12416639127) (lf 66526963769417) (lf 3227907)) (node (node (lf 15100797085) (lf 16912449603) (lf 15100797085) (lf 15100797085)) (lf 139101174472885) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 129207314784459) (lf 129207784521898)) (node (node (lf 11879456909) (lf 95668115193886) (lf 11879456909) (lf 11879456909)) (lf 63225878454323) (lf 133605361377491) (lf 112434676557187076642734132)) (node (node (lf 1269787) (lf 12214452278) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 136903762026649) (lf 3522833)) (node (node (lf 15101075601) (lf 126458199326806) (lf 15101075601) (lf 15101075601)) (lf 1433759) (lf 15101305049) (lf 3342667))) (node (node (node (lf 9740205152083657170950) (lf 123154966773776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906349229) (lf 15906480331) (lf 925775)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 14564368595) (lf 2039929)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 990912328639266970) (lf 3473695)) (node (node (lf 1384611) (lf 15369764960) (lf 1384611) (lf 1384611)) (lf 811075) (lf 1941733) (lf 3359067))) (node (node (node (lf 13624369291) (lf 10201096216) (lf 13624369291) (lf 13624369291)) (lf 11745452199) (lf 53331750412365) (lf 132507057856721)) (node (node (lf 17044108140563) (lf 15033720928) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 118761685926086) (lf 1711436585663037500)) (node (node (lf 14832345243) (lf 15369502784) (lf 14832345243) (lf 14832345243)) (lf 35738222026797) (lf 53332555702301) (lf 3244337)) (node (node (lf 127005875314855) (lf 16912449637) (lf 127005875314855) (lf 127005875314855)) (lf 56630687948871) (lf 66528037642343) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 13490512009) (lf 7315742763)) (node (node (lf 43432789794823) (lf 117658213859356) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 63228026216531) (lf 134156727894226)) (node (node (lf 118209782145159) (lf 123156980039726) (lf 118209782145159) (lf 118209782145159)) (lf 12282290327) (lf 103972048106303450790821912) (lf 3326211)) (node (node (lf 12953313425) (lf 827470) (lf 12953313425) (lf 12953313425)) (lf 139100905906333) (lf 139103053652125) (lf 3473729))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 119860459298954) (lf 132507057873101)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 981902380739747986) (lf 139104664576213)) (node (node (lf 32437539397651) (lf 12214640694) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184567) (lf 136903761928345) (lf 3211543)) (node (node (lf 319523) (lf 136353804124246) (lf 319523) (lf 319523)) (lf 1441187618913452080) (lf 1859683) (lf 3244369))) (node (node (node (lf 1812045835) (lf 128652524994576) (lf 1812045835) (lf 1812045835)) (lf 26941189349391) (lf 15906611405) (lf 876591)) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 16443449557) (lf 1693419987324829752)) (node (node (lf 120407194820755) (lf 126456320278586) (lf 120407194820755) (lf 120407194820755)) (lf 12685107379) (lf 120410617757850) (lf 3195173)) (node (node (lf 1482921) (lf 133055940280416) (lf 1482921) (lf 1482921)) (lf 11953940565911115726914) (lf 6913024039) (lf 3539291))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 53331750412305) (lf 132506990739664)) (node (node (lf 47832447000599) (lf 15704809578) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 118761685827734) (lf 139104664527037)) (node (node (lf 8117414155484147122316) (lf 133053792796736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064438813) (lf 105181121517887267174711324) (lf 3359031)) (node (node (lf 127005875298439) (lf 133056342933606) (lf 127005875298439) (lf 127005875298439)) (lf 127007083520135) (lf 108807751488355205487820872) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 15638143177) (lf 130307900334283)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 102158438002440724053245970) (lf 2007157)) (node (node (lf 31337759285257) (lf 128654538260526) (lf 31337759285257) (lf 31337759285257)) (lf 66524279136309) (lf 123709622509769) (lf 3547567)) (node (node (lf 12953297049) (lf 16107044942) (lf 12953297049) (lf 12953297049)) (lf 1581239) (lf 9298167940976811278492) (lf 3178821))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 7315497035) (lf 130307900154029)) (node (node (lf 1812127763) (lf 123155906297886) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 5973385299) (lf 139104933028021)) (node (node (lf 32437673615379) (lf 131953610063926) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280857) (lf 1794139) (lf 3522841)) (node (node (lf 1368227) (lf 15369715802) (lf 1368227) (lf 1368227)) (lf 175926222979120) (lf 1089997568963535010) (lf 3342675))) (node (node (node (lf 5033287691) (lf 138548129792016) (lf 5033287691) (lf 5033287691)) (lf 3154468903) (lf 5436465227) (lf 13503521123394619293742)) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (lf 4094074901) (lf 1761367) (lf 136905574121688)) (node (node (lf 120409073868939) (lf 136351925076026) (lf 120409073868939) (lf 120409073868939)) (lf 103916399648923) (lf 68725987057755) (lf 3326245)) (node (node (lf 1876149) (lf 15436914790) (lf 1876149) (lf 1876149)) (lf 1745101) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 918828892453707914) (lf 131951596797976) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 101553901283135817486237712) (lf 132506722107568)) (node (node (lf 47830836371463) (lf 16241680498) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 66526426882133) (lf 139104597409980)) (node (node (lf 157232243359758) (lf 14362001475) (lf 157232243359758) (lf 157232243359758)) (lf 35738221912093) (lf 123709890977949) (lf 3522871)) (node (node (lf 3288670247) (lf 133056611369066) (lf 3288670247) (lf 3288670247)) (lf 1646665) (lf 132506789404841) (lf 3342701)))) (node (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 129204227498123) (lf 50033081294923) (lf 129758144512202)) (node (node (lf 10035244958226898321416) (lf 136349911810076) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7084346957107568115856) (lf 118211795902611) (lf 68727329415253)) (node (node (lf 10268893321) (lf 138550143057966) (lf 10268893321) (lf 10268893321)) (lf 66524279136297) (lf 119311441666201) (lf 3211535)) (node (node (lf 15101075613) (lf 119861129461846) (lf 15101075613) (lf 15101075613)) (lf 1532079) (lf 1585320401323098192) (lf 3293509))) (node (node (node (lf 13745036271623) (lf 105562780467216) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 5570256915) (lf 128653464518686) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 7852466261) (lf 9298276040563618513076)) (node (node (lf 50031738740763) (lf 105565599039546) (lf 50031738740763) (lf 50031738740763)) (lf 7084382990303170461848) (lf 1558295504352788506) (lf 3490077)) (node (node (lf 368675) (lf 133055537627226) (lf 368675) (lf 368675)) (lf 12953559225) (lf 893029) (lf 3473751))) (node (node (node (lf 13624254603) (lf 95667712540696) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 5302214671) (lf 7584194609)) (node (node (lf 10182981059645553156114) (lf 14362632278) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12148170901) (lf 1540278906820018198) (lf 1121530463204868280)) (node (node (lf 10478164998020038606868) (lf 117660629778496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 102816351084699) (lf 68725718605853) (lf 3244331)) (node (node (lf 30239724199943) (lf 16108003440) (lf 30239724199943) (lf 30239724199943)) (lf 1630279) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 17043571204103) (lf 86871887822876) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446953) (lf 132505178546321) (lf 1666395641519816786)) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (lf 12416639155) (lf 66526426882121) (lf 1139544861982818492)) (node (node (lf 1302679) (lf 15435874371) (lf 1302679) (lf 1302679)) (lf 139101174472891) (lf 121510733389981) (lf 3473723)) (node (node (lf 3288670217) (lf 136355548954736) (lf 3288670217) (lf 3288670217)) (lf 7047094345) (lf 136905372803241) (lf 3359091))))) (node (node (node (node (node (lf 548875) (lf 3277173) (lf 548875) (lf 548875)) (lf 12416524455) (lf 14027399367) (lf 9150666052578913616040)) (node (node (lf 25840603750411) (lf 105563585773596) (lf 25840603750411) (lf 25840603750411)) (lf 97318524493969) (lf 1728595) (lf 134706483716275)) (node (node (lf 118208171532435) (lf 11677581358) (lf 118208171532435) (lf 118208171532435)) (lf 12282388647) (lf 53332287234073) (lf 3260675)) (node (node (lf 10671562897) (lf 14362001486) (lf 10671562897) (lf 10671562897)) (lf 139101174472877) (lf 123709890863261) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 120410282221707) (lf 1941613)) (node (node (lf 14026940557) (lf 100066161770526) (lf 14026940557) (lf 14026940557)) (lf 32439284424723) (lf 120410953375891) (lf 139104933028083)) (node (node (lf 17044376608779) (lf 117659958689846) (lf 17044376608779) (lf 17044376608779)) (lf 66524816023577) (lf 136904298930377) (lf 3178773)) (node (node (lf 864778000343957648) (lf 128657222615126) (lf 864778000343957648) (lf 864778000343957648)) (lf 864793395251757214) (lf 15101305041) (lf 3359055))) (node (node (node (lf 900812294115631238) (lf 9664503824) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 13758980237) (lf 925743)) (node (node (lf 14161191059) (lf 11677319203) (lf 14161191059) (lf 14161191059)) (lf 8929061901273685835922) (lf 14832804051) (lf 1693419988130267224)) (node (node (lf 102814874558603) (lf 123157785346106) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 120960977617050) (lf 3490079)) (node (node (lf 1417379) (lf 126458870415456) (lf 1417379) (lf 1417379)) (lf 630857) (lf 2007269) (lf 3391835))) (node (node (node (lf 13624500363) (lf 10201186328) (lf 13624500363) (lf 13624500363)) (lf 11745452175) (lf 53331750412361) (lf 132507057856689)) (node (node (lf 17044108140551) (lf 15435874339) (lf 17044108140551) (lf 17044108140551)) (lf 16443220149) (lf 972895731106496662) (lf 1711436585662906428)) (node (node (lf 103914386186389) (lf 126456722931776) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 68725987057693) (lf 3162419)) (node (node (lf 127004935774343) (lf 16913309820) (lf 127004935774343) (lf 127004935774343)) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 14564335817) (lf 59930564976683)) (node (node (lf 43433863667727) (lf 119857237147676) (lf 43433863667727) (lf 43433863667727)) (lf 106114751766673) (lf 63227757748243) (lf 134156727894194)) (node (node (lf 6715326495144419672198) (lf 11677769774) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828762948696850582) (lf 123709622509781) (lf 3350935)) (node (node (lf 15100797073) (lf 1876046) (lf 15100797073) (lf 15100797073)) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3506497))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 128656552321162) (lf 132507057873069)) (node (node (lf 1543675923) (lf 10603839518) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 1089988771796639890) (lf 139104664576181)) (node (node (lf 50029725442067) (lf 15369420854) (lf 50029725442067) (lf 50029725442067)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3375385)) (node (node (lf 352291) (lf 138552827412566) (lf 352291) (lf 352291)) (lf 1441187618913452080) (lf 106993846205060452603936802) (lf 3162451))) (node (node (node (lf 2885787659) (lf 131951059927056) (lf 2885787659) (lf 2885787659)) (lf 3288719403) (lf 14832738445) (lf 843855)) (node (node (lf 12013756563) (lf 12482723875) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 16443482325) (lf 13872496542763149099064)) (node (node (lf 120407194820747) (lf 128655343566906) (lf 120407194820747) (lf 120407194820747)) (lf 12685107371) (lf 1810525) (lf 3227941)) (node (node (lf 1876137) (lf 136354475212896) (lf 1876137) (lf 1876137)) (lf 1679561) (lf 6912794663) (lf 3244381))) (node (node (node (lf 9887797121271134789642) (lf 15369175064) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622121) (lf 62127843434513) (lf 132506990739632)) (node (node (lf 30238650327059) (lf 16107044899) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796951) (lf 118211594469526) (lf 139104664395965)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 123709890978005) (lf 3408183)) (node (node (lf 6715398561535624495238) (lf 136354877866086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044231) (lf 108807456308923179341512744) (lf 3178861)))) (node (node (node (node (lf 89070240874630) (lf 3506553) (lf 89070240874630) (lf 89070240874630)) (lf 90068884478223274941366282) (lf 15638012041) (lf 130307900334251)) (node (node (lf 9346855575561) (lf 128653330300956) (lf 9346855575561) (lf 9346855575561)) (lf 132504104607913) (lf 102158438020455122562727954) (lf 68727597867123)) (node (node (lf 10330573028832560988180) (lf 131953073193006) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35737953558569) (lf 136904298930391) (lf 3383707)) (node (node (lf 15100780697) (lf 16241279054) (lf 15100780697) (lf 15100780697)) (lf 1581231) (lf 9298154428528259072156) (lf 3195205))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 6241787981) (lf 139104396091597)) (node (node (lf 3422740499) (lf 10604027934) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 6241820755) (lf 136905641074869)) (node (node (lf 50029859659795) (lf 133053121708086) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184553) (lf 1558296054712647754) (lf 3244315)) (node (node (lf 1400995) (lf 126458467762266) (lf 1400995) (lf 1400995)) (lf 1581245) (lf 1089999767986790562) (lf 3359063))) (node (node (node (lf 2885902347) (lf 85772107743256) (lf 2885902347) (lf 2885902347)) (lf 3154468879) (lf 5436465223) (lf 1974385)) (node (node (lf 29139004497941) (lf 639011) (lf 29139004497941) (lf 29139004497941)) (lf 7852236853) (lf 1540279456911474758) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 138550948364346) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916399583387) (lf 53332555816989) (lf 3162407)) (node (node (lf 1026919682631073954) (lf 15704342629) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1876173) (lf 127008828350631) (lf 3440993))) (node (node (node (lf 1171471) (lf 133051108442136) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 16643981347) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 53332287348809) (lf 139104597278908)) (node (node (lf 157232243326990) (lf 14630469699) (lf 157232243326990) (lf 157232243326990)) (lf 68723839311917) (lf 139103053766869) (lf 3359035)) (node (node (lf 3825541159) (lf 136355146301546) (lf 3825541159) (lf 3825541159)) (lf 5436416071) (lf 136904835915977) (lf 3285391)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 58829979639883) (lf 129758144512170)) (node (node (lf 10035389090457605750796) (lf 138548935098396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1466419) (lf 133605361361107) (lf 68727597867093)) (node (node (lf 12416393367) (lf 102266795671606) (lf 12416393367) (lf 12416393367)) (lf 66524279136281) (lf 136903762043033) (lf 3244303)) (node (node (lf 12953264273) (lf 123159664394326) (lf 12953264273) (lf 12953264273)) (lf 1532063) (lf 193520556802136) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 9664225296) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 6241755149) (lf 9298240007367613317292)) (node (node (lf 5570453523) (lf 131951999451166) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 5973385237) (lf 9150688575524852891828)) (node (node (lf 85232590957988797898440714) (lf 12482797626) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9150449853405433594024) (lf 121510733439179) (lf 3359007)) (node (node (lf 368681) (lf 136354072559706) (lf 368681) (lf 368681)) (lf 581699) (lf 958565) (lf 3490135))) (node (node (node (lf 10403045515) (lf 100065759117336) (lf 10403045515) (lf 10403045515)) (lf 11879702699) (lf 5302181903) (lf 7584161873)) (node (node (lf 99516339658901) (lf 14630469667) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 119311441748167) (lf 2072701)) (node (node (lf 10478164998020038606860) (lf 119859653066816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 846779546229620890) (lf 68725987057749) (lf 3309867)) (node (node (lf 56628540137479) (lf 16242221170) (lf 56628540137479) (lf 56628540137479)) (lf 47834058006599) (lf 127558852591782) (lf 3162467))) (node (node (node (lf 43431850270727) (lf 10940022812) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446929) (lf 132506252353681) (lf 1666395641519816754)) (node (node (lf 118207768879251) (lf 100067235512366) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 66526426882073) (lf 3162371)) (node (node (lf 10671595673) (lf 15704342595) (lf 10671595673) (lf 10671595673)) (lf 139100906021045) (lf 139103053766813) (lf 3506491)) (node (node (lf 7046832169) (lf 138554572243056) (lf 7046832169) (lf 7046832169)) (lf 5436416009) (lf 132506789159081) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3309941) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 14564270279) (lf 1925227)) (node (node (lf 43432789794827) (lf 10469531676) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 63227757764691) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 117659421818926) (lf 118209782145171) (lf 118209782145171)) (lf 12282388631) (lf 66526963769369) (lf 3285391)) (node (node (lf 12953313433) (lf 14630469710) (lf 12953313433) (lf 12953313433)) (lf 139101174472861) (lf 139103322218653) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 129206375243915) (lf 110016382146554406048989228)) (node (node (lf 14027202705) (lf 102265185058846) (lf 14027202705) (lf 14027202705)) (lf 63225878470707) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 32437673631771) (lf 119858981978166) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 123709622395033) (lf 3227925)) (node (node (lf 1008911880251736216) (lf 131955757547606) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 1581121) (lf 15101272273) (lf 3457359))) (node (node (node (lf 1138699) (lf 15369109520) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 14832771277) (lf 876647)) (node (node (lf 10403111059) (lf 11678277678) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 16443416787) (lf 1693419988130267192)) (node (node (lf 120407060603019) (lf 12483076154) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 120960977551514) (lf 3522847)) (node (node (lf 1482915) (lf 128657893703776) (lf 1482915) (lf 1482915)) (lf 696393) (lf 1892455) (lf 3440987))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 792729753094504590) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 15436374118) (lf 30238650343447) (lf 30238650343447)) (lf 16443154581) (lf 118761685926038) (lf 1711436585126035516)) (node (node (lf 12684861589) (lf 128655746220096) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 68725718491165) (lf 3277107)) (node (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 66527500755017) (lf 3228009)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 15638077641) (lf 7181459499)) (node (node (lf 81605370723237347941498886) (lf 123155772080156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132504104607917) (lf 63228026183699) (lf 134156727763122)) (node (node (lf 7896026205551422750854) (lf 15369355310) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 136903762043093) (lf 3449251)) (node (node (lf 15101075615) (lf 15435874382) (lf 15101075615) (lf 15101075615)) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3522881))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 3288702989) (lf 1679437) (lf 139104127639757)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 92487031301390908245950482) (lf 1089990970819895442) (lf 134706483601589)) (node (node (lf 32437539397643) (lf 126456051843126) (lf 32437539397643) (lf 32437539397643)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3424537)) (node (node (lf 417827) (lf 123159932829786) (lf 417827) (lf 417827)) (lf 175926223011896) (lf 133606435250403) (lf 3277139))) (node (node (node (lf 1812062219) (lf 133050571571216) (lf 1812062219) (lf 1812062219)) (lf 3288719399) (lf 15906480269) (lf 843823)) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 16443416725) (lf 136905641238745)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 53332555817045) (lf 3260709)) (node (node (lf 1482925) (lf 138553498501216) (lf 1482925) (lf 1482925)) (lf 1745097) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 774704907479523466) (lf 126454038577176) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416622097) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 47830836371475) (lf 16107462768) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 1777753) (lf 139104127525053)) (node (node (lf 17044242358287) (lf 138551351017536) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860061) (lf 123709890977997) (lf 3424567)) (node (node (lf 8486322021408760414342) (lf 138553901154406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 117661167575174) (lf 136905372803303) (lf 3244397)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 8560262142083443769480) (lf 130307900137643)) (node (node (lf 44533509398543) (lf 131951865233436) (lf 44533509398543) (lf 44533509398543)) (lf 132503030800529) (lf 120410953392339) (lf 66528306159701)) (node (node (lf 84628054252196339615170568) (lf 133052584837166) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558553) (lf 123709622509721) (lf 3211529)) (node (node (lf 12953297041) (lf 16643981390) (lf 12953297041) (lf 12953297041)) (lf 1581215) (lf 9298167940976408625308) (lf 3227973))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 7315529805) (lf 139104396091565)) (node (node (lf 5570224147) (lf 15369224222) (lf 5570224147) (lf 5570224147)) (lf 133602810945683) (lf 7852433491) (lf 139104664330421)) (node (node (lf 32437673615371) (lf 136351656640566) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184537) (lf 1558296054712647706) (lf 3375389)) (node (node (lf 1466531) (lf 128657491050586) (lf 1466531) (lf 1466531)) (lf 1581241) (lf 827491) (lf 3408215))) (node (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (lf 3154436111) (lf 5436465167) (lf 7584194665)) (node (node (lf 46731190542357) (lf 1335374) (lf 46731190542357) (lf 46731190542357)) (lf 12416622771) (lf 1540279456911474710) (lf 136905573990584)) (node (node (lf 8043618172539877081226) (lf 12885450816) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12550824107) (lf 68725718605909) (lf 3309863)) (node (node (lf 1368103) (lf 15705350250) (lf 1368103) (lf 1368103)) (lf 1876181) (lf 127558852821190) (lf 3490145))) (node (node (node (lf 17043571204107) (lf 136349643374616) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446957) (lf 132505178579089) (lf 1990771)) (node (node (lf 47832446984199) (lf 16644333688) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 66526963769431) (lf 139104060407996)) (node (node (lf 1288046537603203086) (lf 15033172035) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723839311901) (lf 121510733455517) (lf 3391803)) (node (node (lf 7046766631) (lf 138554169589866) (lf 7046766631) (lf 7046766631)) (lf 4899528713) (lf 136904835915945) (lf 3309935)))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 50033081278475) (lf 129758144315562)) (node (node (lf 10035389090457605750792) (lf 10603487262) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 32439284441139) (lf 120410819158163) (lf 112434528969722038816768052)) (node (node (lf 14564139161) (lf 105565330604086) (lf 14564139161) (lf 14564139161)) (lf 35737953542169) (lf 136904298930389) (lf 3375377)) (node (node (lf 15100747921) (lf 14362124374) (lf 15100747921) (lf 15100747921)) (lf 1499311) (lf 193520556802128) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 9664315408) (lf 40133852274697) (lf 40133852274697)) (lf 11879686285) (lf 14027432139) (lf 925803)) (node (node (lf 10134659219) (lf 133051511095326) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 6241820693) (lf 9298262528114529304756)) (node (node (lf 120407194837147) (lf 12482887738) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 121510733373595) (lf 3408159)) (node (node (lf 434221) (lf 138553095848026) (lf 434221) (lf 434221)) (lf 614467) (lf 1876195) (lf 3539287))) (node (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (lf 11879702695) (lf 12322785372643846045710) (lf 7584161841)) (node (node (lf 117108525703317) (lf 14631067738) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 119311441649815) (lf 68727329235005)) (node (node (lf 10537361549) (lf 123158187999296) (lf 10537361549) (lf 10537361549)) (lf 1548349) (lf 53332555767837) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 16643981413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630151028807) (lf 127008761233574) (lf 3309923))) (node (node (node (lf 25840603766799) (lf 95667980976156) (lf 25840603766799) (lf 25840603766799)) (lf 91882494649641645491191848) (lf 1080987069898653896) (lf 1666395641519685682)) (node (node (lf 118208171548823) (lf 102266258800686) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957911) (lf 66526963769429) (lf 3187075)) (node (node (lf 10671595665) (lf 16107044931) (lf 10671595665) (lf 10671595665)) (lf 139100906021037) (lf 139103322218709) (lf 3522875)) (node (node (lf 7046897705) (lf 136355683172466) (lf 7046897705) (lf 7046897705)) (lf 7047159881) (lf 136904835670185) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 15638012103) (lf 7315742795)) (node (node (lf 25840603750407) (lf 10469621788) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607919) (lf 63228026200147) (lf 133605898215603)) (node (node (lf 118208171532423) (lf 119858445107246) (lf 118208171532423) (lf 118208171532423)) (lf 100617327796375) (lf 66526426767385) (lf 3293443)) (node (node (lf 15100797081) (lf 15033172046) (lf 15100797081) (lf 15100797081)) (lf 139100905971869) (lf 139103053717661) (lf 3440961))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 3020251149) (lf 129207314768011) (lf 139104396091627)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 133605361344659) (lf 136905641320629)) (node (node (lf 50029859676187) (lf 123157516910646) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 136904298930329) (lf 3277077)) (node (node (lf 1008911880251736208) (lf 133055269191766) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 35738222010417) (lf 123709823844560) (lf 3211601))) (node (node (node (lf 1006739467) (lf 126453501706256) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 15906513101) (lf 876623)) (node (node (lf 12013723795) (lf 12214255651) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 14832836821) (lf 1693419988130136120)) (node (node (lf 120409073885339) (lf 15369453626) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3178789)) (node (node (lf 1417385) (lf 131956428636256) (lf 1417385) (lf 1417385)) (lf 696397) (lf 7047274535) (lf 3490139))) (node (node (node (lf 15944059559947) (lf 119856968712216) (lf 15944059559947) (lf 15944059559947)) (lf 1450033) (lf 62128917192783) (lf 132506789224625)) (node (node (lf 47830836387863) (lf 15704342563) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 139104664527069)) (node (node (lf 14832607389) (lf 131954281152576) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 3309875)) (node (node (lf 127005338427527) (lf 131956831289446) (lf 127005338427527) (lf 127005338427527)) (lf 118210990497927) (lf 66527500754985) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 14027399305) (lf 7181262891)) (node (node (lf 711647915559436422) (lf 15369207836) (lf 711647915559436422) (lf 711647915559436422)) (lf 132503030833297) (lf 102157552558725185994768402) (lf 133605831098546)) (node (node (lf 1253401) (lf 126455514972206) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 119311441764505) (lf 3514795)) (node (node (lf 10537345169) (lf 15704342606) (lf 10537345169) (lf 10537345169)) (lf 1581243) (lf 9298167940976811344028) (lf 3547567))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 5436448843) (lf 139104127639725)) (node (node (lf 3422724115) (lf 119857371365406) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 1744981) (lf 139104933028053)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 9150593986187708924056) (lf 3490073)) (node (node (lf 811043) (lf 14630559834) (lf 811043) (lf 811043)) (lf 175926223011888) (lf 1053968771944571042) (lf 3293523))) (node (node (node (lf 2885804043) (lf 136349106503696) (lf 2885804043) (lf 2885804043)) (lf 3288719375) (lf 8707854109071898132620) (lf 647215)) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 9003002018649834406036) (lf 136905641238713)) (node (node (lf 120409073868947) (lf 133053390143546) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 53332555817037) (lf 3309861)) (node (node (lf 1876141) (lf 15435874405) (lf 1876141) (lf 1876141)) (lf 1876169) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 918828891648401546) (lf 128653061865496) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 62128917192721) (lf 132506990543024)) (node (node (lf 30238650327047) (lf 16241279011) (lf 30238650327047) (lf 30238650327047)) (lf 11437233557518980268054) (lf 53332287348821) (lf 139104597410012)) (node (node (lf 157232243359766) (lf 639043) (lf 157232243359766) (lf 157232243359766)) (lf 68723839311925) (lf 139103322218715) (lf 3506487)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 126457260597382) (lf 132506789404873) (lf 3309933)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (lf 129205167038635) (lf 1663051) (lf 129207851638955)) (node (node (lf 44533509398537) (lf 133051376877596) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607889) (lf 133605092925651) (lf 66528306159669)) (node (node (lf 10330573028832560988168) (lf 136351119769646) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 66524816023607) (lf 136903762043081) (lf 3178765)) (node (node (lf 15100780689) (lf 16912449614) (lf 15100780689) (lf 15100780689)) (lf 1532087) (lf 1843297) (lf 3260741))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 5436448781) (lf 132507057627309)) (node (node (lf 3422773267) (lf 126454441230366) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 6241853525) (lf 9298276040563618513108)) (node (node (lf 50029859659787) (lf 138550679928886) (lf 50029859659787) (lf 50029859659787)) (lf 136901614182553) (lf 1558296054712582170) (lf 3391773)) (node (node (lf 1859747) (lf 131956025983066) (lf 1859747) (lf 1859747)) (lf 1581233) (lf 860261) (lf 3424599))) (node (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (lf 11142049619144025096206) (lf 5302214727) (lf 7584194641)) (node (node (lf 10182981059645284720658) (lf 14362001443) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685058227) (lf 1540279456911376406) (lf 136904768684216)) (node (node (lf 1286173) (lf 12885540928) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 68725718605901) (lf 3424553)) (node (node (lf 30239724216359) (lf 16107044965) (lf 30239724216359) (lf 30239724216359)) (lf 125358554317000) (lf 127558852821158) (lf 3514795))) (node (node (node (lf 43431850270731) (lf 138548666662936) (lf 43431850270731) (lf 43431850270731)) (lf 35737416572945) (lf 132506252353737) (lf 64329148424243)) (node (node (lf 84023517546404981246148614) (lf 16912449571) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146124410372118) (lf 53332287348761) (lf 1139544861982818492)) (node (node (lf 1302683) (lf 827459) (lf 1302683) (lf 1302683)) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3440955)) (node (node (lf 3825606697) (lf 133057014022256) (lf 3825606697) (lf 3825606697)) (lf 5973352521) (lf 136905372803273) (lf 3482023)))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 99740291179273090748661770) (lf 1062978719843958954)) (node (node (lf 114908697059465) (lf 10940039198) (lf 114908697059465) (lf 114908697059465)) (lf 63225610018867) (lf 133604958691475) (lf 112434676543674628493180980)) (node (node (lf 7969822186296669536392) (lf 12214362166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 123709622493337) (lf 3457297)) (node (node (lf 15101075609) (lf 15369683030) (lf 15101075609) (lf 15101075609)) (lf 1499295) (lf 193520556769360) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 117657408552976) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 14832738507) (lf 925799)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (lf 8929061901273753084066) (lf 7852433429) (lf 9298276040562678857908)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 32439015923739) (lf 120960977617098) (lf 3440927)) (node (node (lf 10773348927599370633250) (lf 15033213024) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 680003) (lf 1908965) (lf 3293529))) (node (node (node (lf 11476885643) (lf 105563317338136) (lf 11476885643) (lf 11476885643)) (lf 11879702671) (lf 1712209) (lf 7583965233)) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 118211661586583) (lf 1711436585663037532)) (node (node (lf 12684861595) (lf 12885729344) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 68725987057741) (lf 3211569)) (node (node (lf 127005338443943) (lf 16644874360) (lf 127005338443943) (lf 127005338443943)) (lf 43435608825863) (lf 1908841) (lf 3342691))) (node (node (node (lf 43432789811215) (lf 100066027552796) (lf 43432789811215) (lf 43432789811215)) (lf 91882494582086001678942224) (lf 1008921229187940496) (lf 1666395090623021106)) (node (node (lf 118207768879239) (lf 105564793733166) (lf 118207768879239) (lf 118207768879239)) (lf 12416639143) (lf 53332287332377) (lf 3195139)) (node (node (lf 12953313437) (lf 16643981379) (lf 12953313437) (lf 12953313437)) (lf 139100906021021) (lf 123709890928797) (lf 3277117)) (node (node (lf 89464347826477860678582280) (lf 138554706460786) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7047028745) (lf 8855486620552901755048) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280e42082711211 0x9c6138827b11fd 0x9c4419826f1071 0x27e4320899484e3) (w 0x18fc320898c940b 0x282620583d6940f 0x282e4f38643121d 0x282c31f864d1225)) (q (w 0x1cee413873a9417 0x283e0b78a0d8f06 0xeba508c8270f05 0x14144384a13941a) (w 0x5ba50ac9f9138e 0x1c443c64a178272 0x1e2a50cc3b10f1b 0x286e3a183b10e1e))) (q (q (w 0x1e1c50ec811101d 0xec4510c6c5143f 0x2896205852e9447 0xf5a513c5ad0ba9) (w 0x209c3ae4a298a32 0x28ae40887d28ebb 0x28be2cf8a2d901e 0x1cec3e74a318d8e)) (q (w 0x28d6413880a9467 0x1dca51bca330b3d 0x1f343a74a39904e 0xf2451dc1bf0f32) (w 0x28fe50f83b0947b 0x2682520ca3702dd 0x28d43b44a438c7e 0x29162d68a42946b)))) (q (q (q (w 0x14fa523c2050c05 0x10f45044a498942 0x27e431f89ea9497 0x1d163888744949b) (w 0x154c44a4a4f82e2 0x3cc50b4a51936e 0x29561b1889494a7 0x295e450821b1149)) (q (w 0x29664a4863f1299 0x13a252dc46f0b3d 0x19144f34a5d81fe 0x4e40b84a5f8c7a) (w 0x6d415d801294c3 0x1d8e40b876294c7 0x29960df82ad0e8e 0xeaa533c31705e1))) (q (q (w 0xb7c35f43ab86ca 0x100c20584e894d3 0x29b6072817294d7 0x1bc2537c2d50579) (w 0x1e0a538c2370472 0xeb41a08a739472 0x1cfc0b94a7586ca 0x25742b7896c94ef)) (q (w 0x189c3344a7992b6 0x29f6313861c94f7 0x1e52392c8090e49 0x159c1e487cb1012) (w 0x2a060f285d694ff 0x1a32541c51b0dad 0x189c30c4a858d46 0xebc5068172950f))))) (q (q (q (q (w 0x207440f87d09513 0x1b42546c59d1517 0xe4c4504a8f8bee 0x64c4584a91872a) (w 0x2a56389881a9527 0x1e2c54bc7d70fa9 0x1e9254dc59d1533 0x1c343b647a58fee)) (q (w 0x2a76519859c8e1b 0x2a7e40e881f0f09 0x5140094aa1875e 0x209c3e04aa38282) (w 0x1dea553c7cf154b 0x207c3ba4aa98e1e 0x1f1a555c73d0eeb 0x2a8c4a04aa99552))) (q (q (w 0x23740094aa3919a 0x51c09f814311bb 0x2a9440d41439546 0x2ab654d83ae9547) (w 0x4a47cc8f90025 0x238400948d191a2 0x2336466801291c3 0xf5a557c19f114d)) (q (w 0x28a2558c5810afa 0x12842704a298a1e 0x2ad654c83ae9567 0x17042e1838b0de1) (w 0x1da255bc1cf03a2 0x28d417a4ab9904e 0x2af650f86c69577 0xbd455fcab90f05)))) (q (q (q (w 0x2b0e14d83429583 0xbd4562c70f0edd 0x170c3774ac78e86 0x20443db4ac98b82) (w 0x135c566c73f1597 0x1ece41387b2959f 0x1c3439f4ad19016 0x436062810c95a7)) (q (w 0x26a2464c8c90025 0x2b564ac8923062e 0x24d256bc57707ad 0x2b66493892309ea) (w 0x207256dc7b30f9d 0x1c3c3a14add903e 0x2b7e28d86d48e87 0x249c4ae83171395))) (q (q (w 0x1c3c3ea859c95c3 0xabc38287648e1f 0x23640e947058e9a 0x1e441e447d5933e) (w 0x17042e186f091b3 0x22ec32088aa95c7 0x190c32685ea95cb 0x2ba6320895695cf)) (q (w 0x1c2c3a84aeb92ce 0xb3c51d470b837e 0x3242a142cf8792 0x28ee35186d48ea3) (w 0x1872576c4a309c9 0x32c0094aef8436 0x2bce0c6885495e3 0x186a57ac6a30d15)))))) (q (q (q (q (q (w 0x209c3d14af78b5a 0x2be640f87c28f47 0x122429a4afb8f6a 0x2bfe35186d095fb) (w 0x2c064d285ed1341 0x176a581c6330cdd 0x29da582c1df0be2 0x244a3b6c76d1022)) (q (w 0x5ca53bc90f0bda 0x22844828b07959e 0x22dc32588aa9613 0x22ac32388b89617) (w 0xd941b1889a961b 0x21f41ba8918961f 0x224c1ba89f49623 0x2c5632789569627))) (q (q (w 0x286c0b94b1791fe 0x2c2c2f68ae49633 0x2c7646280129637 0x2c7e4c1864b1341) (w 0x1a2246ac8d50025 0x1392590c5bd0b86 0x19c224cc50f0932 0x1802591c201040a)) (q (w 0x2c96337866b081a 0x252445b81251121 0x16fc2e186d2964f 0x102c20886709653) (w 0x27bc32489129657 0x190c31e8910965b 0x18742d94b2d965a 0x13d448b4b2f80c2)))) (q (q (q (w 0x19244e24b31920a 0x15644d64b339212 0x187259ac88d139a 0xd1259bc2370482) (w 0xec259cc36d0422 0x20443fe4b3b84da 0x1fe259ec7770ffb 0x2d063c18b3f904e)) (q (w 0x188c3354b438cf6 0x71c0e6833a968b 0x2d261038298968f 0x1b8a5a5ca9f0759) (w 0x12541eb4b4d953e 0x1fec40f876a969f 0x2a5654a87f896a3 0xeb25a9c5c10c71))) (q (q (w 0x29cc1a14b558f06 0x2d6640b86fa96af 0x2d6e0df80050e8e 0x1b1a5aec5df0d89) (w 0x141436346958d2a 0x2d8634988be96bf 0x19ba3fdc81f0ff5 0x1fe433d4b6384ce)) (q (w 0xc5c4b247f98e26 0x2d844604b6593e6 0x1bf437d800496c3 0x1c4c3b482f28df7) (w 0x1da6349867c8dfb 0x21d25b3c35d0759 0xd125b4c315062e 0x2db61d68b6b94e6))))) (q (q (q (q (w 0x2dbe4a88211122d 0x2dc647d831711fd 0x1df25b9c3151235 0x188c37247118e22) (w 0x2d7e18d8b5e8efb 0x16c60db85bd0b61 0xd0c5baca391035 0x17c030862096ef)) (q (w 0x2dde5bb86e296f3 0x19ac337840d08fd 0x2df618b83b096f7 0x19ea5bfc6270c35) (w 0x1bca5c0c6f10d22 0x1bba5c1c69106ba 0xc5c4534b858c4e 0x2e26152867e970f))) (q (q (w 0x14fc56bc57315ad 0x2e3626486ba9717 0x2e3e1d68abf05e5 0x2e4651480fb09c5) (w 0x1bca5c9c2db0de5 0xb8c3774b958d22 0xa941a14b978dea 0x2e6e2f786689733)) (q (w 0x1bd25cec6230cd1 0x205c3d54b9f8996 0x265a5d0c7910f57 0x177c3644ba38d26) (w 0x244c136884a974b 0xc6c4b5427184e2 0x2ea62508548974f 0xf5a5d5c56d0a89)))) (q (q (q (w 0x15b429f4bad8ada 0x2ec61b68882975f 0x13aa55dcabb0d89 0xf5a5d9c033006e) (w 0x10fc2a14bb5898e 0x19bc1048600976f 0x13241eb4bb98cd2 0x142c28883d69777)) (q (w 0x2efe11d838a977b 0x13a421e840307ad 0x131c2a14bc18b4e 0x148c1eb4bc387ae) (w 0x2f1e20283d6978b 0x1af25e4c4c307ad 0x2f2e36886d705be 0x1b1a5e6c56b1759))) (q (q (w 0xb5419c4bcf89f6 0x1b5410585fe97a3 0x215c0094bd38da2 0x1c4c40d86e490af) (w 0x145ac87908e27 0xb8c35f47918792 0x70400946eb8dd6 0x2d6623b83d68383)) (q (w 0x2f5636885c31795 0x14fa5ebc4c90ddd 0xc5442c4bd98982 0x16f42d74bdb91f6) (w 0x2f7620283ec8b5f 0x16425efcab50b35 0x13922c7c58f07a2 0x28a452e45918942))))))) (q (q (q (q (q (q (w 0x2f8e265868897c3 0x1bca5f2c49b0a86 0x145c3684be78ade 0x82c36a45fd8bfa) (w 0x10142724be98da2 0x1c140df4beb89d6 0x2fb61a586f08e0b 0x166a5f7cacd09a9)) (q (w 0x2fce0b78bf19466 0x5ba5dbcbb70a91 0xadc3474bf581ce 0x2fe640f873c97ef) (w 0xd941a18aab02e1 0xec192811697f7 0x106420e87908077 0x103420185da883b))) (q (q (w 0x2ffe2d6868897fb 0x1392600caab0689 0x1842154c038a26 0xbca602c5430a7e) (w 0xdd41d6476d8eda 0x302655e83ac980f 0xf342d381970901 0x112431c4c0b87a2)) (q (w 0x14cc38987c08c73 0x137c26e84ce8e27 0x3036149866a89bb 0x167a607c5ed0ce1) (w 0x304e26b8c1195b6 0x285c3e1cbf90f85 0xf5a5fcc1390a6e 0x19c260ac5250a3e)))) (q (q (q (w 0x1b2460bc2670bbe 0x306e19183b11833 0x2d625e2c51d1789 0x49c29b4b5988e6) (w 0x8fc31c4c1d8836 0x5c231cc6710cd2 0x1fc2348a37946e 0x3086092816e983f)) (q (w 0x308e1eb84950851 0x166a612c5510a6d 0x309e29a8aa7954e 0x1f1c33c87d70ffd) (w 0x1c243c087a09853 0x186220fc005083e 0x18ac30147a18c5a 0x30ae35686a503a6))) (q (q (w 0x1eea616c6411225 0x192c4874ac5958a 0x2b4e56982f2985f 0x192c4814c3182de) (w 0x28ac2cd4c33921e 0x2b340b947b78f6e 0x2b3c0b74a2b89aa 0x175a61ac0f3159f)) (q (w 0x30e60f08c378be2 0x21f261dc4630b3d 0x1b842ac835d02d2 0x1f442cd4c3d8dbe) (w 0x310640e881f187f 0xf22621c37f10f9 0x78c61b479b8f36 0x175a61bc1d30c76))))) (q (q (q (q (w 0x71c61585d5006e 0x1a2435686a9186e 0x2162622c3d10b5a 0x2a7c3724c478202) (w 0x312e1b283ad1893 0x1f3c626c45f0b39 0x314633086d0989f 0xe6c47f836511f9)) (q (w 0x1eea629c8a11522 0x87c53147bb8fae 0xaf4006822098ab 0x31661f784e098af) (w 0x316e3ec878d180d 0x13923b8c78f0ee1 0x23fa62ec4e1006a 0x316c2cd4c5f86ca))) (q (q (w 0x31861b6834298b7 0xaf2631cab10de5 0x315431d81d31872 0x23ea632c5ad0472) (w 0xc1c0f54c6785ee 0x31a62d68c2b0bae 0x175c18281d518cd 0x31a40e3863b0be2)) (q (w 0x30f440e881f0ed6 0x3194310805900c2 0x139406f80c70026 0x243462283d10c46) (w 0x13243568691118a 0x1a3c14d84cb099a 0x16b434486a91232 0xfb42ea481d9866)))) (q (q (q (w 0x16b40e38c2b18cb 0x319e3b882f69857 0x18ec0e985f118c9 0xf44483881d1856) (w 0x1ab4462890d188a 0x30cc2d686890d52 0x14fc0308af0903b 0x1a3c265881d17ca)) (q (w 0x30cc2d68c450d12 0x316240ec90d118a 0x119c2ce4af198ba 0x167451981709857) (w 0x316628985a6988b 0x20741eb86291415 0x315462b4c65921a 0x17542eb803703c2))) (q (q (w 0xb6c0e986bf0bea 0x16b4344868f0c42 0x1104316863118ca 0x2434462881d07ae) (w 0x2a3654686e4903b 0x169a62bc0f302dd 0x1c4a632c449088e 0x1f344024713882e)) (q (w 0x1a7e1e4869f0f32 0x1f4c634cacb09a9 0x175c10186d698d7 0x8843104c6d8bea) (w 0xbe617c868a98df 0x31c62fa81e10bad 0x31ce35382b10d15 0x31d648986411205)))))) (q (q (q (q (q (w 0x166a3cac7950791 0x2a9c2994c778f9e 0x175c01b83ec98f3 0x180c63ec5d518f7) (w 0x177c63e4c7f838e 0x175452385dc9903 0x320e27685a6948f 0x31ba642c5ed0da1)) (q (w 0x7ac2ee4c6f8852 0xacc637800707da 0x31f42f881d30562 0x125c262868b0b5a) (w 0x18ac31483d70936 0x207448688c518ea 0x216240ecc330b5a 0x23ec5b8831b033e))) (q (q (w 0x321e09c8c5298df 0x1bba644c341068e 0x301c47f4c8b8d46 0x323e58888fe991b) (w 0x2eba648c39b11f9 0x1a443714baf8842 0x325609c85369927 0x14fa3ccc7990791)) (q (w 0xb6c35f4c978842 0xeb264cc6890d1e 0x28b43614c9b8646 0x152c3488599193b) (w 0x2bc264fc6f50de2 0x3ec42c4ca18a26 0x328e276850509ca 0x4e40938c4311f9)))) (q (q (q (w 0x2e865d083c89887 0x23ea652c50d15e1 0x23fa653c8fd072e 0x322447e4ca9875e) (w 0x322614d820f06aa 0x1f1a655c5210da9 0x5442a44cad8fae 0x23f41cd88a0995f)) (q (w 0x1f0650887c09963 0x3cc1794a11875a 0x49c0978cb09967 0x32d606e84ce9963) (w 0x2bc265bc5730ddd 0x18c2144cb98a16 0x311a65dc61b0c32 0x311e47f8b710646))) (q (q (w 0x1bba65eca1f0759 0x246265fc6a90afa 0x33062a585510dde 0x99c661c5df0cd5) (w 0x331e55886ee998b 0x4c1108c5d18fd 0x10a42a180cb06b2 0x132426586a500c6)) (q (w 0x31fe347868907a2 0x33261a782370441 0xe4403f8bfb11fd 0xaf447e88331142) (w 0x32c1ac847b02ee 0x10a42a185a70242 0xa6c03188c51206 0x1aa42658c7f1232))))) (q (q (q (q (w 0x243446283d10992 0x31fe344868f05b6 0x31642d386cd18f9 0x10f437a8c991997) (w 0x243463f83d7087e 0x18640318cc90d12 0x30cc57b85ad0d1e 0x23f263fc8c5103a)) (q (w 0x2f940908359068e 0x1b0a1acc29b041e 0x245c63e8b310bbe 0x20443bb8358999b) (w 0x4c62e8ccd101e 0x1a444628be50196 0x1a2435284c90d1e 0x203e22f859e86b3))) (q (q (w 0xf4403183590851 0x321c61243599212 0x1f5c40d87c70dc6 0x23f43b9877b104e) (w 0x1dce2a883551912 0x16b430c835915ed 0xd6663f8c33103a 0x241c37a87731231)) (q (w 0xd641eb8421087e 0x1a444868c7f1212 0x18c66484170d12 0x2bdc2d6868f0c32) (w 0xd66462881d1866 0x5c23b9c5ed0cd1 0xca436a47c780fe 0x16be0db85ae904f)))) (q (q (q (w 0x7aa160c1b50581 0x170c35b41eb8362 0x1aee2e186ba8d6f 0x16ca35ec5c30d79) (w 0x6cc11045b3836e 0x7b60d881ec8443 0x1ae2161c1b50585 0x6d415f46b98b86)) (q (w 0xaf60da82bc857f 0x1afa462c5c314d1 0x16fc2ff46bf8b86 0x180e2df86028bff) (w 0x180231dc5c10c75 0x6d453746018b7e 0x9c61d2827094d3 0x1baa537c5c31719))) (q (q (w 0x6d466446eb8996 0x84e0d58212971b 0x17aa2f4c5b70bd1 0x16ec35045eb8b6e) (w 0x1a762dd869c8d43 0xab2157c1ad055d 0x6b415542ad835a 0x18962dc86248557)) (q (w 0x123a249c3bf0925 0xefc248448f877e 0x7760d481dc8923 0x16aa1f1c3bb07c5) (w 0x16dc57345ab835e 0x126607d849895cf 0x302a532c1ad14c9 0xef420f4c0b8afe)))))))) (q (q (q (q (q (q (q (w 0x2cbe0db8b2e883f 0x30da20ec3bd0839 0x1c1c0024c378016 0x1c2638480048e0f) (w 0x1237fc6ff0009 0x1c0c00247018e02 0x1c0e3a381be800b 0x6fa3a3c749037d)) (q (w 0x1d340df47498e96 0x6fe3a781be8e97 0xf220ffc75703fd 0x1e5c1e4474d8f26) (w 0x10063cf84008793 0x1cda328c7f50ca1 0x20443964737903e 0x7fe40881fe8e5b))) (q (q (w 0x1cba38fc7f70e3d 0x1f5c39c472f8fae 0x1c863c787208e73 0x1f6a398c78f0e61) (w 0x205c3ce474f902e 0x1d4e40b87528eaf 0x1d1a37fc8190dfd 0x20643a647479032)) (q (w 0x1e3e40487e48e9b 0x1d22380c8090e01 0x20243ca47499012 0x163f980048f27) (w 0xf223a5c7f30e95 0x1f343d743c98fe6 0x1e5e3e687be8f2b 0x1e62383c7cd0e0d)))) (q (q (q (w 0x1e0438447998f9a 0x6c60d880128e13 0x4a0e2c1c50025 0x6cc00941b7836e) (w 0x6d60da80128367 0x4a0e1c1c30025 0x23940094781913e 0x1e7e47880128f3b)) (q (w 0x4a3d7c8ed0025 0x23d400947bf90f6 0x1f5e47480128f9b 0x74a009c8310025) (w 0x3c0e9400b8016 0x4600881d2801f 0x74e2da83c10b55 0x1baa2d5c5bd0b65))) (q (q (w 0x17c59745b38b86 0x1f6e2e08c368dd7 0x13c627c84f10f31 0x10a23f2c28d0441) (w 0x1fce03183d70936 0x7343fac1e90579 0x12a41f582210bba 0x1fde06781b506aa)) (q (w 0x205403f8cb1149d 0x1b0c41988a110fa 0x177c0ce81870326 0x13b44818c7d0a5a) (w 0x28fc47f452d922e 0x31bc13383b70d8a 0x291c2ef81e90cde 0x136c0d985d50bba))))) (q (q (q (q (w 0x332c48b852d094a 0x169c3fb868b0d22 0x10fc21e83d100c6 0x2bdc3f98421120e) (w 0x16b430c890d06b2 0x12a2296cc33103a 0x1fce06781b507d6 0x19c2404c7750685)) (q (w 0x2d4c11f81c70c02 0x20460978c608c03 0x6d240bc2fd14d1 0xeb240cc00f0016) (w 0x33c345481f86c6 0x112433748318952 0x227e3198cc690f7 0x28f2472c3230761))) (q (q (w 0xeba2f2c5e50bce 0x1f0c0b845e78f1a 0x23b6383876691d3 0x23c63638ad109a9) (w 0x315a404c8090e79 0x18cc5dc48f5824e 0x293e2618be2947f 0x2cbe34584c50d1d)) (q (w 0x14b45f1c6471221 0x19c411f8b528a5b 0x14b44814c338cd2 0x30de3e185388a5b) (w 0x5cc07880ed0e11 0x31fe1b9870a98c3 0x4bc3728aa30a6d 0x3212643c36d0ab2)))) (q (q (q (w 0xd9464d4c898d4a 0x30762ac8c1c9993 0x3202665cc49075d 0x1c243ef4c818b52) (w 0x334613383ae999f 0x334e1d88a1f0d91 0x19bc33482670bbe 0x440058b1c99ab)) (q (w 0x120c3464cd7801e 0x2cb266dc29b19b3 0x49c5fa4cdd8c66 0x67c0cc885910fa) (w 0x33862f6863899bf 0x19c431182671995 0x31a2665c5ed0cd2 0x1bd2634c73f09f6))) (q (q (w 0x51c47e437986f2 0xeb443e8ce386ca 0x339e1918ce5980e 0x13aa674c6910d11) (w 0x14746444ceb87d6 0x33be246841c99db 0x14d2678c78d0759 0x2bec26a4cf39546)) (q (w 0x122427d80e70a6a 0x33d6578890495f7 0x228442c812715f6 0x2454261818d033e) (w 0x241c2bf887d0a5a 0x131c48b854b0ad6 0x14d257dc90d07ae 0x122467a4cf79962)))))) (q (q (q (q (q (w 0x1b8c40d8aa519ee 0x130c57d88ff1622 0x21f429689150d26 0x241c2be89190afe) (w 0x131c48b854b0ad6 0x23c257dc90d07ae 0x337c47f48f181d2 0x206c371837518a6)) (q (w 0x14d43e48aa50e8a 0x32ea67accb10912 0x1b7c31186690b9a 0x191c39e891115ba) (w 0x37c0bc88a102de 0x241427084e51206 0x168c4838cb119ea 0x245c3498afb18ea))) (q (q (w 0x246426184c70a96 0x15ac2bf887d0afa 0x14b448a890d07ae 0x301c3e0853495f7) (w 0xc341da88ff1962 0x32844824cb18912 0x14b448a86d51962 0x15ac48384c30a96)) (q (w 0x15fc43e857d1232 0x132c2638c75190a 0x2bee57d890d07ae 0x2434197833319ad) (w 0x33d63e185349963 0xdb40978cf30dc5 0x204433b853499e7 0x28341d64cf78dc6)))) (q (q (q (w 0x33ee1cb88fc99f3 0x33f6450839f11f5 0x39467fc2a51861 0x216447d8c6f11fa) (w 0x67c5488391071e 0xdd455086e29a03 0x1bca550c6930ab2 0x8e431d4d0386fe)) (q (w 0x31a2683c6211a0b 0x22842448cdf01ce 0x31a60cf8859031a 0x33f2478c31b11e1) (w 0x337e26a80e701d2 0x33f665d866118f9 0x28aa684c7990fcd 0x1b0a685c4fb01ce))) (q (q (w 0x2462640c6791902 0xd9467d4d0d970a 0x1a4c4788c0911f6 0x189c5f14cfb8646) (w 0x344648c8d0f8dde 0x1072689c6271975 0x115c26c80f101da 0x1cfc57c8acb0a72)) (q (w 0x1fc09381710e7a 0x64c41988a110fa 0x13e442c819d030e 0x3456461890b09f6) (w 0x2b2c29c845709a5 0x5c439e873f15f2 0x228443e807f024e 0x6740c381931066))))) (q (q (q (q (w 0x39c26a4d179a2a 0xeb45c186c69a33 0x1ef43d9878d1016 0xc8c67d891919be) (w 0x23fc68a8d1710b2 0x2e0e481848918d2 0x87c20b8a7d1231 0x2c7422e83a3180e)) (q (w 0x12641ec8101188e 0x244427084e518ba 0x1cec3d287830c8e 0x1fc09381710e82) (w 0x64c47f88a110fa 0x1fba53ec19f030e 0x8c4623c6250f32 0x1b8c36f841919bf))) (q (q (w 0x2be456e8c1d0a6e 0x156403f81710e7a 0x63443e88a1024e 0x3076480890b0332) (w 0x11742f584191a11 0x1d0450e87a50d8a 0x2c640b982770e7e 0x17140bc88a100fe)) (q (w 0x139457883d901be 0x12bc480890b09c2 0x240c329890d07ae 0x169c23d883308be) (w 0x23fc191841995f6 0x21643298693183a 0x11ec419848314fa 0x2e0c48285a708be)))) (q (q (q (w 0x245457d8903095e 0x307648683d70a5a 0x21f445081271a01 0x68a684c199031a) (w 0x133c379817902ca 0xc8c27284190d22 0x29f442c8d0911fe 0x169c22f847b1066)) (q (w 0x240c2578b83120a 0xf5c296891515f6 0x307448c8165921a 0x1fc0b944198906) (w 0x5e439d88a1183b 0x139406f81170e56 0x169c23d88331206 0x106401e85071a2b))) (q (q (w 0x120c53e88590646 0x20cc68488ff08be 0x2e0c48285a708f6 0x240c48683d7095e) (w 0x1066296891515f6 0x191c2ac8d0d1221 0x5c439e8af90a6a 0x21f4262807f024e)) (q (w 0x61c0c98a7d1142 0x11ec419845f1206 0x1f8c2f54a7d8b4e 0xdbc68bc7471a1b) (w 0xeb4362827304ee 0x346e3c1880b0762 0x38409b8ccf03a5 0x5cc0b8867901c6))))))) (q (q (q (q (q (q (w 0x191c68d873b167e 0x1a4c191807f0c96 0x301c2ac8b4c81c7 0x22840c0887d1622) (w 0x242c36d869301c6 0x38e19188c31202 0x24640b284c51a1d 0x29f442c865301c6)) (q (w 0x20cc68488ff0832 0x2e0c48285a708f6 0x240c48683d7095e 0x38e296891515f6) (w 0x5cc1cb80e511f5 0x205403f88fd0e8a 0x30243638c5306ca 0x131468883230d26))) (q (q (w 0x38c01e85071a2a 0x106453e88590646 0x11ec4198d0911fe 0x240c5c189050b4e) (w 0x2bec48683d7095e 0x3442071c52d122a 0x23fc481816599f6 0x241442c848918d2)) (q (w 0x13b4285851f0992 0x24341eb8c7501c6 0x14b448a891715f6 0x31740628b1c81c7) (w 0x150c030841989ca 0x2d3624a8a7d8a7e 0x2e0e17986770d8d 0xc2c08f81e10085)))) (q (q (q (w 0x2407c80bf0196 0x21641cb819302a6 0x3394673830d18de 0x10c08f40bf82ee) (w 0xc3400480f9038e 0x68c1d181530716 0x57c1a684cd075a 0x1bd4377835d05c6)) (q (w 0x243c05f89190c4e 0x5c439d87830c96 0xf5c0bb88a100fe 0x11ec4198903121a) (w 0x23fc0908afb0b4e 0x301409080611a02 0x14b448a853f0a86 0x1fc68540bf95f6))) (q (q (w 0x63442c88a101f3 0x13ec0b2434d833e 0x13c43ee4ccf90b2 0x1b8c64081d30aca) (w 0x1fec56e8a1d0cf2 0x1a4c268873d0e7e 0x4940798ca69903 0x242c64087c702e6)) (q (w 0x243c481807f1202 0x23fc1ba864b0c8e 0x21f42968915069a 0x240c0c388a10326) (w 0x240c688847b1066 0x13141a688ff199e 0x24341eb80bf0906 0x20cc481852d122a))))) (q (q (q (q (w 0x2fe57d85a708f6 0x31d405f8b4d1209 0x245c57d890d07ae 0x340205fc0e3120e) (w 0x2af46734c818242 0x1a4c64088ff0646 0x150c6028b851232 0x28743c18c1a957b)) (q (w 0x31d260dc73f0e76 0x147c2648859157a 0x241c05f84ed0982 0x2bec48683d701c6) (w 0x2fe2968915122e 0x38e5c880ff1639 0x33ca28fc431083d 0x2b743704b918ab2))) (q (q (w 0x39c0c988589903 0x1d14603817310fa 0x19e447f88010f1a 0x1b5c2d4830d076a) (w 0x32142f68cfd0d22 0x2414244864b121e 0x240c03f852d122a 0x241c63a847b1066)) (q (w 0xf5c28e8afb0b4e 0x30f2653c0bf121a 0x1bc3358add0c46 0x4fc133873d038e) (w 0xe8c19c81a3001a 0x42c47f8b1902e6 0xed406f83010236 0x1b5c2728c5d061a)))) (q (q (q (w 0x1a4426284cd0d66 0x192c4878c850bda 0x240c450807f194e 0x241c63a847b1066) (w 0xf5c28e8afb0b4e 0x204209fc0bf121a 0xeb415287831472 0x23fc47e88fb17b6)) (q (w 0xe6c1cf8c5310fa 0x5ac0c08187031a 0x241c2968915027e 0x18bc16e8cd6827f) (w 0x2fa436a86ef0de6 0x2462180c90d0d5e 0x147457d8301027e 0x2f8c48683d7017e))) (q (q (w 0x4842a1413f9206 0x339450687c6987b 0x4840bb88ff1142 0x1b5c2a1830d076a) (w 0x243c64285ed098a 0x31d423d88330c96 0x14742d383011232 0xf5c57d813f017e)) (q (w 0x240c5f18903121a 0xc0635786ee827f 0x1b521dac48309c9 0x33da63ac30d0d22) (w 0x1392653c559025e 0x156429a4ccf892a 0x2a8447f4ce7824e 0x244c3378267076e)))))) (q (q (q (q (q (w 0x111443e89190c82 0x243422485831562 0x24544838903027e 0xb8c37a4cf38a5a) (w 0x4fc2398c2c99ef 0x20cc07c885899fb 0x1aea07cc1970326 0x33f42d34d0185c6)) (q (w 0x33ce48b890319e6 0x19a2614cc290a65 0x1f1450e86c30bbe 0x1f742aa879899fb) (w 0x115c1ed81d30a66 0x1ecc59f84d30cf2 0x177c2e286c31016 0x18a467e86691772))) (q (q (w 0x1224349842d0c0a 0x1bbc68086f48aab 0x342e21f86189a03 0x167a687ccd10cd5) (w 0x3446687878b152e 0x344266bc90d19ad 0x335c2f8866908be 0xd741c2838911fe)) (q (w 0x18cc66086f50d56 0x33062a9887d0a96 0x335a248cba10921 0x19a45c285f10d56) (w 0x10f421f82171772 0x243465d86190c36 0xa5423f4d11903a 0x34562f8866b0cd2)))) (q (q (q (w 0x1f4426984530b31 0x346e3e28af91596 0x115c2cc8adb09a5 0x2b6e68d853308a2) (w 0xf441c48d1519ad 0x7f42f54d158d6a 0x23f415288fa9a37 0x310c4508bed073e)) (q (w 0x19e433f86910de2 0x16642d487cf167e 0x105c22886190c3a 0x191c48885330a6a) (w 0x34766068cd697db 0x139268fc48915b5 0x16241eb4d2181fa 0x349637a8d238b0e))) (q (q (w 0x24340938c4310fa 0x349e22c81709887 0x24443138c430a6e 0x1d1432089130c8e) (w 0x310e3e78aa50fb2 0x1864694c5a90cfd 0x23ec47e8417054a 0x120c1cf839b0a66)) (q (w 0x2cfc62188a11a42 0x244431387cf154a 0x34ae32089130c8e 0x120c30c84170a65) (w 0x1bd2696c3590b5a 0x10fc110866f0476 0x186c30c8425087a 0x16b440e8cbb1a22))))) (q (q (q (q (w 0x191c48789131222 0x3446481864b0c82 0x32d635484971969 0x335a5ebc4c717ad) (w 0x34c614a8d2f851e 0x12b2699cbd71a01 0x34d627484e10192 0x1b7c37182310c49)) (q (w 0x34e63f686249a6f 0xf9469dc5ef0ba9 0x1b7c2ef8b9c9a7b 0x73435d4b9d8d86) (w 0x59c0c886f10532 0x176c2c680a50402 0x17bc680866b0cd2 0x34ac1e583cd07ca))) (q (q (w 0x19d429885970b3a 0x192c4878b3109da 0x189c48b850510b2 0x59e32389111232) (w 0x228409388e90a6d 0x20cc0c7818310fa 0x59c228845508d2 0x141442c86411226)) (q (w 0x120c29a4167922e 0x1b1466283b09a7f 0xd9447e839716e2 0x349c6124b7191fe) (w 0x5cc06f84e4998b 0x228469b88250e8a 0x74c61484831a42 0x1e4c3cc87ed0fba)))) (q (q (q (w 0x242c228845508c2 0x192c27686471202 0x5ec0c28c8e9853 0x21f40c88b70991f) (w 0x323c4508cc5024e 0x287436f86e30c46 0x1e343a28aa515ba 0x1f643e787d10fa6)) (q (w 0x1b6c3498c290b3a 0x1404320891302ce 0x141442c8b3109fa 0x4040f54167922e) (w 0x139c10080331853 0x19a469583e517fa 0x191c48886270cd6 0x34aa273c64b121e))) (q (q (w 0x192c48784e70bde 0x60c0c2829889cf 0x18744508209046a 0x10fc621866f0cd2) (w 0x28a42878d01088a 0x19d448684e70a32 0x1f3c5528bed0906 0x59c32089130c4e)) (q (w 0x60e48c86471222 0x6161e683e51a69 0x1392273c64b121e 0x139c62188a102f2) (w 0x2e6a621c9190a62 0x310c5eb852f144a 0x2a945f684830306 0x59c33a85970f9e))))))))) (q (q (q (q (q (q (q (q (w 0x190448989190c4e 0x192c48786471222 0x59c68f89050b36 0x7f43a68d0c8307) (w 0x14cc36186c7090e 0x206c4108aa5143a 0x1e4c2438532944b 0x34dc31187ed19fa)) (q (w 0x118c2308a250dbe 0x191c325845f08a2 0xf0c69b4a258d26 0x1c2c3f487f10bd6) (w 0x1b1c11881fd059a 0x287436f86e30d86 0x16643e887d315ba 0x60c3498a250787))) (q (q (w 0x245c46189011216 0x191c32586411226 0x74c33d416782ce 0x1bd41e68d148307) (w 0x24443138d010dde 0x21f43258647121e 0x152c2a885531232 0x19d4320891302ce)) (q (w 0xf942ea41678b2e 0x2fb62d68d3c944b 0x245440e8c43985e 0x19a2647c6471222) (w 0x243a662c4070806 0x24643258d1117da 0x191c4888c2d0a62 0x33f60b389151662)))) (q (q (q (w 0x3436337840d0cd5 0x1a2c46282e5023d 0x88466b80290566 0x3fc11a85f10bba) (w 0x2c74337866907d6 0x10941e8843d094a 0x2fb430c8cbb06b2 0x192c4878af70b5a)) (q (w 0x24446478cfd0db6 0x2cc427685310c8e 0x141442c8167122a 0x23fa67ecc2d122e) (w 0x99c1d84d118762 0x29761f58a5c9a2b 0x192c4878aa71a59 0x59c48a8cfd191e))) (q (q (w 0x245462186411226 0x2f8c0b386411226 0x310e2d68c98954f 0x189c40e83cd185e) (w 0x244c0b38915121a 0x241456d84830c82 0x323e5f18cfd154e 0x32ec32585ad121d)) (q (w 0x245429883590796 0x323c5f18adb0906 0x33f40b38aa7120a 0x2b6e2d68618954f) (w 0x176a647c4970d11 0x2fb44884d2183c2 0x323e3548c8e9a4f 0x191c48885ad1a25))))) (q (q (q (q (w 0x2454298890f1982 0x59c67e86411226 0x192c55385511232 0x2a9e08084e882cf) (w 0x1a2a660c3e50bb5 0x39c4504cfd8d56 0x34ae0c8817f10b2 0x34c423f4d2d91fe)) (q (w 0xf341e886690cd6 0xb8c36185df1a02 0x245c37a86ef0d22 0xdc419081be9a63) (w 0x335c1d783b1058a 0x99c14b829511fe 0x124a1b8c8c31216 0x350626984d7016a))) (q (q (w 0x350e40e85ef144d 0x167a6a2c13d0a89 0x33145134d478866 0x108466b83d70be2) (w 0x2b6c11b82e30d52 0x189c37a86ef15ee 0x109c2a24d49921a 0x2c746a6c1451a97)) (q (w 0xf341f48c99094e 0x16b4486881d1a86 0x207632389111a92 0x114c2318ba11a81) (w 0xf5c24d83589743 0xfa458e4d4f921a 0x17bc64c8a27094e 0x18c2108d4f079a)))) (q (q (q (w 0x21f440e8af715b6 0x16b46a489190ac6 0x191c488854b121a 0x20cc1478370903b) (w 0x167c22f84690cde 0x1e4c3cc87cb0ad2 0x30ec6a389011216 0x2054409878d152e)) (q (w 0x245c48c86271a62 0xdc6598854b0b2e 0x346e3618d1b0d8d 0xd941d882eb0555) (w 0xb24133829711fe 0x34ac62f82aa9a8f 0x150a62fc2c905d6 0x65447f4ce599ca))) (q (q (w 0x120c2458c5f19ca 0x11a441984d309ae 0x158c43e854b08a6 0x2a5c33d86e10b3e) (w 0x1e343d98b3f15ba 0x2054405880d1026 0x1f743b381d31a36 0x242c3a687990fc6)) (q (w 0x1a4c2af86531202 0x151a62fc6470c46 0x23f466681470c22 0x1b8469588ff06ca) (w 0x1f443e98add143a 0x2cc42cf8623120a 0x241426984d70906 0x118c1ed8c111662)))))) (q (q (q (q (q (w 0x24142a58c5f07e2 0x245c48a86931662 0x20741b8856310fa 0x243c3238911120e) (w 0x19ea62fc1670c96 0x1e3459f83af1a8e 0x74c47f88151016 0x1f743b382970d86)) (q (w 0x20cc2ef82670916 0x19bc26984d70f32 0x114c23184690cd2 0x191c480890b08be) (w 0x346a3b3c6930abe 0x242c3a687e3145e 0x339634986531202 0x1a4c4828d2b16e1))) (q (q (w 0xebc6964b71922e 0x177c335826716e2 0x1f4c3c68a1d0d86 0x2cc4482859f0fb2) (w 0xf6c26b89170d26 0x2cc4482876719ca 0x21f448b89150abe 0x241c40e83710ac6)) (q (w 0x192c48786471222 0x346a3b3cc5f02ce 0x19a25b8c74d0fc6 0x30ec5b84c5f901e) (w 0x2b2c3d987d31016 0xdc42af86930ece 0x2404485881d122a 0x243c3298b31122e)))) (q (q (q (w 0x241c32389110c96 0x3524680437182ce 0x12bc2ad89190c4e 0x243c323891106e2) (w 0x152c0b389070c96 0x1e4c3e5856886e3 0x19e42d485d48ad3 0xdc61b88c2c8ecf)) (q (w 0x19ec33c80bb091d 0x2dc44058b3f0177 0x207646c87ab0d26 0x33962508bed06b1) (w 0x1e6440e87dd03a5 0x10845148418903b 0x243429f8543084e 0x18a421086188833))) (q (q (w 0xfac5d985da9a57 0x150c2138141163a 0x11d43364d2d8a7e 0x88460f82351066) (w 0x48409e81471142 0x108430e854500be 0x34b424a83d70c52 0x118c51786c30bbe)) (q (w 0x1a4c43e881d07e2 0x242c48685630abe 0x2454268854b1202 0x244c323891119ca) (w 0x241c325890f0c82 0x34042648b4c8cdb 0x19b240ec627170a 0x339440e89190ab6))))) (q (q (q (q (w 0x191c48789131222 0x241c48b864b0c82 0x19b61b8854b02ce 0x151425181451639) (w 0xf945f04a2f8a7e 0x108421383d7163a 0x29745174d47921a 0x10645a684a31a8e)) (q (w 0x192c323890f1222 0x152c483856310fa 0x1066282885909da 0x191c489881d1221) (w 0x106448c8a2f8c82 0x241c1b8854b0cea 0x106648b866d02ce 0x245253ec4a114f9))) (q (q (w 0x19b42768a7d0832 0x59c483854b06e2 0x203456e8d3686e3 0x1a4c3c98b710fda) (w 0x346c3c787ec8833 0x2b74405866d9a6e 0x121426987b50f66 0x114c23184610832)) (q (w 0xf0c34986470c96 0xf0e323864b0d26 0x19bc41985f11a5d 0x166422f846914f6) (w 0x340435a8813152e 0x24643138b851a62 0x191c48789110786 0x230c480890b0c96)))) (q (q (q (w 0x19d44898597122e 0x10661b88641120a 0x2f7c47f83811a39 0x1e3e133835d0476) (w 0x26c03d80770e11 0x1c2c3b380690916 0x346c16281fd0fd2 0x1bc434886bb0d8e)) (q (w 0x2cfc50e878f193e 0x1f643e787d30e42 0x117c23c85991066 0x343443e8a7b04ce) (w 0x15ec1f885ef198a 0x2464313857315ae 0x191c1e1890f1222 0x2404485890d0c96))) (q (q (w 0x59c48389171186 0xdc43208913120a 0x2e8203bc4190cea 0x118c3258b7115a2) (w 0x1c2c3f443c388c2 0x346c11882cd03fa 0x1b7c37186c30d8e 0x1ed43d98add1016)) (q (w 0x12bc621848309a6 0x118c229864b0786 0x1a6c3db8ba08787 0x242c48684610786) (w 0x241448b88c31202 0x191c4888d491232 0x24541b886411226 0x241c325890f00ee))))))) (q (q (q (q (q (q (w 0xfc468b43c382ce 0x333411882cd03fa 0x1b7c37186c30d8e 0x243c48b88c31216) (w 0x2b6c2108d4e8833 0x1d9e5138d430bde 0x134c20c848319d1 0x1f4c3d98add143a)) (q (w 0x24642cc87cf0fa2 0x16b44828d490786 0x191c488876707b2 0x1dc48a864b121e) (w 0x241c1b886411226 0x1edc26943c382ce 0x331220cc3d90906 0x106462183590c4e))) (q (q (w 0x16b43b383c3149e 0x192c323890f1222 0x19044898905121a 0x241c03b891506e2) (w 0x2874336407782ce 0x1a4c3e887d315ba 0xf0e23184610b36 0x74c69b83c70175)) (q (w 0x1d243ca874f0fda 0x7f416681bf0e06 0x1b7c36186c70462 0x2cfc56e8a1d0dc6) (w 0x16643e787d10fa6 0x230c48586930786 0x2444672891509a2 0x244c325890f0c8e)))) (q (q (q (w 0xcc0f541fd920e 0x8045358309059b 0xf942f785db14f6 0x28bc3138ad71a1a) (w 0x244467281fd1232 0x24343258647121e 0x7f64898907122e 0xf0e5d481450b29)) (q (w 0x7f21e3c3e509c1 0x59c03b83710c82 0x7f662086e280ef 0x10661d68a990b35) (w 0xd62336ccf10fb1 0x1e3e4868c43079a 0x23f41b682a516ed 0x4840a2815110fa))) (q (q (w 0x40421388fb0a92 0x328c2728c5d163a 0x1a4c282885909da 0x34dc54a80ba8f2b) (w 0x1f743f787ab03a6 0x1ffa3dbc79911b2 0x34f42d486790e1e 0x1edc216846107ae)) (q (w 0x18143ca8483092a 0x1404480890b121a 0x194c48384fd09ea 0x24545f185c50d26) (w 0x1e643f78d368e1f 0x1c3e3878c2e8f2b 0x109c1e583cd0785 0x2c745f184a106b2))))) (q (q (q (q (w 0x128453e8ca318ba 0xdc42cb86db0e1e 0x59c4838b3109da 0x30a21b8c91700ee) (w 0x2f8427485db0402 0x15dc1f285ef1a1a 0x189c486881d15ae 0xd4c11b82208787)) (q (w 0x138a1a9c5430dea 0xd4c56b8cc501c6 0x14ec68040e3921a 0x108421380e3092a) (w 0xf0c2d886190c36 0x2cc42768be30c4e 0x245c03b850510b2 0xdc448c8167120e))) (q (q (w 0xd4e1f28c2e81c7 0x128453e84e115ae 0x24341b8891901c6 0x59c4838b3109da) (w 0x5145d4407780ee 0x1de03b8c2c81c7 0x59e2ee84070bad 0xdc62a381211481)) (q (w 0x2f7a1e1cc6b0b35 0x158c2cd44e386c6 0x2b6c21f8cba8e1f 0xfac27447b78b5a) (w 0x28be66284e0903b 0x29ea568ca9d02dd 0x28bc598c40b0822 0x1a043784a2f8c4e)))) (q (q (q (w 0x3342554b4d9976 0x10845d78b718a8a 0x21625bbc3d10ada 0x169c2768525157a) (w 0x2af61e6890d16b2 0x242405f8917185a 0xe446544ba180ee 0x3d463782f29853)) (q (w 0x74c02987dd0e0e 0x19ec1a083430916 0x30a447d82a50cfa 0x17bc5ac867104ce) (w 0x192c320890f1226 0x1e343b88711167e 0xdb437188251036 0x24342a5857110fa))) (q (q (w 0x1a4c48288c31202 0xf3403b8909122e 0x6841a6883281eb 0x149442c8cfb11fe) (w 0x24345ac85a709da 0x1dc4848905122e 0x120c616834d879a 0xf3435b80f51742)) (q (w 0x1dc4848b77017e 0x3d63028919122a 0x11cc67984ed0aa9 0x245c480890b121a) (w 0x1dc484813f120e 0x60407c88a08aab 0x12245c8887d01f3 0x1dc48480f5120e)))))) (q (q (q (q (q (w 0x246448a8693120a 0x120c1a640f5922e 0x23f407a8be2869b 0x10143b38c2e81eb) (w 0xf344868b590b4e 0x2e8603b89090a5a 0x150c34681211585 0x2f8c5d08c2c9883)) (q (w 0x1b9454f8c289743 0x2c8c0f5862304ce 0x59c66283e90ce2 0xdb42d687670bde) (w 0xf344868b59185e 0x21f42a58be30a5a 0x242407a8ba10ae2 0x30b447e891900ee))) (q (q (w 0x19a46a18c2e953f 0x169c5d0c4050822 0x14b41e6890d16b2 0x1e3c24180f89853) (w 0x164c6178905122e 0x2a7c1e58c2918d7 0x1dc484852d079a 0x39c26b40f581ea)) (q (w 0x3d607a8be2953f 0x30a6214800d0951 0x155207ac0f51859 0x4fc48a890516ee) (w 0x15565f180771212 0x242448b834d1579 0xd361e5891500ee 0xe5c1c78c6f1919)))) (q (q (q (w 0x188c36f88250f1a 0x30bc23b85ef0cd2 0xd342a5857110fa 0x245434980771212) (w 0x15541e686b7122e 0x21621a6c0f51232 0x13b429288ff02ca 0x11dc48b85a718d2)) (q (w 0x59624480771212 0x12240b280f90b25 0x2454482834d120e 0x1dc48483cb122e) (w 0x24642aa83cd0d6e 0xfa459181ea81f3 0x30bc2d6876702ce 0x24242968477072e))) (q (q (w 0x3e407a8be300ee 0x14b423b8ba081eb 0x59463585a682cb 0x14b423b83cd0796) (w 0x3d403b890901f2 0x2c4464d40f597c6 0x3d607a8c2c81f3 0x574050823500d9)) (q (w 0x187433786190dd6 0x10843148545089e 0x11dc2d3406d88e6 0x243403680bf177a) (w 0x242407a8c2d00db 0x11cc09f40bf80ee 0x2f8a0aec5a708ee 0x46420a40bf817e))))) (q (q (q (q (w 0x17bc1f28b5909d2 0x190442c890f1226 0x20943c680f90c96 0x15c45de8b110dc6) (w 0x152c2b5856d15f6 0x242407a890d017e 0x245434988ff00ee 0x335205fc9171232)) (q (w 0x191c19189110c52 0x16945de851510b2 0x3d4486815d09da 0x30b448b80771212) (w 0x139c67940f991fe 0x1dc48480f50b42 0x30b205fc0bf01f2 0xd4c27040f982ba))) (q (q (w 0x349c48741198942 0x30ca0b2c64b0c8e 0xed21a6c3cb0bde 0x594296435381be) (w 0x1dc48480f5017e 0x15b40ae40bf985a 0x19f20b2c13f19e6 0x1b45f143b58906)) (q (w 0x1b603b890901ea 0x113e56e8a1d1739 0x24540368d09120d 0x1dc48480bf122e) (w 0x1dc48481650b42 0xe4459182cc80db 0x17bc1f285db09d2 0x144423b864b121e)))) (q (q (q (w 0x242405f80f500da 0x339a036cc2d00ee 0x120c0b2c73d15f2 0x100c09384e10f8e) (w 0x144453e85a7120e 0x4642c942cd8a5a 0x21f44508833059a 0x14440cc818d0342)) (q (w 0x1b429683cb079a 0x242448c80f5017e 0x18b466e406d80ee 0x2fe1e8806d1a02) (w 0x4fa07ac6331a01 0x2fe03b8909017e 0x34066842b0a89 0x2f8a08ccc050956))) (q (q (w 0x2424036815d1662 0x2fe05f8c2d00ee 0x29ec65d85ef0b61 0x2444616815d8c4e) (w 0x16042b785a30c8e 0x1b448680bf1562 0x29ea05fc0771212 0x243c48882cd8bde)) (q (w 0x11dc215c64b0c8e 0x242405f852d00da 0x244a036cc2d00ee 0x21f203bc6410856) (w 0x19a42b186111a8a 0x314c2f68ccb18fa 0x2fe4508a9111fe 0x1e0c15280e90df9)))))))) (q (q (q (q (q (q (q (w 0xebc47d8bdb10b2 0x23fc629839f0a52 0x22844868a911796 0x10ae1e689151232) (w 0x134448c80bf185d 0x29433540bf80da 0x1514210861108fe 0x30bc2f68c7d02ee)) (q (w 0x2284484806d017e 0x10ac64840bf89a2 0x2f2a215c06d1142 0x17dc21582671656) (w 0x1b448680bf079a 0x99c5a240bf985a 0x1e3456e83af0dca 0x117c2ce87d90fa2))) (q (q (w 0x23fc629842b9996 0x1b461785ed1522 0xf5a292cc2d09cf 0x34122aac5790aea) (w 0x1ade30c86210892 0x242405f854b0a49 0x145c1eb40bf9232 0x15145e584210ecf)) (q (w 0x2434696813d092a 0x158c21549178bda 0x24642f6891710fa 0x1d243ac8212922f) (w 0x314c48b8c2e94fb 0x24644508a9111fe 0x41c40e491780da 0x245e48b8c2c820f)))) (q (q (q (w 0x2462215c5ed0855 0x241448b854b0a4a 0x1b5a05fc909017e 0x4f410385451496) (w 0x1ac411d838b19ae 0x1bd4334866b0d5e 0x24343138b850bda 0x22845488c2d0736)) (q (w 0x14964838c2f00da 0x343422f82671559 0xd8c616862714f6 0x17cc47f839b11fa) (w 0x23f603688a11522 0x119c48985f714f5 0x23f4617491788be 0x152c56b857b10fa))) (q (q (w 0x242448680bf0a4a 0xdc0f540bf920e 0x21f631986ee8a4b 0x14962eb85250ba9) (w 0x23f61f2851709d1 0x2f7205fc0bf17c5 0xbfc0f486d709b6 0x18442ea85250bae)) (q (w 0x2c42548c5430a8a 0x1cec3c183af19c6 0x23fc548812102e2 0x20cc1338297052a) (w 0x115423486690ce2 0x244c2f6891908be 0x192c487806d0c82 0x12745ee8bca9523))))) (q (q (q (q (w 0x175c01b8b1d0946 0x2f2a556c90d0baa 0x2af62f68c85098a 0x19a455e84c11495) (w 0x15142138aad0c22 0x2ab62f6890d0a86 0x31b436b82ff0a49 0x10841eb42ff8bae)) (q (w 0x101426d850d0a7e 0x175c01b82ff17ba 0x34bc23f4afb8baa 0x2c763358669040e) (w 0xf44359853f0c22 0x2f2c36b8abd079a 0x24342f68afb190a 0x2d1618686d2957b))) (q (q (w 0x292c47f84c90762 0x19ac3348267052e 0x19a25cec90d0c22 0x2e725d0c62908ea) (w 0x2e76276859f1532 0x33426087670955 0x20cc5d08b9d0a7e 0x2bec55e84ed183e)) (q (w 0x17b45488aad0242 0x192c320890f1226 0x1d9e484806d121a 0xf5a548c5f707ad) (w 0x2fa556c5170a1a 0x8823b3c9070ece 0x1864310863100be 0x28962f98a24957b)))) (q (q (q (w 0x31f257dc1091039 0xf5a5cec5d5080a 0x13525edc5290a42 0xdc61b884831822) (w 0x2f762418c3d18ad 0x39c22984551611 0x13b45568859120a 0x15d42aa8bcb0a52)) (q (w 0xa5c47f842b1622 0x19a433888330892 0x5ac486845f08d2 0x1b42f6854b1232) (w 0x2c262658bca8aeb 0x3442588c5ed190a 0x1b4c133830d1962 0x1b7c1eb86911656))) (q (q (w 0x243431184490c56 0x2822608c4c70a96 0x19a2504c4c7088a 0x1e3456e8a091822) (w 0x13b42cc87d90fa2 0x24342f685751622 0x15d6036854b1232 0x30461e685f71795)) (q (w 0x30ba629cbc915e1 0x18a433445758aea 0x31ae2f98bca98d3 0xd943718c750759) (w 0x24242ba8c2c98df 0x2fe48380bf0ece 0x1b5c11d820719ad 0x17b437a866b0d62)))))) (q (q (q (q (q (w 0x14fa2bac627170a 0x2cdc37a476796e2 0x15d46164b718c5e 0x18b41eb4c7580da) (w 0x1f642f388fe991b 0x117c66b859f181a 0x1ac41ae82670476 0x17b437a866b0cd2)) (q (w 0x179e2768627170a 0x31d60368c75185a 0x30ba648c3350dad 0x31d605f890918ea) (w 0xec466b828d11fd 0xc346868267040e 0x1ac43738c2d193f 0x2b5c2f986d10dae))) (q (q (w 0x1da651c06d121a 0x30ba03bc90d1412 0x1f643c680771946 0x152c56b89170b3a) (w 0x1b448680bf18ea 0xeb203bc909120e 0x5042a140bf86ca 0x31d61b283ae922f)) (q (w 0xb1c04482a916b5 0x1c441d681710686 0x1b4a154c78d0e8a 0x2f8a651c6b1064e) (w 0x10843d0407780ee 0x32a61bd86f28f43 0x39c6094cb18d62 0xf342068bca9997)))) (q (q (q (w 0x337607c8076999b 0x15b409f8c6b185d 0x1dc4838cdd0ad6 0x3e2635c90d00da) (w 0x241c03b8c6b0ade 0x144c5bb8be281f3 0x241c03b80f9178a 0x335a03bc06d121a)) (q (w 0x1acc58e83370c56 0x32146088bcb0dae 0x190448789130bda 0x2f2a07cc90d0c96) (w 0x243c48983d10bda 0x2434325864101f2 0x347c27b885900da 0x245403b89190aa2))) (q (q (w 0x313433840f99212 0x335c4118207152e 0x2c74311862b0dbe 0x1b5c34886b307a2) (w 0x6142f68c851796 0x192c320890f1226 0x241448c8909121a 0x242448c855101f2)) (q (w 0x3e603680770a62 0x18bc483c3890de9 0x167454c8c9e98d7 0x1ac422f8445163a) (w 0x3214334854b0dae 0x242431385750bda 0x3e607c8c2d00da 0x1b5a2bac32b0dad))))) (q (q (q (q (w 0x189c2fc866b040e 0x327e2ef8a7a963b 0xa6207cc0f9185d 0x17b46174cdd846a) (w 0x304409f83d11796 0x2f2e03680f9121a 0x4fe1e683d1027d 0x29da5e5cbcb1859)) (q (w 0x316253bc64b0c82 0x1862671c43d087e 0x29dc0364ce58b9a 0x33ce5ac8a7a99d3) (w 0x4fc5e58ce9185a 0x3e65f1890d01f2 0x1904489807f09cd 0x1e42273c0770aa2))) (q (q (w 0x26c01c83f50092 0x1234273809d08ba 0x242c6128533090e 0x2ab421688c31202) (w 0x241428d8859121a 0x1c8403689151a3e 0x1f3c55287a30fb2 0x13b403b85510b32)) (q (w 0x121c677404981f2 0x2434525861889cf 0x1a6405b841c9797 0x33be27386790cfe) (w 0x14d467785a91795 0x27401c803d09ce 0x2a9459f804908b2 0x20cc3ec87cf0e42)))) (q (q (q (w 0x117c23a82670b32 0x244431486690cd6 0x17b4461890b0c8e 0x243455686411226) (w 0x241428d88590a1a 0x1dc2a884ed1a3e 0xf607c806d122a 0x179a024c36517bd)) (q (w 0x19044898a7b1412 0x33a407c806d121a 0x19c201ec03d1232 0xf45f1407788be) (w 0x31a201ecc2f1212 0x4fc61684e796b2 0x1b401e890d178a 0xf65f18ce901f2))) (q (q (w 0x10145ce84db06b1 0x1b8a07cca270b5a 0x31b4292413f9696 0x179e253868e86b3) (w 0x10aa390cad71915 0x904379483386ca 0x2426072816e9187 0x242e22484410a7d)) (q (w 0x2ab2486c5771915 0xf5a489c4a11216 0x3e46174919888a 0xf40368be314ee) (w 0x2ab4489890c81f3 0x244e1b783ac921b 0x244417fc5ad05fd 0x192c3238a77121e))))))) (q (q (q (q (q (w 0xf607c806d007a 0x322a036c6350de1 0x1a2207cc3d70c66 0x16b451248319062) (w 0x24461b68ca6921f 0x88253bc62907ad 0x7c451e4bcb8472 0x9fc3a3875e97c7)) (q (w 0x30be26283d6985b 0x19e433f82cb0d41 0x329e35783d698d3 0xf5a674c62f0de1) (w 0x1512180cad70602 0x8c1f14cef8aaa 0x34021f1c4d509a6 0x1f4a67dc3d70c5a))) (q (q (w 0x113e2cd87d1089e 0xec2682cad71709 0x1b8a684c6c90cba 0x1a4c3714a8b9516) (w 0x3476516859a9a23 0x1c2a693c3cd0b19 0x2d7a696c27504f2 0x3cc0b94d2f9a3a)) (q (w 0x29961638a649a63 0x350e3cc88050d39 0x350a6a2c43f1769 0x1a226a3c2d30972) (w 0x1b7a6a4c4970d4a 0x19a26a3c6e51a8e 0x12942724d4f8882 0xbfe2f682fe9aa3)))) (q (q (q (w 0x189c5988bd707ad 0x286650c87d89aa7 0x1b4c6aac2070ce1 0x1b9430483409aaf) (w 0x11043004d5986ca 0x353e6a78c328c03 0x3032300c6011771 0x10fc5e44c0d8be2)) (q (w 0x23a647485349793 0x167a32bc6570dc9 0x129c48b4d5b89ea 0x5ee0bd852e922f) (w 0x167a6aec2010bb5 0x1eec3ff4c9d993a 0x3d61e880f49abf 0x35862fa83370dad))) (q (q (w 0x13526b1cac30d19 0x12242694d658912 0x35a63498c089acf 0x35ae07384891455) (w 0x33ea6b6caa90689 0xf44814d6f9562 0x35c635886d4807b 0x1b426b9c0e517f1)) (q (w 0x35aa6bac6ef1412 0x3943b64d7780fe 0xf5c22486689af3 0x35f60a985429af7) (w 0x1af26bfc3330dad 0x360e3698d818992 0x1ba0fec56303f9 0x4bc29a4d858886))))) (q (q (q (w 0x291e2d68a469b0f 0x32601980c90361 0x24c232bc6570b39 0x18fc4964d898c82) (w 0x24bc32389209b17 0x363e32789209b1b 0x1226c8c3651235 0x28642cf40498aa2)) (q (w 0x10dc25d82ce9b27 0x56c0ac81f7045a 0x365628a84e8859f 0x316a6cbc64f11f5) (w 0x158c5ef4c5b8ac6 0xc8c49a4d9986ea 0x36761b183ae9b37 0x367e2a88a9b18e9))) (q (q (w 0x1b926d0c5ad0c41 0x192c4964da386da 0x24826d3c9211b4b 0x2a5c52d4da98c82) (w 0x31266248c749b57 0x1c226d6c647125d 0x244a6d7c131026a 0x9ac3814913863e)) (q (w 0x2dac63a4db184d2 0x4dc3834db386ca 0x15fc1eb41338266 0x154c2714db58b06) (w 0xd7c18e83ac89c7 0x63b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(29,84629271881429188815798289),(30,1425454),(36,37782510941183410327478320),(54,1139544862318100653),(59,132506721845329),(93,916177787583101432530488442964),(95,1441220604597854264),(100,116009685147786),(113,8966104026352293486731),(122,9335169527061703000269),(124,626472924476876542457211945160),(131,1040450275608092807),(134,7896026205551691227270),(140,73148646153823890047664332),(153,122407096840658888262115334),(159,4612208486566060326968),(161,707150362641645626),(174,626470808782878213465190269129),(178,10588994098295986184221),(179,127008761258150),(189,74961665934849711505924253),(193,111838699131638170830815282),(194,8929264583050610270409),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194620672491619),(238,10847144907794660253702),(245,819750800968704134),(246,1035927981128999046),(254,4612208489316382900253),(255,127243279689435022388150280),(265,10994736874783114616842),(272,837765199746654346),(312,1080959577744744497),(340,324019572647874969340736345710275872230766664298479626),(341,11289668611578937106450),(342,11289920813158069854226),(343,11289920815357093109778),(350,837769598330101906),(351,1089973376620331187),(352,1089973376486105234),(353,1089973376620322962),(358,9335137998015349522633),(359,25942769225122153660684405521167855167062856146970),(380,1099011914909294775),(383,75264598474127207284015278),(384,76473745632148873740386504),(398,1441187618846318617),(422,9298244509318174605513),(425,118761684885527),(428,75264192600716640590938286),(440,4462672391594907445082475408384022),(444,1139540462862344379),(469,11806479192865622130736),(474,1666447868389384242),(481,3579082729849721864214),(483,1040450275608510665),(484,14794739153262386675778),(497,846849518089030855946956030024),(512,124523196739434889154707464),(524,3579082729848245289016),(526,2028466290842674116885172300431366),(527,262466865186225991416331452422),(533,616566985867709923647262564412),(551,596749967690404270978947055704),(583,12470404365078758055954),(584,2312442308819152052944432278290450),(585,12470512453668838203410),(588,118211795427475),(622,73752592532275843088703636),(625,29319808829428677921341469),(627,72846451646456524242059469),(632,122408203798455938494070850),(655,269902967976462551764787347462),(658,8560329705972183711912),(662,1094498417932353582),(682,1026942225773822109),(692,2515266406971510306941989988876316),(698,1121523865061089449),(711,1135030266232520860),(712,1094495120471548054),(725,16242262243),(727,15705358563),(728,16242229475),(729,136355885326525),(754,20106703344301110340738612848971055138),(755,1094498968963268755),(756,13282196226605860044872),(757,13282160193960348811304),(766,1121530462063894697),(767,1080992019110232232),(768,5111781311226121239412233716981960),(769,1117024664621220008),(786,13429734148749316948012),(796,76171219020335037466517712),(797,1135039063399170220),(808,14905473672996545216558),(811,114860939934229745460019260),(822,194068164870200),(842,13872496542212319518776),(846,13724918087124272185396),(847,2515308503280075497729613917339700),(848,13724936103172250435636),(859,9298240006267967611082),(860,1135043461982863540),(861,1117027414004367540),(862,1135041812513849524),(863,1135043461982617780),(885,8929287106547042967691),(893,14351864145614343323654),(894,1860017436120989718),(895,14499438098204019736582),(896,14647012050793696149510),(897,14315123789751604543522),(898,2312442300355490579888528234397714),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,1585335794821431325),(904,3547451),(905,61357597517900201402712124),(911,3481873),(912,76473745663678469782593736),(914,3252501),(918,3449113),(919,3514649),(920,3547417),(923,3416349),(924,3514653),(925,3383583),(929,3514655),(930,3547423),(931,14499591230488700059682),(932,14647165183078376472610),(933,14794739135668052885538),(934,14499591248083033849922),(935,3187043),(936,990912324880752787),(937,3186983),(939,3187015),(942,3383599),(945,3186995),(947,8929215044004330766538),(948,13651153631026661179442),(950,2066283061724846407694),(952,3547447),(953,1121528814205984976),(954,3416379),(958,1711498158918041660),(960,711649014735487006),(966,3547457),(967,623996742166823858300951838766),(968,2028448957264014187361744988487686),(969,14647165200672710262850),(970,517249969260297448407461202620828462153794),(971,3318105),(972,14942313105852063088706),(973,15052993570294320398402),(974,1035908187906162790),(975,1089951383434608754),(976,1139539913509396685),(977,3383631),(978,3481935),(981,3187027),(983,1080944184179867760),(985,3383639),(987,8966180598543021744346),(989,3514711),(991,702641815480746012),(992,2842945),(993,2842911),(995,1288072926217846801),(998,1116972981198831736),(1002,963869287847886934),(1003,1053922586415644778),(1005,623993417178057513059625566343),(1010,72844901912760708811284618),(1017,69823509818040105039192202),(1018,69822329082286605218234503),(1019,4685796233235572398658551666794634),(1020,1860050425496748082),(1021,3416435),(1022,3449203),(1028,1292566082363998234),(1031,193528073035864),(1032,11585118278274758623261),(1035,837771247530205330),(1036,8412526043962317013138),(1038,1040450275608019079),(1039,1441187618846343197),(1043,1121530462130938039),(1048,9003105606939157643476),(1049,616566985867709923647262564411),(1067,684627416971264024),(1085,1085489020191482032),(1086,1139544862318362829),(1103,76473561187226135184384200),(1121,1139544862049927341),(1122,1135043461982617785),(1124,819735405792378934),(1126,837749804301860922),(1128,864771402066083904),(1130,80273610948686),(1132,14315123807345938333762),(1134,981864992377716826),(1136,1008886590141939808),(1138,1441218405574508569),(1140,3394610782210705539086),(1142,11326598117525976858630),(1144,36574286084332234618626073),(1146,10551947485560401289245),(1148,1134987379708313724),(1150,1121523315238314134),(1155,1139540462862180509),(1156,1288059732078313497),(1157,130306826453197),(1158,76473745663674071132086487),(1159,9187573052624927908041),(1160,940939013525403965817992208413),(1161,1441220608355999797),(1163,1094495670428213395),(1164,1026942225304133832),(1281,8264925050529462878257),(1282,16644964472),(1283,1884273),(1284,125359158403281),(1285,16108011694),(1286,2629919),(1287,176473696845846),(1288,190769629986872),(1289,157784281153584),(1290,9150666047626010296409),(1291,1288079525166702614),(1292,194068164837424),(1293,157784281120816),(1294,3449209),(1295,3088705),(1296,1445722008624889912),(1297,4464634540573453647920),(1298,1121523315976626377),(1299,1094503917638443206),(1300,1026940026482163865),(1301,3247018815222519611406),(1302,3088737),(1303,9335137998014275797193),(1304,4464634536726706651192),(1305,2892063),(1306,3088695),(1307,3579064711049407315982),(1308,3383611),(1309,1139547611231617208),(1310,2028448957264014187371642338213922),(1311,626472622171585122908373622984),(1312,3579064711049407315990),(1313,126458199416918),(1314,8966176090544206127190),(1315,614091710584585833374241325254),(1316,1094495670428688586),(1317,1026940026280878283),(1318,136355549855864),(1319,133605831188693),(1320,8855419025868775497821),(1321,10551947485560669921311),(1322,8855139778499468304443),(1323,8670739917045080899614),(1324,131956831895610),(1325,1585329197751664657),(1326,1040450275608043655),(1327,16108011627),(1328,1288079525166702606),(1329,1094477525801844870),(1330,282280554205729115229634494482),(1331,11437526296992653131814),(1332,837771247731761298),(1333,118211527385238),(1334,1288059732078305294),(1335,1117027414004408500),(1336,139104596893867),(1337,2629947),(1338,4611978784842518511658),(1339,8892398125847609508040),(1340,8154325639884241059904),(1341,1139543212648366288),(1342,2150183021712667094620374800023562),(1343,2028478672963555933725056765018140),(1344,1044962122311065775),(1345,1121523864993988761),(1346,1139547611231568050),(1347,1139543212648317130),(1348,2398346971950243561486),(1349,1589839395723903036),(1350,4612172460519632535612),(1351,1121530463808848073),(1352,9187564044325960188108),(1353,711655063055761438),(1354,3121523),(1355,3514721),(1356,2892097),(1357,176478126571600),(1358,157786428899408),(1359,12617969311017995591705),(1360,37783396492986988710199325),(1361,3121499),(1362,3383643),(1363,972895730301067417),(1364,2842939),(1365,2580767),(1366,1121521666105204940),(1367,1013396787845136414),(1368,1139536065151606984),(1369,1094495120471548102),(1370,194068164870192),(1371,1139536612692541596),(1372,3383607),(1373,36574286156372784414244886),(1374,71032730754029767500349595),(1375,2629943),(1376,1445686270402805782),(1377,1414228693312036890),(1378,2810167),(1379,1292563883072208918),(1380,16980418780),(1381,3449175),(1382,2810143),(1383,3247018808625449877526),(1384,3579082725447916797974),(1385,1292563883072307222),(1386,9150548936445525671993),(1387,1139536064883155144),(1388,9150593984536427307062),(1389,1094504467595583690),(1390,3416445),(1391,1121530462063755417),(1392,9150593972441799458873),(1393,16980418748),(1394,16107421726),(1395,1621353595046060072),(1396,12885827648),(1397,16107700288),(1398,986407080079573139),(1399,1062978718233223343),(1400,1035946675981140168),(1401,1013416029231235096),(1402,1139547611231699122),(1403,1094504467595583658),(1404,3416411),(1405,1040450275608289415),(1406,12765664863547799822362),(1407,1139547611231748312),(1408,9187528005075795230806),(1409,1139543210836205744),(1410,1085494517078286505),(1411,3247018808625449844750),(1412,623997044472097264001439473880),(1413,15436333086),(1414,15704768542),(1415,1134992872366907451),(1416,623997044361412295409798979800),(1417,9298212941231439749181),(1418,12885426223),(1419,12886327360),(1420,2398328957551734079502),(1421,136904835317790),(1422,9335174030111171870889),(1423,15436791894),(1424,16309330130),(1425,132505111175335),(1426,74962293209726508034556072),(1427,8486340030308973068315),(1428,16711983288),(1429,132505715417264),(1430,16108044462),(1431,133605831123122),(1432,1139543212648243401),(1433,128657894260832),(1434,9298167939323382202461),(1435,129206173802669),(1436,94905289007684416478355482),(1437,1441187618644942865),(1438,3039547),(1439,3383667),(1440,3039553),(1441,1445719259778662450),(1442,136905574121529),(1443,1116998273120780461),(1444,7084382987553988771984),(1445,209461327659064),(1446,626471110829865676385589756092),(1447,8412701704141611303112),(1448,3039543),(1449,1135037413930401964),(1450,226503757889592),(1451,1445688469694595098),(1452,1085492869623087313),(1453,2028404384168011861222355525255174),(1454,1693481561117065272),(1455,13872496542762679066649),(1456,9298275992726473170974),(1457,132506990542897),(1458,9150639008432972570679),(1459,175934544551992),(1460,1116976274834137143),(1461,1445688469694529562),(1462,2398346977999235399706),(1463,9150422825756194070571),(1464,1139539913106604205),(1465,6863008486290155315225),(1466,3121467),(1467,8929282601297611768013),(1468,129207784136843),(1469,8892393616199057277072),(1470,1441218405574565936),(1471,1139543212648317098),(1472,111834973429807369564209202),(1473,7626953570371634206016490371997718),(1474,1139544862318485724),(1475,7084261359569871495198),(1476,13651108582383788974135),(1477,9335079442422691348680),(1478,851278747542053002),(1479,2398346976349900914710),(1480,4612208486017445355549),(1481,1139531664621740211),(1482,139102986403957),(1483,139104060407989),(1484,11585073225236054728730),(1485,1085497268072218825),(1486,1044962122311344342),(1487,1139545411738575036),(1488,1085496718383489169),(1489,1134973634403524686),(1490,1693481561116835896),(1491,9150449786876590481433),(1492,1094495120404332698),(1493,1013430326440575130),(1494,8412728729038447345864),(1495,1058469622188753101),(1496,7084252354570109820987),(1497,118211594215559),(1498,1026942225639637192),(1499,120410617782426),(1500,74962293209726508034818248),(1501,1103507267595632840),(1502,1026944424662982860),(1503,7084401006900703273116),(1504,564568668109027016408521334934),(1505,68916852369334729294020762),(1506,1121521666642092236),(1507,1026940026280837319),(1508,1026942225236975816),(1509,1067455377946534026),(1510,1026944424931451080),(1511,13872496542762007986201),(1512,7084382990303103352984),(1513,75264635363109006095352008),(1514,9298280542513307254996),(1515,139104060383445),(1516,990912329109119178),(1517,1121521666105114777),(1518,86446313656174570914635807),(1519,3579082729848245289008),(1520,8412683683694915035271),(1521,16617053857906804222948496783695994914),(1522,1094498968963555482),(1523,1139544861244612796),(1524,136905573990569),(1525,118211594494102),(1526,8966203116541158547657),(1527,1292581477406097430),(1528,157786428899416),(1529,3579082729845963309078),(1530,1288077324264357913),(1531,1094498968359362743),(1532,3394610777814538117142),(1533,37781330205426611837419534),(1534,127007620407462),(1535,1099011915513651410),(1536,1292566082363932698),(1537,1121520016703504534),(1538,1053963273782313164),(1539,1441220604597829661),(1540,4464634531777360658488),(1541,1080987620124303517),(1542,1085497268072095913),(1543,1121528813870252208),(1544,76171514204273961640591561),(1545,3579064714900986707990),(1546,1026944424662892697),(1547,132505110650929),(1548,113647919311233919278841905),(1549,86749319824808420141703193),(1550,1288072926217814033),(1551,3579064710499651502097),(1552,1288061931101593622),(1553,68916704768357243251392650),(1554,12765709902292852490266),(1555,3579082731499056414746),(1556,8043744303020015976651),(1557,1585329197751697487),(1558,2271877479334687806636249575604240),(1559,1103507267192979656),(1560,2066283061724846440470),(1561,9298244509318241714380),(1562,3247018808627060531226),(1563,1292583126337929242),(1564,1085494518957400233),(1565,1585320401054589001),(1566,120960977616923),(1567,228704928890968),(1568,777500098112323837167787278395),(1569,623996742166823858302160109778),(1570,3579082725447916797966),(1571,2271899778577775247328590166507564),(1572,37782916774043986845720624),(1573,4612172457769041354808),(1574,193528073035868),(1575,226513421869148),(1576,9187577559523492823249),(1577,69521647338553068435898568),(1578,8966176068551625236614),(1579,1288077325875011610),(1580,1121520017039089872),(1581,4612122915974116999197),(1582,118761685926023),(1583,12987593325159662755928),(1584,1012721393541574235948121702410),(1585,9335151504965538218172),(1586,130307229155533),(1587,1950088878576943126),(1588,921139219441970303187357958226),(1589,1139539913106366621),(1590,1121523315976634537),(1591,940931153109909574209830920251),(1592,1121523315976364201),(1593,1121529913046130869),(1594,1441220604597854256),(1595,226505905635416),(1596,3579082731499056414794),(1597,8560329705974331408583),(1598,1044962122311319752),(1599,1012672734756945604285477224482),(1600,1878069771875745852),(1601,123709823778905),(1602,1121530463808970968),(1603,4612172457219889520669),(1604,9187573055923462799573),(1605,1139547611231781084),(1606,9335119983616638746824),(1607,1139544311555875029),(1608,1121523865061171353),(1609,1711502556964552764),(1610,12765561280205473407007),(1611,1058466873409683661),(1612,76171477315282266889027794),(1613,1441218405574606873),(1614,4464634540575601393744),(1615,1139543212648169577),(1616,9187514500331140169928),(1617,1139547610493149365),(1618,9187514494833447813320),(1619,9335174032309725266120),(1620,1139544860908806325),(1621,1121530461929537689),(1622,3514715),(1623,986403780672577675),(1624,1139547609687875765),(1625,11437373169657520209951),(1626,626471110239484295984830455961),(1627,1139544861982810325),(1628,8486515702034347999432),(1629,1062978719844090060),(1630,207262304403512),(1631,1139544312227045589),(1632,1044962121573015718),(1633,132506990280809),(1634,132506990485703),(1635,9335151509363786260680),(1636,11806479223652350386201),(1637,29319698144468883111927833),(1638,76171514204266814009647305),(1639,986407080080089238),(1640,175933739245628),(1641,4464580488581832179760),(1642,72846488431799447537066040),(1643,810743601982406702),(1644,134156727500883),(1645,134156726722611),(1646,7084346957107501006992),(1647,2271899778577775247328590166507581),(1648,623997044324487282064988283088),(1649,1121520016703463627),(1650,8707921676811948867783),(1651,12765709898993713274909),(1652,1139544861915447469),(1653,1040449725516660871),(1654,9187573055923462873301),(1655,8412701696994047139994),(1656,238048629981240),(1657,76473450479742294387597524),(1658,1292583676697788442),(1659,1139545411738632373),(1660,157784281153592),(1661,626472622208501129054734942408),(1662,1139544311555596466),(1663,34758794281953104282992662),(1664,9335169527061367455956),(1665,1139544860908806301),(1666,76473561187229983676522696),(1667,76171182140359338062610634),(1668,113650833504979999760326712),(1669,1062978719844114637),(1670,132506990485680),(1671,11807001704442251190332),(1672,14020088512500852293692),(1673,9335137998015014060236),(1674,175933739245624),(1675,2271889873848535090615370251567138),(1676,12617969311018800898073),(1677,931039717331005828323848421448),(1678,207264452149336),(1679,34760196396652087829258319),(1680,1044962120432017577),(1681,1139536064882999453),(1682,9335115476166841434269),(1683,8265136760399987286172),(1684,1666456664415027250),(1685,1085496717980950733),(1686,123616834470152191827386402),(1687,36574286124867380446683161),(1688,1288077325875011598),(1689,9335169527061367455961),(1690,8929206035155875692742),(1691,940944446718682437742161002572),(1692,14610325769466728251436),(1693,1085494518957547718),(1694,1085494518957662409),(1695,1558361475721682970),(1696,846853145309220565352855535686),(1697,2434178864865468816033824912195636),(1698,1026942225639629000),(1699,517249969341432039186687935647780430217282),(1700,1121529913046393045),(1701,1058466873409224843),(1702,1058466873409249419),(1703,9298244509318241714379),(1704,1094493471136465043),(1705,9335137998015148269772),(1706,1085495067505270953),(1707,9187577559523157213353),(1708,940929335145896711482962829362),(1709,1585333595798167632),(1710,1044962120431968425),(1711,3039575),(1712,1121523315305160857),(1713,94909679945346522674585626),(1714,12618090910408166268950),(1715,12618090910408166268998),(1716,37783396492985339442855992),(1717,34759975017706601956188174),(1718,1562782060006162458),(1719,626472622208501129055070486728),(1720,1139547609419415733),(1721,27808651491856697866313753),(1722,76473745668182069678473425),(1723,284753715345052509613775331345),(1724,2066283061724846432270),(1725,72846340947973834312122568),(1726,544759813722661489263521185930),(1727,1121523865061171369),(1728,1135041812513890484),(1729,76171514204269013099806900),(1730,914325292021031050),(1731,12765561280206010277917),(1732,131953609793590),(1733,126456051933238),(1734,15704965174),(1735,12214255663),(1736,6863008519275973943350),(1737,3579064711051689263152),(1738,1013428126947156118),(1739,100067235717174),(1740,4612122915974116933661),(1741,9150404751430072582169),(1742,1441187618846277661),(1743,37782510941179012280967216),(1744,1094503917571096746),(1745,14020088505352482938909),(1746,126456051654710),(1747,15436529718),(1748,12214738998),(1749,1932106369059192849),(1750,128655074910262),(1751,123615100291544634567647238),(1752,117269494144196338226946082),(1753,4611978784841981575194),(1754,1026944424931295389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa581c4751605 0x24b26dbc26904d6 0x23226dcc92f0c8a 0x36ee4958011001e) (w 0x2caa6dec57d0de9 0x24b420285db04ba 0x24c432788fb0c96 0x176a6dfc4110c82)) (q (w 0x36fc4904dc184ba 0x39c1918b189b7f 0x1a4c2a8844e9b87 0x36ee0058dba889f) (w 0x1b342d88d0b1709 0x29ec3138d530bda 0x371e12d88fa9b8b 0x24b42d8864d0c36))) (q (q (w 0x3726334866f0bda 0x248c2a88d1f1241 0x18a45e28aad124e 0x24ac6e289371b92) (w 0x37164998d8d09da 0x2482227c4ed089d 0x2a946b3853308ae 0x122436f881b0f66)) (q (w 0x372603f892088af 0x60441a88a31ad6 0x115c2ac887f032e 0x30545de885b1246) (w 0x24dc349844f124e 0x24ac31186290c4e 0x113e4998d8d09da 0x249c43f81811145)))) (q (q (q (w 0x14e42a88559026e 0x1f7420b87070a66 0x16a40e980b30c32 0x135433c867d0046) (w 0x231c48f84891ace 0x239448e40238c0a 0x21fc28a819910b6 0x115e2a88559124e)) (q (w 0xc9401f80d90229 0xaac3a480df1222 0x121c16484eb0f2a 0x19e433d8483091a) (w 0x1d3c3b1872503a6 0x216c69b87eb0fda 0x24ac5de8515085a 0x13b449488c7123e))) (q (q (w 0x1a4c37186df0462 0x20d414b891c807f 0x1e54155846d06ca 0x19ec24684870592) (w 0x1d3c3b181d30cf2 0x166421a8d370fd6 0x1b7c371803f124e 0x2a5c011892308ae)) (q (w 0x1ecc5528b3f15ba 0x204c3c687310e22 0x1b0c40a880b101a 0x13b4494891f0d26) (w 0x24cc3298d8d0c0a 0x19bc13386690bbe 0x24d42278bb90b8a 0x8e6df892b1b8a))))) (q (q (q (q (w 0x1874490864f1b8d 0x24dc6a980f5087e 0x24d4227866f0046 0x8e6c6892b1b8a) (w 0xfe1cc8c751235 0x19bc1338287123a 0x247208ac64f11f6 0x1b841c983991b22)) (q (w 0x1e3456e81150c46 0x1a4c3618815101a 0x177c32788fb09da 0x354c56b80f4822b) (w 0xc966e086708557 0x454192444f8bda 0x113c49a82ab126e 0x192c327892d11f6))) (q (q (w 0x24cc01189251242 0x8e6c68dbf1256 0xaae26484c10d11 0xc962d68d2b07ae) (w 0x2bdc49082591b2d 0xaac1eb86290cde 0x8c6d385ad0bba 0x8e6c68dbf1256)) (q (w 0x8c227cda91261 0x115e1d088a28047 0x13b42a28121183e 0x307a392c64f11f6) (w 0x1c9449284570272 0x20d44958a0909da 0x24c4239892708ea 0x10f4577891b0c82)))) (q (q (q (w 0x193c47d8023088e 0x289c68f89328e4b 0x13b428685ed1246 0x1904498864b125a) (w 0x24ac6df872507ae 0x24cc1b28d108f2b 0xe645ff891d1236 0x2b743ca89350726)) (q (w 0x13b42a885990fa2 0x23ec325892d08be 0x2e1449b84c10c9e 0xf5c26486411262) (w 0x8c5048dbf0e4a 0x35dc49947959256 0x24b41d08bff1146 0x1fae32788fb0c96))) (q (q (w 0x249c49185511a3d 0x13b44958c151452 0x21411282a88fdb 0xeb40b8834503ee) (w 0x1e343a2871118ea 0x246c2cf83650fb2 0xe841cc891d1146 0x247c2a181210726)) (q (w 0x193c47d8929118e 0x13245c28937124e 0x192c49683251266 0xf5c26086411262) (w 0x24ac5048dbf0e4a 0x1694276802308be 0x1fac41a42a98046 0x305423d892310b6)))))) (q (q (q (q (q (w 0x190449884ed177a 0x36fc1eb84c10992 0x1e5449343259256 0xaa44928023064a) (w 0x16b415540238e4a 0x12245f78a168553 0x36340118920864b 0x1c96223861c8047)) (q (w 0x24d442d8cc91239 0x1fae12d866e8f2b 0x30544918a9f10b5 0xf64276892b177a) (w 0x15442cd480d8046 0x244630486e091cb 0x2a2a54fc4c71759 0x33429f4a8b8d26))) (q (q (w 0x1bd449b4bad8a8a 0x33261c386f297df 0x2f12583c0e7160d 0x2fba28ec51d09ce) (w 0x1e341d78c7506ba 0x247448d859f0fb2 0x10f4133828715de 0x1dcc335845f1412)) (q (w 0x193c47d84ed0c52 0x24b42f6851d124e 0x24bc32089310c96 0x2bbe49589210c8e) (w 0x249c22f8ccb08ad 0x228c2348cca97df 0x19c414483a1106a 0x2ab442d892317de)))) (q (q (q (w 0x14744938aef17b6 0xf64276892b0bda 0x24b4323892f0046 0x23ec32089310c96) (w 0xfa577c9210c9e 0x11a42cf87d90f1a 0xa1c144891d106a 0x24dc338803f84ce)) (q (w 0x191c49784ed14f6 0x193c47d86411262 0xe646be4bef9242 0x24940038009031e) (w 0x216c51487ed07da 0x24cc34986c70646 0x24bc01184ed0552 0x24d4325892d0c8e))) (q (q (w 0xf5c26084c715de 0x193c47d892b1b7e 0x13b42cf8a2d1242 0x131c2648b85126e) (w 0x1904498892b07ae 0x117c4908647125e 0x5ac2cb8dbf08fe 0x1fb41c9891c8fdb)) (q (w 0x248432788fb17de 0x332e0ef85d697df 0x193c47d8bef08ad 0x1fb448e44579242) (w 0x23ec1d083931146 0x24ca3f6c9210c9e 0x192c4968bff022a 0x115c2608aef126a))))) (q (q (q (q (w 0x131c2648b85126e 0x24c44958dbf07ae 0x2484323892f0c82 0xd946b441158fda) (w 0x1fb6314866e88af 0x191c49786411262 0x173412d861a97df 0x2fbc01f893714f6)) (q (w 0x193c47d864b125a 0x24bc32089310c52 0x2b6c67d4bef8c8e 0xfe495803f126e) (w 0x10f401f8ce50cd5 0x8c5f7892b1412 0x2bbc08a83d10c52 0x1904498864f11f6))) (q (q (w 0x191c497864b125a 0xfe2768dbf1242 0x18742e6825b0cd5 0x1ecc40641158c32) (w 0x19a463a843d0f06 0x186c69985cd126e 0x8c133825b15ee 0x192c4968647125e)) (q (w 0x24c401f892715de 0x24741d088a30c82 0x23ec1cc891b0726 0x11725f7c9210c9e) (w 0x20d43dc807f0f4a 0x117c21e847b101a 0xe844518bef0cde 0x193c47d802307b2)))) (q (q (q (w 0x1904498803f124e 0x23ec08a84171242 0x24b432089310c9e 0x2484323892f0c96) (w 0x24ac08a8d450046 0x191c49780231b7e 0x193c47d864b125a 0x8e49086411262)) (q (w 0x247448d832308ad 0x216c49983930732 0xf5c60a89370552 0x249c01186290c4e) (w 0x23ec5778935007e 0x193c497892d1262 0x2484323864b0c82 0x8e276892b1b7e))) (q (q (w 0x7b201fc92b1b75 0x16b46834115840a 0x10441eb41ed95b6 0x16b41548b9d0f73) (w 0x232453185e6901b 0xacc353868a95df 0x305611d866e97df 0x150a672c12702e1)) (q (w 0x2c243684cfb95ae 0x341e152867a9613 0xc3433c8b5105e9 0x347e36886d70d22) (w 0x34ce27080c909d1 0x34de0e382811649 0x2f0a6bbc43d08fd 0x2dac1d74bc3976e))))))) (q (q (q (q (q (q (w 0x2e3e18a8b8e9afb 0x6d2560cac10761 0x130c48c4d91818e 0xaf248cc5490a8a) (w 0x1a3c3448da985b6 0x139420283ee9b77 0x12843474dbf89d6 0x1a2416d868e9b8b)) (q (w 0xaf43474dc78942 0x2b026e5c4a11b8e 0x8140f54ac1862a 0xf946e6c5d50bba) (w 0x18845e586189b9f 0x374620885da9797 0x374e2728beb1785 0x16326eac3e507ad))) (q (q (w 0x375e37986f10892 0x19f26eccb3d0cf9 0x2ca44ef4ddb854a 0x377e15282f09bbb) (w 0x37861e085b516b5 0x378e208840709d1 0x2fa416e83b90671 0xc42ee43b98daa)) (q (w 0xf945e1402f805e 0x13a25e1c4eb09ca 0x9b463a4de587ca 0x12ae26184aa9bcf) (w 0x37a61eb849b19f5 0x29da6f5c5ed0bad 0x1a45ad4ded9656 0x3440ac406780ce)))) (q (q (q (w 0x17dc33440698256 0x186c31788188257 0x29a416a85bf06aa 0x37be36a8be90da2) (w 0x170429d8aad1061 0xd2430d86210de6 0x1a8c344868b06aa 0x7443dc86d29be3)) (q (w 0x37c43dcc2bd14d2 0x1a2c34480cf1bde 0xd3c15e4def8d46 0x1bc421f82d70c3e) (w 0x1bc21a7c62d0dde 0x16fc40c862f06fa 0x2fa43688a6905aa 0xaac6f7461f8daa))) (q (q (w 0x1a24067834f0c3e 0x18ea1a7c6a30d16 0xce40e382070ce2 0xf5c52584110da6) (w 0x186c31085c117b6 0x1ee41aa8bef071e 0x1a2c34480cf069e 0x1104310461f8556)) (q (w 0x1fc5fd47b98c36 0x253445d896713f6 0x36ca6f7c9911096 0x190441e899704f6) (w 0x37ce320893c9be3 0x37bc6f98df115d1 0x373426d83ec9bdf 0x37ba6f8c007043a))))) (q (q (q (q (w 0xac053820f0536 0x1514090802f04b6 0x6cc0f385dd0fe6 0xaf40e682210742) (w 0x8841c980cf06aa 0x113431485ff1be2 0xf2c22484470882 0xd5415e81cd0392)) (q (w 0x17fa017c0cf0f72 0x96c130866f0bba 0x10f4418822109b6 0xbc30c8421084a) (w 0x29a40e481cd0da6 0xf2c3dc8355057a 0x1a24067834f0c3e 0x20b2017c2ab0d16))) (q (q (w 0x20f22ffc0810116 0x17fe2ff88ab00fa 0x2eaa30fc0f309a9 0x4944434bab8842) (w 0x22526f7c93d1156 0x37c64a688bb024a 0x37ce4e38641130d 0x37326fac62b0c35)) (q (w 0x37de214800707da 0xf5c6a4849b0732 0x18843dc8df517a6 0xb5440c8a69042e) (w 0x1b442df8be90daa 0x1a2c34480cf005e 0x3526079876c97a7 0x33c53483991415)))) (q (q (q (w 0x2f4c2f9868b0d12 0x206453482171bea 0x16fc5f486d505aa 0x1a24067802f0da2) (w 0x22c453402f8d16 0x2c3cf4bd392ae 0x23323cfc9db001e 0x444a3800f0016)) (q (w 0x2c0078780919b 0x37e645a8011116a 0x1bd437884cb0d75 0x3c00888d09bf7) (w 0x23126fec9610016 0x2d4a6ffc68b165e 0x19ac3388e01888e 0x2e463498b909c07))) (q (q (w 0xfb268ecd1d0d8d 0x16b42ee4e0582ce 0x38262d685d69c0f 0x1aea705c4c30951) (w 0x230c3774b9f973e 0x3836317861a9187 0x2e7c35c4e0f842a 0x11a423789908d73)) (q (w 0x15442a9889a973f 0x384e5ac86709c23 0x38564a185531101 0x36fa70bc6270cd5) (w 0x158c4de4e19894a 0x264a708ce111116 0x1a8c3784ba39746 0x1df656e877c9c37)))))) (q (q (q (q (q (w 0x164a66cc69119b1 0x2cd270ec3cb079a 0x31740854b359c22 0x8e46fc4e1189ca) (w 0xa141408df89c3f 0x2ac456b858c9c43 0x388e2658d23088a 0x11fa712c2151be9)) (q (w 0x81c3354e2787a2 0xaac52785a69c53 0x17542018b229c57 0x37e2716c5fb0bae) (w 0xd32717c28f052a 0x37e2718c3cd16b2 0x19a433886350402 0x189c67b8b849c67))) (q (q (w 0x1bc471186f499ef 0x38d62f6866a9c47 0xa0471bc64f1141 0x38e631a8d0d1156) (w 0x33ea71dc64f1155 0x23c214800902a6 0x2cdc2e7826500ba 0xe241be82371bea)) (q (w 0x11cc711823b0cd6 0x2d643578d37098a 0x228471c8ab10dde 0x2c3445a86351c76) (w 0x388c1c18389034e 0x69e45a86351c72 0x2cda71ec4f51939 0x2a945868537082e)))) (q (q (q (w 0x154c097859d0f9e 0x390603081529c7f 0x215424c853f19f6 0x327427a8505115a) (w 0x22fc45a866b0bbe 0x15cc37784c50d22 0xf5c71f88af0602 0x69c23d84751162)) (q (w 0xe2411d88a510f2 0x117c71c8e2306fa 0x1bc20d3c635116a 0x22da71cc6b106f6) (w 0x390e6428e3f8c8a 0x22e4298858d098e 0x22c2722c1570b2e 0x22bc43c8e451562))) (q (q (w 0x19c42fb8ad71a46 0x32c422486b1116a 0x390a722ce390c4e 0x166a721c8b51412) (w 0xc3419788a71432 0x1ac436886d309da 0x148c3684a198a96 0x198c50c88b11562)) (q (w 0x22e47218e4504ce 0x1ac46588e390c4e 0x1b9c7144523916a 0x32c62fc8be90dae) (w 0x22d450485f91aa9 0x1b4c37386689c73 0x22d46588a091c72 0x191445c4cb18bf2))))) (q (q (q (q (w 0x390e1bf81a29c73 0x167a722cb590b4d 0xeb43c58a9700ee 0xccc103835d114e) (w 0x17e436986f3061a 0x2a5c62f407789da 0xd746874c5f8f16 0x2cac1eb4d0f8dea)) (q (w 0x19244504e47916a 0x18cc45c8e471c42 0x317c6874e218c4e 0x1dc35784ed1c42) (w 0x229a03bc5f91962 0x390a03bc077071e 0x19cc37a83791c5e 0x2f1429384730c66))) (q (q (w 0x17e445a80771162 0x175c58540779962 0x1b5c35182030b56 0x1dc1bccb1d17d2) (w 0x1de2918df90bf2 0xde2291c5d71c7d 0x1ac436843798bf2 0xfdc27b84908ce7)) (q (w 0x166c152843701aa 0x1a40ad81590b3a 0x1cdc54b83431b0e 0x1e143c58a39154a) (w 0xd8c09783ad0f06 0x2b5c69188af10f2 0x318c45886f30a96 0xc9c45388551146)))) (q (q (q (w 0xc3416e832f0662 0x1ac445988a9116a 0x189c37840698bee 0x317e5c28e389167) (w 0x1ac433980690da9 0x1dc45283791bf2 0x22d444f8bc480d3 0x22dc3668c5e86f3)) (q (w 0x2d8c27146738bda 0x18cc3788381114e 0x131c457887907ae 0x19cc56b8d231412) (w 0x1b346fc83791162 0x229445a85f90bee 0x1de03484ed00ee 0x28621bcc6ed0cd1))) (q (q (w 0x2f14458867104ce 0x1bc445a8a090c66 0x22d450486b106f2 0xde46588df886f3) (w 0x148a1bcc07700d2 0x355c35185ab1c66 0x167a291ca7b1172 0xd745ac88b1156a)) (q (w 0x13b445a8e2317ae 0x1994453840b08be 0x199629182670526 0x1f643c68b450759) (w 0xccc36946738b3e 0x1bcc1ae8673114e 0x2f141eb88b10d5e 0x22d4332866b0c66)))))))) (q (q (q (q (q (q (q (w 0x148c205845f09da 0xde403b80691bf2 0x148e35886ee80d3 0x1ac437982dd0da5) (w 0x1a603b837900d2 0x14da03bc60f0a6d 0x11e41eb43798836 0x19ce0a385428ccb)) (q (w 0x12b469a800907dd 0x16b417c802e87df 0x227e2bb86ee85f3 0x22ba50cc6431141) (w 0x10145134b458aa2 0x345e54b638822 0x317e0f081df057a 0x1a3c3538c551bf2))) (q (q (w 0x175a631c5ad0d12 0x190c45d4cb18bea 0x17c462f85d69a1f 0x7b411c8c551bf2) (w 0x317e2d68adb0c42 0x90c120816910f1 0x2304311863b190e 0x85430185249aaf)) (q (w 0x17c45724e21838e 0x37e411081df0bae 0x3262717c0630b5a 0x1edc21486f507a2) (w 0x149420383ed1786 0x38bc0e38237042a 0xad415c80cb018e 0x16b445a8009019e)))) (q (q (q (w 0x37e2717c0630c2a 0x17c437a866f0476 0x71c1ce82209c67 0xaf471986031c7f) (w 0x1fcc64c88310d56 0x1edc21483d1087a 0xfac63e8615116a 0x18c717878107d2)) (q (w 0x85471b47f38b5a 0x1ab415e8e3f1bf2 0x10841eb849b0d12 0x38bc3c083e90fe6) (w 0x18c45585ad116a 0xcf43278a568fe7 0x12a23f9c8ab0fe6 0x1e02717c3ed0012))) (q (q (w 0x38ba719c3eb094a 0x1e0271fc3d70842 0xf2c1f48cbb094e 0x1a3c5978e331c7e) (w 0x22d430a80630fe6 0x109c3c047f38b5a 0x30a66148e43894e 0x3264723c62715c9)) (q (w 0xf341f283e91852 0x1fcc3dc861b116a 0x2f0c1f64e498b5a 0x392e00480cb018e) (w 0x31f40e38df50c05 0x392c3c083eb0fb6 0x126c34486ad0d52 0xf5c597861b084e))))) (q (q (q (q (w 0x22d43f987b91c92 0xadc2924e4b8b5a 0x180c6ab88a50732 0x293c30d8df91bea) (w 0x22d43dc83d7165e 0x77c71b42b78b5a 0x71c31d85f10bae 0x1a2435684cd056e)) (q (w 0x1841f68497191e 0x392c4578429000e 0x186c3dc8e4907ae 0x16b445a84170fe6) (w 0x1ab462f42b79156 0x2cbc24b8c8f0d12 0x38da3f9c5ad07a2 0xadc31088ab043a))) (q (q (w 0x323464c4c5f8b5a 0x22d41f58e330fe6 0x1fce15b8adb0b5a 0xf5c717862d1931) (w 0x15446254c8d8b5a 0xe4c18d88b1114e 0x228c08f88551c56 0xb5416c88a50442)) (q (w 0x1f6c33082b30562 0x8e431188c103da 0xaa41e8862115b6 0x323472385ad165e) (w 0x31f41f6802b006a 0x22d44578c5f0fe6 0xadc56d88bf0b5a 0x1ab435487da9897)))) (q (q (q (w 0x32361e8849b0d12 0x32341eb8d2b15c9 0x2b6c11c88b507da 0x312c2d682b70c42) (w 0x2ea402f87f2991b 0xadc3108c4b191a 0x1b9c2a347f38b5a 0x1a243478c990196)) (q (w 0x13ec4784547894e 0x30c08f88551897 0xaec34784830192 0x7840ef88a31796) (w 0x8e43558df90406 0x1a442d6862115b6 0x7941cb8bca991b 0x215427d88f11146))) (q (q (w 0x120c06480c3023e 0x1a446468c99118a 0x317c3c085471062 0xfa42048167115a) (w 0x1fcc1e6840507ca 0x22d445f82b715b6 0x31b46fc40c38b5a 0x2b6c3108239056f)) (q (w 0xf2c20283e91852 0x30c35386a50b5a 0x2b6c2fa8e1e8813 0xf5c71f8c7d0f72) (w 0x16b445a8e330812 0x102606186a70d4a 0x17d42eb803718c5 0x16b456d82391bf2)))))) (q (q (q (q (q (w 0xae43c045478186 0x1fce2eb8525006e 0x10f4220877315c9 0x22d41eb87b90a8e) (w 0x16b406186a70d4a 0x1fcc7128ae48a8f 0x17cc15b85ad038e 0x10243478547080a)) (q (w 0xade06185ad0d4e 0x1e041f48b1b18f9 0x1a243458e33019e 0xade06185ad056e) (w 0x37e410c8df515c9 0x30c15b82b118e2 0xe641ac44098b5a 0xf5c20285f306b3))) (q (q (w 0x1a9c15e8c550f72 0x1c2d688b50d4a 0x102406182b7001a 0x30c2d68409005e) (w 0xf5c1f28c288813 0x1c45a86210f72 0x1024597868f056e 0x2cac63645478b5a)) (q (w 0x804572862907ae 0x2b6c6fc85f50bae 0x1a9c2a380630432 0xadc204868b165e) (w 0x30e2d688b50186 0xade31485ef07ad 0xadc30183cb03d9 0x2cbc35384098d56)))) (q (q (q (w 0x37346fc82b10d16 0x18c10e821915b6 0x177410288b5000e 0x8660618a270b5a) (w 0x88406781e70f01 0x1a9c5f786890d16 0x1e040f382208a8f 0x1a2434580cf0566)) (q (w 0x1fcc35684088fe7 0x8e430a8df90a8e 0x16b42ee8205116a 0x102610c80c3144e) (w 0x23160f283970441 0x21e2478ce3b1141 0x14cc09785511526 0x2abc4584a938a72))) (q (q (w 0x1b0c36284f5062e 0x215454987c5143a 0x129445788ad1896 0x79c52b87811c86) (w 0x231445188f1048e 0x1aac64c88c10906 0x1fcc45f86910d5a 0x177445a81cd0a8e)) (q (w 0x30c51385df0b5a 0x102456d84170432 0x1fce3fa87808a8f 0x17b468747f5819e) (w 0x1fd43458b2f0d7e 0x85c10a88a10432 0x8142a38df90db6 0x30c51385ad0bba))))) (q (q (q (q (w 0x2415c8dcc8feb 0x1bd23f9c5dd0fe6 0x69c3374a578a96 0x1fd44608d0f034f) (w 0x85c45087f30d1e 0x151c6fc8235042a 0x177410282190812 0x8660618a270b5a)) (q (w 0x16b410c8e470c35 0x7941cc82bc8813 0x1a2c2a3ca19039a 0x81430183cd0d7e) (w 0x22ec0618a270bba 0x10243dc863b039a 0x1fce2d682190c36 0x17cc1eb8547165d))) (q (q (w 0x22d445d863b0fe6 0x186c06185dd144e 0x10242d682190f72 0x16403081688a8f) (w 0x21e46fb81e70f02 0x125c24d88af190e 0xb5c16c8689114a 0x2cbc35682b10566)) (q (w 0x37d415b8df9149e 0x102446085470bde 0x289c2ee8205116a 0x188420b87b90186) (w 0x16b410c861b0c46 0x37e415a8b2e80c3 0x81445a8df5056e 0x186c0618a270bba)))) (q (q (q (w 0xace03085ad0432 0x10261e686a5148d 0x102464c85f307ad 0xad43448df90c5e) (w 0x177410288b5019e 0x1ee430d80c3144e 0xacc03085ad0432 0x37e431786be80c3)) (q (w 0x734355863a8813 0x2cbc1eb85f30812 0x1ee415980610d16 0x177410282190c36) (w 0x22d42d680c3144e 0x30e18484e880c3 0x86669183890df1 0xace4a884fb10b9))) (q (q (w 0x102649a84fb10b5 0x21a22a3c40d0c05 0x272a3f9c4f509f6 0x1fce3f9887509ee) (w 0x1fd64cd850510c9 0xb02450c50510a9 0xb0616d8685019e 0x1fce3f987f51351)) (q (w 0x1fd643184f71305 0x2bc245aca950dc1 0x361a50cc4e1080e 0x1ba549c483195a) (w 0x11ec2ff406f889a 0x31c1828da8952b 0xaac24b84e50d12 0x18445e4aaf965e))))))) (q (q (q (q (q (q (w 0x1b4c2648dec9637 0x1bd25f7c6d71c06 0xa4401f4c298c5a 0x22c490428b8516) (w 0x1ad635a83d68523 0x388c37984471775 0x2a7a5ddc40b1412 0xf442954a9f8a22)) (q (w 0x1646c24c558796 0x317e3548cb680b3 0x1baa40cc0111031 0x143c65a46eb8b7a) (w 0x30461e78c1098c7 0xada643c1af1bc1 0x2c8464c42b78b82 0x12461df8490991b))) (q (q (w 0x86264cc5bb1a85 0x16dc2f24219839e 0xc2e462830a8bcb 0x34da462c58718c5) (w 0xf2c0ae4c63839e 0x1c0438d808c82bb 0x23364a388cc8e37 0x1afe59786bf0d15)) (q (w 0x32d6003800902a5 0x4fa65bc2891c25 0x152c2a14d0f86ea 0x289c2d68c7a9a6f) (w 0xdc2e8811498f7 0x265c2348850822b 0x20ac23488869a87 0x355e21e84289057)))) (q (q (q (w 0xf4c6c2c5c11975 0x17043354da98b7a 0x59c3014de18b7e 0x2a8c6884ded8bae) (w 0xdb434981fc9bef 0x1864031822083fb 0x1ec04e4e1f8c36 0x38ce17186d280f7)) (q (w 0x11ae420846b130d 0x18ea71bc36d1a21 0x1f3271fc61b0f72 0x277c005800f0022) (w 0x381670285dc8f9b 0x390e4d386931355 0x13920d3c635034d 0x3140854e47898a))) (q (q (w 0x339c55186e29c93 0x1c622680709547 0x113631a86b900d9 0x6da725c5831779) (w 0x16f4005800f0022 0x393e00881b09c9b 0x27da728c4c50d79 0x26ea729c9fb0d26)) (q (w 0x1dfa72ac8990ab2 0x1a4c49a477f8e96 0x396620489229caf 0x56406880d300cd) (w 0x128434440d182b6 0x39762508c5c9cb7 0x32ba72fc1470a89 0x10145da4caf884e))))) (q (q (q (q (w 0x176a5dac4e509d6 0x131c36a4e6187d6 0x102c36b4e638d5e 0x1fec33d4e65881a) (w 0x34de2418d369ccf 0x1b8a734c1e11c09 0x166a66cc53519b2 0x18445c4a8b9516)) (q (w 0x360436b4e6b917a 0x39be15282f29cdb 0x393245ac8b50cf5 0x2ea2195c3270656) (w 0x215a02fc05f00c6 0x2c435800f0022 0x37641a34e7190d6 0x151429f81210906))) (q (q (w 0x3c00587d69bb3 0x6ca3ebc9d50022 0x2352739c0110016 0x262c008800f0016) (w 0x1b4c374866a9ceb 0x1b5c5dd86709cef 0x72c14985f91777 0x1b046ee8bba9cf3)) (q (w 0x18cc711866e9777 0xf5a73dc6af07ae 0x1bc437986331cc6 0x37745dd85f71cf6) (w 0x198c3694bbb8d82 0x19244f246638de2 0x4944454e638c9a 0x39f60b88a611cf7)))) (q (q (q (w 0x2eea73fc6490fad 0x17b429246638cc6 0x6cc5bf8e7e9d03 0x44007800b19ae) (w 0x198c2e186b11c9a 0x2eec1468e790726 0x2eee1c98cd68cc7 0x6cc5bf87d70c92)) (q (w 0x44007800b1c9a 0xe041c186c11bba 0x1ff439f4cd78cc6 0x84409288929bbb) (w 0x1cf43ba83410686 0x1a8c3694e799cfa 0x198c2fc8e769cff 0x26b2149ccd70526))) (q (q (w 0x2632331c9870836 0x4e473d4cd78c8e 0x39ee32289489cef 0x2eea741c41b17f1) (w 0xa4c199832f0c6a 0x189c31a87d70c92 0x3a161498333065e 0x2742743c64d0f39)) (q (w 0x3a1c0058e898c9a 0x3a1e1498333065e 0xccc7438e89001d 0x42743c293065e) (w 0xcbc1998e871d12 0xca41238e810526 0xa4c19783331c9a 0xa4c199832f1776)))))) (q (q (q (q (q (w 0x19ac367806c8653 0xca41c1828d0526 0x39443242939d0a 0x2c470432981e6) (w 0x21e2367c00f0022 0x2202470c12f0272 0x39c4914bbb824e 0x4a742c32910b6)) (q (w 0x27043674013801e 0x44005879c8d9f 0x1e7a3cec9d1001e 0x1f4530479f8022) (w 0x3a262508dd29d0f 0x3a2e20384111565 0x3a36201840b1565 0x293c55985cd1431))) (q (q (w 0x2ea474583d71a8a 0x2ea62508543176e 0x24226a2c0f305e9 0x36442724e8f824a) (w 0x383610b8e0c9d23 0x84a749c3150759 0x3a561a0834300a6 0x1c19883270215)) (q (w 0x193c4c34e97801a 0x3a6e1fe85ea9d33 0x3a76136807d1631 0x10a6edc4891bb5) (w 0x1b4204fc40f013e 0x263a207c5c30b7e 0xaf274fc64f0c92 0x15645514ea1801a)))) (q (q (q (w 0x35b429b4aa386ea 0x248c7428cfe9d47 0x268c31e89a49d4b 0x3aa663586351d4f) (w 0x1e62755c7ef0c49 0xdbc63f4ead8ab6 0x157c2ad879a98ff 0x3ac621386209d5f)) (q (w 0x3ab261dc5011875 0x7c40ee4ead8abe 0x3ad656a83ac9d67 0x77275bc18f107d) (w 0x377c0108e950376 0x28e455c8e6f054a 0x3aee01081dc9d73 0x3af618c83110e15))) (q (q (w 0x19e2510c6911441 0x37c0b74ebf8906 0x269c7218d069d83 0x3b162d689a09d87) (w 0x7725a5cb4b0dc1 0x3b1e01087030ea6 0x260a764c21515ed 0x73435f4ecb8c82)) (q (w 0x3b3e32789829d9b 0x268a768c6451341 0x191c4c14ed38c8a 0x3b5e0c9899a9dab) (w 0x1b4a76cc1350df5 0x1fb44d24edb8bda 0x2f6c2cf845f0cbe 0x2b5413386d509da))))) (q (q (q (q (w 0x2a5c4cf8a75075e 0x1e0c74988650ef6 0x25641b283411472 0x149c36a47ed9246) (w 0x21943f68ed69dbb 0xd0451c87831d26 0x25641b289a7054a 0x2c7a76fc9a31246)) (q (w 0x3b864d1868b0b5a 0x3bc17a801d02e5 0x2ae451c83451b5e 0x14043c18eaf0e76) (w 0x2b5460483ad027e 0x235c4ce89711352 0x3b8e4ac83651246 0x16b4658c1df1961))) (q (q (w 0x1a9c3ea8b1f1dcb 0x83c77086911dc6 0x34e2771c9a3042a 0x19642af8d398e92) (w 0x1a4437086e3045e 0x1e0c40d87ed075e 0x28e41868313061e 0x269c152834114ea)) (q (w 0x248c46b899d1dc6 0x268c107895906ca 0x2d6415b866e9dc7 0x98412d85d71bda) (w 0x268c4cf8b1f0b5a 0x3b9e0e486a70d5a 0x2c7c2d68ee50d7d 0x85436d8ee70faa)))) (q (q (q (w 0x22b4771899b1dc2 0x3ad44ac4ee19346 0x3ad41988edc9d6b 0x3ad42938be89dcf) (w 0x28e43c18e9310ca 0xd944d382a50682 0x1f52774c92312b2 0x3a4c4328ee91dce)) (q (w 0xa941a08a390f06 0x248c4ac8365134e 0x2c0432c83ae9dcf 0x16a41308eb50bae) (w 0x3b9c348867b0dc2 0x1e0c40d8b1f0b8a 0xd043bb8a390ffa 0x266c77089a7054a))) (q (q (w 0x25641b289231dc6 0x268c10a820f115a 0x3b8623d866e9d6b 0x3ad649f8ed51d69) (w 0x3092771c54b027d 0x99c1d54ee78272 0x2094201878d0ce2 0xf5c15b86e1144e)) (q (w 0x18a43458b2f0d22 0xd9457b85ad0c46 0x38fa774c99f163e 0x3ba44d28a451d9a) (w 0x29164ac86db15aa 0x260c766c6411349 0x1a9c3ea862b1dd3 0x2bdc2d68ee5005e))))))))) (q (q (q (q (q (q (q (q (w 0x29164d18a45163e 0x840e98daf0fbd 0x299c73783431d86 0x25c455c8a39167e) (w 0xa941b286db11ae 0x19646234ec3934e 0x8bc25b83fd0872 0x1b1c3628d110dc2)) (q (w 0x1e0c405881b0756 0x26a456a8e431d86 0xd9436d899d12e2 0xeae49189a712b2) (w 0x3ae2721c48f0cfd 0x14c38387550eb6 0xd041a1802101d6 0x2ae451c82f11cde))) (q (q (w 0x235c4b88b55054a 0x2c7c2e289a706ca 0x18a4210861c9d73 0x15445ed89991d87) (w 0x267c2f6842b0dae 0x2c02775c3651dd2 0x266c29386d71d96 0xc3418a88651dd6)) (q (w 0x2c7c2e283ab1d72 0xeae49189a312b2 0x3b541238a45115a 0x1ec434c848e948b) (w 0x4e46d7867b0cfe 0xd0c07580ef0c1a 0x28e459f8e6f0682 0xd941d687831572)))) (q (q (q (w 0x974701448f854a 0x1b5c2eb8d81039a 0xc3456a8b011db6 0x25c431e89a5091e) (w 0x269c4ac86db11ae 0x171430285ab1246 0x3ad4522448f9da2 0x19c04d4699927e)) (q (w 0x1a3c59784a880cf 0x1a661d08698948b 0x182e372860b0a6d 0x285a34cc3930d31) (w 0x2d626c0c55117e2 0x2be466c4eb599da 0x12fc64c4cd995ba 0x564371843507ee))) (q (q (w 0x158c2cd86e50b3a 0x10bc303841e9d73 0x3ac077845900a2 0x2984612859d0dca) (w 0x32b454b881b142e 0xd0c3bd8a390e86 0x2c7a20fc5510272 0x356431189a315ee)) (q (w 0x1626acc3650dca 0xb5c16c81690142 0x245c2a282bd039a 0x2b7412d8d590a96) (w 0x4e44cc81210f0a 0x28e41a181251112 0xd9413383af0f06 0x24fc34c829b12b2))))) (q (q (q (q (w 0x28624788ac80b3 0xd0402c820f0756 0x99c1d787831472 0xd9434c829b048e) (w 0x166456893f12b2 0x17bc51384030ce1 0x4846958be507ae 0x268c4d28bfb0b5a)) (q (w 0x2c7c323864100fe 0x20fc20f89991306 0x267c0c9818f1336 0xd9414d892311ae) (w 0x2c0216cc93f12b2 0x2c7c36b827b0b8a 0x266c0ce8527107e 0x2b5418b830f1d72))) (q (q (w 0x206c1d683af061a 0x28e439c8a970f06 0x222409283430ef6 0xa6c491897105b2) (w 0x19d449f895906ca 0x21947428b8e85b3 0x9cc5ad441f9246 0xebc0758313061e)) (q (w 0x1d0c3c1816f075a 0x1dec51c807900ea 0x123e1b2834317f6 0x22b420f805905b1) (w 0x1a6414d895906ca 0x1fb44d14059927e 0xb640ce899a85b3 0x2224092848f107e)))) (q (q (q (w 0xb541d5820f1dbe 0x16415f80a105b6 0x235c4ce8971083e 0x1a6414d82471246) (w 0x22b449f895906ca 0x28607786fa80b3 0x16216cc20f04c9 0xfdc3c840598742)) (q (w 0x11c25f80ab0036 0x166c2ce86e3086e 0x56c0ac817102de 0x1ce43a18a971036) (w 0x158c1a1877b1472 0x162055c36d024a 0x38244d040598726 0x269431e863f1346))) (q (q (w 0xeae14282090402 0x10de1c383890fa9 0x385a247c5f91349 0x2a6c1d846998be2) (w 0x3434691446f88de 0x3b223f6c6350dea 0x18fc4d189a10c5e 0x267c3f689a50c7a)) (q (w 0x2b543488b5c971f 0x322c377866b1352 0x2a9469f868c96bb 0x26641d881390f06) (w 0xb9c2a5857b061a 0x1f5435580db0de6 0xeac21b82670502 0x12c4217849081b7)))))) (q (q (q (q (q (w 0x77c2d6816685cf 0x3b340464d3f9342 0x23612380910512 0x19ba6accd0d15ad) (w 0x2f6c3138b85088a 0x2bd42f686d50b5e 0xc3456a8e7f0d46 0xeac21b4eb9933e)) (q (w 0x26a2765c9ab1d93 0x1bcc34886a316be 0x285c4cc857b1d96 0x1e0c3c3873b143a) (w 0xc544d5899b0762 0xeac3ea4ecb84ce 0x1bd4379823f0d56 0x26ac76585851d92))) (q (q (w 0x2422765c9231d93 0x4941d487830e76 0x99c765888906c6 0xea64918315115a) (w 0xd8c18a8cf91d1d 0x1cec3c18e929d97 0x2bd46f64ecd9212 0x18fc4d189a10b5a)) (q (w 0xeac06d89a50c7a 0x1644d5893f04ba 0x268a06dc8ad12b2 0x1a2c30883ab9daa) (w 0x332c4d04ed18dde 0x1b144d285df0bc2 0x1ba434089a916ba 0x150c76886910d46)))) (q (q (q (w 0x48409c89990a8a 0x269470b8ed28bc3 0x77c10289a10c7e 0xb6603982d896bb) (w 0x28e439d8171068a 0x17842bd89989da3 0x1e1c50e8ed10272 0x2d744ac83ad0f06)) (q (w 0x17d452145e1886e 0x2b5475c8e7f134a 0x178621b85e1061a 0x150c34085d7163d) (w 0x3b4409081391332 0x1f543628b5d0bbe 0x1a4435186ab1352 0x3ac1734a438de6))) (q (q (w 0x4e450b8535192a 0x166c2ce899907e2 0x290c2a5857b1a46 0x1cec5528a1d152e) (w 0xeb43c187870f16 0x2e3c33a899f133a 0x1bcc2948d2285cf 0xc3456a86a30daa)) (q (w 0x248c4cf85e105ce 0x2ff44d042e792b2 0x268c2fd86450ce2 0x267c319862707ae) (w 0x34fc61483d68bc3 0x269431e863f1346 0x1aac3ea8b5d0bc2 0x267c37986f50d52))))) (q (q (q (q (w 0x167404a8eb69487 0x1d143e783b102e2 0x3b4e3e48aa50f1a 0x18f431f8d3f1345) (w 0x1b9c3ea8d0d134a 0x1b5456a4d3f8d56 0x14d42768ed3061a 0x34fc3468483184e)) (q (w 0x15ec69189990272 0xd745c78a430a96 0x3b5c4ac899f05ce 0x26ac456893f01b6) (w 0x3b2445640db80b2 0x171458f42e79246 0x1c1c3aa81dd1a7f 0x29b417a8135003a))) (q (q (w 0xa8c39d8ab91da2 0x107c0f78b5d0f06 0x25c41ae84371d26 0x26ac123893f11ae) (w 0x219418a8e8500b2 0x2e3c5214ec99246 0x1644d58ec91487 0x21944568e8505ce)) (q (w 0x1fca173c93f00b2 0x14d42cd8483150a 0x1cf439d8af90f9e 0x26644cd8139142e) (w 0xb9c2a5857b0b0a 0x256449f80db1d0a 0x36e02c89ab115a 0xeaa173c5531b0d)))) (q (q (q (w 0x3b144d147f3970a 0x26925c7c63d0c7e 0x1fce3458b8f0fe6 0x236406b856102b1) (w 0xa7402786fb0e46 0xd0c1a280eb01de 0x28e439b8c2102e2 0x13f43c187850e76)) (q (w 0x2b5460483ad0a02 0x1fcc34886a31352 0x248c46b899d12e2 0x43c092895906c6) (w 0x13b47228ee89d8b 0x1aa44d48ad51812 0x266c3f986910d46 0x25641b1899f1d8a))) (q (q (w 0x24fc02c89ab1112 0x7fa3f9c8ad01b6 0x20fc60480930bd2 0x12ec25f863d0c8a) (w 0x35c109808d078a 0x1f84381875b0e32 0x1bec38386ff0e46 0x13c14e82eb044e)) (q (w 0x56407580ef05da 0x5c41a1834502b6 0x1cec51c87371842 0xebc3c187850f0e) (w 0x91c46b899d12e2 0x248c133812506c6 0x2362a588ad12b2 0x266c06b84bb0b35))))))) (q (q (q (q (q (q (w 0x266437d856f0e46 0x3ac0778047053a 0xd0c6c3815b02b2 0x1cdc54b8c2102e2) (w 0x1e2c39d8a39154a 0x3ae41d687830f0a 0x1a2c2418b8f134a 0x248c46b89710d1a)) (q (w 0x43c092895906c6 0x19412240938a96 0x9845ae815b0faa 0x1e0c3c28ed10e6e) (w 0x16cc3738ad5075a 0xd8c04986a30d56 0x2342a5812512b2 0x1644d5810f0fe6))) (q (q (w 0x24fc06d8889115a 0x194765886480cb 0x248c49f80db1112 0x1a82032c8ad12b2) (w 0x1bcc4d5408d896a 0x1d4c381409386ba 0x171c0fa8ec681af 0x2b543628a671cde)) (q (w 0xa9446b899d1352 0xd7c1b08923134e 0x31ac4d140db92b2 0x82458087d50c7a) (w 0x7542e489a10bae 0x13c0b841ff8b52 0x3bc6438135068e 0xbdc189829d81d6)))) (q (q (q (w 0x36c35881ff1bbe 0x287404986910cf6 0x1cec55c8a39167e 0xa944d587830f0e) (w 0xd7c1b08923134e 0xa7417b409392b2 0x28e459f867b03fe 0x269c152873b1572)) (q (w 0x20fc2768a5a83ff 0x82414189a50dae 0x3a9a141c99b050a 0x1f5214ec28118d6) (w 0x7fc3e7829d0506 0xc4c37986910d62 0x24c1d8830d15aa 0x99c4d582471246))) (q (q (w 0x25641af836106ba 0xa1467b87d48127 0x190432389a51346 0x7fe4d58983053a) (w 0x10dc37485f90cd5 0x13b46b087d48507 0x268c4d0859f18d6 0xa7631e863f0cbe)) (q (w 0x1c1c3ee8d3f03a5 0x5cc33f80ef0c1a 0x9942a180730906 0x4e409a820f1332) (w 0x3b441a081210262 0x25c439d8a39167e 0xbb64d382a511ae 0x2b54369829d091d))))) (q (q (q (q (w 0x1f3c1d683af061a 0x10dc5ae82ed0f06 0x25644918cc90de6 0x120c2a1899885db) (w 0xd0c33e81210272 0x17821e2ca39167e 0x1bd43f687d516ba 0x1abc14e89a50506)) (q (w 0xeb41d78ad50d62 0x1a441e287830f9e 0x1644d5899f05da 0x248c4d382a512b2) (w 0x1fe2141ced7127e 0x1b143ef880b03a6 0x2b541d8865d1a5a 0x256446b899d1352))) (q (q (w 0x74a14ec63f0c7a 0x1d3c4d2863d0c7e 0x7bc5ae87030bc2 0x36c35886af0faa) (w 0x2ae459f8a1d0cf6 0x235c4ce87830f0e 0x248c4d382a5048e 0x1a444ac835f06c2)) (q (w 0x269431383aa81b7 0x248c4d382a5053a 0x1a4437a895906be 0x358214ec35d0de6) (w 0x268c4d08c2917b6 0x17844d2863d0c7e 0x1ac435787d516ba 0x1bd475480db053a)))) (q (q (q (w 0x267c141835d0de6 0x36e02c89ab127e 0x18cc2fc8bdb0dad 0x7fc06d429d866e) (w 0x36e03288ad00b2 0x167c319865f1349 0x1b544cd84ed17b6 0xbb64cf86ef1dba)) (q (w 0x1d44d1863d04fd 0x1d24643861b0ec2 0x1bd41c58223046e 0x9fe2d488d7133a) (w 0x267c14e86350fa9 0x34b43ef81d2853b 0xa744d2863d0c7e 0x1a44358867b04fe))) (q (q (w 0xc3c07580ef05da 0x5c41868ad50626 0x26741d683af1842 0x1644d5824711ae) (w 0x1e0c3bb87fd152e 0xd0c3bd87431472 0x49449189a7054a 0x24fc4ac888906c6)) (q (w 0x19445680db04ff 0x4940ff888881b7 0xebc3c18a390686 0x7fe456895904ce) (w 0x290c48b83870579 0x28e41a181391332 0x24fc56a83ad0f06 0xa6c4ac80591356)))))) (q (q (q (q (q (w 0x26945c786888757 0xe1c15e829d019e 0xeac3518c8b0de6 0xa0e02c89ab0506) (w 0xc3456a86a305d9 0x2a5c3c183ad075e 0x4941a1877b1472 0x7fc141888904fe)) (q (w 0x256402c89ab127e 0x7fe06d829b115a 0x1ba13fc2d71725 0xb6c0b486f9031e) (w 0x3406580c1039a 0x1ba141c2c3057e 0x3040b4818f0486 0xb046dd800d0196))) (q (q (w 0xa0c37986f50d06 0x7fc1ae83631112 0x1644d5893f01b6 0x1944d3406f92b2) (w 0x248c49f829b054a 0x30620f88ac80cb 0x36e09288091d1d 0x2f9c2a186910769)) (q (w 0x48409c87fb1332 0x24c7378ea50ed6 0x3a144d583a9134e 0x248c4328315115a) (w 0x3041b1888906ba 0x290c4d5409392b2 0x3041b1888906ba 0x194037809312b2)))) (q (q (q (w 0x3a92049c93f00b2 0x1d0c50b8999187a 0x1a4433e84830ede 0x3a14737876b0ff6) (w 0x269c379893f1246 0xc54060835d0126 0x26ac491806f10ca 0x194456895900b2)) (q (w 0x12c4217879080df 0x3ac07780510127 0x325429a859b0b3a 0x32b454b8a1714c2) (w 0x4e41a1877b0e86 0x16144cc83f11336 0x26744b8857b1a46 0x152c45688d7133e))) (q (q (w 0x7fe0928b568183 0x3ac07780470df5 0x1c0c0928c2102e2 0x1ce43a1815b045a) (w 0xc4c18783430ef6 0x26744b883af075a 0x152c4ac892311ae 0x17dc7094047824a)) (q (w 0x22240ff8046845b 0x11e45689230182 0x3ac077804f0125 0x325429a859b0b3a) (w 0x2a5c0b78171068e 0x1e2c39d8a39154a 0x3252049c1390f06 0x13c02883471552))))) (q (q (q (q (w 0x5c407580ef0df6 0x1422060c13902de 0x1f3c29a859b090e 0x30439e873b15f2) (w 0x6fc3cb8a3b134e 0xc5c18985290e06 0x26744b8830d15aa 0xfc4087892311ae)) (q (w 0x3ada087c9590272 0x25c4060870304ee 0x11c2060c8d7133a 0x1e9c10982770836) (w 0x1d343ad81bf1a5a 0x12c421787990f36 0x14d42cd859d00aa 0x2be43e78347192a))) (q (q (w 0x30439e873b0eea 0x4e4049810f0762 0x16144cc83f11336 0xd7c444857b1a46) (w 0x25c4023836106c6 0x248c46b899f133a 0x152c4568959048e 0xd842588be2808f)) (q (w 0x10bc29a82ef0b36 0x1f3c749831d0762 0x24c5688af90e1a 0x2fe439e873f0e76) (w 0xfc44cd8139142e 0x15ec69185851332 0x235c4cf899d12e2 0x36a02ac3150a96)))) (q (q (q (w 0x3a1402a888906c6 0x194037804710ca 0x1644d58923127e 0x11e1d088ad12b2) (w 0xe2a02ac6911709 0x1a8c379405999ee 0x1e0c51c8b9880cb 0x24e626866e80df)) (q (w 0x3063ec87111731 0x3212023c393008d 0x241206dc69109da 0x11e023810f9d9e) (w 0x19bc595844907ad 0xa0e3488d0683ff 0x75e18c81d705e1 0x28214ec1311db1))) (q (q (w 0x14042cc40a181d6 0xb063118e34857f 0xb0e381874f03a5 0x74c33d808d0cfd) (w 0x1c2c3a7808d900e 0x16b41a742ed8e06 0xc665fe8b9a85df 0x6fc0e986970cf5)) (q (w 0x20c383431d8fba 0x1aa4379434f810e 0x2363ef808c8753 0x22b21d5c6270cdd) (w 0x131c0ff43b59d0a 0x154409c8cd883ff 0x43c1ce8046878b 0x107e2d68e0487e3)))))))) (q (q (q (q (q (q (w 0xf1609c8ac30789 0x10de11a823f0c39 0x19bc33886371521 0x11d623a8664891f) (w 0xb74378448f891e 0x34ac18044bb85be 0x16661588cfc8a13 0x11e45cd45b38b5a)) (q (w 0x17bc23c86708bc3 0x17a62f08d2488f3 0x2982306ca770cdd 0x17ec1eb46378116) (w 0x179e15c85e68cbb 0x2652332cbef0cd5 0xeb2341c9f30c8e 0x191c4c946a1862e))) (q (q (w 0x19044b346e993e2 0x255c32389648df3 0x1ce618b887e8e33 0x26523a4c64f132d) (w 0x23b4157474d8c9e 0x28042a889ba8ec3 0x1e9e03f8d308f2f 0x202c1d686dd0d8d)) (q (w 0x1f86327803c8fab 0x20f236ec6dd0b35 0x1ccc09d47f38c9e 0x336439e413b8e02) (w 0x201e32289f28e67 0x26404d83fb0081 0x26650681708083 0x20261dd83bf09b1)))) (q (q (q (w 0x2de0d680b70ec1 0xec23b0c5f90ce1 0x2196189883f84ee 0x315a324c6490079) (w 0x1bf2444c0f315a6 0xdda37ec78301e6 0x1f454443778efe 0x18c6318861c8eff)) (q (w 0x2c2a456c375110d 0x167a46bcb0d00c2 0x1a1c01748ed88aa 0x8ec71a46858d0a) (w 0x118c60946878482 0x25921edc3db09e6 0x9b43bf49058c92 0x248e1c9803c8eff))) (q (q (w 0x26424acc4f50b35 0x10a31ec6470c7a 0x119c42540438826 0x22524cdcb9f107a) (w 0x1224673499d8c82 0x193c326898c933f 0x27424f8c03d1353 0x262c63e8a438c96)) (q (w 0x296e2de83cf0b7e 0x261a53bc12717e5 0x19044e34a918c96 0x2b562fa85da9553) (w 0x1b4c26384110a55 0x3a7c01e4b018daa 0xa4614888a296af 0x2d764c7864113dd))))) (q (q (q (q (w 0x2e3e5b48d9b10b5 0x2da65b48ba710bd 0x218c5c9c64710dd 0x3a140748854973f) (w 0x85c6fa4ba789a2 0x2fbe0078e7297c7 0x2fce35883310da9 0x23d647a855317e1)) (q (w 0x1492137c26f17bd 0x154c53b4bf18402 0x2fe631389c694ef 0x1e7a626cacd1a61) (w 0x189c4c8479f93b6 0x321e3278e9f0c86 0x33f632786431321 0x341e42783171069))) (q (q (w 0x1872692ccfd0079 0x193c46a4d3f884e 0x39ce14a86989b37 0x193467e8e75131a) (w 0x27aa752c64f1d3e 0x2d144604807900e 0x225409389b6968b 0x15a64d785689d4f)) (q (w 0x3aa62b0855d0f35 0x3ade17b8251068d 0x1e0c1a2824b075d 0x3ae639e873b0eea) (w 0x3352762c64f1279 0x1062763c59f08be 0x5c220cc4f5062e 0x4bc4434ec99d72)))) (q (q (q (w 0x82414c4ecb930a 0x3b1e27a8ec69d9f 0x298451c82530689 0x3b461d78eb90f06) (w 0x298412782531b65 0x36ce1b281391d72 0x3b4e2dd85b70d85 0xd1264fcc9f12cd)) (q (w 0x1e2c3bd83af0492 0x3b562f686d68493 0x26664cc80f31249 0x1b7c371843519bd) (w 0xec455f8d44886b 0x3b5e63f8eae99bf 0x4e00580110025 0x2cb276cc2db1031))) (q (q (w 0x912596ca0b0b5a 0x50446a424586ba 0x152c67b4145828a 0x2dbe5b789f29dbb) (w 0x3da76fc5f10ce1 0x1e0c68a40f78e52 0x345622f8ede8e53 0x1b2215fc463057d)) (q (w 0x2262774c31709ea 0xc5c4ca47398e72 0xc5c3e64eeb9242 0x443df4eed807e) (w 0x1eba3dfc00f0016 0x3bbe007800b0022 0x3bc615284890cfd 0x23ac4eb897d1479)))))) (q (q (q (q (q (w 0x27d42a889b4947b 0x1a2c0678a689de7 0x209437140cf8d12 0x3bde6bb87729deb) (w 0x2fba77cc6330ee5 0x3bf61048efb846a 0x5c277fc3830899 0x3a1c41e4f01824a)) (q (w 0xe047264e879156 0x20645224f038706 0x24f404588a49e0b 0x3c26320894c9e0f) (w 0x3ada3bec77d0cdd 0x1cf439f87750e1a 0x447268f049d6f 0x3c00588dc9e0b))) (q (q (w 0x189c60640118022 0x30364ec8eee91bb 0x3bbe43185051329 0x20a2008c9b10021) (w 0x3bbc234884f0a0a 0x35c2785c59b0b3a 0x21140094f0d864e 0x21dc2828a008027)) (q (w 0x221c2b18996908b 0x3c4632789849e1f 0x2612789c4f710d9 0x2bd26c0c93d1b02) (w 0x73477f4f159032 0x3c5e3138e1e9dff 0x36064cb8eef1b01 0x3c664a981391379)))) (q (q (q (w 0x261278dc4450b15 0x393a78ec93d1d0e 0x2612727c00f0016 0x5bc0458f070272) (w 0xe0c6744f0782e6 0x3c7e70a894099d3 0x1aee5378e470d75 0x222a537c1271281)) (q (w 0x1efa723cc21142e 0x1adc3b347bf911e 0x2692790c3d10842 0x24fa791c87109ee) (w 0x1c2792c85d09ee 0x9c04f40718486 0x27e2df8ba8804f 0x38c2121c2e9174d))) (q (q (w 0xa4c77f4ba7879e 0x139e1e984e69753 0x3332592cde11649 0x7342264ccd879e) (w 0x311e2dc8c46889b 0x8b269cc5b91a71 0x25cc2b4422d879a 0x123e0e7848e8ad3)) (q (w 0x19923f6c1cf0fd9 0x102c66646659bc2 0x7fe6f081fe8817 0x1fb2247c28f091d) (w 0x34ac79047ed8712 0x389e1e68e26999b 0x1ad2718c23917dd 0x74456b86f301ea))))) (q (q (q (q (w 0x3c8611483409dff 0x2202793c12f1135 0x3392794c9410ab2 0x21444de889b00fa) (w 0x4bc4d94f2b9182 0x13d44a14f2d9122 0x192c4c8493f927e 0x21b24f3ca0713ce)) (q (w 0xf2503c9a109f6 0x19144f64f2f873a 0x2a444e14f3193ea 0x3cce32589969523) (w 0x3cd603f864b108d 0x26aa799cf3313d9 0x252a4d5c9cd09ea 0x280c4e34e7b9cf6))) (q (q (w 0x26ca501c189031a 0x336c6c34f378aa2 0x3ce651c8aa50686 0x3cee4fd8641132d) (w 0xdb479ec1250685 0x271432389869e7f 0x3d0e6f283d69e83 0xf21e3c3c707ad)) (q (w 0x120c5784f459cc6 0x38de2ac8e369e8f 0x3d263d7864111a9 0x39342e088190d15) (w 0x271a7a5cce90de2 0x3d364fc89a509ea 0x22ba49fc93f12a1 0x38fa7a7c8e11cee)))) (q (q (w 0x4145764f518366 0x3d4e265868c95db 0x1514241854b0785 0x13941f843c38a92) (w 0x3ac27aac4ed09ea 0x125c3464eb1843a 0x1e3450e8d089eaf 0x334a684c7d90fa6)) (w 0x34242cf865f0cb6 0x19a7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,981883686357368922),(9,810742502202146832),(17,14564114486),(19,114910240563337),(23,9187577560622870315190),(29,84629271881429188815798289),(30,1425454),(31,819754099772031030),(32,5517469059042582719095983793340422),(33,1049431081818857606),(35,117660227911766),(36,37782510941183410327478320),(42,1139543212648267893),(44,5132046387855317505098096957554844),(47,1094495120404078731),(48,1094503917570736158),(50,1139547611231649980),(51,24846642980786600741089406530492738447876611489798),(52,9335174030106943537182),(54,1139544862318100653),(55,11843327642267988451354),(56,130302598029450),(59,12765628834750780497946),(61,82209907568657337390530567),(70,8276139231400080858977336694308914),(73,12987593325155904659548),(76,176473696845838),(79,1094502817254269082),(80,117570471175457090184601610),(85,2535548817783202240660741470543901),(91,282270278373146871828672757766),(93,916177787583101432530488442964),(95,1441220604597854264),(96,13023919262985399754778),(97,972895730301067431),(100,116009685147786),(103,9003105606937009922230),(104,3166841946425577600608726120151796729356886022),(107,10884029392041627942946),(109,1121528813869506649),(113,8966104026352293486731),(122,9335169527061703000269),(123,118477903405421912725274630),(124,626472924476876542457211945160),(131,1040450275608092807),(134,7896026205551691227270),(135,14362722390),(138,128106460790951),(140,73148646153823890047664332),(149,1121528814205796553),(153,122407096840658888262115334),(157,1825580289944514897476308764278790),(159,4612208486566060326968),(161,707150362641645626),(162,986374640459890766),(174,76473487400253688167137481),(178,10588994098295986184221),(179,127008761258150),(189,74961665934849711505924253),(193,111838699131638170830815282),(194,8929264583050610270409),(211,9335137965575863779358),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,194620672491619),(235,11437526291494759424041),(238,10847144907794660253702),(245,819750800968704134),(246,76171292834334579537576138),(254,37783396492990288788676637),(255,1085489020795486384),(265,10994736874783114616842),(268,9335151509361906786461),(272,837765199746654346),(278,9187564041576979701936),(289,711652309847171095),(290,8707655931444491026493),(292,129357461045743320324849679),(311,34155733486843122430738479),(312,1080959577744744497),(319,139102986346675),(321,13651694059682269716535),(325,7121262966551994310710),(328,819741997224288271),(329,139104932995265),(334,117570471193471488694116358),(340,1094503917571219669),(341,133605831155925),(342,11289920813158069854226),(343,11289920815357093109778),(345,9150422813659485626426),(347,8892398125847945208020),(350,837769598330101906),(351,12987052816778924777545),(352,1121528813869989997),(353,262474119626695491017844785186),(358,9335137998015349522633),(359,25942769225122153660684405521167855167062856146970),(364,792729752825061391),(371,12765583798204147130397),(374,4125806661722910743014263376384913609589063714),(375,9335174031210683621558),(380,9187577560622870356153),(383,75264598474127207284015278),(384,76473745632148873740386504),(389,571983915489858026226276548746),(396,1085497268072161446),(398,549957784193497929607120731413282958934050),(402,34759975017706603835285526),(404,963853886832238615),(405,1121521114201645228),(422,9298244509318174605513),(423,122406174417886809864421391),(425,118761684885527),(428,75264192600716640590979254),(440,4462672391594907445082475408384022),(443,2515266397298923014271456770277404),(444,12765628834750780792858),(468,1139544311153205436),(469,1139543212648169648),(474,7896026205551489368087),(476,9187577545776375971992),(481,66196141802114400809312278),(482,8458542304514273450104985848602655),(483,69823878770938177635631308),(484,14794739153262386675778),(493,436896997912944662),(497,846849518089030855946956030024),(503,599232500292505206097327055048),(504,14362820694),(512,124523196739434889154707464),(516,9150404799260976144438),(517,1135044011537080521),(519,16711983320),(524,36573585126071831024336951),(526,2028466290842674116885172300431366),(527,8966176092743229816966),(533,616566985867709923647262564412),(538,517249969260297448407461202620828797698114),(539,129206173704365),(550,9335169527061702738093),(551,16107618358),(555,37783396492985339442847800),(565,1008885488952279121),(567,34155733486830477442940945),(570,1085492868750647441),(572,1085494517279621265),(583,1121528812594897041),(584,282280555275775397087943393298),(585,12470512453668838203410),(588,118211795427475),(597,1089992620221554834),(605,139104060121269),(622,73752592532275843088703636),(625,29319808829428677921341469),(627,8892389116998885998797),(632,122408203798455938494070850),(644,5132066196709925290091024949665992),(654,75264524660127665212891353),(655,269902967976462551764787347462),(657,1139547610761887925),(658,8560329705972183711912),(662,1094498417932353582),(675,1117024664621293736),(682,1026942225773822109),(692,539779337260333621221463228444),(698,1121523865061089449),(711,1135030266232520860),(712,1094495120471548054),(716,1139544311555612853),(725,16242262243),(727,15705358563),(728,16242229475),(729,9335147005214604058805),(752,1085497268072161425),(754,2454431560583041301546289728946210),(755,1094498968963309715),(756,626470506366937860168507170961),(757,13282160193960348811304),(766,1121530462063894697),(767,86871082655759),(768,5111781311226121239412233716981960),(769,1117024664621220008),(773,7708172341677700124820318760296474),(774,72846451628433328498606256),(783,12617969311018801094687),(786,13429734148749316948012),(792,1058458625931321514),(795,10551947481162623344671),(796,76171219020335037466517712),(797,1135039063399170220),(798,1966187),(804,1425515),(808,14905473672996545216558),(811,114860939934229745460019260),(814,8892380107599735521449),(817,1008926170479853643),(818,76171514199765411257778348),(822,194068164870200),(825,990912328639144093),(833,16644915320),(834,9187573052623585460403),(835,1121528813870096557),(842,13872496542212319518776),(844,9335137998015349260457),(846,13724918087124272185396),(847,2515308503280075497729613917339700),(848,1441218405574606903),(858,9335156008563756302517),(859,9298240006267967611082),(860,9150688575525389566132),(861,9150688575523980214422),(862,1135041812513849524),(863,9298276039463032750258),(871,1008905284121591904),(878,12987070842172886155325),(884,16242262130),(885,1090000867430719627),(892,131954280882240),(893,14351864145614343323654),(894,11843201539279130345503),(895,14499438098204019736582),(896,14647012050793696149510),(897,14315123789751604543522),(898,2312442300355490579888528234397714),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,3449143),(903,1585335794821431325),(904,3547451),(905,61357597517900201402712124),(908,15705047104),(909,1582191371073917348503010435743750),(911,3481873),(912,76473745663678469782593736),(914,1058460825156141226),(916,226511274123320),(918,3449113),(919,3514649),(920,3547417),(921,710651031360953757292124667930),(923,3416349),(924,9150404801458388541468),(925,3383583),(929,3514655),(930,3547423),(931,14499591230488700059682),(932,16912449583),(933,14794739135668052885538),(934,16643981359),(935,3187043),(936,990912324880752787),(937,3186983),(939,3187015),(942,3383599),(944,1121528812326486185),(945,3186995),(947,8929215044004330766538),(948,13651153631026661179442),(950,2066283061724846407694),(952,3547447),(953,1121528814205984976),(954,3416379),(958,126039408962314107372666940),(959,2398346971400487747601),(960,711649014735487006),(966,3547457),(967,623996742166823858300951838766),(968,2028448957264014187361744988487686),(969,14647165200672710262850),(970,792356585627828945952193339446),(971,9298276025712023183453),(972,14942313105852063088706),(973,15052993570294320398402),(974,1035926881885814886),(975,1089970077414260850),(976,1139539913509396685),(977,3383631),(978,3481935),(979,10551929466763845296145),(981,3187027),(983,1080944184179867760),(985,3383639),(987,8966180598543021744346),(988,129207784546474),(989,3514711),(991,810742502202245148),(992,2842945),(993,2842911),(995,1288072926217846801),(998,1116991675178483832),(1002,1020159311048953521966351392824),(1003,1053941280395296874),(1005,623993417178057513059625566343),(1008,1425487),(1010,72844901912760708811284618),(1013,1085497266528444587),(1014,1139543208688459933),(1017,9664061456),(1018,963853889651286094),(1019,4685796233235572398658551666794634),(1020,1860050425496748082),(1021,3416435),(1022,3449203),(1027,136355147202680),(1028,188022327369750),(1030,73450914551760238665187532),(1031,193528073035864),(1032,11585118278274758623261),(1035,837771247530205330),(1036,1026919683100868776),(1038,1040450275608019079),(1039,1441187618846343197),(1043,1121530462130938039),(1045,702640713217220636),(1048,9003105606939157643476),(1049,616566985867709923647262564411),(1055,1441187618644893713),(1058,9298275989428407902297),(1067,684627416971264024),(1074,1441187618577784849),(1085,1085489020191482032),(1086,1139544862318362829),(1092,3209985700644520189978),(1103,1139544861982810317),(1104,5829855740962542395422),(1110,702630266581557309),(1113,1139544862318485692),(1114,37783212025555599678210098),(1121,139104597278893),(1122,9335146994218279608473),(1124,819735405792378934),(1126,837768498281513018),(1128,864771402066083904),(1130,80273610948686),(1131,16308748318),(1132,14315123807345938333762),(1134,9335137998015349399721),(1136,711654509138894875),(1138,1585335794821455960),(1140,3394610782210705539086),(1142,1585320401054588943),(1144,11678236702),(1146,29319808829440772280672285),(1148,1134987379708313724),(1150,1121523315238314134),(1154,128655746777152),(1155,1139540462862180509),(1156,1288059732078313497),(1157,130306826453197),(1158,76473745663674071132086487),(1159,9187573052624927908041),(1160,14020088509751536091179),(1161,1441220608355999797),(1163,1094495670428213395),(1164,8412701700842472407194),(1169,1581102),(1183,9150593984536695742522),(1196,1585333595798208599),(1228,8043744286519219970071),(1229,131951059804241),(1230,131951864963100),(1231,104576695600647841765384221),(1236,1884207),(1237,9298167937122211668057),(1267,1966310),(1272,1884334),(1281,8855306445776849993777),(1282,16644964472),(1283,8486466127797655748697),(1284,125359158403281),(1285,16108011694),(1286,2629919),(1287,176473696845846),(1288,190769629986872),(1289,157784281153584),(1290,9150666047626010296409),(1291,1288079525166702614),(1292,1049465171511795922),(1293,157784281120816),(1294,3449209),(1295,3088705),(1296,1445790178681356344),(1297,4464634540573453647920),(1298,1121523315976626377),(1299,1094503917638443206),(1300,1026940026482163865),(1301,3247018815222519611406),(1302,3088737),(1303,9335137998014275797193),(1304,4464634536726706651192),(1305,2892063),(1306,3088695),(1307,3579064711049407315982),(1308,3383611),(1309,1139547611231617208),(1310,594245071879327059109264850984),(1311,626472622171585122908373622984),(1312,3579064711049407315990),(1313,15436914767),(1314,8966135553199758000274),(1315,614091710584585833374241325254),(1316,1094495670428688586),(1317,1026940026280878283),(1318,136355549855864),(1319,133605831188693),(1320,8855419025868775497821),(1321,10551947485560669921311),(1322,8855139778499468304443),(1323,139104060145757),(1324,131956831895610),(1325,1876182),(1326,1040450275608043655),(1327,16108011627),(1328,1288079525166702606),(1329,1094477525801844870),(1330,282280554205729115229634494482),(1331,11437526296992653131814),(1332,837771247731761298),(1333,118211527385238),(1334,1288059732078305294),(1335,8043618117555973234715),(1336,139104596893867),(1337,2629947),(1338,4611978784842518511658),(1339,3579078226246335963158),(1340,8154325639884241059904),(1341,1139543212648366288),(1342,2150183021712667094620374800023562),(1343,2028478672963555933725056765018140),(1344,1044962122311065775),(1345,1121523864993988761),(1346,1139547611231568050),(1347,1139543212648317130),(1348,2398346971950243561486),(1349,37783396492990289057349692),(1350,4612172460519632535612),(1351,1121530463808848073),(1352,15436873824),(1353,15828256725347812728861),(1354,8892344068353730928655),(1355,3514721),(1356,2892097),(1357,176478126571600),(1358,157786428899408),(1359,8412728729038447386839),(1360,37783396492986988710199325),(1361,37783211917454912755327005),(1362,3383643),(1363,972895730301067417),(1364,131956428505167),(1365,2580767),(1366,1121521666105204940),(1367,1094498968695120058),(1368,1139536065151606984),(1369,1094495120471548102),(1370,194068164870192),(1371,1139536612692541596),(1372,3383607),(1373,36574286156372784414244886),(1374,71032730754029767500349595),(1375,2629943),(1376,2398324453952576495638),(1377,1414228693312036890),(1378,2810167),(1379,1292563883072208918),(1380,16980418780),(1381,3449175),(1382,2810143),(1383,3247018808625449877526),(1384,3579082725447916797974),(1385,1292563883072307222),(1386,1121523314097201318),(1387,1139536064883155144),(1388,9150593984536427307062),(1389,1094504467595583690),(1390,3416445),(1391,1121530462063755417),(1392,9150593972441799458873),(1393,16980418748),(1394,16107421726),(1395,1621353595046060072),(1396,12885827648),(1397,16107700288),(1398,986407080079843475),(1399,601707171482019217629267410998),(1400,1035946675981140168),(1401,1013416029231235096),(1402,1139547611231699122),(1403,1094504467595583658),(1404,3416411),(1405,1040450275608289415),(1406,12765664863547799822362),(1407,1139547611231748312),(1408,75264635291046463315312792),(1409,1139543210634641553),(1410,1085494517078286505),(1411,3247018808625449869326),(1412,76171514204269013838307544),(1413,15436333086),(1414,15704768542),(1415,1134992872366907451),(1416,623997044361412295409798979800),(1417,9298212941231439749181),(1418,12885426223),(1419,12886327360),(1420,2398328957551734079502),(1421,1058472916629209118),(1422,9335174030111171870889),(1423,15436791894),(1424,16309330130),(1425,132505111175335),(1426,9150670557827942449320),(1427,8486340030308973068315),(1428,16711983288),(1429,132505715417264),(1430,133606770761902),(1431,133605831123122),(1432,1139543212648243401),(1433,128657894260832),(1434,1135030266030686301),(1435,129206173802669),(1436,94905289007684416478355482),(1437,1441187618644942865),(1438,3039547),(1439,3383667),(1440,3039553),(1441,1445719259778662450),(1442,9298140884736309698590),(1443,1116998273120780461),(1444,7084382987553988771984),(1445,4612208495362153349176),(1446,626471110829865676385589756092),(1447,8412701704141611303112),(1448,3039543),(1449,1135037413930401964),(1450,226503757889592),(1451,1917102),(1452,1085492869623087313),(1453,2028404384168011861222355525255174),(1454,16108044394),(1455,13872496542762679066649),(1456,9298275992726473170974),(1457,1094503917571219657),(1458,9150639008432972570679),(1459,175934544551992),(1460,1116998270905163831),(1461,1445688469694529562),(1462,2398346977999235399706),(1463,9150639005139001606187),(1464,1139539913106604205),(1465,6863008486290155315225),(1466,3121467),(1467,8929282601297611768013),(1468,129207784136843),(1469,8892393616199057277072),(1470,1441218405574565936),(1471,1139543212648317098),(1472,111834973429807369564209202),(1473,7626953570371634206016490371997718),(1474,1139544862318485724),(1475,7084261359569871495198),(1476,13651108582383788974135),(1477,9335079442422691348680),(1478,851278747542053002),(1479,1116992773347090489),(1480,37783396492986989851140125),(1481,128653061644312),(1482,139102986403957),(1483,139104060407989),(1484,11585073225236054728730),(1485,1085497268072218825),(1486,1044962122311344342),(1487,15704719384),(1488,1085496718383489169),(1489,1135040155125456974),(1490,1693481561116835896),(1491,9298244509318174744777),(1492,1139543762806513837),(1493,1058469622188712090),(1494,120960977551507),(1495,1058469622188753101),(1496,7084252354570109820987),(1497,118211594215559),(1498,8412710711340798935190),(1499,120410617782426),(1500,74962293209726508034818248),(1501,6862891406993494630427),(1502,1026944424662982860),(1503,7084401006900703273116),(1504,564568668109027016408521334934),(1505,69823878784448976383066262),(1506,1121521666642092236),(1507,1026940026280837319),(1508,1026942225236975816),(1509,8670987639222433071242),(1510,1026944424931451080),(1511,13872496542762007986201),(1512,7084382990303103352984),(1513,864777994169081871),(1514,9298280542513307254996),(1515,139104060383445),(1516,990912329109119178),(1517,1121521666105114777),(1518,86446313656174570914635807),(1519,3579082729848245289008),(1520,8412683683694915035271),(1521,1085496717980688557),(1522,1094498968963555482),(1523,1139544861244612796),(1524,136905573990569),(1525,118211594494102),(1526,8966203116541158547657),(1527,1026919682631098536),(1528,70126220951324129169359015),(1529,1139547609419391129),(1530,1288077324264357913),(1531,1094498968359362743),(1532,9335119983616369492064),(1533,37781330205426611837419534),(1534,127007620407462),(1535,1099011915513651410),(1536,1292566082363932698),(1537,1121520016703504534),(1538,1053963273782313164),(1539,1441220604597829661),(1540,4464634531777360658488),(1541,1080987620124303517),(1542,1080962878159519856),(1543,1121528813870252208),(1544,9298280542513911234761),(1545,3579064714900986707990),(1546,1085497266528559277),(1547,132505110650929),(1548,113647919311233919278841905),(1549,86749319824808420141703193),(1550,1288072926217814033),(1551,3579064710499651502097),(1552,1288061931101593622),(1553,68916704768357243251392650),(1554,12765709902292852490266),(1555,3579082731499056414746),(1556,1139539913106628796),(1557,1585329197751697487),(1558,2271877479334687806636249575604240),(1559,1103507267192979656),(1560,2066283061724846440470),(1561,9298244509318241714380),(1562,3247018808627060531226),(1563,1292583126337929242),(1564,1085494518957400233),(1565,1585333595798102089),(1566,120960977616923),(1567,228704928890968),(1568,777500098112323837167787278395),(1569,623996742166823858302160109778),(1570,3579082725447916797966),(1571,277331515939597768003812868140),(1572,37782916774043986845720624),(1573,4464634531228745654297),(1574,1544782504635129870),(1575,226513421869148),(1576,9187577559523492823249),(1577,69521647338553068435898568),(1578,1008925627905581208),(1579,1288077325875011610),(1580,1121520017039089872),(1581,4612122915974116999197),(1582,118761685926023),(1583,1139544312226996437),(1584,1012721393541574235948121702410),(1585,9150670557827942441133),(1586,130307229155533),(1587,1950088878576943126),(1588,921139219441970303187357958226),(1589,1139539913106366621),(1590,1121523315976634537),(1591,940931153109909574209830920251),(1592,1121523315976364201),(1593,1121529913046130869),(1594,1441220604597854256),(1595,226505905635416),(1596,3579082731499056414794),(1597,8966176093294126874824),(1598,1044962122311319752),(1599,123617277192009961460531234),(1600,1878069771875745852),(1601,123709823778905),(1602,1121530463808970968),(1603,16980484143),(1604,9187573055923462799573),(1605,1139547611231781084),(1606,9298276039463033012434),(1607,1139544311555875029),(1608,1121523865061171353),(1609,1711502556964552764),(1610,12765561280205473407007),(1611,1058466873409683661),(1612,297140974714950986839901093940),(1613,1441218405574606873),(1614,4464634540575601393744),(1615,76473228997194221915807808),(1616,9187514500331140169928),(1617,1139547610493149365),(1618,9187514494833447813320),(1619,9335174032309725266120),(1620,1139544860908806325),(1621,1121530461929537689),(1622,3514715),(1623,1058466323049701515),(1624,1121523315976298665),(1625,11437373169657520209951),(1626,837756402579759239),(1627,72846340947976033335107729),(1628,8486515702034347999432),(1629,1062978719844090060),(1630,207262304403512),(1631,1139544312227045589),(1632,1044962121573015718),(1633,132506990280809),(1634,132506990485703),(1635,9335151509363786260680),(1636,1139544860908757149),(1637,1044962122311000233),(1638,76171255918323485374070989),(1639,986407080080089238),(1640,175933739245628),(1641,4464621025927824416824),(1642,72846488431799447537066040),(1643,15435915366),(1644,1032515441575152628765896966170),(1645,134156726722611),(1646,7084346957107501006992),(1647,26296534905579585715617823),(1648,623997044324487282064988283088),(1649,1121520016703463627),(1650,1288079523287638030),(1651,12765709898993713274909),(1652,1139544861915488429),(1653,1040449725516660871),(1654,9187573055923462873301),(1655,8412701696994047139994),(1656,238048629981240),(1657,76473450479742294387597524),(1658,1292583676697788442),(1659,1139543212648267957),(1660,157784281153592),(1661,9335079442422691332250),(1662,1966127),(1663,34758794281953104282992662),(1664,9335169527061367455956),(1665,1139544860908806301),(1666,76473561187229983676522696),(1667,9150404794861318774800),(1669,1062978719844114637),(1670,132506990485680),(1671,4612208486566060294173),(1672,14020088512500852293692),(1673,9335137998015014060236),(1674,1085494515601842257),(1675,2271889873848535090615370251567138),(1676,12617969311018800898073),(1677,931039717331005828323848421448),(1678,4464634536726975152184),(1679,5050894460773731803735194545209366),(1680,1044962120432017577),(1681,1139536064882999453),(1682,1966254),(1683,8265136760399987286172),(1684,1666456664415027250),(1685,1085496717980950733),(1686,123616834470152191827386402),(1687,36574286124867380446683161),(1688,1288077325875011598),(1689,972895730300936330),(1690,8929206035155875692742),(1691,120406858768467),(1692,277331515939561726010775109666),(1693,1085494518957547718),(1694,1085494518957662409),(1695,1062978719373934731),(1696,846853145309220565352855535686),(1697,1134986279256858705),(1698,11437373169657520111647),(1699,517249969341432039186687935647780430217282),(1700,3209985700644520189966),(1701,1058466873409224843),(1702,1058466873409249419),(1703,9298244509318241714379),(1704,1094493471136465043),(1705,9335137998015148269772),(1706,1085495067505270953),(1707,119860794843274),(1708,76473450484243694521901232),(1709,1585333595798167632),(1710,1044962120431968425),(1711,3039575),(1712,1121523315305160857),(1713,94909679945346522674585626),(1714,12618090910408166268950),(1715,12618090910408166268998),(1716,37783396492985339442855992),(1717,34759975017706601956188174),(1718,1562782060006162458),(1719,626472622208501129055070486728),(1720,1139547609419415733),(1721,27808651491856697866313753),(1722,76473745668182069678473425),(1723,1008921229120831632),(1724,2066283061724846432270),(1725,72846340947973834312122568),(1726,2398346977998698528794),(1727,1121523865061171369),(1728,5111781304273026537844242173386774),(1729,76171514204269013099806900),(1730,1058471821681836236),(1731,12765561280206010277917),(1732,131953609793590),(1733,126456051933238),(1734,15704965174),(1735,12214255663),(1736,98416425255046),(1737,3579064711051689263152),(1738,1013428126947156118),(1739,100067235717174),(1740,4612122915974116933661),(1741,80273610948655),(1742,1441187618846277661),(1743,37782510941179012280967216),(1744,1094503917571096746),(1745,14020088505352482938909),(1746,126456051654710),(1747,15436529718),(1748,15772459226),(1749,1932106369059192849),(1750,128655074910262),(1751,123615100291544634567647238),(1752,117269494144196338226946082),(1753,4612095881731566329887),(1754,1026944424931295389),(1755,122105197422654854925770786),(1756,128658296979510),(1757,8966135548799832473746),(1758,1139540463198052540),(1759,1035946125889290374),(1760,1044962120431968431),(1761,36573216069571724135571470),(1762,1094498968963571890),(1763,1094498968963571893),(1764,819684821075894287),(1765,73450582456316567458594962),(1766,8523413684433464967302),(1767,69823804979450584575099014),(1768,1040450824424702118),(1769,8412701704141543784598),(1770,8523422700980582056135),(1771,76473561110659443088392348),(1772,544759813427198308464242081834),(1773,111829918476942290041921591),(1774,3039519),(1775,11437499272096421175334),(1776,16175112368),(1777,128107534688406),(1778,1040450275608436886),(1779,11806479192865622056977),(1780,76473524235186243397812378),(1781,1121528813870399654),(1782,9150666051479267508390),(1783,837756402579128347),(1784,8855274911783164182555),(1785,16107962464),(1786,1085496717980573866),(1787,12802603403636021887036),(1788,810742502202261534),(1789,9335169527061367193780),(1790,864790096045736000),(1791,9298276039463032791218),(1792,1135037413930442924),(1793,9298244509318241452204),(1794,1040455773099180166),(1795,1094503917571063974),(1796,1094503917638443174),(1797,995415378779332754),(1798,1139539913509134509),(1799,1139539913509036205),(1800,65289927304997658451706002),(1801,8892375604000980631728),(1802,8264979100320718872634),(1803,1139543212648366256),(1804,8966153565944704819334),(1805,1139547611231781052),(1806,1135028616763613340),(1807,8707921672960638042284),(1808,5030631863957386563715866889134251),(1809,9335115476167445512380),(1810,1085496717980590253),(1811,123159598211216),(1812,1085497268139139241),(1813,1094498969366208720),(1814,1085494518957547689),(1815,8043744303020015943879),(1816,1067478468093370536),(1817,1121523863249158325),(1818,1121528814205984944),(1819,114852565094406981922807837),(1820,128653464494110),(1821,10603585566),(1822,4464634540575601385552),(1823,9298240006267967209642),(1824,7490215850328657715346),(1825,7505328435577908255056601729613842),(1826,8892357587952868196564),(1827,10552519480646496935958),(1828,6715326496793754263686),(1829,8412728729038313152669),(1830,124806650757288),(1831,1026919682631073959),(1832,1135041812513841332),(1833,9298249016208954138736),(1834,9150566931049000927325),(1835,9150404784419448447030),(1836,9150548930945954291766),(1837,1099011914909573335),(1838,1094495120471548039),(1839,990912328102273181),(1840,1044962121572728967),(1841,15705358383),(1842,136903225057464),(1843,1878064824006230066),(1844,8523413693229625057414),(1845,1040418382992457758),(1846,76171514217785310546690228),(1847,11437499272096421175318),(1848,810742502202212376),(1849,9335137998015349203089),(1850,98967590600782),(1851,981870484633411611),(1852,4746623636261940145002764738748430),(1853,128658297012282),(1854,10552519480646496935950),(1855,1139547611231748280),(1856,75264524642109965081100456),(1857,32342160285471893740576790),(1858,963870386016215063),(1859,86444025922141657565192239),(1860,8966144560948835467414),(1861,1094502817254269129),(1862,1094495120404390089),(1863,10551803352778528759833),(1864,7969961829223145488518),(1865,1441187618913443865),(1866,777516413555760094553181634604),(1867,9187311814154826997899),(1868,15033172015),(1869,13282160193960348950568),(1870,2398328957001978265617),(1871,1916975),(1872,837769598330101899),(1873,27808651491857247890653210),(1874,1139509673315147823),(1875,8855419025868774957083),(1876,123314123386407213708361757),(1877,14905473674646081077292),(1878,122408351372412926619615298),(1879,123315045737123898500644930),(1880,1058470171944280203),(1881,10847144909444330348550),(1882,75264598474125008059506897),(1883,86742604520875811462660118),(1884,10588723865274370351130),(1885,10847144907794660253719),(1886,123617129618052973334986786),(1887,1666447868389384290),(1888,157240296464410),(1889,1085496717511073962),(1890,12482723887),(1891,871582634144947686614732644408),(1892,19647258443764787853869070),(1893,981870485908709403),(1894,2398346975798534291481),(1895,8597047526795563597968),(1896,225324734408382975370324074522),(1897,206716307021912),(1898,1121528813870317752),(1899,20771215915288153484462613428554760226),(1900,1103507265045233832),(1901,1121530463808970936),(1902,1139543212647948381),(1903,1085494517749383337),(1904,1085497267669303441),(1905,8154023894309080105016),(1906,9187573052624927580329),(1907,104576695519583047600529439),(1908,113643491624268673533354039),(1909,1116992768381034553),(1910,74960116241692341310070841),(1911,1116976276981882958),(1912,111829881506892948957519927),(1913,9298212975316300472413),(1914,1945623766286172220),(1915,616566986052654815771297906832),(1916,9335174030110903369933),(1917,1026919682966642856),(1918,1049464069583937707),(1919,626472622208528145703354466485),(1920,1288061931101593614),(1921,1139535513248047272),(1922,73450656238788712510881960),(1923,86446239720618518619873302),(1924,131953878229050),(1925,12987624804171660402780),(1926,1139547609419407541),(1927,1134992874514653262),(1928,14630469679),(1929,8486186877131357364311),(1930,626472924476817994559859818664),(1931,76473450479738993033724076),(1932,9298140900131283918875),(1933,9298167940976811344081),(1934,86446239720618525129818159),(1935,8265123232005697019962),(1936,11585046203638290464813),(1937,8855401009271242760281),(1938,7896044216647773003834),(1939,9297861642867312123931),(1940,8043618171438351753274),(1941,708177872841365309530366246959),(1942,8486484144393913065499),(1943,1499182),(1944,138554170458236),(1945,16913318012),(1946,1035907084434268175),(1947,8486484127351483146333),(1948,8377239354492949303023205873852442),(1949,16913399932),(1950,11584825526706189361181),(1951,11585118260681968443421),(1952,15705309280),(1953,69823878770938177635582102),(1954,15705358510),(1955,1035946675981058131),(1956,131951194357894),(1957,626471413319574983329378107560),(1958,9150666047630171045977),(1959,981871590654828571),(1960,623994324019996159026714984582),(1961,1094496219781808306),(1962,7748470262960195641433),(1963,1099011914171326642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a684c57b0a85 0x15ec44c4f59831e 0x20fe190883e9eb7 0x3d1251fca3f07ad) (w 0x192c49e4f45873a 0x192c4314f5d9292 0x2dfc11b844c9ebf 0x2dfc35f4f619e2e)) (q (w 0x6dc0d981c5036a 0x3d9661b8a609ec7 0x3cba7b3c62b18c5 0x8dc78b4f698c9a) (w 0x1bb46ac4f6b96fe 0x35661338c748ddb 0x263a4f2ccd713c9 0x27964f286450c96))) (q (q (w 0xe2a66bce39116d 0x3343474e3985ba 0xde445540cb8196 0x378c53d4f6d9172) (w 0x293c2c54f6f947e 0x265432589ea9ee3 0x1dd41b283c49ee7 0xf2c3168cc69eeb)) (q (w 0x3d5e3548f56998f 0x3dde15c84a50d1d 0x14fa7bcc513081d 0x102c24044238846) (w 0x18042df8d4e9ef7 0x16fc2e086688c03 0x108e2118c049a9f 0x3df61f280c30bb5)))) (q (q (q (w 0x109c29f4f7f8bde 0x2d0433c4f81980a 0x3e0e59e8b989683 0x2cf65cc8b3d0cfd) (w 0xed2675c0df19d5 0xa40f542438486 0x176c20a8b2304ba 0x3872014c5ef0ce2)) (q (w 0xed60c9811b1476 0x35bc5de84a1175d 0x301220ac50b1592 0x35425d7c3d10936) (w 0x70c7a84d518206 0x3e160bc8de29ea3 0xdd47c3c693027d 0x3d460db8f509f13))) (q (q (w 0x2aca0a5c14b1a95 0x2f443454d4b9baa 0x24f25e8c6d517d2 0x17b45ce4f8b9e12) (w 0x322424b8ca0973b 0xce436b4f8d8a26 0x321463685ed0d66 0x3e4620184e09f1f)) (q (w 0x36ea7c9cbcd175d 0x252a7cacaf10b5a 0x3e6649e8f978c8e 0x26f25b4cb691239) (w 0xb42744f279e4e 0xde4449402d8062 0xd141b688871116 0x391c39e877515f2))))) (q (q (q (q (w 0x4e429a4f9b9cee 0x3e7e03f88509f3b 0x1f0e50b87c31f39 0x18e46da85ef13c9) (w 0x27527d0c5a31a9e 0x3e964c58fa38c8e 0x120c3e14fa796b2 0x389c78d4fa981be)) (q (w 0x33842418a189e37 0x26142a58d810f86 0x198c6b988b09b03 0x198e49389c510d2) (w 0x22e442481390f8d 0x3c2c3ec87450c8e 0x191c4da4d738cc6 0x31d26b9cd731e17))) (q (q (w 0x23847514fab8f1a 0x1244ab4fad8836 0x2d5a7d7c997130a 0x33844f24fb18742) (w 0x164a7c6cf8d16b2 0x1edc2d68449149e 0xe8401e89a91f67 0x3ce27dac1811f62)) (q (w 0x2fc09f87830d22 0x36cc7974fb786da 0x2a8a7ddceeb1f73 0x1b5c34885ed1e8e) (w 0x3edc1868fbb0daa 0x139406f8f9a9547 0x1dec6568d870906 0xe4c01e8b390422)))) (q (q (q (w 0x3b2c4c78aa312ae 0x265c4c288ab110e 0x24bc18b8fb69547 0xe74323889313e6) (w 0x8447d64b3991c2 0x18dc14d87329e8f 0x3d1c45c808b1cf2 0x3e32399c36511c2)) (q (w 0x1ccc01e8b39081e 0x3ed42a58e1d1546 0x38745518f0b0e32 0x2d5a399c54b1f6a) (w 0x1cce3998b398726 0xa2431c811504c9 0x21441ce84e908f6 0x83c01e807301be))) (q (q (w 0x3d1c5308e830f8e 0x23044f18b0f1f5a 0x27d41bc87c90e8a 0x68479541158a96) (w 0x4544b68393007a 0x3c9c1bc87c90e8a 0x2a8c39989f5137a 0x45670e8fb50a96)) (q (w 0x1b5472683270745 0x1a0411a83b704b6 0x186430e866f0bf2 0x319421f84e71772) (w 0x130c2c985a307a6 0x387408a8fb315e2 0x379a08acfb5067a 0xe7401e8e87141a)))))) (q (q (q (q (q (w 0x218c41e8ecd1242 0x4e41b28193032e 0x265c4c288ab12ae 0x2fc79a809886f3) (w 0xce2399c139171e 0x1b4436b82850d4e 0x2fb439985f7045a 0x64c0cb8d4f1b6a)) (q (w 0x3612399c39d0b46 0x1ccc46b4aa38b7a 0x361632589628e67 0x1cce6da8bed0e66) (w 0x1ccc73cc64b1365 0x160c5518db517da 0x2b0e5618cd88e67 0x27b2399c7330fc1))) (q (q (w 0xde439989ed8c96 0x3e845518db517da 0x66408a85831f6a 0xf342c54115822a) (w 0x1a9c64243798796 0x19a411a8ece8e67 0x162c224861d0cde 0x353c1bc84c31792)) (q (w 0x3a1e6a88f949d07 0x162c222817d1d05 0xe841cf8e870986 0x4541bc858f067a) (w 0x4542c7817f1f62 0x5fe1d087e082fb 0x3ec6dd4e83932e 0x3a1e27084e50b9a)))) (q (q (q (w 0x37c3318d731b01 0xcf42a584e51d0e 0x45478d8ce102fa 0x1e346ac866e8cc7) (w 0x3e742c587c90892 0x152c33184830986 0x45478d8d4f0c72 0x26d432389848cc7)) (q (w 0x279438c86631ab3 0x3a7c01e839d11ae 0x1e1405f466382fa 0x261c7758f751ae7) (w 0x1d141248a609b03 0x4e47ce87c9195a 0x32242478e028493 0xc5c6b94e878bda))) (q (q (w 0x271449789f31eea 0xf41ce8d810c8e 0x35ce38c88d71d3e 0xf41448e871ab2) (w 0x4543318e9f13ca 0x11247b8466382fa 0x1f426c0c7b70b5a 0x367c2ce82670efa)) (q (w 0x22c4455882d08d2 0x1c446b1477d86ca 0x162c41284c30996 0x152c31184490dca) (w 0x1e1451c8ac2905b 0x19bc1338c750f06 0x3c6c3be8139105a 0x2fa3bec3650a96))))) (q (q (q (q (w 0x2a743e34ac3861a 0x111443d4d6388d2 0x20b43e8809290f7 0x4e42a583651eea) (w 0x1f466c289568127 0x24e3be82890125 0x24c3bece791309 0x26a4548803d0fa2)) (q (w 0x5f43318d811616 0x35b47ce4093822a 0x11245dc417d8272 0x10dc43d4663888a) (w 0xe4415e482d887e 0x367e4d489229b0b 0x24c59c8e879b02 0x191c4fa4093822a))) (q (q (w 0x17e42ba4ecf932e 0x3b3c6c089ec8aeb 0x24c4cb811513db 0x45659083c68127) (w 0x24c1e3c63d16b9 0x1adc24187128c7b 0x16b43118a4f191a 0x1c4e2a589e70f6e)) (q (w 0x259a5aec95706ca 0x2d74389864106ca 0x279a389c63d0126 0x3ecc4f34b5d9b02) (w 0xaf2785c63d0126 0x6647854f1b894a 0x24c31e8b5d0e26 0x26dc32089848e27)))) (q (q (q (w 0x1c4e389809316bb 0x3ecc6c085c11b69 0x1c4c31e87b7121e 0x205a31ec09313ce) (w 0x3ea450c4713818e 0x37c3e14f0b9bc6 0x3cae0c788629e4f 0x1a221e2c7750789)) (q (w 0x3c6a7a3c6d10b9a 0x1b54344868b065e 0x3d1c2704827904e 0x3dc632089fa9e37) (w 0x24e31e89970126 0x2ee44f345a18b42 0x7fc1338fae8c7b 0x11144c383c709da))) (q (q (w 0x360404984c70b16 0xe8401e4f8d8b42 0x36043278d731f2b 0x30fa6b9cf8d0b42) (w 0x35cc6ac4c3f9eea 0xf1a6b9c5a11b02 0xf4c6c08d7319c2 0x24c263858b088a)) (q (w 0x30fc4554ce18b42 0x5ee263817a9ae7 0x1f445488c3f1615 0x1df4276854b02f6) (w 0x168404983790b1e 0x35cc4ab417b99c2 0x27921bcc987130a 0xe7c4904c3f99c2))))))) (q (q (q (q (q (q (w 0x1f643c683ad062a 0x255c43183650b36 0x96c01e4d73930e 0x193c30e81ff1eeb) (w 0x152c6b98f8d93ce 0x10fc224844509da 0x33842d084c70b16 0x30fc049817b0a36)) (q (w 0x5ec7c6837882f7 0x13b42a58ce1187e 0x162c21f8449088a 0x24e04984c70b42) (w 0x16840498e871672 0x26b431b88b08127 0x24c4f6899682f7 0x8445b640938b42))) (q (q (w 0x218c4c783630646 0x255c4ca8ecb110e 0x3b341ce89208423 0x22ac1088363007a) (w 0x255c765888710c6 0x176c06180288423 0x162e2f783e506f3 0x2ac42be8fa713ca)) (q (w 0x24c19e8585156e 0xf9c5f045a1878e 0x1394241824887cf 0x4061ce8101007a) (w 0x28e455280770689 0x40477583ad0f06 0x263c45583630422 0x1de4708957110e)))) (q (q (q (w 0x1e0c2c684cb1e71 0xc5c14483ad1606 0xd8c6b1892f1092 0x271444989f3073a) (w 0x3a7c46b8647007a 0x152c47080770e32 0x3ec42d080931ab2 0x353c6914077878e)) (q (w 0x31c34741018b16 0x348a108c4e51b76 0x167406f89c114d6 0x1f3c22f854b02de) (w 0x3e743e48aa50e8a 0x45408081390906 0x16842a589e511ae 0x1dc2c385891f62))) (q (q (w 0x1de1e38d590126 0x11e2080cac702dd 0xe7c6e742498512 0x112464783a107ae) (w 0x1edc2d681070b82 0x16867c28cf2820f 0x1dc08383a113e1 0x3c9c27446378126)) (q (w 0x18408a83e50906 0x33cc78588d680c3 0xf5c03089e707ae 0x152c2c0857d156e) (w 0x1eda08ac093067a 0x261c548864117f2 0x18dc03b8093022a 0x323c03083d6822b))))) (q (q (q (q (w 0x1edc2d685c10892 0x3432030c0930a96 0x41c54848498c4e 0x27b6049858500ee) (w 0x16144f680611521 0x45603b8093022a 0x16b42248c8f0b19 0x16844f349ed8f6e)) (q (w 0x15f44d88ab1020e 0xc5c08041078126 0x75406180df124a 0x16b41f2816709d2) (w 0x22bc73b8e791376 0x26b45588585020e 0x4544d8898512b6 0x349a083c0770126))) (q (q (w 0x112431e41158796 0x16862c683d3088a 0x27b408a8af10986 0x41c2cb80770126) (w 0x37c63389248c7b 0x13a40ea80c30fb2 0xf940b38c2b0536 0x261469189b70d16)) (q (w 0x1842e086270dce 0x24c2a587b70b5a 0x290e521898a80c3 0x2d3465d83871c99) (w 0x28bc4248f67050a 0x26a44f3803d0c4e 0x2c0e18f8702958f 0x290c563cac71a45)))) (q (q (q (w 0x18dc03080930b12 0x18603b81070c7a 0x2bc433184c30b19 0xbf45e840779562) (w 0x378c2d783b50d16 0x103c51d8ab10be6 0xce2083c6a30da2 0x375c27482dd01fa)) (q (w 0x29a457a8f570b9a 0x2fa43688a3b073e 0x1a2a07ecd510d46 0x3f42d7839f14d2) (w 0x3f651d86a31aa2 0x2bd42e6811b09d1 0x12940d2832d14d2 0x1a8c3688a3b1e36))) (q (q (w 0x24c030810701fa 0xcb40d242fd867a 0x2bc434584a514d2 0x1a8c51d82fd0b5e) (w 0x184083811501fa 0x205a07ec33d0126 0x16bc50c868b094a 0x3f469185f31bc6)) (q (w 0x1b442078a3b067a 0x3f604980610d46 0x33c2083c6a305f1 0x21e445387c906c6) (w 0xbf647087c30a6a 0x18de1b18cf91841 0xbf44ad888b115e 0x2ac46f180df02f2)))))) (q (q (q (q (q (w 0x1a8c368840f0a96 0xe2a17eca3b061a 0x375c5e482dd166e 0x1a8c19e82fd022a) (w 0x130c2418a3b081e 0x348c2fb89e685fb 0x3f40838a1905fa 0x1a8c368840f1476)) (q (w 0x3612030c09300c2 0x16f4590868b094a 0x18207ecab103a2 0xedc42441079672) (w 0x1edc2c08aa300ee 0x36a403b42fd8c4e 0x189c3db82fd022a 0x3f42e183d680ef))) (q (q (w 0x373207ec57d0b02 0xf940b384e90066 0x1dc67e42fd8b5a 0x1840838393007a) (w 0x28bc1eb40778126 0x18f63138aa3169a 0x7440e585c31e95 0xe1431e8d24902f)) (q (w 0xe4c03b85890b0e 0x1de083809300c2 0x2ee2083c9ed13cd 0x23841a14a439c46) (w 0xf5c26184e094d3 0x16bc22485f30b9a 0x39347818ce91c36 0x1b445f48827065e)))) (q (q (q (w 0x1dc3518a3b081e 0x186049833d00c2 0x221a03bc5111561 0x39f438c845909c6) (w 0x1d145528f6d0a6e 0x3d042cd87d90f9e 0xc5c66a432f91c2 0xcbc4dd895b124a)) (q (w 0x7fc1338a3f0f6e 0x13b42a583a1073a 0x45419e8ab71412 0xcbe263858d0892) (w 0x209e08a89ed0cc5 0x1634197803d1d3e 0x131c19e8ab700ee 0xf2197c09300c2))) (q (q (w 0x3a7c0ff85db04ba 0x10442028a0913ca 0x1840498fa51a46 0x2a8c6a94b4d865e) (w 0xcbc2c48b4d16db 0x1da197c0610126 0x29544b34ab7956e 0x2d3619783c694ab)) (q (w 0x24c55b832f020e 0x279a083c061067a 0x14be2978ab796c6 0x27664c5864113b1) (w 0x131c5a6852f1452 0x16242c2832f00c2 0xec2083c093020e 0x2ce4083432f971e))))) (q (q (q (q (w 0x3f628880fc8a5f 0x2aa46a98589104d 0x14bc07e89c1130e 0x24c0838061067a) (w 0x27b408a85a081fb 0x165c03084c70126 0x348a07ec52f01fa 0xe145b68817156e)) (q (w 0x24c29780fd0b12 0x7fa07ec10700c2 0x2bd416b838b0476 0x375c19e87730b5e) (w 0x112422280930d46 0x3f428984c70b1a 0x336c29a410780c2 0x1f6438888e114d2))) (q (q (w 0xf1a297c7cf154a 0x4bc79c4107820e 0x41c14983c68b43 0x2582083c0fd0126) (w 0xd741c285331422 0x2b8c241830d0836 0x262c5908b2913aa 0x152c0838d231362)) (q (w 0x18407e85170126 0x1a34549877a820f 0x1b3c10782d7068a 0x29ec2fc861d166e) (w 0x205e097835d0d46 0x11941ee85e30801 0xeb469681110f36 0x35440b89c7075e)))) (q (q (q (w 0x1e0c39a815901a6 0x270c4ae812f1e72 0x237c4c38869111a 0x144c27689bf12ea) (w 0x34e1ae851b0d46 0x220c0978d6d1b0d 0xb5c346848317be 0x2cdc1338e4d041e)) (q (w 0xeac2fc86190c3a 0xd7435184ed14f6 0x3b2c79c888681ab 0x220c13788948223) (w 0x14bc1d0803d0b42 0x34c06a859b0f9e 0x34e1ae86a309da 0x20404e803901a1))) (q (q (w 0x624501884108d6 0x261c46f8975137e 0x336c7ce4081938e 0x1cf43ba8af914d2) (w 0xf404088b102f6 0x1cd438e812f130e 0x7bc1c9888d0b42 0x33a414988690d9e)) (q (w 0x16844ce40818d46 0xe040408c770222 0x144c27680d30526 0x1df41ae851b0d46) (w 0x10b42228449087e 0x152c4f6858d1bae 0x24c3518513098e 0x206083806101fa)))))))) (q (q (q (q (q (q (q (w 0x2042c48aa31a45 0x18407e8517020e 0x3a7c29640618126 0x38742c78f990732) (w 0x22b44cb408180c2 0x198c5de8c528127 0x130c65c409d9b52 0x3ecc04e89e681a3)) (q (w 0x27670e858f0102 0x21ec12d89a90a59 0x103c6508bc90c3a 0x3ecc06885930892) (w 0x2742898e1d0102 0x2047d989e70b1e 0x1841cc8f988103 0x3462618f52813b))) (q (q (w 0x233204ec09d16ad 0x3e62069c28f052a 0x77c56a40d580c2 0xfac0f385dc81fb) (w 0x36d42c58f5c820f 0x251c2bf8b591c96 0x4446c08f5c8223 0x3c24030809d0102)) (q (w 0xe64088c061127a 0x36d417e89f082b3 0x27455183971c96 0x2042c181590222) (w 0x130c2638af08103 0x36040ac89f08223 0x2b02040c09d0102 0x37c080409d81ca)))) (q (q (q (w 0xf940b384e903aa 0x1fc41b41598b5a 0x99c14480df1512 0x18f44248f6f06ba) (w 0x229449e894716b2 0x49c0ac8f8b0742 0xc5c4a083a1114a 0x246c49e87e112a2)) (q (w 0x1ca20acc9391102 0x242403880a70e76 0x386c74b802d024e 0xce408581a3114a) (w 0xed442e81790772 0x104c2068a19094a 0x17f4368830d1bc6 0x564351890f1476))) (q (q (w 0x160448d89411272 0x251c03b8ab10afa 0x24f47cb85851102 0x3b12016c0610102) (w 0xb41c9803d00c2 0x251c4138f08805b 0x1c60308081127a 0x27b403881110b19)) (q (w 0x3540168081022a 0x24f45f68f08805b 0x20403089471a46 0x16244a38ac680e3) (w 0xb403080710102 0x2d8c17e402d81aa 0xb41778f5c80e3 0xb6040806101aa))))) (q (q (q (q (w 0x1de016839916ad 0x35603f827b1631 0x17041cc807107ad 0x27b43db8c8f0b02) (w 0x42e01680810b5a 0x42c016839913e1 0x1c44d4410b80ee 0x348c03b8399007a)) (q (w 0x42c016837f15c6 0x189c521402d8102 0x393478a407195c6 0x255c58c88aa80ef) (w 0x42e1ce87e08103 0xe5c030893d005a 0x4441f7402d805a 0x2652030c02d15e2))) (q (q (w 0x2dd440841599746 0x392c0c2417b9c6e 0x114462241899b6a 0x11542ce426f88b2) (w 0x2a943a287cf02e2 0x9be13785370f92 0x99c03981d504c9 0x1dc41d8817305ea)) (q (w 0x39b216bc78d0e8a 0x38d476d85ed0c6a 0x1865e6806085fb 0x22f21c0c5f91afd) (w 0x360c1c043b59a62 0xa4c0e485f90666 0x3e656480f88667 0x90e74282431145)))) (q (q (q (w 0x2d621c0c2870079 0x81c78243b98b7a 0x8fc36886d70d4e 0x103c116812b0bee) (w 0x18ac21b866e845b 0xfbe56684d887bb 0xee45588bc50459 0x16042b788310b7a)) (q (w 0x2ac2116c6a30afa 0x144c20786d10bee 0x22aa116c6a3045a 0x10064c189211a92) (w 0x114623986611975 0x11960b78a171775 0x321476a82df1ca1 0xd4e1a985388aff))) (q (q (w 0xce20c4c5710311 0x11cc77c458385be 0x298450680be8b17 0x49404c8d9c8b1f) (w 0x1b542fb8c2e8133 0x1acc3cf45938dae 0x153c2ce45e387ae 0xa2442645fd88c2)) (q (w 0x12cc05c87908c7b 0x12f405687908173 0x198631a8c14897b 0x303a38ec6af1909) (w 0x38d211fc773047e 0x1cd614787298c56 0x38408980ad02dd 0x3865ee861e815b)))))) (q (q (q (q (q (w 0x1e4627d8c1b17e9 0x1e7e15281251111 0x359a32ec65d19e5 0xb7437948118f76) (w 0x209e35886d5102f 0x376a43dcd5f09b1 0x1a445f48ad9f06 0x2586142803c80d3)) (q (w 0x260e2f6851d1909 0x25324cec43f0851 0x4e444449b1854a 0x8a41a249c1854a) (w 0x2e3c5b449ed8462 0x14ce2a585329407 0x1ed2508c58101e9 0x28643684a439cce))) (q (q (w 0x342144a69990a 0x1dcc2e18b589527 0x2ac42d1815c9547 0x17b463e415d8ade) (w 0x142631385088b47 0x16aa483c635120d 0x17e457f8c6d163a 0x2b0609c8f64956f)) (q (w 0x2a8e642871d1545 0x1e2c54b8a570b39 0x261c14089031676 0x2a8c71a845f107a) (w 0x18d411f848f0d0e 0x2adc38e89571cea 0x3b541868c850d62 0x2b1e56b86f294af)))) (q (q (q (w 0xb840e2849d099d 0x270c32289c495ab 0x250c40f888c95eb 0x1abc5f44b2192ba) (w 0x391c23289409653 0x17e471486d888cb 0x2d363138e229677 0x2da630c843d1975)) (q (w 0x1b4437785f715ad 0x26a4712890296db 0x8dc37a4b7593ca 0x2e3e31a8b7f105a) (w 0x24f422f852f0b39 0x261c1be86610742 0x8b47268219130a 0x17dc5b6835d0a96))) (q (q (w 0x1a8c70d8c8b0976 0x16c458e8a3b15fe 0x240c4f286271316 0x1b6210cca571352) (w 0x39d428484bb0bee 0x262c5c28b3b133a 0x385a297c6270c32 0x1ac473a85f9050a)) (q (w 0x2dd45bf821d0a5e 0x27944d489030432 0x100c2ea421994ae 0x3bac4ab452f98fa) (w 0x240e27d8d188db3 0x221a52bc19310c5 0x16b44f34b1d8326 0x156466c4b3b878e))))) (q (q (q (q (w 0x2dd6093890896db 0x38ca5d1c3990079 0x17343684bbb85ba 0x1b442c186d697a3) (w 0x2fe65ed8a3a8b07 0x2ac42be85ef1c25 0x306e0fd8d16982b 0x288a023c399008d)) (q (w 0x19bc33482670bbe 0x37ec5048ab69447 0x29ec0e486270dea 0x30ae2d585b10be2) (w 0x14da023c047021d 0x1e6a087c6e50c0e 0x24ba617c4ef09e6 0x362c49846458c8a))) (q (q (w 0x8ac1688b5a987f 0x2b408981f9002e 0x7e60b981170762 0x2c0a168c4771799) (w 0xebc1d6827304ee 0x105628884149607 0x2d6e29f8e410a85 0x311662c851300c1)) (q (w 0xeb20fcc1f90759 0x314e0908a0f941e 0x41608281090f5d 0x22ba084c3651d45) (w 0x319e6b384d71332 0x31de4a883171271 0x25321dac3b51265 0x34e263ec9b70272)))) (q (q (q (w 0x24441a04cb98872 0x2c92488c77515ba 0x2dd2592c1c70c6a 0x2aac79f416582ca) (w 0x33661528e8f16eb 0x336e26b8ac51cdd 0x33a627d8ce181d2 0x2fa678cd530431)) (q (w 0xd4a55fce6f157e 0x124a1a9ca170272 0x124e26b84d90962 0x33ba258c4750c19) (w 0x1ba444b89b90842 0x3b3462d81210272 0x2ab44e48873062a 0x276c289851b0a2e))) (q (q (w 0x24cc0bf88bd09da 0xe4c4b48365073a 0x135a306c64f122a 0x1ecc1da8cf988b6) (w 0x22f449980f30e76 0x119c60789f69a2f 0x149c4e4859f08be 0x31d4749826710e6)) (q (w 0x27a468b87830f9e 0xd9430689a70c96 0xe4c1ce89691266 0x13b40bf864f122a) (w 0xf432789928c1b 0x186a68bc3a1122b 0x264a68cc6f5046e 0xd7c0df4d278c82))))))) (q (q (q (q (q (q (w 0x27f45ed8ed49aa3 0xc3418a831710e6 0x1ee42f14d5f93b6 0x1b542d885f91c4a) (w 0x18346088ed50dae 0x276c186831713fa 0x178e4ff839d1266 0x21cc51484951e85)) (q (w 0x3944d389e91ba6 0xed4325812101be 0x1cec761817102e6 0x2fc2c787831372) (w 0x22f44ed89ff0bc6 0x1cc1ce89331a2e 0x28845c24d6384c6 0x10a42b983ad13fa))) (q (q (w 0xf5c1ae8d5f1c6a 0x10f45a685b100ba 0xeac5bf861d0bbe 0x358c31388491c2e) (w 0x264c4ed825f04c6 0x18f212fc39d1266 0x177c0908e170f8e 0x1a4426286c519f6)) (q (w 0x22f44ed8ad7170a 0x28743c1873b1a2e 0xd4c4d345738f0e 0x27f42b989b914a6) (w 0xf445eb8d5f0e3a 0xe744998d17117a 0x187420b8b7f0b62 0x1e0c552873b0c4e)))) (q (q (q (w 0x10fc3b98d0086a7 0x276c1a983d7087a 0x2dfc2d886270c3a 0x21242f78dc086a7) (w 0xec22b9c627198a 0x29ec133843d1abe 0x99c5be463d9c2e 0x173c2f6826513fa)) (q (w 0x16c42b983530c7a 0xe744998b7f0c3a 0x14245b443538c4e 0x189c4ed8e350b62) (w 0x26e2284c3ab1092 0x1b1409c86911a0a 0x1e1c51c8a1d068a 0x27f418b83ad0f06))) (q (q (w 0x177c5a6835d0a12 0x96c4248e170756 0x22f44ed8353041e 0xe7449989931a2e) (w 0x3cc26c435384be 0x17744d383d90a13 0x185c21084831846 0x225c2aa8cef0a86)) (q (w 0x4e409289e91372 0x1ecc1a2864b0242 0x345c45e89db1472 0x32e22b9c20f1326) (w 0x1a4437086e3045e 0xc5c4fe860d0daa 0x2fc18681f7061e 0x23bc3c1881b18ea))))) (q (q (q (q (w 0x9842b9460d86ca 0x15ce1ce8933043a 0x269c6e98ec3169d 0xed406f81211372) (w 0x1fc60e87c714c2 0x185e68b88bd13b6 0x26e420b8ee71391 0x174c24a8621033a)) (q (w 0x21cc51484e909ca 0xbd44d380df01ca 0x9941e881d51a8a 0x185c42682890962) (w 0x22f44ed85730bc6 0x97c1ce89331a2e 0x1cec1a989ff06ca 0x192c4f48aa51572))) (q (q (w 0x28a4014425f9326 0x269c535887307ca 0x30741da80df01ca 0xf2c124884d00fe) (w 0x1cec32589e904be 0x24cc1a989ff0c1a 0x345c45e89db073a 0x1f84302899313ee)) (q (w 0x253c69386e91326 0xd4e1c987e084bf 0x97e12f89691326 0x29ea1dac0c50ea1) (w 0x2c62258c3ab0412 0x35e22b9c31501ca 0x2f1c36b45d3862a 0x47a2f1c6d30d5e)))) (q (q (q (w 0xfbc69840dd81ba 0x28240ff43ef81e6 0x18363fe867a83ff 0x271a30bc43d0e49) (w 0x2d14458463d9e46 0x266c23589c68dd3 0x86e10d861a88d7 0xce2392c64b110d)) (q (w 0x1a946448edb0a42 0x123e0e381cd091e 0x14860e78eb5047d 0xc9e19386a71db5) (w 0x1d4619685270dad 0x13245958b590a55 0x378476d8ed5181e 0x1d1c3af827c8993))) (q (q (w 0x13dc07484d684fb 0x1d7e3d984d88a57 0x14d2426c4cb0b29 0x2dd46104535995a) (w 0x25ac5e7885e90e7 0x1cec50e8783075a 0x2cac72248978e7e 0x15dc07a48bd87ae)) (q (w 0xf343578ac691df 0xf3424a8cfa9267 0x25a62e08e30929f 0x264e354849b0d19) (w 0x862273c3d109cd 0xf5449942198526 0x266e1e98cc69267 0x7fa1f3c3cb07cd)))))) (q (q (q (q (q (w 0xf544a741ff9bc2 0x18e66a7863887ab 0x2c224a7cd4f1771 0x2b8c71149a7881e) (w 0x27260b58f069373 0x4424edc7a11999 0xf2c3314111879a 0x19760e5865c8cc7)) (q (w 0x306a4f4c1ab14f9 0xc6c67449f78b6e 0x28861498cf093fb 0x2e2171c2e315a9) (w 0x134463340b9877e 0x29f62de8c2a94d7 0x198a1f3c3cf07cd 0x73417e466387a6))) (q (q (w 0x1056289841485fb 0x1f41368a1302e1 0x284e28d8e5c80fb 0x136256ac43d0b4d) (w 0x123c7004ae387b2 0x3472247ce35181e 0x2e1c4514b0989ea 0x2d3e34084e0968b)) (q (w 0x29ba5bac12f1119 0x3e7c4604a6f9cee 0x15140a18880970f 0x50e298854b0ac6) (w 0x3d1a2b1c7130d19 0x49c13747138d4a 0x206613f88189773 0x9bc09c83991295)))) (q (q (q (w 0x193c01e86471ab2 0x154c3f68892978f 0xf41408bc71de6 0x191c6ac83c70c9e) (w 0x154c5dc4bc79e82 0x2f5e08f8862979f 0x2da43378efd0cd1 0x24f260dc7b90c52)) (q (w 0x30ae45589850272 0x1a3a633cea10441 0x552663c4a50576 0x34047405b80b6) (w 0xb1c05b408f8012 0xb1e63b891a82ab 0x24c44b3831713f1 0x33360c8887098ef))) (q (q (w 0x11fa674cc1b1a25 0x19c431984750806 0x19044fc4cf18cd6 0x1941208c8a9a0b) (w 0x345e18b80be8483 0x254a693c551132d 0x2c3e587888106ea 0x5a26a7c6ab1991)) (q (w 0x261202bc05700b6 0xd24379405b9a4e 0x138420183d70d52 0x12ac2a44d278b4e) (w 0xd9462444ab8a8a 0x18644b486208a93 0x253c28885a68c43 0xd9415289fe9893))))) (q (q (q (q (w 0x22da4ffc345068e 0x35ea45bc92d01e6 0x255a6afc4c71412 0x38a233c96708ce) (w 0x2f1436b40e3884e 0x359e28d84e49ac7 0x35b63178b371c35 0xba3b0c2850ec1)) (q (w 0x1a3a6b9c6a718e6 0x150c6c880c5036e 0x128462e842709ca 0x35cc3104d7b9492) (w 0x167c2318eae9aff 0x8944f44d818b36 0x360e1a1834100a6 0x1bd2167c3f7059d))) (q (q (w 0x361669183d70c66 0x2c4253fc43914fd 0x3cba6c3c5ed1abe 0xa940bd4d8b8c86) (w 0x37061cc8e7a82f7 0x119479a80df17ad 0xebc3c1873b02e2 0x3d745858e770f22)) (q (w 0x13ec7af8a068f23 0x61c1ce8a0319aa 0xd741bd82e10f22 0x1f4425d86ab0de2) (w 0x99c14482871c9a 0x104c7b98f67163e 0x1974116802d0756 0xee45588d5319e6)))) (q (q (q (w 0x189c6898da90b62 0x16144d489e5007a 0xb862b785810afa 0x279a1dcc7c10a6d) (w 0x329c2a342e185c2 0x12ee0e781c7081a 0x25944978b7d13e5 0x197632388928afb)) (q (w 0x1e4609388e11101 0x1f062c2888f1561 0x1e4673b87911281 0x2e6a447ccf502dd) (w 0x1a8c5f44a078c6a 0x197632e8886963f 0x2df6443836312ad 0x2f5e4b58e9310e9))) (q (q (w 0x329e433831512b5 0x1a6267ac6470fad 0x193c2964da9850a 0x3394698887e8a5b) (w 0x374e27688e49b9f 0x205a6ebc4e71779 0x114c2cf481785be 0x1f3c39f8acb09ae)) (q (w 0xb3c2cd4ddb8e76 0x1f3c1d783ad0b3a 0x1cf439d87370f06 0x2470c42cf86c6) (w 0x304633a8c109c03 0x303a68cc62f1a31 0x250a70cce35088e 0x2234458895d0132))))))))) (q (q (q (q (q (q (q (q (w 0x103c16e80769c3b 0x1de0328a3b163e 0x207a16ec5ad0195 0x1392207c36316d6) (w 0x59a5b5c4970a1e 0x16b41f28b631a66 0x2cbc1558e909a67 0x161c1d44e23892e)) (q (w 0x161e6958c1a8753 0x22c2067c0cf0da9 0x354a60dc9271112 0xe6449c4e2991de) (w 0x38ce3a28a171c63 0x20542cf865b0d91 0x25ac5018e330fb2 0x25b2321c643007a))) (q (q (w 0x1b24321845f193e 0x1f6440a859f11ca 0x280c4b585051c66 0x190e42f891d01ca) (w 0x39bc00e804d0275 0x29b40b780ad05ea 0x20543a287310ee2 0x25b4349870f0d8e)) (q (w 0x25542cf845f14f6 0x2b60728505119e 0x3943b88e6f1c61 0x177c05684668277) (w 0x1f6440a859f0d92 0x25ac28286430276 0x2b642f8a03123a 0x25b453d865b12cd)))) (q (q (q (w 0x2d7c36486930bbe 0x4ee22f8505102a 0x20c233c3fb0979 0x45c08982f5003a) (w 0x1cc43b88a6d02de 0x166c219813b0e8a 0x233c4aa895f0b3e 0xbd2041c0e50a0a)) (q (w 0x1d143b88a6d04aa 0x2b401e80830fb2 0x24744b5885f01ca 0x3fc46840839406) (w 0x36f46b740ad81f6 0xeac25882988277 0x1de12080768c87 0x196e3138d0b1a25))) (q (q (w 0x37ac71a82011d01 0x28ec5e28b008e1f 0x10a5fcc6a317f2 0x2d8c1eb4043841a) (w 0x2d3453d4b638552 0x35dc222853e993f 0x342e74684a108fe 0x206220dc41b1d45)) (q (w 0x64c44848199592 0x283450b4ac990da 0x99c1224dbd817e 0xe2a122c3b1075a) (w 0x221a718c6f31186 0x13d46694e338c82 0x1ecc3c687d49c83 0x197c54647d58f7a))))) (q (q (q (q (w 0x2dbc20d46598cb2 0x36ea20dc95113e6 0x34f232fcdcd09be 0x30cc1eb8403169e) (w 0x321457f83d7121e 0x378470c8aad1912 0x39346f5490f8bda 0x158c36a4a8d9c9e)) (q (w 0x158e24b86a509ca 0x2d3e2fc8d550dad 0x11dc5b7c49715e1 0x2dba644c51316b2) (w 0x2bc25b7c3cd0a1a 0x2f442704af19f22 0xf5c38984e097a3 0x17341084713955a))) (q (q (w 0x31c2754d5589c2 0x391e344868d0b9a 0x13846aa85cd198d 0x270a6aace470d9a) (w 0xe403d49c39e26 0x1ee2f689e48073 0x5cc0b780790539 0x152c67b879680f3)) (q (w 0x97e1cc825e9c8f 0x394484831b15a5 0x25e04b81169213 0x2b4e1be86350de9) (w 0x190e32186610899 0xbd212fc25f1229 0x2aac78049158636 0x1bb45c24e4b9e7e)))) (q (q (q (w 0x39b676e859c9ccf 0x19ba73bc8491699 0x14ba4dccd0d1372 0xeaa73cc23f0bda) (w 0x3a161ae8e779cee 0x163a743c4531869 0x8246ae4e8f80fe 0x17b42978c0e9abb)) (q (w 0xe441ce88fe9d23 0xe3274bcb1511ff 0x4bc441438d8d0e 0x3a8e32088709d43) (w 0x18fc4364eb590c6 0x198c3148c488c7f 0x144c31f887116b2 0x18fe285886b177a))) (q (q (w 0x18a457b825b0a59 0xedc197885e8a5b 0x217a331c267072e 0x31d41c0c64f0702) (w 0x20543c6866310ba 0x35bc43b86930d86 0x1444276852d04be 0x177c431851310ea)) (q (w 0x18a4337826709ce 0x21ac2858b59177a 0x2e4c4318ea30c7e 0x1284620451190c6) (w 0x2162296c25f0d22 0xd4437a463f8c9e 0x198e7af886c86a3 0x169c722849715e1)))))) (q (q (q (q (q (w 0x21b67b4886c90b3 0x301c60e8af310bd 0xb2579c78d0e8a 0x17bc1bc4b939566) (w 0x130c5c98d35179a 0xe021bcc5a709c2 0x19c41c0c2671542 0xe741c98a029543)) (q (w 0x208401e8a1d0d8a 0x19bc31186df0c9e 0x1a4c55085df0702 0xb412f8b1110ea) (w 0x36d45e6885310ce 0x169c2a5837907ca 0x198c431887710d6 0xe7450143798a22))) (q (q (w 0xe4c42f8d0f0703 0x21d412f85590d26 0x18fe431863f10ee 0xe6442e83811d1d) (w 0x217c42a864f007a 0x18fc42981990302 0xde423d882910c6 0xe3c42f438190ee)) (q (w 0x3bd41b6837510ba 0x217231fc55915e6 0x21547478e9d1746 0x214c0cc818110be) (w 0x11ec41488630c7e 0x300c06f887706f2 0x32142bf830d0d22 0x144433183811daa)))) (q (q (q (w 0x3e041da88568703 0x2f3424a84e518ba 0x2d64288838110ce 0xde4239847710d6) (w 0x5e46638e108703 0x2e7c2d68aaf17ee 0x2d641c0849709ca 0x1444435866306f2)) (q (w 0xe062b7802c86f3 0x349c06383050579 0x3d5c24b827f09ca 0xe042d38e4508e6) (w 0x14444358379060b 0x2e140bc86ba8703 0x5e6323886f19ee 0x33dc6358da91ce1))) (q (q (w 0x193c323803d10de 0x391438e81790346 0xde429881851562 0x198c431838110d6) (w 0x215a0bcc0910a22 0x3e042728c5d018a 0x3914239849507aa 0x1444435856f0b4e)) (q (w 0xecc09d463f86f2 0x218c323886f0c4e 0x6145588e450e3a 0x21ac1c086630c7e) (w 0x219c0bc851106f2 0x2ac42d3847b1052 0x14441bc886b030a 0x4ee1c0863f0cc6))))) (q (q (q (q (w 0x3ad20bcc64110c5 0x27a41a2413b8276 0x16b4695880c86f3 0x1446703825e8703) (w 0x1544084463f87b2 0x15342a788d88213 0x2ab42b183d69053 0x214e6e2825e8ac7)) (q (w 0x97a42bcb631af5 0x372441a43c5878a 0x213c03f899490d7 0x22ac51b89869543) (w 0x2e4e2e18ed895e7 0x150a5fbc0e50275 0x1a3c12f4c418ade 0x312633a8dfa8d1f))) (q (q (w 0x175a687cf9304bd 0xa841a14bf197e2 0x1edc12f436786ce 0x349e07980468f6f) (w 0x4e47788ddd02e9 0x10142ed417581e6 0x2a16542825e9b6b 0x322a6e2c2471c3d)) (q (w 0x17cc6da4dc9805a 0x2fde5fb83289b6b 0x2262067c0cf04bd 0x64c5fb4ddd8326) (w 0x3806700825e9bf7 0x381e11f87331519 0x1d143d98cf91a61 0x33e607987d90f9e)))) (q (q (q (w 0x43e57c8add021d 0x265c4c28db31279 0x1d8401e4db38c9e 0x24f466c88868ec3) (w 0x22ac4cb88631242 0x16b42288c7a99b3 0x4e41b283429c23 0x310c3568bfe9ce3)) (q (w 0xa941878d828d5b 0x11546094d8383ee 0x304e6ed817308b6 0x3072747c0e709ee) (w 0x97a54ec469153a 0x16b46b94af795ee 0x56402d8d1c9ae7 0x228645088be9d47))) (q (q (w 0x97a250c4a104bd 0xad412f42b18562 0x1a9e353825e856b 0x97a355c6ab04bd) (w 0x1a2412f468b8d16 0x1a36346825e8d13 0x1af22d6c5ad04bd 0x298c12f46bd8cea)) (q (w 0x16ae33a85aa94c7 0x12b2340c68104bd 0x1a8c12f44ad8cea 0x1aa6354825e8d47) (w 0x97a24bc49704bd 0x127c12f449b8936 0x129e253825e893f 0x97a252c4a504bd))))))) (q (q (q (q (q (q (w 0xaec12f46a58d4a 0xae615c825e8577 0x16c2375c6750dd5 0x19d45ea45b18cea) (w 0x2f965f2825e97ab 0x97a646cc8d04bd 0x32fc12f4c8b9916 0x310e621825e997f)) (q (w 0x34d2680c6751a01 0x33b412f4d358cea 0x323e647825e99db 0x97a5f6cbed04bd) (w 0x231412f4a27944e 0x1e3e3c7825e918b 0x97a527ca4f04bd 0x317c12f4b2f965e))) (q (q (w 0x2c4633a8b1098bf 0x97a17fc2ff04bd 0x19d40c24adb95b6 0x2ace559825e830b) (w 0x97a08cc6750231 0x19d43b3490d921a 0x102e33a840a8ecf 0x2dda418c83104bd)) (q (w 0x19d46b74b778cea 0x3d633a80f49adf 0x97a523ca4704bd 0xaa412f42ab8556) (w 0x245e48b825e8553 0x97a6e5cdcb04bd 0xbc12f4dc79b8e 0x7b60f6825e805f)))) (q (q (q (w 0x97a6f4cde904bd 0x19d44d34aef95de 0x2036406825e934f 0x97a35cc6750d71) (w 0x38ac12f42f985f2 0x37fe6ff825e9c57 0x97a35fc6bf04bd 0x397412f4c7b98f6)) (q (w 0x396e72d825e9cbb 0x394a226c6750899 0x386c12f4e538cea 0x2abe557825e9c37) (w 0x97a73fce7f04bd 0x17c12f4dbb9b76 0x1c86390825e80bf 0x97a04fc09f04bd))) (q (q (w 0x3a2412f4e8d9d1a 0x3a2e745825e9d13 0x97a032c06504bd 0x16cc12f4a3b9476) (w 0x16662cc825e8b67 0x97a639cc7304bd 0xbbc12f4a45948a 0x36866d0825e85df)) (q (w 0x97a765cee504bd 0x2cb412f48d791ae 0x1aee33a86ba965b 0x3bfa5ffcbff04bd) (w 0x19d45d44ed98cea 0x276e33a89da9753 0x97a76ecf7704bd 0x19d47bd45e78bce))))) (q (q (q (q (w 0x3b9e33a8f609dcb 0x97a477c67511dd 0x32c12f4ef59ec6 0xb6016825e8197) (w 0x97a108c21104bd 0x292412f4baf975e 0x16862d0825e9493 0x97a399c73304bd)) (q (w 0x1a1412f4d4b9a96 0x56633a81588d0b 0x15fa199c6750665 0x19d417e457f8cea) (w 0x284633a8a1085fb 0x97a57fcaff04bd 0x3e412f422d845a 0x57633a815c81f3))) (q (q (w 0x97a728c6751ca1 0x19d453e4e099c12 0xc9e193825e94fb 0x97a247c48f04bd) (w 0x2db412f45218a42 0x284e509825e96db 0x12aa4c9c99304bd 0x90412f44ab8cea)) (q (w 0x35b66b6825e8483 0x97a6bdcd7b04bd 0x19d44ff4d4f9a9e 0x2c7e58f825e93ff) (w 0x97a071c0e304bd 0x35fc12f4cc7998e 0xea61d4825e9aff 0x97a699cd3304bd)))) (q (q (q (w 0x19d46c34bf997f2 0xb7616e825e9b0f 0x97a5b1cb6304bd 0x19d432147138e26) (w 0x197e32f825e8c87 0x97a644cc8904bd 0x388c12f407780ee 0x16462c8825e9c47)) (q (w 0x97a5b5cb6b04bd 0x243c12f4d0b9a16 0x2dbe5b7825e921f 0x97a714c6751c51) (w 0x19d40c44d559aaa 0x107e20f825e8313 0x97a42cc85904bd 0xc1412f40d181a2))) (q (q (w 0xe061c0825e860b 0x97a2b1c56304bd 0x372412f485790ae 0x381e703825e9b93) (w 0x97a59dcb3b04bd 0x1ab412f4e119c22 0x97e6b9825e8d5b 0x20e233ac6751d45)) (q (w 0x29544a64d079a0e 0x3a8e18b8f889ae7 0xd1203dc07b078d 0x4bc2ac836d0c16) (w 0x1e0c55c8e6e8c17 0x1ad277ecf991df3 0x74437a86f30c66 0x3bfe0cf8bf68d6b)))))) (q (q (q (q (q (w 0x1d9a5eccbd90ecd 0x3c161e884210aee 0x1a4c6888a7f0dc1 0x1b84117870a94ff) (w 0x142c6a9847c8e17 0x10f460283d71af6 0x11f65248e8d0942 0x228a6bdce9d1745)) (q (w 0x90a583c047160e 0x2fc49b4f078326 0x3c2e76a871d061a 0x99c1d68e85126d) (w 0x3c2c1978a030f2a 0x2492742c91d1256 0x307453080df199e 0x246c74287830e76))) (q (q (w 0x6241cc81991c8a 0x191c4978da70046 0x21ac41a864f11f6 0x64c0c088a3032e) (w 0x24ac49086411262 0x3a141cc891a8313 0x369c01181991c8a 0x193c47d8647125e)) (q (w 0x24ac32089310326 0x249472c8d6a999f 0x333c2c285711622 0x90c60e873b0f06) (w 0x64c42d8189008e 0x20d46d380231256 0x1904498819710d6 0x6260c088a31242)))) (q (q (q (w 0x14843998ecb007d 0x193c496892f11f6 0x2484011864b0c8e 0x21aa47dc44f0312) (w 0x228c5308ccf832e 0x20d26b5c91b0302 0x150c09087c7032e 0x60445180470942)) (q (w 0x228a785c1890ae2 0x5ca667c181199e 0x3c2c2688ccf1e0e 0x6044518d6b124a) (w 0x64c3ca4ccf9242 0x23ec667873b0f06 0x24ba3cac1991236 0x1e0c3238e451d0a))) (q (q (w 0xf8439d8931125a 0x39645838c1d01aa 0x216c0118a030486 0x248448d84d10326) (w 0x228c0cb886b106a 0x16140cc891d0302 0x24ac47d8795126e 0x9ec73b893081ab)) (q (w 0xeb4197835d04ce 0x191c39d892f0f06 0x169c23e892514c2 0x248448d80231406) (w 0x228c0cb886b106a 0x16140cc891d0302 0x23ec3ca89370312 0x64c06a80471256))))) (q (q (q (q (w 0x11f61cc8524865f 0xcbc49083991b2d 0x35642a9865c8f2b 0x386c11d86ec8cbb) (w 0x3a3433446ed8482 0x11a468348fb9d16 0x13d45848c9d0db2 0x25745708a22960f)) (q (w 0x2c1e33485df160e 0x3a645848317162d 0x1a4447d80470e9a 0xa0411d803d0de2) (w 0x18d41748d0d051a 0x73c56b856f0a96 0x333e11d8b2491f7 0x35ae31a88fb0dea))) (q (q (w 0x11c7a08e3d0d05 0x2d646bb85df1492 0x1984335845f08ea 0x1a446b58af71a1a) (w 0x1bd4461823b046e 0x317c0e782e911f6 0x18d40e786ed0c6a 0xf432782188ddb)) (q (w 0x343433482811412 0x18d40e78ad70bee 0x16c45bf89e491f7 0x23ec37a8687046e) (w 0x113247dc6ed0c6a 0x35ae37688fb199e 0x230c68084c51809 0x343447781cf15ae)))) (q (q (q (w 0x23ec226823b0c6a 0x280c44b4d978dda 0x4340238d31023e 0x69c0398027196a) (w 0xe841328cfb09c2 0x71c17481cd0676 0xe241be835d1752 0x173c2e68e290cc2)) (q (w 0x1a4433582370c36 0x23bc1eb84c5099a 0x35ac31a8e671a1a 0x113411d81cf1b2e) (w 0xe8a013c6ed11f6 0x9c47d844d06fa 0x9e3768ba905d2 0x1314013817719f5))) (q (q (w 0x399c68688ef07ae 0x8ec0e78d970c6a 0x9e37688fb089a 0x3122086c3890899) (w 0x1bda0bbc1cd06fa 0xa04740433b8f82 0x279230dc1c71c6a 0x8fc37bc5b10cb6)) (q (w 0x9c1c486351c36 0x1bdc70d47c1920e 0x355a37bc3890c6a 0xc6421b81eb000e) (w 0x186c69182810b56 0xba43e086f71c6a 0x386c01381cf038e 0x10de48383890c6a)))))))) (q (q (q (q (q (q (q (w 0x43237bccc51a75 0xa0401e410d886e 0x1f063f68e9f086f 0x3bec01e8af71351) (w 0x7343e08e770502 0xe2408681cf038e 0x18d44dc410d8c6a 0x47a146c383051a)) (q (w 0x377c45240438086 0xd8c03743839a8a 0x25944a5812f103e 0x19221c4c9b51126) (w 0x398c5d147c18502 0x37023f6c9491c1a 0x1fb4326803d1c4a 0x38944f247ed8b62))) (q (q (w 0x1ea44bc64d007a 0xbb44f5866b0c0a 0xc3c189831704ce 0x1ff43c1881f075e) (w 0xd8c5cc87771472 0x22444b188e3139e 0x88c36d88971e5a 0x9c146810d0c6a)) (q (w 0x1ee3f682a50b62 0x4523f6cea112b5 0x16ac64f86f508ee 0x186c2f687730d0e) (w 0x250a08ac635039e 0x1bbc2a58c150b3a 0x287454b86c50d22 0x24e41d687870f16)))) (q (q (q (w 0x19ac2ef8951058e 0x225e5ba89ac8c37 0x28e454b8b990b3a 0x30247dc7830f16) (w 0x256c441859d025e 0x30647d83ad1642 0xc5c097c12f1375 0x1c445cc87ed0e72)) (q (w 0x304570859d0fb2 0x186c2a58c1505d2 0xd7411d866108be 0x43408a8177089a) (w 0x18d4146807b004e 0x1b12060c2e9039e 0x26544ab88fb997a 0x341c36249638db2))) (q (q (w 0x287473e87c71542 0x2e643bd87770e86 0xf41d081a71e9e 0x177c77089630c9e) (w 0x198422f861b0cd6 0x5dc226835d0476 0x1ec013810d022a 0xba40e78635051a)) (q (w 0x26d606088c30d22 0x344c3bb85a90c19 0x69c7a78bc71732 0xa94327803d0742) (w 0x8ec330845f0c36 0xa340bb844d06ba 0x45407a8635039e 0xba4013810d00f6))))) (q (q (q (q (w 0x26d406088c30d22 0x304461869112c6 0xd7411d866b0bbe 0xba403d8115089a) (w 0xa3408680270c6a 0x30618b88fa80f7 0x3d6060812f1131 0x9040ff864b0431)) (q (w 0x1a0c0608718822b 0x2bdc33585df051a 0x18d459289b9046e 0x198470d412f80f6) (w 0x2a4c15e41778c6a 0x16342d780d11ada 0x5dc5048445019e 0x4bc71a82410d46))) (q (q (w 0x18d40e781cd05d2 0xcf403d810d004e 0x3c44583841a819f 0x177c01e833d12c6) (w 0xa34140828f0cd2 0xb4023882d0a96 0x163403d8e1b088a 0x1bd401386f10996)) (q (w 0x43431a80cf0476 0x3d43f640d185d2 0xa3433485df01a2 0x1634222807b1c36) (w 0x43401386f10996 0x18d4067823b0dea 0x8ec66180c0819f 0x18d456986f512a2)))) (q (q (q (w 0x3043e08cc281a3 0x27ca07ac9511296 0x19a42ef86490182 0x132c2c684450732) (w 0x18d407a837d0de2 0x33c068810d004e 0x22cc5ff8cce81eb 0x20b42c686a90986)) (q (w 0x43401380d101ea 0x2412068c0cf00f6 0x1bc4265858d105a 0x24e41be86f50732) (w 0x434013863501a2 0x2522068c0cf051a 0x1a1c1be823b022a 0x33c0688e1b01eb))) (q (q (w 0x2a6a067c07b0c6a 0xb1c33783ad08be 0x18d449c894301ea 0x1fb2068c23b06fa) (w 0x1c4450e83431dd2 0x16743ec87d30d06 0x117c146854b01a2 0x177c261868d0536)) (q (w 0x11c5388af70cd6 0x11142c68b25005a 0x1b411d810d0cde 0x1a4401386350dde) (w 0x3d6174807b019e 0x306c4e283a10c91 0x11c07a8ae1112e 0xa6c5928af7005a)))))) (q (q (q (q (q (w 0x11142c684c30d1a 0x34411d8a710cde 0x1bbc2a5810d004e 0x33c348806d0c6a) (w 0x3d6174828d00f6 0x2824590830d1475 0x22342d081770f06 0x152c06881cf135a)) (q (w 0x1b41be86350dde 0x19842d08c4e825f 0x4bc08a88911366 0x8ec06880f50d0e) (w 0x1a44377806d0a96 0x9c31a82e9019e 0x1b603d828d021a 0x2c92067c22d0481))) (q (q (w 0x1b406781cf182a 0xb8403640cf80f6 0x73c5038ab081a3 0x3a7a068c06d01a2) (w 0x3443338477193e 0x33c140823b007a 0x19ba067c06d039e 0x33c37a823b16b2)) (q (w 0x1b431a8cbf039e 0x2e6c170406d80f6 0x132c0e78ab116b2 0x1b41ae86f50de2) (w 0x19245b240cf8c6a 0x19bc140882d051a 0x1bc4265858d088a 0x43437a8027019e)))) (q (q (q (w 0x18d4036835d1c36 0x2c244f940d180f6 0xb40238b330c92 0xa04068854b05d2) (w 0x163441684450cde 0x386c34884cb019e 0x1b41ae86f50de2 0x18d4013810d00f6)) (q (w 0xbcc75d82f080db 0x1c6ea8dcc80f7 0x3462028dd0819f 0x2b5c2508a2f089d) (w 0x31c74440f59256 0x32e6e588530196 0x15b44858351176d 0x12842898bbd191a))) (q (q (w 0x36e2086c2ab10a6 0x39746a588c9195e 0xaec2508bb7155a 0x45649580cb10a6) (w 0x21ac053828b0349 0x37c03984eb0056 0x1cec451816f02e2 0x13b42cd87cf029a)) (q (w 0x11142258e5d1426 0x51c0a8859515de 0x128464681150242 0x165c49580cb1b8e) (w 0x3b02039ca4f0a96 0x15dc3ec8bb50e8a 0x43449380730b36 0x2bbc4518e5d09da))))) (q (q (q (q (w 0x32c2508151029a 0x36e2039c54b1256 0x2ecc01a85d901ea 0x32344958e89013e) (w 0xd62508a4f022a 0xe6465780cf1b71 0x12845db80351192 0x24ac06588530576)) (q (w 0x4840394035949e 0x8c72e4035806a 0xd42a1815115de 0xd6250892b0196) (w 0x248401a85ad1b49 0xfa01ac9211b5a 0x37ac73c8ed50406 0x2b340b840738e66))) (q (q (w 0x1c243d580851a82 0x3c43cd88d91b5e 0xb3449b40cf81da 0x33c257855b07ae) (w 0x30ec2cf843308be 0x247c463892912b2 0xd402385311256 0xf5a067c5ad1a56)) (q (w 0x34ac3138c5f0dee 0xf3463d40f58b5a 0x3d43618c8d0bbe 0x134c2418bff0d22) (w 0x1f3c3e987b3143a 0x1cc49a8ad9019e 0x11c49585ad0702 0x24c46d28597006a)))) (q (q (q (w 0x2a3a039c91b0c82 0x189c39086a31662 0x33c5928058819f 0x189c2b786f501ea) (w 0x24dc5328f3e80b3 0x1dd43c1881f00b2 0x1cec133827304ee 0x24743e380990e7a)) (q (w 0x6740cf883510d6 0x5ac121892b1252 0x49401a804701da 0x362448d879510fe) (w 0x373202cc073124e 0x36ec5c980091c4a 0xf5c24d8b2f17fe 0x8146c48d2b0bde))) (q (q (w 0x24b42d68511144e 0x24ac02c83d907c2 0x19b202cc035008e 0x117c36a859d061a) (w 0x1ce2a5866f03fe 0x3ab472b87e71a35 0x43649a891f1252 0x3c2208ac2891c31)) (q (w 0xb1c7ae893d1daa 0xbdc17a82a5061a 0x53632087f4825f 0x312a0a8c6411819) (w 0x27f44a941778d26 0x69649b88771402 0x69e7a084f50d05 0x2a320ffc7f5130d))))))) (q (q (q (q (q (w 0xa0476a8c8505be 0x2adc2c14241850a 0xa363cb89ca8517 0xf1c1428cf51ce9) (w 0x168c5ce8c108557 0x2c3c5d8896c8577 0x262c65d8fa2859b 0xd462e083d30b7a)) (q (w 0xd941b1833b13c5 0x17042e183cf06ba 0xdf6325898a8677 0x16f41be85d713a1) (w 0x2ae46ef43e18b7e 0x1a841f0878303aa 0x170c72d89470676 0x277c18b85bd06a2))) (q (q (w 0x7440e58dfd1ef2 0x19244ea433b839e 0x16f41ce83519c3e 0xf861cb81cf0b82) (w 0xcec1be847d13a1 0x72c2de83e11256 0xce20e5ca5b0b7e 0x744155411d823a)) (q (w 0x17042de821b039e 0x193c4c541d19bc2 0x7460e8821b807a 0x73c0e885c106a1) (w 0xa2423f41cf8b7a 0xf4c1e786691bc2 0x73c0e585c10b7e 0x73e18b8e408397)))) (q (q (q (w 0x86a0e5c1cb13b1 0x72c4ec8de1050e 0x285c09c8c368397 0xeba10dc41703a3) (w 0x2c3c49c427184e2 0x20c45342cd859a 0xcee29d8e0a8107 0x161a1a8c4ad0059)) (q (w 0x10843b3437d8396 0x72c1eb43cf87a2 0xf5e0e58a4a87a7 0x28a21f0c1cb1561) (w 0x72c56b441b8396 0x11de0e58be08897 0x2f02256c1cb1779 0x72c61144af8396))) (q (q (w 0x14ee0e58b5889a7 0x310a2b6c1cb1789 0x72c00745878396 0x2e0e5800a801f) (w 0xc022c6c1cb1621 0x72c55643018396 0x168e0e58d528b43 0x33ca2dec1cb1219)) (q (w 0x72c50445bf8396 0x15560e585548b83 0x35d22e1c1cb1add 0x72c5ed45d98396) (w 0x14760e5851c8c1b 0x348a30dc1cb148d 0x72c48c46678396 0x1a1e0e58de88cdb))))) (q (q (q (q (w 0x33ea37bc1cb1715 0x72c5e147218396 0x1e5e0e5880c8e67 0x2f223e0c1cb1c89) (w 0x72c70947ed8396 0x20b60e58bb4901b 0x17a244bc1cb1d11 0x72c5f745e98396)) (q (w 0x24160e58cee91f7 0x32da486c1cb147d 0x72c6a549198396 0x251e0e58bcc9257) (w 0x11d24a4c1cb1305 0x72c56344758396 0x262e0e58b4c9307 0x572030c1cb00c1))) (q (q (w 0x72c2c9415d8396 0x26ce0e58efa8b27 0xb424dac1cb1889 0x72c51042d18396) (w 0x27160e58e4e9373 0x36122f1c1cb0bc5 0x72c6af49d18396 0x27660e58cf093ab)) (q (w 0x375a4efc1cb1ac5 0x72c67449e38396 0x27f60e58bf893d7 0x2d8a503c1cb1b0d) (w 0x72c64f4a098396 0x1c4e0e587129443 0x3222514c1cb1519 0x72c7334a3f8396)))) (q (q (q (w 0x292e0e58e28948f 0x216252dc1cb1a1d 0x72c45e48598396 0xc160e58304917b) (w 0x158a42bc1cb10ad 0x72c35645638396 0x29960e58e768d5b 0xe02538c1cb1c0d)) (q (w 0x72c06543818396 0x2a360e58a9e8197 0x33a07ac1cb01e9 0x72c12040cf8396) (w 0x90622286388397 0x18da222c0e91229 0x120c542463781e6 0x44c23381168c73))) (w 0x4678866 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,810742502202146832),(17,14564114486),(19,1139543211574140983),(20,72846304000435343800713398),(22,121510666362994),(23,9187577556224219463794),(26,986406528108871734),(28,82209907568657337927475207),(29,84629271881429188815798289),(30,1425454),(31,819754099772031030),(32,5517469059042582719095983793340422),(33,576945347090337350419834077318),(35,14362787926),(36,37782510941183410327478320),(42,1139543212648267893),(43,36558191914900458220800452084559372427),(44,4766908530817115286564888622915607),(45,1135026959375114318),(47,986406527370879090),(48,8486515705333084250312),(50,1139547609687883890),(51,24846642980786600741089406530492738447876611489798),(52,9335137963375833579550),(54,139104395567159),(55,11843327642267988451354),(56,76473708761182573486997692),(57,5050924178894925691513496209465404),(59,1139547609688113266),(60,963203791195364248658964037649),(61,767611684168065468537604784168),(62,2398346971400487780369),(64,58034268863941053086089230),(65,5030619471559233061865463296565312),(70,8276139231400080858977336694308914),(71,86871284777103),(73,1134992873239355453),(75,693273021356469244245145993233),(76,2398342468350616248334),(78,2398324453952576544793),(79,1049459124130234482),(80,117570471175457090184601610),(85,2535548817783202240660741470543901),(86,7932964726946336424000),(91,282270278373146871828672757766),(92,2028471242300489109506482273075206),(93,916177787583101432530488442964),(95,1441220604597854264),(96,4464634540573453680695),(97,972895730301067431),(100,116009685147786),(101,8338914727845095194738),(103,9335174030111171895410),(104,127008157278374),(105,8892168412026620747834),(106,8301872602766084071478),(107,10884029392041627942946),(109,1121528813869506649),(110,65289853400914029070958728),(112,846837433184856283151939854367),(113,8670956121169920614514),(122,9335137998015349612658),(123,118477903405421912725274630),(124,76473745654662473360932978),(126,1121523314097250473),(128,2066283055127776673814),(130,8855405529915917942896),(131,1040455773166362759),(132,309514329630111447007919161370),(133,1499215),(134,4192877687674215211631825992392432482469347382),(135,126035128862779262621941786),(136,126458670014677),(138,9187564043224904753297),(140,70730278001254219290083443),(142,8006751720835441393832),(149,1121528814205796553),(151,6288081825264291465718382450753558),(153,122407096840658888262115334),(157,123709487775768),(159,4612208486566060326968),(161,542278794823679445675146977338),(162,986374640459890766),(165,1058466873409265803),(166,963853890725093465),(168,1080962878159519823),(170,282270278373169389826809610246),(172,1135043453391888462),(174,9335137998014946975859),(178,37782289539703984942719001),(179,127008761258150),(186,284755831075917288663582760974),(187,37783396492984790827851801),(188,10201473048),(189,37783396492986988307603485),(190,27808651527886044909617183),(191,1302607),(193,111838699131638170830815282),(194,8523377665534265466995),(196,1013409982253522998),(210,5111781294601472406989464989786182),(211,1117021365481447511),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(229,9187564043225642967215),(231,4464621025927757307959),(232,3357676757270472679446),(233,194620672491619),(235,11437526291494759424041),(238,10847144907794660253702),(245,819750800968704134),(246,76171182131349938308202610),(252,29233222134314316329596799643072931737703702249482),(254,37783396492990288788676637),(255,1008923974476439630),(264,68312278770055771986509938),(265,10994736874783114616842),(268,1139547611097399374),(269,7489787966576105086998),(272,837765199746654346),(278,9335174030110500823154),(287,1121528813870252205),(288,9298244509318241820877),(289,963870386419859479),(290,96722773211589328304087096),(292,1085494517279613073),(303,1121525515335147634),(311,3579082731498452017178),(312,11806997166751857778748),(318,2271877482961575959456478019256354),(319,139102986346675),(321,13651694059682269716535),(325,5132066196709777698117437411999896),(326,9298276029017134923869),(328,819741997224288271),(329,139104932995265),(334,117570471193471488694116358),(340,1058472920589443186),(341,1053941280730898604),(342,11289920813158069854226),(343,11289920815357093109778),(344,100617462112370),(345,9150422813659485626426),(346,99517816004722),(347,8892398125847945208020),(348,100617327632498),(349,76171514199764864320847987),(350,837769598330101906),(351,12987052816778924777545),(352,1121528813869989997),(353,262474119626695491017844785186),(355,9150449853955188408377),(358,1135012671697158205),(359,47688082829932397457944366957449158682),(360,1085491220087267537),(363,1072108970797933207916078424086),(364,792729752825061391),(366,1058472916428152946),(368,139103657795805),(369,544759813944144032382082695302),(371,12765583798204147130397),(374,4125806661722910743014263376384913609589063714),(375,9335174026812368273522),(380,9187577556224555032690),(382,75264524642086874934255731),(383,75264524660127114651353202),(384,9335174027361318961352),(386,9335137992516784808050),(389,571983915489858026226276548746),(396,1085497268072161446),(398,549957784193497929607120731413282958934050),(402,34759975017706603835285526),(403,9187564043223428407410),(404,963853886832238615),(405,1121521114201645228),(407,1013412182954844214),(409,1121528811319795827),(413,995413179554685074),(422,9298244509318174605513),(423,122406174417886809864421391),(424,8154442783510117376146),(425,1581135),(428,75264192600716640590979254),(435,11585073224685896048666),(440,4462672391594907445082475408384022),(443,2515266397298923014271456770277404),(444,427412267152032391248770278294783531368458),(446,1085496717980836020),(448,72846451641947976275509362),(449,767579045237236939775961128998),(452,4746623647146921537925904060579895),(454,623997044324473749823011897524),(468,1139527816330846322),(469,1139543212648169648),(474,120960977133715),(476,1445706064028319770),(481,66196141802114400809312278),(482,1032479775902164654429017956383),(483,1966314),(484,14794739153262386675778),(487,8670960626972396986483),(489,14228750536),(490,1139531116678127770),(491,119311240405195),(493,436896997912944662),(494,1085496716772851885),(496,139103322218696),(497,846849518089030855946956030024),(499,118210990121095),(503,3210102802481504575502),(504,14362820694),(512,64684246675837116960096270),(516,9150404799260976144438),(517,1135044009322422387),(519,2398342472749400956954),(522,76473229073770815925461207),(524,36573585126071831024336951),(525,119311441690777),(526,2028466290842674116885172300431366),(527,8671010163816297185394),(529,1053963273782313099),(533,616566985867709923647262564412),(538,517249969260297448407461202620828797698114),(539,132503030833198),(546,11437526309087280939033),(549,139103053766856),(550,9335169526508390031475),(551,16107618358),(552,72846451650959024357851345),(555,37783396492985339442847800),(562,10552519497145680912406),(563,25577393817150391245302906748612830453105021763590),(565,131956428898385),(567,34155733486830477442940945),(570,132505379938449),(571,968386083359498375),(572,1085494517279621265),(574,8560329705972519321768),(583,41875732783973988881666786822137716850),(584,282280555275775397087943393298),(585,846853145309220564801958363154),(587,118211795902578),(588,118211795427475),(589,120410819158130),(591,117112149532786),(592,120410953375858),(594,118211661160562),(595,120410684416114),(597,8080637785666051260531),(598,123709622509772),(599,68010194893611054520688790),(600,1139543212648169641),(605,76473598076213430681436333),(606,16617236399593237087901235419493253126),(612,75264524642103368145567896),(617,7933050323380293140618),(622,73752592532275843088703636),(625,29319808829428677921341469),(627,1085496718383653069),(632,122408203798455938494070850),(644,12617964804669589348383),(648,1058472919313989746),(654,9187564045425740357849),(655,269902967976462551764787347462),(656,9187564043226246914162),(657,1139547610761887925),(658,8560329705972183711912),(661,12618009843414642122777),(662,777492843671939859775008243771),(663,1044962122311319761),(665,1558366973212639306),(666,1932094823784398874),(669,132506252378321),(675,1117024664621293736),(676,4612172457769041354800),(682,121510733349021),(689,9187446934790850691186),(692,539779337260333621221463228444),(694,136904298930380),(697,2398324453952106733582),(698,1121528812863414441),(702,96723216208178772049739824),(703,76171514199764863649734771),(705,75264192533143952200892568),(707,76171477279255118197964914),(709,9335174030110903509197),(710,76171514199764863985320051),(711,37782289463144991978414094),(712,986407080079573106),(713,9187564034978970435768),(716,1139534962821079154),(720,136903762043084),(721,1139543212648243404),(725,15705333875),(726,129208120270962),(727,15705358563),(728,15436898419),(729,9335110974215340597362),(734,9335174018015335997554),(735,9335137998015416770772),(736,14832836817),(737,76473708734155476956676211),(745,2398324455051618361358),(748,9335174031760506552529),(752,1085497268072161425),(753,9335174025161289031864),(754,2454431560583041301546289728946210),(755,1017933924591100018),(756,76473450484245341574242449),(757,13282160193960348811304),(766,1585320401255915597),(767,86871082655759),(768,623996742093032377856596467912),(769,1117024664621220008),(773,940939013525403961419945697309),(774,136903761952921),(779,129206643695786),(781,74962256311735308865028210),(783,12617969311018801094687),(784,1058470170803470504),(786,13429734148749316948012),(792,1058458625931321514),(795,26296534919090934823247901),(796,1139547606868705363),(797,1135039063399170220),(798,8855446079355061403737),(799,1058472917166080071),(801,5132063720829809704225343093735539),(802,128655075106870),(804,1425515),(808,14905473672996545216558),(811,114860939934229745460019260),(812,4612194978517769224241),(813,9335137998015014084826),(814,1053962170041901149),(815,38386042735230309766337391595998986354),(816,1139543210836074669),(817,15436283928),(818,76171514199765411257778348),(819,139103053611165),(822,986403230916870298),(825,990912328639144093),(826,5111781304270628294481474390442040),(832,134705409843314),(833,16644915320),(834,9187537010630480781426),(835,9335038901779036323954),(836,134155586912370),(837,134155586650226),(838,134154512908402),(839,124258908258418),(842,13872496542212319518776),(844,9335137998015349260457),(846,13724918087124272185396),(847,2515308503280075497729613917339700),(848,1441218405574606903),(849,139104933027954),(850,136905641074802),(851,136905640812658),(852,139104664330354),(853,139104664068210),(854,76171477279255118063509618),(858,9335137989766931775669),(859,9298240006267967611082),(860,9150688572223633391731),(861,9150688560678224183411),(862,1135041810500321395),(863,9298276030114096889970),(871,1008905284121591904),(876,1116998272918601785),(878,12987070842172886155325),(884,9298167939323516395550),(885,1062974317032202355),(886,9335137989215363416119),(891,1139531116342493384),(892,131954280882240),(893,14351864145614343323654),(894,11843201539279130345503),(895,14499438098204019736582),(896,14647012050793696149510),(897,14315123789751604543522),(898,2312442300355490579888528234397714),(899,14942159955973048975366),(900,15089733908562725388294),(901,67964488909673283996701188193312374818),(902,3449143),(903,75264524664630714949877934),(904,3547451),(905,75264155635162102235725938),(908,15705047104),(909,1582191371073917348503010435743750),(910,9335174030110903435477),(911,3481873),(912,1139531116342476954),(914,10469826588),(916,9187564045425672847533),(918,3449113),(919,3514649),(920,3547417),(921,8523382168583801094294),(922,9187564045425672822929),(923,3416349),(924,9150404801458388541468),(925,3383583),(929,3514655),(930,3547423),(931,14499591230488700059682),(932,16912449583),(933,14794739135668052885538),(934,16643981359),(935,3187043),(936,1121523865665069209),(937,3186983),(939,3187015),(942,3383599),(943,1860034480363323414),(944,1121528812326428718),(945,3186995),(947,8117553798412569755763),(948,13651153631026661179442),(950,2066283061724846407694),(952,3547447),(953,1121528814205984976),(954,3416379),(958,15436824666),(959,2398346971400487747601),(960,711649014735487006),(966,3547457),(967,623996741871657927175801028654),(968,8043618172539943247899),(969,14647165200672710262850),(970,123707273224246),(971,8671010165468786425970),(972,14942313105852063088706),(973,15052993570294320398402),(974,1035926881885814886),(975,34759827313132582266462237),(976,1139539913509396685),(977,3383631),(978,3481935),(979,10551929466763845296145),(981,3187027),(983,1080944184179867760),(985,3383639),(987,8707921675711766282354),(988,129207784546474),(989,3514711),(991,810742502202245148),(992,1085491220020134100),(993,3394610782212584628246),(995,1288072926217846801),(998,1116991675178483832),(1000,15436611648),(1002,103670001262959567227592760),(1003,1053941280395296874),(1005,623993417178057513059625566343),(1008,1425487),(1010,72844901912760708811284618),(1013,1085497266528444587),(1014,121510196502728),(1017,9664061456),(1018,963853889651286094),(1019,4685796233235572398658551666794634),(1020,1860050425496748082),(1021,3416435),(1022,3449203),(1027,136355147202680),(1028,188022327369750),(1030,1085495068646342832),(1031,193528073035864),(1032,15827824379233628250182),(1035,139102986379445),(1036,1139531664017686696),(1038,1040450275608019079),(1039,1441187618846343197),(1043,1139547609688113333),(1044,117269494288334069109948482),(1045,702640713217220636),(1046,995413729243398294),(1048,9003029041347177382002),(1049,616566985867709923647262564411),(1055,1441218405574451217),(1058,9298275989428407902297),(1060,1139543212648112304),(1062,9298262518218454827164),(1065,1017933926738837618),(1067,71032915289033846801662066),(1068,72846267147486191104483442),(1074,1441187618577784849),(1077,819734300642762767),(1078,126456119361560),(1081,4611951758295274070038),(1085,1670883296013762582),(1086,1139544862318362829),(1092,3209985700644520189978),(1095,3394610782210705539094),(1099,986406526230118514),(1103,1139544861982810317),(1104,9150296712870456139806),(1110,287236849089221411937397956634),(1113,1139544862318485692),(1114,37783212025555599678210098),(1115,8486322015906839584791),(1118,8892344074404670046384),(1121,139104597278893),(1122,9335020892325443477618),(1124,819735405792378934),(1126,837768498281513018),(1128,864771402066083904),(1130,80273610948686),(1131,10604134430),(1132,14315123807345938333762),(1134,9335137998015349399721),(1136,711654509138894875),(1138,1585335794821455960),(1140,3394610782210705539086),(1142,1585320401054588943),(1143,9335169526510470668403),(1144,11678236702),(1146,29319808829440772280672285),(1148,1134987379708313724),(1149,98967590625448),(1150,1121523315238314134),(1151,12281446446),(1153,12618117929806504124441),(1154,986399382491603098),(1155,1139543211641249949),(1156,4464359791307088150553),(1157,130306826453197),(1158,76473708761179823500034248),(1159,9187564043225575850098),(1160,126035128903319903525101618),(1161,1441220608355999797),(1163,990912325082046578),(1164,8892375602350840471697),(1169,1581102),(1173,69823546729544850863652978),(1177,1139547609620979900),(1183,9150593984536695742522),(1187,123709890977992),(1188,9187577559523358728417),(1191,9150670557827942711496),(1196,1585333595798208599),(1200,132503030800430),(1201,74960485185550224135405628),(1204,130304208887976),(1217,1139544860841803964),(1221,9335137998013873062076),(1225,1139531116543623282),(1228,8043744286519219970071),(1229,1139544861915750605),(1230,121510666264714),(1231,104576695600647841765384221),(1235,9298280537015010918515),(1236,1884207),(1237,9298167937122211668057),(1240,8855274888140710928435),(1241,98967926169768),(1242,9187514500331140153544),(1244,9335174030111171772494),(1248,34759975013187610843996191),(1249,8486511163792654278743),(1250,98967590600871),(1252,10552519497138366046230),(1256,9335137985368885264541),(1258,1085495068377948360),(1260,76473450466227096385020080),(1261,8670987648570161209459),(1263,1121523865665241272),(1265,8892389116998886039767),(1266,1917158),(1267,1966310),(1268,262473513392659557448776220682),(1269,9335137998015014060212),(1270,1414190210337841178),(1272,1884334),(1275,277330306866150144393750085666),(1278,76473745564587181741637746),(1279,777502511240898437642916806682),(1281,1116998272919207993),(1282,16644964472),(1283,76171514199764863985188979),(1284,1058472920589369458),(1285,16108011694),(1286,2629919),(1287,2398346976348290105366),(1288,9335169526510873321587),(1289,9187464955233519591538),(1290,9150666047626010296409),(1291,1288079525166702614),(1292,1049465171511795922),(1293,157784281120816),(1294,3449209),(1295,3088705),(1296,9335137998015416565948),(1297,72846488431799449416114232),(1298,1121523315976626377),(1299,1058473471284658290),(1300,9187564043223227007144),(1301,3247018815222519611406),(1302,3088737),(1303,9335137998014275797193),(1304,4464634536726706651192),(1305,2892063),(1306,3088695),(1307,3579064711049407315982),(1308,3383611),(1309,1139547609419415666),(1310,594245071879327059109264850984),(1311,75264524637605817912795250),(1312,3579064711049407315990),(1313,1544798451580813362),(1314,8338910223695174844530),(1315,76473561187229983072297136),(1316,990912328974811250),(1317,76473708761182572748939379),(1318,136355549855864),(1319,124259646742642),(1320,8855419025868775497821),(1321,10551947485560669921311),(1322,8855301932278463569979),(1323,123705594855448),(1324,131956831895610),(1325,8634089656823047585906),(1326,1040450275608043655),(1327,16108011627),(1328,1288079525166702606),(1329,842271545871089778),(1330,1139543212648005808),(1331,11437526296992653131814),(1332,9187577559522083528914),(1333,846816880043695580120248672326),(1334,1288059732078305294),(1335,8043618171432042995739),(1336,75264524642104469267742834),(1337,2629947),(1338,4611978784842518511658),(1339,3579078226246335963158),(1340,8154325639884241059904),(1341,1139543212648366288),(1342,9335137993614417010803),(1343,4237311749011185027091816076414821594164592668),(1344,1044962122311065775),(1345,1121523864993988761),(1346,1139547609016713330),(1347,1139543212648317130),(1348,2398346971950243561486),(1349,37783396492990289057349692),(1350,1013431426891849943),(1352,15436873824),(1353,119860459298963),(1354,8892344068353730928655),(1355,3514721),(1356,2892097),(1357,176478126571600),(1358,3579082724898160951313),(1360,1116971880478400527),(1361,76473745654671270729228504),(1362,3383643),(1363,972895730301067417),(1364,131956428505167),(1365,2580767),(1367,1017931727581429874),(1369,986407080079966322),(1370,194068164870192),(1371,9335174030110903435433),(1372,3383607),(1373,36574286156372784414244886),(1374,71032730754029767500349595),(1375,37783174906860530037088278),(1376,3357676757270472679438),(1377,1441253593973268539),(1378,2810167),(1380,1035951616198672408),(1381,3449175),(1383,3247018808625449877526),(1384,3579082725447916797974),(1386,1013430876934611147),(1388,9150593984536427307062),(1389,1062978720179503218),(1390,3416445),(1391,1121530462063755417),(1392,9150593972441799458873),(1393,1540340479806816278),(1394,16107421726),(1395,1621353595046060072),(1396,12885827648),(1397,16107700288),(1398,986407080079843475),(1400,1035946675981140177),(1401,67705675465907278910275598),(1402,128658297323616),(1403,1062978720179241074),(1404,3416411),(1405,1040450275608289415),(1406,12765664863547799822362),(1407,1139547610493419634),(1408,75264635291046463315312792),(1409,960738189015586725194300145681),(1410,1085494517078286505),(1412,4464634536726975143992),(1413,15436333086),(1414,15704768542),(1417,9298212941231439749181),(1418,12885426223),(1419,12886327360),(1420,2398328957551734079502),(1421,1058472916629209118),(1422,123705326419996),(1423,1139547609419292786),(1425,132505111175335),(1427,8486340030308973068315),(1428,1139547609419653289),(1429,132505715417264),(1430,131956630470770),(1431,124259109585010),(1432,1139543212648243401),(1434,1135030266030686301),(1435,129206173802669),(1436,1917121),(1437,16107987058),(1438,284755830743754298146871984154),(1439,3383667),(1440,1445719259778662482),(1441,1445719259778662450),(1442,7084369466306188484638),(1443,1116998273120780461),(1444,7084382987553988771984),(1445,4612208495362153349176),(1447,1121528812863619241),(1448,3039543),(1449,1135037413930401964),(1450,226503757889592),(1451,1917102),(1453,66499000698567076326113426),(1454,16107913306),(1455,13872496542762679066649),(1456,9298275992726473170974),(1458,9150639008432972570679),(1459,175934544551992),(1460,1062978719844090065),(1461,968391028141899890),(1462,1032495794575179479080858001434),(1463,1121522765482598514),(1464,1139539913106604205),(1465,6863008486290155315225),(1467,8670983144970533838963),(1468,129207784136843),(1469,8892393616199057277072),(1470,864776895597092923),(1471,1139543212648317098),(1472,111834973429807369564209202),(1473,7626953570371634206016490371997718),(1474,1139544862318485724),(1475,9297870661063897899023),(1476,13651108582383788974135),(1478,851278747542053002),(1479,9335137998015013953709),(1480,37783396492986989851140125),(1481,134702188298408),(1482,139102986403957),(1483,139104060407989),(1484,11585073225236054728730),(1485,1085497268072218825),(1486,9187564043226314383574),(1487,15704719384),(1488,1085496718383489169),(1489,1531950),(1490,1693481561116835896),(1491,9298244509318174744777),(1493,1058469622188712090),(1494,120960977551507),(1495,1053963273782337650),(1499,120410617782426),(1500,3579082731498452017181),(1501,136904768463029),(1503,7084401006900703273116),(1507,8634085152670979055647),(1509,8670987639222433071242),(1511,436899196935856157),(1512,75264635322574959376261330),(1513,864777994169081871),(1514,9298280537014675341427),(1515,96723216019005593306497079),(1516,8117553800061971415155),(1518,86446313656174570914635807),(1519,3579082729848245289008),(1521,1085496717980688557),(1522,1017933926604423282),(1523,1139544861244612796),(1524,136905573990569),(1525,118211594494102),(1526,8892389116448459006066),(1528,8560329705972183736494),(1529,1139547609419391129),(1530,1288077324264357913),(1531,1013393482733314071),(1533,37781330205426611837419534),(1534,127007620407462),(1535,1099007517198532722),(1536,1292566082363932698),(1537,1121520016703504534),(1538,1053963273782313164),(1539,1441220604597829661),(1540,4464634531777360658488),(1541,1080987620124303517),(1542,1080962878159519856),(1543,1121528813870252208),(1544,9298280541962477576307),(1545,3579064714900919279638),(1547,132505110650929),(1548,113647919311233919278841905),(1550,1288072926217814033),(1551,3579064710499651502097),(1552,1288061931101593622),(1554,12765709902292852490266),(1555,3579082731499056414746),(1556,1139539913106628796),(1557,981886983951990811),(1558,2271877479334687806636249575604240),(1559,123314123386405015691821122),(1560,2066283061724846440470),(1561,9298244509318241714380),(1562,3247018808627060531226),(1564,1085494518957400233),(1565,1585333595798102089),(1566,120960977616923),(1567,131956831862838),(1568,1139534415481421978),(1571,277331515939597768003812868140),(1574,1544782504635129870),(1576,9187577559523492823249),(1577,5718783429814847266838),(1578,1008925627905581208),(1579,1288077325875011610),(1580,1121520017039089872),(1581,4612122915974116999197),(1582,118761685926023),(1583,1139540462795399282),(1584,1012721393541574235948121702410),(1585,9150670557827942441133),(1586,130307229155533),(1587,56221766037669437796352171),(1588,921139219441970303187357958226),(1589,1139539913106366621),(1590,1121523315976634537),(1591,940931153109909574209830920251),(1592,1121523315976364201),(1593,1121520564311597170),(1594,1441220604597854256),(1595,9150666030035837517881),(1596,3579082731499056414794),(1597,8671014676764995158130),(1598,8855419042361449373723),(1599,123617277192009961460531234),(1600,1878069771875745852),(1601,123709823778905),(1602,1121530463808970968),(1603,16980484143),(1605,1139547610761887858),(1606,9298276030116244635762),(1607,1139534964968824946),(1608,1121523865061171353),(1609,1711502556964552764),(1610,12765561280205473407007),(1611,1058466873409683661),(1612,297140974714950986839901093940),(1613,1441218405574606873),(1614,4464634540575601393744),(1616,9187514500331140169928),(1617,1139547610493149365),(1618,9187514494833447813320),(1619,8043645190834743615543),(1620,1139544860908806325),(1621,1121530461929537689),(1622,3514715),(1624,1121523315976298665),(1625,11437373169657520209951),(1626,837756402579759239),(1628,277331515939638287204440408098),(1629,1062978719844090060),(1631,1139540463198052466),(1632,1044962121573015718),(1635,1017931725836279922),(1636,1139544860908757149),(1637,1044962122311000233),(1638,1080970023978008600),(1640,175933739245628),(1641,4464621025927824416824),(1642,72846488431799447537066040),(1643,128658296782878),(1644,623978001565770236149292228686),(1645,284752808613717738307371589654),(1646,7084346957107501006992),(1647,26296534905579585715617823),(1648,284752808613717738307371589657),(1649,1121520016703463627),(1650,1288079523287638030),(1651,12765709898993713274909),(1653,1040449725516537879),(1654,9187564043226247241842),(1659,1139543212648267957),(1660,13023797680640209903647),(1662,1966127),(1663,34758794281953104282992662),(1664,9335169523761758765171),(1665,1139544860908806301),(1666,136355548954703),(1668,1139531116342124698),(1669,8265127751551800180850),(1670,132506990485680),(1672,14020088512500852293692),(1674,1085494515601842257),(1675,11806479223652350386231),(1676,1139539913509404845),(1678,4464634536726975152184),(1679,5050894460773731803735194545209366),(1680,1044962120432017577),(1682,1966254),(1683,963870379506655255),(1684,1666456664415027250),(1685,1085496717980950733),(1686,123616834470152191827386402),(1687,36574286124867380446683161),(1688,1288077325875011598),(1689,8671010164368401842290),(1690,8043753311868605218931),(1691,120406858768467),(1692,277331515939561726010775109666),(1694,1085494518957662409),(1695,1062978719373934731),(1697,1134986279256858705),(1698,11437373169657520111647),(1699,517249969341432039186687935647780430217282),(1700,3209985700644520189966),(1702,1058466873409249419),(1703,1139531664151781490),(1704,1000285777286429109445917474850),(1706,616564568016476080483823935602),(1708,15705260122),(1709,1585333595798167632),(1710,127006882013353),(1712,1121523315305160857),(1714,12618090910408166268950),(1715,1121514518809354390),(1716,37783396492985339442855992),(1720,1139547609419415733),(1721,8855301948774091194429),(1723,1008921229120831632),(1724,2066283061724846432270),(1725,6899375048331557519377),(1726,2398346977998698528794),(1727,9187537018878160076914),(1728,1010265462141132823407404638274),(1729,427413762655321143917864083924467887513646),(1732,131953609793590),(1733,1499249),(1734,15704965174),(1735,12214255663),(1736,98416425255046),(1737,3579064711051689263152),(1738,1013428126947156118),(1740,4612122915974116933661),(1741,80273610948655),(1742,1441187618846277661),(1743,1884353),(1744,1058472919582457970),(1745,14020088505352482938909),(1746,126456051654710),(1747,15436529718),(1748,9335137998015349252265),(1749,1932106369059192849),(1751,123615100291544634567647238),(1752,117269494144196338226946082),(1753,9298140900127324626975),(1754,1121523315372531878),(1755,122105197422654854925770786),(1756,128658296979510),(1757,8338874179505261527154),(1758,37782289463144991978414102),(1759,1035946125889290374),(1761,36573216069571724135571470),(1762,8707921672960638025775),(1764,9335174027361251942514),(1766,8523413684433464967302),(1767,86444911419900391755866126),(1769,1585386374235431003),(1772,544759813427198308464242081834),(1773,10588867995857488306198),(1774,1117016412914647068),(1775,11437499272096421175334),(1777,128107534688406),(1778,1040450275608436886),(1779,11806479192865622056977),(1781,1121528813870399654),(1782,9150666051479267508390),(1783,837756402579128347),(1784,8855274911783164182555),(1785,16107962464),(1786,1085496717980573866),(1787,12802603403636021887036),(1788,810742502202261534),(1789,1013396231512383511),(1790,864790096045736000),(1791,9298276030114432434290),(1792,1035946121862733938),(1793,9298244509318241452204),(1794,1040455773099180166),(1796,1058473471284396146),(1799,1139539913509036205),(1800,4888642616122284800380874824155250),(1802,8264979100320718872634),(1803,1139543212648366256),(1804,1121528813870227632),(1805,1139547610761625714),(1806,554655172902092315284621099022),(1807,8707921672960638042284),(1808,5030631863957386563715866889134251),(1809,8338896712343852466290),(1810,1085496717980590253),(1811,123159598211216),(1813,1017937225139748978),(1814,1085494518957547689),(1815,8043744303020015943879),(1816,76473561092630749182853276),(1817,10469908508),(1818,1121528814205984944),(1819,114852565094406981922807837),(1820,7084401006901038776476),(1821,10603585566),(1823,9298240006267967209642),(1825,7505328435577908255056601729613842),(1827,614091105937131996633853861981),(1828,6715326496793754263686),(1829,4611951758295274070030),(1830,124806650757288),(1832,1135041810433212531),(1833,9298239943588489093232),(1834,9150566931049000927325),(1837,1099002568590942322),(1839,990912328102273181),(1840,1044962121572728967),(1841,15705358383),(1842,136903225057464),(1844,8523413693229625057414),(1845,1040418382992457758),(1846,106394807264085379367313488),(1847,11437499272096421175318),(1848,94905288935630121780789279),(1849,9335137998015349203089),(1850,98967590600782),(1852,9187564043226314358957),(1853,128658297012282),(1855,1139547610493157490),(1856,75264524642109965081100456),(1857,16912736380),(1859,26599578129825671523065882),(1863,436896997912600601),(1864,9187564043226314358960),(1865,1441187618913443865),(1866,777516413555760094553181634604),(1867,12886401088),(1868,15033172015),(1869,13282160193960348950568),(1870,2398328957001978265617),(1871,1916975),(1873,37783396492987538466070557),(1874,1139509673315147823),(1875,8855419025868774957083),(1876,123314123386407213708361757),(1877,14905473674646081077292),(1878,122408351372412926619615298),(1879,123315045737123898500644930),(1880,1058470171944280203),(1881,10847144909444330348550),(1882,16107372568),(1883,86742604520875811462660118),(1884,10588723865274370351130),(1886,123617129618052973334986786),(1887,1666447868389384290),(1889,1085496717511073962),(1890,12482723887),(1891,871582634144947686614732644408),(1892,19647258443764787853869070),(1893,9187537021625127215218),(1894,2398346975798534291481),(1895,16913350780),(1896,225324734408382975370324074522),(1897,206716307021912),(1898,1121528813870317752),(1899,20771215915288153484462613428554760226),(1900,626472622171535567917967384691),(1901,1121530463808970936),(1902,1017931725567844466),(1903,1085494517749383337),(1904,1085497267669303441),(1905,8154023894309080105016),(1906,76171514195249168588603507),(1907,626472622171607639805522198643),(1908,113643491624268673533354039),(1909,1116992768381034553),(1910,74960116241692341310070841),(1911,1116976276981882958),(1912,111829881506892948957519927),(1913,9298212975316300472413),(1914,74962293205176722878677106),(1915,616566986052654815771297906832),(1916,11843327641718031310870),(1918,97024930938033243708383254),(1919,1013416022721683479),(1920,1288061931101593614),(1921,1139535513248047272),(1922,9335110967620351402099),(1924,131953878229050),(1926,1139547609419407541),(1927,1134992874514653262),(1931,76473450479738993033724076),(1932,9298140900131283918875),(1934,86446239720618525129818159),(1935,8265123232005697019962),(1936,11585046203638290464813),(1937,8855401009271242760281),(1938,7896044216647773003834),(1940,8043618171438351753274),(1941,86321394204696),(1943,1499182),(1944,138554170458236),(1945,16913318012),(1946,1035907084434268175),(1947,8486484127351483146333),(1949,16913399932),(1950,11584825526706189361181),(1952,15705309280),(1954,15705358519),(1956,131951194357894),(1958,9150666047630171045977),(1959,981871590654828571),(1960,9298240006262598221958),(1962,7748470262960195641433),(1964,1080950232500273168),(1965,9335169515515353694236),(1966,15436562490),(1973,76473450479738993235148974),(1976,138554572243023),(1977,16644882552),(1978,11879669806),(1982,8560329700476840386743),(1983,8892371093803612315831),(1984,990912328639283339),(1987,37783396492987538466111544),(1989,16107651130),(1991,5050916748232006472816148891484312),(1994,1302574),(1996,15704997946),(2005,1950127362490720304),(2012,6752071330963258826783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8248ac64712dd 0xe6449d4a8f86ba 0x20243de87451842 0x2f3c4b94a9f81e6) (w 0xc542768096955b 0x15c44aa85a70ae6 0x117c56089730726 0x1e941cc845d1276)) (q (w 0x307439f87410e5a 0x2fdc0cb883b00fe 0xef41dd819310c2 0xc3c1bc4097877e) (w 0x219440f836304e6 0x1dd43c189551b3a 0x3c0439e873b0726 0x1fc1cc893b024a))) (q (q (w 0xe123800312ee 0x251c1bcc4950a85 0x3b344b989710242 0x21841ba8165153e) (w 0x67415b898112aa 0x3b8433883ab0342 0x20ec23d82890492 0xefc04b88850006)) (q (w 0x2ffa04bc91512f6 0x30424a86910d26 0x25fc2ef82b71302 0x303c338866f0756) (w 0x2b420b2c91512f6 0x13945ad80df0a96 0x11d428784950932 0x3b34430816508be)))) (q (q (q (w 0x5ac1c9895506c6 0xe6449d81250512 0x25c4ba8aad110a 0x245444280031076) (w 0xe4428a9f12e2 0x1ee42a8820f02f9 0x25541e9897306ca 0x2fb41c98aaf0196)) (q (w 0xe6449d83bf0b5a 0x2fc6c18c7482cb 0x1c441c9895506ca 0xa9433f88010f1a) (w 0xefc4bb83c102ca 0xe6449d824705d2 0x24544bd809712ea 0x185c068847e82cb))) (q (q (w 0xa2412d825d0396 0x5f63138e350ee6 0x1a84133835d14c9 0x3021bac3170762) (w 0x177c1ae866700aa 0x189c3358a651092 0x96c5c48af680ab 0xdd43c18b3f00aa)) (q (w 0xe4c4aa817d12fe 0x24ec0b289810c4e 0x25ec1df83c10732 0xe0018097122a) (w 0x24ec1df83c11711 0x345c607897e812f 0x2f944c0895508ea 0x25c2d680f50726))))) (q (q (q (q (w 0xe6449d8a5312e6 0x20ec62b82890242 0x1fc3c687450ff6 0x20241f787bd0f6a) (w 0xeec001897101e6 0x25bc48a897b077e 0x25e327896e8007 0x396c1e984cb10ad)) (q (w 0x5962d68bed1a56 0xc0bec0971201 0x22a41d0817c8007 0x192c4b740038006) (w 0x25ba001c00312f2 0xe001897d0c82 0x5f62d683990195 0xeee2138b790a89))) (q (q (w 0xf342b78b310f81 0xbfe1c082fe877b 0xeaa1dfc39d1201 0x30e42d98b7f1366) (w 0x37fc18543c18b5a 0x1682185c1cd0562 0xfbe351807710fa 0x3cf224ccdd318dd)) (q (w 0x134c2a1450f86c6 0x25c1df45b38842 0x10a2001c003123e 0xd5431080978f72) (w 0x1a243478dbb05b6 0x240038a27040a 0xb6e28881e90b5a 0x38ac34284510c35)))) (q (q (q (w 0x289c2d683cd165e 0x2c5c0498962877f 0x1a2c0cb86910c9e 0x1fdc11a83b70532) (w 0x1ee423982b70cde 0x12a469983d30c36 0x8142ef82db077e 0x1c00485ad144e)) (q (w 0x14440f481e7007a 0x10f421f85a688e7 0x35fc35286cd07a6 0x16b4239802f0be6) (w 0x14440f48a27040a 0x186c67b89c488e7 0x12a40168d331a32 0x11cc17782db077e))) (q (q (w 0x16b4003800903d2 0xb6e2888a27040a 0xf4c016840d0b4d 0x98455787b91412) (w 0x373451385110732 0x12a2239c2db0b5a 0x10a40068dbb077e 0xe641308da10f72)) (q (w 0xb6c2d68dcd0a22 0xc0c34743bf88e6 0x2cba239c5110b5a 0xefc28885ad0606) (w 0x1a1406184a88d0b 0x16b43dc8a0908e6 0x30e00683bf0a22 0xadc30183cb03d9)))))) (q (q (q (q (q (w 0xac46398599165e 0x30c0318adb0c42 0x144451382050b5a 0x10a45e540c3877e) (w 0x16b430183cb072e 0xefc0f28a27040a 0x2b520f2c0c30a22 0x1a3c1e986cd0fda)) (q (w 0x17cc6bf83030d16 0x1afa102c2050b5a 0xc2418183c10616 0x16b410281e508a2) (w 0x30c1df8a270a22 0x2cbc15c81b083cb 0x79404b8da0840b 0xb6c1df80c3040a))) (q (q (w 0x161a04bc5ad0a22 0xbec5c989df0c5e 0xf4c0b38af703c2 0x169a061c5ad0f72) (w 0xd642c341e18dce 0x12a40618dbb03c2 0x10a4418800d148a 0xf4c201840707ca)) (q (w 0x1ee45048da115ee 0x1b52061c0970b5a 0x1ee450486a505f2 0x31ea0f2c5ad0186) (w 0x81631d81c70c06 0x125c214800707d9 0xf3404b87b91b42 0x2482158c5ad0186)))) (q (q (q (w 0x2a5432786d90eda 0xe6c2d380df1636 0x36ec3c784e5071e 0x30e42f88ccb07da) (w 0x2bdc6fa8b930fb6 0xf3404b87b91412 0x30c597829b149e 0xac435685ad0d12)) (q (w 0x11f46dd42b983ca 0x13946f68603060e 0xae431d8205038e 0xf343dc8a0915ee) (w 0x7942d680c3165e 0x1ee46d08a930562 0x302c1c541e58b5a 0x1bcc13f83b30692))) (q (q (w 0x7945bf862f0d52 0x28240618b2f149e 0x30e2d68af70f72 0x65c0d086a91c61) (w 0x9fc201848107a6 0xb441841e58b4e 0xd540f28a4f0dce 0x282431380c30b5a)) (q (w 0xf4a0f2c0970c5a 0x1a2c59781e10806 0x16b43168a0903ca 0x136c71741e1812e) (w 0x1edc1e585a703cb 0x78465f8b691976 0x31f213fc5ad012e 0xac60b78c2b0c82))))) (q (q (q (q (w 0x28743c186cb17ad 0x2fdc158873f0e76 0x64c50185df1636 0xe7466583a1065e) (w 0x2e3427689eb0716 0x2e4c1ae834b0766 0x34645cb868f0d22 0x266c37a8c8b0b4e)) (q (w 0x2da465d87b704fe 0x16b40f08adb00c6 0x1b3463d41e18186 0x794344858718b2) (w 0x169c0f080970b5a 0x32ec3db83cb03cb 0x32ea13fc5ad16d2 0x9fe2d6827f07a2))) (q (q (w 0x2aba158c5ad1c55 0x7b41588e1106aa 0x16b41e683d1165e 0x30c13f861503c2) (w 0x112422381e48563 0x796158827f07a6 0x29141cb800d0441 0x80412c8b930a4a)) (q (w 0xf940f6880d1062 0x16b41e58167080e 0x8e430a81e1012e 0x79415880c304fe) (w 0x30e2f98582812f 0x786042813702e1 0x19ba0f2c02d07dd 0x1f1c42341ed88ea)))) (q (q (q (w 0x286c0b84201931a 0x1b1c34b89f68473 0x1acc1e942598d92 0x134c2f785da84ff) (w 0x31741f5881d0192 0xae624a83d28563 0xb6e2a28bad02a5 0xf4a0cdc19b10c5)) (q (w 0x12940d942f987ce 0xc0e15c882c85f7 0xf2184cc0102dd 0x1340aa430b9d96) (w 0x315c69882f71a8a 0x55600187450ee2 0xcbe4d4876113cd 0x21721a4c1390611))) (q (q (w 0x1e3402483b116e6 0x1a7a024c8e50fb2 0xd56001854f0a9a 0x28221acc5ad0d7d) (w 0xece2d685910f42 0xefe1e98a091bc9 0xbee272881d05f5 0x193c02d8c791309)) (q (w 0x18a456d84171d32 0xf0601e80970c36 0x3daa1f3c6cd005d 0xf0431386f50696) (w 0x12841a883e70c36 0x13ac3dc81e90906 0xaa45048a270a22 0xfac0838d3309da))))))) (q (q (q (q (q (q (w 0x16b40038009103a 0x387c0ef88fa800f 0x77e2e88a7b1c42 0xd0450282c70d95) (w 0x1f643e98711143a 0xaa42cf8df28553 0x29c614846b06ba 0x3882053c7b9041e)) (q (w 0x29a154c3cb171e 0x17c4106820904c6 0xaa470f88fb0726 0x1a440ef8e090bbe) (w 0x13ac5ff829b056a 0x12946638edd0d1e 0x372417d81b309da 0x10f42218425087e))) (q (q (w 0xf2c3dc862d15b6 0x323c1d983bf012e 0x161a053c0070b5a 0x16b400684a51c46) (w 0x27e468b894c83bf 0x8264fd89671262 0x28241df849709c9 0xf43148cfc84c7)) (q (w 0x18c10e8adb0553 0x1ee400381df0366 0x1862031c5ad04c6 0x1ee4212821d0552) (w 0x319a154c5ad04c6 0xad413081eb038e 0x3b746aa868f1c12 0xaa40d984a5198e)))) (q (q (q (w 0x98c3dc800700c6 0x10d2031c0a70b5a 0x23941fb84ef0d3a 0x1cec56e87cf0b3a) (w 0x29e00185510e7a 0x2ffa131c65b19ed 0x1a2a154c6ad0d56 0x268217dc29b0d22)) (q (w 0x389c5ea43519386 0x33e457243b3981e 0x98c4f543bf8b3e 0x9c6138896684c7) (w 0x14421e0cde31981 0x1e003803307d6 0x14411987071d55 0x1b9405a801b0862))) (q (q (w 0x5bc673853702b6 0x1cec552873715ba 0xc2ac87830f0a 0x259c6b98ecc8067) (w 0x31da05ac8bb0726 0x315c40f89a51ace 0x1dec51c87430f06 0x21c41c989670a1e)) (q (w 0x3340628121016a 0x50444a81491176 0x24c40a7894d054a 0x279c16e83c6819b) (w 0x34941ce80cc8293 0x34bc4e340cd8292 0x13b428b8a8d13f2 0x24ac4f341498a96))))) (q (q (q (q (w 0x1a4426583d30292 0x3ec06388710d1a 0x3342a18bb7112e 0x33f47ca414f894e) (w 0x8ce67c899082b7 0x166c119815b1175 0x3342a1854b1e46 0x24c40a789a5094e)) (q (w 0x27f442686d48467 0x37c41678967066a 0x152c4eb88eb112a 0xc30689c7129a) (w 0x3345db8543031e 0x63c6f842cf894e 0x269445d82cf18ae 0x2a744c842cf829e))) (q (q (w 0x3cc16783e79096 0x271c119815b1176 0x129c06685430a96 0x8ce498814f134a) (w 0xa6c56e8c930d19 0x3cc61088730e7a 0x61c19c42cf86da 0x1b545f482b5031a)) (q (w 0xe84138418d8d1a 0x1b8c412878d072a 0x22ec0c5818d0d22 0x22544fd836d059e) (w 0x8cc2b88c410ada 0x3342a1854b176e 0x53c4d2894d094e 0x6541f3418b9262)))) (q (q (q (w 0x129c06685430a96 0x271c4d288bb01e6 0x28cc4ac418d829e 0x271c0c688951842) (w 0x129c06685430a96 0x22ec07989f9129a 0x27ea0c6c14f134a 0x15c46208895059e)) (q (w 0x65645d894d0a96 0x35cc1b28d0913f5 0x271c0c689670832 0x3342a1854b032a) (w 0x53c4d2894d094e 0x24c40c5815b13f2 0x179c1ce8b2c829f 0xe64596414f829e))) (q (q (w 0x53c0048a630d1e 0x22520a7c00d094e 0x1fa42f5418b8322 0x65651a86c6831b) (w 0x271c4d28e8f10e1 0x9c61ce8d248467 0xad645d88731129 0x2afa167ce5313f1)) (q (w 0x2d219cc31501ca 0x3ec416436d9be2 0xfb61cc8d2487cf 0x259a1f7c10b1321) (w 0x1cf43ba850f033e 0x64c45d88951842 0x174a1fbc3ed129a 0x65c4b3884b00fe)))))) (q (q (q (q (q (w 0x24c415289910332 0x193c05a803c880f 0xfdc43884071be2 0xfbc49882a501e6) (w 0x53c1f6894d1322 0x264205ac9a51176 0xf4a119c8bb0466 0x15542a183cf093a)) (q (w 0x15ec6358c0c87ef 0x1b5c5ea86d105be 0x3341fb83cd0be6 0xfde4f383c7029e) (w 0x101e6108aab0a1d 0x22544f38d6107ed 0x3d341c98967080e 0xfb44a682a509da))) (q (q (w 0xf44d280f3029e 0x313426b43f799fa 0xefc212c45308aa 0x22ec4c883f701e6) (w 0x2d411989c7134a 0xefe1388930816b 0xb3c0a440b5816a 0x15541f284e10a2e)) (q (w 0x21c4498836d1a12 0x2edc39983e7020a 0x279c67e803d0a86 0x33400680b50946) (w 0x19a05ac3ed029e 0x207a01cc0030072 0x56c05a40679df2 0x3360818062816b)))) (q (q (q (w 0x40e3508a0d1a61 0x4164f38097078d 0x31f467f4149816a 0x35ec425414f929a) (w 0x259c18a814f032e 0x64c5fb88710332 0x22ec0a482711262 0x2e62167c0b502b6)) (q (w 0xe644a6839314aa 0x56c45d82cf1d4e 0xdb639e8775016a 0x2d41678ea702de) (w 0xf9e692815b1176 0x22ec1f3819d17ed 0xdb401e43e782b6 0xf9c425864f0f8e))) (q (q (w 0x2d41678ea71322 0x5241df815b1176 0x31dc0798a0e8293 0x18e2167c9671262) (w 0x25341a1861f0536 0x1dc681835d09da 0x15444fd86a300ca 0x1dd44db854b14a2)) (q (w 0xdb639f8acb0e7a 0x7c424187c30e09 0xeb41d88a850592 0x22244b382230536) (w 0xc3419a8c0d1a8a 0x23ac58f8a3b17e6 0x1cfc38680f313ae 0xb2662b873b0f06))))) (q (q (q (q (w 0x201431281bd014d 0x351c3cc86070fde 0xb244fd8c25085e 0x13b431e84f309de) (w 0x1f3c1b6859b15a2 0x1cf439d8af915ba 0x271c4db89d718ae 0xc36089a501e6)) (q (w 0x24c40a480b50152 0x29e0ad88bb07de 0x166c47282cb06a9 0xfcc50e87cf0d8e) (w 0x2904444873f0e76 0xb260798c57186a 0x29c7a688f50315 0x2d44db8149138e))) (q (q (w 0x22ec4d283ef1262 0x31dc164418b82b6 0xcd64fc893113ae 0x62c438831b0591) (w 0x29c4fc8f4d066a 0x2d44db89d7134a 0x5244e3815b1176 0xd52053c3ef1262)) (q (w 0x166c47282cb07f2 0x28743e786c70d92 0x2904618873f0e76 0xd0c4a6418b82de) (w 0xd5414d8a6305a6 0x167c34883f90d1a 0x28743e786c70d92 0x1cf439f873b0eea)))) (q (q (q (w 0x12944eb800d0012 0x271c2a889f9014e 0xb2605a89b70292 0x1ea40f0807508e1) (w 0x153441487930142 0x30ec4c842d38006 0x275c475859f05a6 0x1a22169c42d136e)) (q (w 0x287436386911676 0xb240b882d30fa6 0x129406f84e50836 0x27e40c580e510e2) (w 0x2d44db8149138e 0x24c40ad88bb13ae 0x2642164c0a707de 0x56c45d89b704de))) (q (q (w 0xb4e05a8149138e 0xb2463b831b1999 0x271c05a82d314a2 0xfbc4fc89310292) (w 0xb4e07d84e48593 0x52416484ed142a 0x14da164c0a7094a 0x1cf42488af9085e)) (q (w 0x15440b7888f15a2 0x21c44fd84ff0a06 0x37c06380fb150a 0x275c05484ed09ca) (w 0x271c0ad88bb136e 0x29c25284d10292 0x259a054c2c9016a 0x1941ae83851d9a)))))))) (q (q (q (q (q (q (q (w 0x166c472854b13f6 0x29dc39d88950f9e 0xb4a032c0e502de 0x2a403288710a36) (w 0x24c405384a50592 0x22ec05a89b707de 0x1960a489c702b6 0x1c02053c00309e1)) (q (w 0xc00240a98006 0x31e0018706800b 0x31820a4c0030e11 0xc3c942c98006) (w 0xd5600183c8866b 0x23621b6c0030f31 0xc3cd43858006 0xf2600186fa877f))) (q (q (w 0x32621f3c0030dfd 0xc09943ed8006 0xfbe0018dae8267 0x311a1fbc0030bc9) (w 0xc75644358006 0x11460018eae888f 0xd3a055c0030155 0xc050434f8006)) (q (w 0xa76001829c8143 0x2da235c0031d51 0xc25e40b78006 0x7e600181f888e3) (w 0x1c6a239c003185d 0xc6c0447d8006 0x1e600180788923 0x20a224bc0031dad)))) (q (q (q (w 0xc53f449d8006 0xe0018466894b 0x1e42233c15714dd 0x2a3420a44a982d6) (w 0x15e0068056882b 0x15fa196c32d1da9 0x27ca25ec53f17b2 0x24bc4b2894b1a2e)) (q (w 0xbcc48e44d393ea 0x1ef43c68771075a 0xa9c17b44eb89b2 0x13fe042814889e3) (w 0xe12281c4a10a85 0x1a5415385998792 0xc5c5c142a785e6 0x2446a18d928ba3))) (q (q (w 0x17b40e583b28bcb 0x180e6d98b168767 0x192c6f74607848e 0x15247994615964e) (w 0x35f230dc7d11eba 0x18e63e88f5d0c2a 0xd0a30dc6230c35 0xeba029c34100a6)) (q (w 0x35cc6f8806f80de 0x53a31ec94d12ce 0x37ca32dc31501ca 0x23424181091806) (w 0x78422c81490a72 0x5c400d82a50c96 0x26440b780eb01be 0x32b44db88eb044a))))) (q (q (q (q (w 0xfc435087770ffa 0xe941748c7718ae 0x28e43c183ad061e 0x1bc5cc877b0e86) (w 0x282046cc7d129a 0x2343818c2d00ea 0xeb41278313061e 0x1d0c3c1817102de)) (q (w 0x2e64037877b1472 0x31f44a688eb13ae 0x28403a8f58811b 0x426475817102de) (w 0x13c02580411095 0x19344f4818f0002 0x1d1c38a860510e2 0xd1c17688eb13ae))) (q (q (w 0x1d043ba87fb0e3e 0xe9c38181090e7a 0x23ac4eb8313062e 0x196c4388c7d054a) (w 0xe946b9836106be 0x2534302808d06ca 0x135469b859a8003 0x1e0c3c587b3152e)) (q (w 0x5c2a784708083 0x44c2cd859f07f6 0x1dbc3978a97022e 0x35e41798c31009a) (w 0x4dc001404b81ca 0x29b42cd859f002e 0x1d0c54b811702de 0x309a001c0e50e5e)))) (q (q (q (w 0xabc09b854f0cee 0x1c9c3b183c906aa 0x2bc25f80d90e46 0x45c08983ff0032) (w 0xa9c05b40178596 0x4dc00e854f07f2 0x5bc536859b0b3e 0x1cac398873b0fb2)) (q (w 0x1b2417a82cb002e 0xc409876f16be 0xe28280e50096 0x16b4778848910f5) (w 0x16b46dd40178b52 0x5c22d81748033 0x12e2d685a901e6 0x34fa026ce4d0c41))) (q (q (w 0x26c449840af843a 0x38642d08c84816f 0x17b417e866481b3 0x4e413789568213) (w 0x168476a411386ca 0x39461841759c32 0x3ccc3258f36854f 0xb7c06c42af80b6)) (q (w 0x3dc402d417582ea 0x1f62165cb5d0aa2 0xa9448442fd9f56 0x2e6453986a087f7) (w 0x11c6050849c87ff 0x1d0c54b81e11876 0x12fe2a888f713c2 0x14424385010b31)))))) (q (q (q (q (q (w 0xb9c2cd859d085e 0x32b454b8171192a 0x221a028c5530e86 0x2840b942e78322) (w 0x17f42ce838508aa 0x1b12217c743152e 0x1e2c40983b113ee 0x33dc4a94487885e)) (q (w 0x1ad229cc54b0aa2 0x3b7a2ccc3870cce 0x1d5c1c24295852a 0x256c09c89388bfb) (w 0x19de0c782cc8ccb 0x285c04483e701ed 0x1a3207bc1e114c2 0x21a216ac2df05aa))) (q (q (w 0x137c28843e78276 0x1492344c0630d0b 0x38cc44a468b8b5a 0x1a761148d388d2f) (w 0xf9407d844b16b5 0x1a7e2508ab30b22 0x19ea354c51b17e5 0xf4a0ebc1d70586)) (q (w 0x242c20d42c387ca 0x1afa356c5910942 0x150235fc1b7036a 0xf4a0a0c4a30282) (w 0x99401e45418986 0x3ee07d8e008d97 0x1afa373c2890079 0x3af436241c5838a)))) (q (q (q (w 0x135c1f9859e8d7f 0x1bee2af845108e6 0x2ae4698801d05ed 0x1bca00ec0f30e76) (w 0x1f64348878d151e 0x27d237fc59f1462 0x1c0634886931a06 0xddc616846d088d)) (q (w 0xa7c12681f1037e 0x15f417982f50456 0x28c440a878d0ee2 0x252c3808c090d8e) (w 0x152c17489d311ce 0x2ce44b28cd30d82 0x117c60b43779126 0x202c2cf857d0d92))) (q (q (w 0x1dbc55c8a970f06 0x27bc36082e91cde 0x11b659c896519a6 0x1e0c4058c190af9) (w 0x2e8a380c6c11672 0x1c0455c82f5049a 0x1f9c2f5470585d2 0xfe40fa85c706da)) (q (w 0xec43c38a1d0d92 0x1c0455c82f50e0a 0x15844fa86ff08be 0x252c1bb8c5b0aba) (w 0x152c17489d308da 0x2ce44b28cd313de 0xa14573803c86ef 0x171c2f5446d83de))))) (q (q (q (q (w 0x32a44a58ddf03ea 0x1f9c338846d0fae 0x10cc4fa836d00da 0x1a4c2ef83f908be) (w 0x1b2434a859f0d22 0x2ae450e8a970d8e 0x274c3c187870f16 0x259466989ef0a96)) (q (w 0x203c38041f59672 0x11b63b78ab9152e 0x1a442e487f90e01 0x1bfc379807b08be) (w 0x9340f887030ea6 0x274c47382a51bbe 0x259466989ef08da 0x157616282e91672))) (q (q (w 0xe8443780e51171 0x104c731811f007a 0x117c59586710bde 0x1bfc40b86b505ca) (w 0x27bc2ae894b1952 0x37c59c896519a6 0x11042a242e584ce 0x28c422f8cd516a6)) (q (w 0x2c4c2698693028e 0x73417289f51de6 0xddc66989ef0a96 0x2594350822b06ba) (w 0x1b0417481f50afa 0xa6c1ad42e59672 0x335432681d712d2 0x202c22f803d167e)))) (q (q (q (w 0x51c3638a310732 0x2c4c269869306de 0x1f5c03689f51de6 0x8ac1ae89d311ce) (w 0x1b040fa857d0d42 0x259466989ef08da 0x51e17282e91672 0x2c4c26986011cbd)) (q (w 0x152c59c89651de6 0x1bcc266811e8457 0x8ac319890d0836 0x394079886f1346) (w 0x398c01e83a11172 0x3b7c2fd820d0416 0x37c2a5867119aa 0x1b04174857d04ce))) (q (q (w 0x2ce44b286a106ba 0x1a4c37f89f4823f 0x51c08f845f1462 0xddc66989ef0a96) (w 0x47e59c896503ea 0xbda0a3cb1d10c5 0x192c1a841f5854a 0x8362f9844a8417)) (q (w 0xf203bc07715fe 0x89418440fd81fa 0x20e041895c8457 0x3384152845b0ed9) (w 0xd462d6826285cb 0xd6e2a58d4f0cb9 0x1cfc0c58a1d1da5 0x18fa1bbca170272))))))) (q (q (q (q (q (q (w 0x23b40b9439983aa 0x13521d0cddb19f2 0x28743868acb0ba2 0x1106301803c8827) (w 0x7e2236cb311441 0x1cc418a8bf5026e 0x232c4a2878d0e8a 0xc943de891b1272)) (q (w 0x7e22aec0e71aca 0x4d439787430f06 0x39bc618876f1572 0x24944a08315054a) (w 0x157446d89af12b6 0x120c51541f981ce 0x39d451481508abb 0x774063875482a3))) (q (q (w 0xa94244894083bb 0x360a2b0c67b0cf2 0x15f673783a7874e 0xf240df83611605) (w 0x20fc0b980f1018e 0x4d43ec878d0e8a 0x11a460f859f0262 0x231c494886b106a)) (q (w 0xe8449e45c99242 0x11f22e8c0f3127e 0x4d41d88d5b012a 0x1e1c3e9801f0262) (w 0x10042098cdb1862 0xe8446989950db2 0x256152804701e6 0x100667c84251ab5)))) (q (q (q (w 0xfba212c0f30741 0x31d40378783003a 0x761b282a51a5a 0x31d2093c127111d) (w 0x1e343b887110afa 0x17ee67b8df88afb 0x211a0fac0f303e9 0xc92300c92d0f4e)) (q (w 0x3cc322432581e6 0x20da301ccd7116e 0x267c43f463f831e 0x224a322c795124a) (w 0x3cc093464d8326 0x49e49a88991caa 0x373c322845b0a11 0x1ffc3a287bb195a))) (q (q (w 0x49c34986791002 0xc9443f45098912 0x155c2ac8f29014e 0x29c6fb8afc814f) (w 0xb342da81d30fba 0x122409385090952 0xffc3ca887e814f 0x29aa093c3651722)) (q (w 0x3854447450989da 0x15660c8887e8aaf 0x38122abc4a90aad 0x1e0c66845b58016) (w 0xd941e2873c8c8b 0xfcc01280b88d2b 0x135c30f82f50b3e 0x157c09a8ab9152e))))) (q (q (q (q (w 0x283c3c1878b0faa 0xc5c1b28d170832 0x7b614481ec804b 0x246c56c85c91269) (w 0x22fa20cc3f1123a 0xd322e4c95117f6 0x152c2aa859d08be 0x26244698024869b)) (q (w 0x36347cc80f30742 0x235c0d387190d06 0x3cc02c89208d6b 0x9627a802480b3) (w 0x1a3a380c4f51825 0x35c03d47058906 0x1ae40e4829881af 0x113453288b30bd2))) (q (q (w 0x2e5c726444d8c4e 0xd945cc46b9920e 0x1c1e4b589351402 0x2fdc1f885150609) (w 0xa34137470994a6 0x3bcc137428d9396 0x13f421747159e82 0x2a5c2cd82bf03c2)) (q (w 0x1e0c3c585390e76 0x1b46d48375119a 0x232c4a2864f007a 0x121a0f0c6471296) (w 0xdcc09b850109fa 0x4fc1378d1d06de 0x7844a986930aa2 0x24e44a8891b058e)))) (q (q (q (w 0x17144a189451196 0x391c3e641378ca6 0x24d41378da900da 0x193c01e89cb0d06) (w 0x1efc036887e83c3 0x152c2a98cf70d72 0x61215fc62704de 0xfc444685990a32)) (q (w 0x12c1b188691c9a 0x249c1ff83fb00da 0xf41318da9057e 0x2b02025c1390c9e) (w 0x13940508483010a 0x13b4280841d093a 0x37c07580ef07e2 0x15346188889023e))) (q (q (w 0x363413782a5062e 0x12c7a088e713a6 0x2e5a025c1390c8e 0x189c6d48dfd0a96) (w 0x257438c806d04de 0xf40f0804b123a 0x42c09b81390c9e 0x377c0f880d68097)) (q (w 0x12fc3c5876f0762 0xffc618836106be 0x278449b82a5062e 0x193c137855111ee) (w 0xd941ff40d78272 0x35c4e68927023f 0x154413740d78272 0x10764ae896d057f)))))) (q (q (q (q (q (w 0x4e4025828d01ae 0x12e2e2810b026e 0x1e0c41b873b1839 0x39340ae8cf681af) (w 0x4de1318da900da 0x1b1436387e31d35 0x9cc13b8a1d0e8e 0x174c58c873f053e)) (q (w 0x65c41b807f183a 0x194c0c9885d17ee 0x3a8a14fc8cb128a 0x1a4c14f88811e52) (w 0x246c163813712a6 0x171449c89511296 0x12c327803d0c8e 0x4dc49a429f8216))) (q (q (w 0x173c132442f8d06 0x2cdc70b842900ba 0x1bd401f8bbf046e 0x4dc3ca815d19ee) (w 0x189c1318da91422 0xe240c9886e80bb 0x1746c68b6507f6 0x193c01e8647085e)) (q (w 0x395422c853680bb 0x1d0c656819314c2 0x1c1c19c877b10ea 0x4e44b589351402) (w 0x20943a280f6846f 0x29c0938e37091a 0x1e54463893710fe 0x4e43238323062e)))) (q (q (q (w 0x21fc019858e814f 0xffc1d688c7126e 0x30c207bc139059a 0x3dc3ca82a51bf6) (w 0x4e43238653014e 0x64c44140a7846e 0x25b41fd817b10be 0x17411b80a7123a)) (q (w 0x1714085829f0272 0x17441f8404b8096 0x2a7431f405d9286 0x217402e806301be) (w 0x9bc5dc84a90006 0xb1c1a889530aa2 0x232c4a8894b1236 0x3cbc3238943128a))) (q (q (w 0x2daa001c64f0096 0x283c1f8886f01be 0x1bfc1ae81a70a0a 0x3b7c4ec845f0752) (w 0x1f5c15585f1160a 0x2d942a5865d06b6 0x3d0438c8d8d04de 0x191c1a881e1178e)) (q (w 0x193c0258f2f007a 0x24da053c0030272 0x84207bc927057e 0x26ac0ea80630d0a) (w 0x16b40c5810109da 0xfc2093c9e1139a 0x5ee06f80f300c6 0x4e40bd8dbd024d))))) (q (q (q (q (w 0x191c38a4127862e 0x62c093841c8317 0x4e4053828d01ee 0x193c0258f2f0006) (w 0x1e0c39d87088007 0x4e41b1881f141e 0xd741d4880c814f 0x1f5c1558ecd0be2)) (q (w 0x16140c98d4f10de 0x4e403680a71126 0xcc32640a79f32 0xd946de858f17ee) (w 0x4e40538ecf09a6 0x3e644738d8d16ca 0x3cbc00180970e32 0x193c01e86470ca6))) (q (q (w 0xf042cc40038096 0x37c4cc81d51116 0x28e47378ddf0a1e 0xdd472687831572) (w 0xa94131806d1b52 0x1292025c925062e 0x2b7423383ef08a2 0x3bc1ff83fd096e)) (q (w 0x304604813f0f0a 0x1a4c68b8abf06ca 0x249418b804b137a 0x25044d788db073a) (w 0x1a1400c404b9376 0x18c00381df03aa 0x9455c83f105ea 0x1a8418b817b0f06)))) (q (q (q (w 0x26f41ce8365124a 0x12c04b8351135a 0x25044ad8d591376 0xf400188db135e) (w 0xdd449040038c9e 0x265a012c957132a 0x24f44ca89211a2e 0xd74768404b92ae)) (q (w 0x173470b8a2104ce 0x13b47778aa7030a 0x29e1ce803d04c6 0x190c1ae85e916f9) (w 0x2bcc530845f1d72 0xf4313895702d6 0x221c1ae844c81ef 0x93c12984e31afa))) (q (q (w 0xf44c3895701ee 0x13d405383f081ef 0x24f44ab839d01ee 0x261c4ca816b1856) (w 0x3a7c79740a78006 0x3c72053c0a701ef 0x1bd423d835d1d72 0x28442d1815d0b4e)) (q (w 0xe7401e8e9f190e 0x255c49e8c2b014e 0x199a053c00302d6 0x113437a825d0632) (w 0x1aea093c62700aa 0x34f433386f30b32 0xfc406f81270b56 0x2224618835d16fa))))))))) (q (q (q (q (q (q (q (q (w 0x248436c82a507fe 0x255c49e8c2b132a 0x35420aec00302d6 0x31c581883f06c2) (w 0x13d4192418b8792 0x29e053815c83bf 0xd941ce83ff1241 0x30ac4ca89970882)) (q (w 0x29c0b58957127a 0x353c72640a78006 0xf94014415d920e 0x207c30783b88053) (w 0x263c32e8887081e 0x1bfc4628eee83c3 0x17c4582845f13b2 0x353c1558e751dbe))) (q (q (w 0x19244ca898703c2 0xb40368351131e 0x12b43198cd483c3 0x78418285a509da) (w 0x2ff433841e1932a 0xea44e882670bde 0x1e0c0ea835d0762 0x1cec0808a0f110e)) (q (w 0xfc452980f30c6e 0x3cbc49086d903c2 0x24f461583511d3e 0x29c001816b12ae) (w 0x8de1428ede83c3 0x9964ab8fb9132d 0x221c02d8193130d 0x2b744c7860b021e)))) (q (q (q (w 0x218c0bd8a39154a 0x3b346de87830f0a 0x99449086d90096 0x24f4615899706ca) (w 0x29c001816b12ae 0x287c36140a783c2 0x19a413385df18ea 0x1b0a087c6930cde)) (q (w 0x1e3450e8c75182e 0x188c37088251042 0x43e3498365021e 0xe00180a71309) (w 0x9dc51e40a784e2 0x1fc60f82390a02 0x9bc2a6854f1eb2 0x21c452a836106be))) (q (q (w 0x24c463b865b07fe 0x19040018d050272 0x11bc03a847083c3 0x63c41e827b0472) (w 0x30c44318b7d0a02 0xa941fd83ff19a6 0x234c4ca89210db2 0x4e40f089911312)) (q (w 0x37cc00180a71f16 0x7860018b5d0006 0x2952132cd8b1321 0x196c1ff88710326) (w 0x29c7c581391262 0x3414320800303c2 0x295c5be428d8006 0x265449083ff07f6))))) (q (q (q (q (w 0x29c7c58139051a 0xc5ae81e10006 0x1a22053c00315d6 0xddc0808f4d03aa) (w 0x31dc1e3817b0032 0x26444e3810b1262 0x1944fc89b7129a 0x414053800318fa)) (q (w 0x1904032c0a70006 0x137c0ea851083c3 0x5ec03182110202 0xfc427683c71676) (w 0x248436c81cf19a6 0x7846158995130e 0x29c0328d8b02d6 0x67441e40658006))) (q (q (w 0xc08280648203 0x73c1f84065814e 0xc0328aea814f 0x11842af859c8007) (w 0x7861ea8d0080cb 0xf4c52384c50e41 0x8464778a651092 0x1142146c10b1279)) (q (w 0x210c0b78c3b07de 0x1cec54b859d105e 0x1e2c22a808900fe 0xd9463a8a890f06) (w 0x15ec7138d00853f 0x31a182c6270c86 0x74c12b87dd0042 0x120c33e8679067e)))) (q (q (q (w 0x34442a582578a86 0x4c43ae8b3f15ba 0x1e0c3c28121026a 0xd946f3807d0efe) (w 0x221c1828159132e 0x265441e826d0132 0xf432785ff11a6 0x18142e2816b073a)) (q (w 0x327203ec28d0006 0x117c2ef83b51eaa 0x241c3308e1716b6 0x1a442628ea50476) (w 0xf4c5c28cf70dea 0x23bc31385e10896 0x95a11dc64f132a 0x2a2409081350262))) (q (q (w 0x1d7439d860502e2 0x95e1d78783167e 0x1bec182c1d30175 0x5b41f787df0f62) (w 0x95c0438253068a 0x2a5c371854b0ab6 0x28e43d98b3f15ba 0xebc3c187850f16)) (q (w 0x21e1b286050a62 0x1b8437189131971 0x1cf439d8add0f06 0xd9464d8f2a84af) (w 0x1b8c1508cb8867f 0x28e456e83410dc2 0x37bc19f87830f0a 0x93c125825702e2)))))) (q (q (q (q (q (w 0xd94043826b04d2 0x261c11d8159132e 0x193c4c488d3132a 0xa3403e839d007a) (w 0xc30285c502d6 0x2a5c736407d8ca6 0x36a4013878b119a 0x105c0a1423b86ea)) (q (w 0x2a5c1ec859d08ba 0x1e2c40e84e90f46 0x2c641d880df0f06 0x167451686c48287) (w 0x14041b7849713ee 0x111c3f342699462 0x30409f833f8bd6 0x50c139827704d2))) (q (q (w 0x28c402e84ed0a02 0xc2e289530d26 0x246c4a888cb128a 0x24f4234807f058e) (w 0x8ec3f041439286 0x250c41b84690286 0xc49e89511236 0x33da0a1c07d0ca6)) (q (w 0x2a843e680991eb6 0x20ac54d83748477 0x1bd42a5857b10fe 0x9a6313835d06c6) (w 0x20ac5cd85990025 0xfc2009c45f08d2 0x16746ad854b03c2 0x5c478081210026)))) (q (q (q (w 0xffc0b682f28027 0x78643582a5062e 0x24841adc0ef018d 0x2c409a88d30ca2) (w 0x78454481710026 0x1e2c39d8ab9152e 0x171413483af0f06 0x8ec31386530c0a)) (q (w 0x38742bd8cf68027 0x261c42086cf00fe 0x91c6d482810026 0x99c0a1807d02d6) (w 0xc477862716f6 0x4e03e816b0746 0x19438b822700d5 0x2a5c05083410136))) (q (q (w 0x1e2c09a8a390e3e 0x172454487830f12 0x11a404c836518ea 0x213c5508a01054a) (w 0x1ae0b588f3126a 0xefc04d843b0b39 0x13f41f7871f152e 0x3bc3c4878b0a02)) (q (w 0x8e458c83b10bca 0x27844288d43062e 0xc1204dc93711ee 0x6e43d682c90fba) (w 0x10d41aa83bf06da 0x30ec09a855b0b72 0x5c468886e100ca 0x1cec59f8add152e))))) (q (q (q (q (w 0x31d43c187850f16 0x26e04d83650d26 0x2e1c08f816d053d 0x5ac035809b10d6) (w 0x26e098835a80d7 0xd943288a3900a6 0x1e0c152811f157e 0x12c49086d9132e)) (q (w 0x171403588d3132a 0x1e2029c0030a62 0x1dec38187430142 0x9dc13983a7061e) (w 0x84c063875a80d7 0x29d4050c0ef00f3 0x4d4098806b157e 0x280415282730b92))) (q (q (w 0x23cc49a884f1542 0x1ea035c16b13ba 0x2c63aa831d16a2 0x207427284a311f1) (w 0x11409a8c1f09da 0x3ac07780b1018e 0x35243b683f101be 0xa9418b827304ee)) (q (w 0x24dc47b89e110a2 0x353446440458b8a 0x13941f284a30aaa 0x35a20dcc4e9103a) (w 0x6e420c8ad9063e 0x307478080df10fe 0x20d4139827704ae 0x181400188c70046)))) (q (q (q (w 0x50c1b2807d0ca6 0x111c05841e18d26 0x7ec1fe81ab044a 0x29d46b4813f0b6e) (w 0x78415283170182 0x171402283650d26 0x194c029806b0006 0x181403e81430026)) (q (w 0x47c0b68abe808b 0x1144358b87062e 0x194c029806b02d6 0x181403e81430026) (w 0x194409a809a808b 0x1b644cb811f157e 0x1ac02288d31242 0x194c30285c500a6))) (q (q (w 0x116009814300fa 0x12dc1fe8add0949 0x4fc06080538f0a 0xa9468b8e4b1ad2) (w 0x2b8403f83650d26 0x261c42089cd124e 0x21a035c9bf1396 0x20f40ac899704da)) (q (w 0x114327898911a6 0x17140a1801300d6 0x4e03e80030a62 0x33dc06986991199) (w 0x189c01385e10896 0x1f743d58304808b 0x30ec27e836d070a 0x287454b86c700ca))))))) (q (q (q (q (q (q (w 0x1e1c3c584d1167e 0x17141d8805d0f06 0x24f44a280030a62 0x1ae4a886931286) (w 0x30428081fb067d 0x21e3498d69027e 0x217204dc4510b39 0x7c455d80e50cee)) (q (w 0x2443298c2d03f6 0xdcc1b788cb128a 0x1ac043864f12a6 0x250c02289530d26) (w 0x24f44a8891b058e 0xc30285c5128a 0x1ae009807d0ca6 0xf4069cda90f99))) (q (q (w 0x265449a864f004e 0x249c56c8c9c8287 0x177c70785cd09c2 0xeac70b803f08be) (w 0x193c01e82891b52 0x4840a183ff1242 0x1a44262835d0a86 0xf4c5c28cf70dea)) (q (w 0x189c52585e10896 0xf7c22e414391de 0x31c223808908c6 0x105c33f81d30fba) (w 0x152c2a185450906 0x118c21a416d8c0a 0x15242ce84b90452 0x1940b68bdf0dc6)))) (q (q (q (w 0x2cfc56e8a970682 0x4d40988a390f46 0x1e0c3c2878b0242 0xa943028c7500de) (w 0x5b437241e186ca 0x1e943fe881b045e 0x1de43bb8a39185a 0x18140fb83a7061e)) (q (w 0x4d40908365054a 0x894050416d8262 0x4c40b68a75157e 0x7841528605026a) (w 0x156c0e98e428143 0x5242ce87df0f62 0x214044845501d6 0x1ff40b8816f18ae))) (q (q (w 0x1dec3bb8743152e 0x181429880a10e0e 0xa9450088f313ba 0x2864ca864f126a) (w 0x13d43ee87ad0609 0x156c086844706aa 0x2a5c68880651876 0x1e2c59f8add143a)) (q (w 0x24a43c187850f0e 0xfbc04d416d8d26 0x256204dc08908aa 0x6e41f88ad9021a) (w 0x21fc04d817301be 0x28741a28c3b024a 0x20843a28711152e 0x89437088251046))))) (q (q (q (q (w 0x2fc0fb8c2d045e 0x1a4c0b6891318ea 0x231c011893706ca 0x181429885c51252) (w 0x35342d98904821b 0x8e416c89fe82db 0xf042aa816d0242 0x75406f83f11136)) (q (w 0x299c7378cb30a1e 0xec43c18ab91472 0x21120dcc317054a 0x202c61d8259031e) (w 0x377c3b78ab9152e 0xd841af8c2d03e2 0xc5c04886530b8a 0x49444d89e111ee))) (q (q (w 0x89406380b0844f 0x39bc1a0802103e2 0x1e0c55c8a3914ce 0x4d409882270d42) (w 0xc5c15286050b8a 0x1e2058c9e111ee 0x1dd40b889ff010a 0x377c3b7876b0e86)) (q (w 0x3ac0778c2d03e2 0xffc618836106be 0x23dc4f081b90162 0xa2404886530c0a) (w 0x1e618b82a5007a 0x16dc042c14908a1 0x4c40d580ef0a02 0x35a4060813f026a)))) (q (q (q (w 0x1a4c08f8a75157e 0xc5c03c80b186ca 0x284327810d054a 0x4c048806b0286) (w 0x1714001865300fa 0x14042af80b880f3 0x4fc09a80ef0ed2 0x47c55f8b3f1ad2)) (q (w 0x265c3c182a506ca 0x12c49086d902b2 0x28403c898911a6 0x50c04886530b8a) (w 0xc03e801300d6 0x4fc092805280f3 0x47c68b8d690182 0x249c57083650d26))) (q (q (w 0x1e44df89cb139a 0x1f4009806b0286 0x3e2c009c0030a62 0x13b45d285da80a7) (w 0x37c1f8881d07d6 0x28740f38e6f1966 0x1e1c3d7803d1572 0x15ec6a68cfd0f06)) (q (w 0x2d40b5863d0762 0x299c67e8eb280d7 0x74c33f88010ee2 0xfbc06387df0eaa) (w 0x353424187af002a 0x4c46f88d090af6 0x18140b58121026a 0x11da00ac0b511d6)))))) (q (q (q (q (q (w 0x35343d783eb1852 0x295443883f10af6 0xffc1fd888906ba 0x24c463b806b002a) (w 0x341400180b5016e 0x4c08586410b8a 0x5140b6407980a6 0x221c40e83c10af6)) (q (w 0x39bc28781d501be 0xa9455c8a391bbe 0x1fec5ca80ba80fb 0x1eac0e9807b0ed6) (w 0x1c0c2bd874f0ea6 0x9e41ae835f16fa 0x1e0c1d886a104ea 0xfc427684fd00fa))) (q (q (w 0x1b6415281cf19a6 0x33f401e839d1242 0x26444c488d3132a 0x181429885c500f2) (w 0x1e602980130006 0x27ec0f08365010d 0x23ac4eb893118ee 0x171413886411a0a)) (q (w 0x1e402980130006 0x1e1432a8c8080fb 0xf41ce804b12c6 0x5644cb8cfd06ca) (w 0x4c03c807d1322 0x4e0098df300a6 0x594085805d1235 0x14e78480130006)))) (q (q (q (w 0x2f94078855d0b0d 0x1762d68121053a 0x1cec54b809b18ad 0x31d454487830f16) (w 0x1c2a03cc36507b6 0x7dc187847307da 0x1e0c3e783ad00ca 0x13bc39e873b15ba)) (q (w 0x1ec43d9849280fb 0x26c1f787cf0123 0x315c044845b0262 0x1e4609807d02e6) (w 0x23cc49a8a0106ca 0x16438083db13ba 0x3d40b283f10216 0x14c00980030a62))) (q (q (w 0x341203ec27100f3 0x32c1f880590e02 0x16b4001807900fa 0xfbc04840798026) (w 0x1e0c044845b0262 0x16468b8103141e 0xf41ce892715c2 0x27341f883650c9e)) (q (w 0xc29880f502ca 0x272c46f80530026 0x14e03c8aa900f2 0x94c02081211af9) (w 0xc2203cca89075e 0x93c1258db100ba 0x3741e9407980f2 0x7a428881670056))))) (q (q (q (q (w 0x221c2a58d4d11aa 0x179c5048d9917be 0x174764402b8b5a 0x37c015824f1b62) (w 0xc8c18f886300f2 0x265c27a8365061a 0xae4c488d3132a 0xfe421985fd07c5)) (q (w 0x1b246ad89590906 0x1ecc50e8a9717fe 0x1e1c3c586910d36 0x171405f8c090f06) (w 0x3cba03cc4f506ca 0xfc403c86d90056 0x34ac07a8165132e 0x24f44c485ad0006))) (q (q (w 0x2de404f402b932a 0x214c1838d911c12 0x1e62d68063000e 0x14c4c3802b04c9) (w 0x32c053407d8026 0xac4c8807d1242 0x16b40298995130e 0x2afa009c0030026)) (q (w 0x3cc209402b81e6 0x187412d8d0c80a7 0x4ba03ec6270896 0x37c0ea88010ee2) (w 0x16a427485db0cf6 0x17bc28c8d3d07ca 0x1a4c05588830aaa 0x257c467807d12da)))) (q (q (q (w 0x1f649c891d054a 0x2342048c6271a01 0x83c6a68ec305f2 0x1a4c0558dd91106) (w 0x14fc24a809112da 0x233c001807d175a 0x2474152896b12be 0x3a1c520407d9272)) (q (w 0x13d407983c30242 0x2474041807d07e2 0x5ac58a803d11fe 0x255c4ae896b0006) (w 0x128c468407d8026 0x106c05682b109ca 0x13d40798400813f 0x2474041809f07e2))) (q (q (w 0x10842138b1511fe 0x25ac001816b00fa 0x1f6009895712ba 0x11541c2805d1869) (w 0x356c032855b08a6 0x1641ed8cf912b2 0x13d458a88ff123a 0x3d40b2896d07e2)) (q (w 0x257c467800300fa 0x255c4ae896b1272 0x4c4ab86f90026 0x1f0424a853e8027) (w 0x88202ecf7f128e 0x34ac76186eb07ba 0x12b42a282b70a76 0x17454689e30a16)))))))) (q (q (q (q (w 0x2bec6cd405d873a 0x108421384ad15da 0x9c41ce805d007a 0x1d2202ec0030026) (w 0x188c40682670a92 0x15ac2b78b9b0bde 0x1f62a582d1128e 0x221c0c98dc310c5)) (q (w 0x11ec41e826d0132 0x265a041c16b152a 0x169c2768a4b021e 0xa3403e864f0106) (w 0xfc41ce803d0e9a 0x9c4009800300ba 0x251c546802880bb 0x1fac761402985a2))) (q (q (w 0x14ec4f184ad056e 0x64c0a9409f8f82 0x13947c083b51c92 0x142c24a854318ba) (w 0xe8c014809f07a2 0x28045508e4a8053 0x15c42b782491132 0x4941ff409f928e)) (q (w 0x34444a989371136 0x99c1d7878515ba 0x15bc2f782cd101a 0x152c4a3856b0ae2) (w 0x9c67b80d28143 0x21cc6ee8874804f 0x27c0138a010672 0x1d3407982a5007a)))) (q (q (w 0x9e1f88951126a 0x13e42b280b90ebd 0x48c044845b0f06 0x1a845078d69027e) (w 0x251416688810206 0x254c34980f31196 0x5dc39f8bdc813f 0x64c159885d00a6)) (q (w 0x35a029c953013e 0x3cc0298375008a 0xfc449e891b058e 0x17401480270142) (w 0x116001801302d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,39881606779602410751957295374520475679),(1,9150625511933514039327),(2,1805962143481282566),(3,1058472920454586482),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,74962071826276324432363551),(10,12706325284009756500756886896540661353906386953828997626322971),(11,4766938253766190357717882698653718),(12,71032915243979706371031154),(14,4560672553392917500983468777805583707694972959),(17,14564114486),(18,792358098851404558506376216654),(19,22655962938329229100390558305783669194684891668511),(20,40047760311273757121618108959738478750),(21,309519769648685224554146488351),(22,121510666362994),(23,9187577556224219463794),(25,436943330585811472800078864689168600219663),(26,986406528108871734),(28,24846642980788760736582557018786207138197924880398),(29,84629271881429188815798289),(30,1425454),(31,819754099772031030),(32,97024377391585950889074710),(33,576945347090337350419834077318),(34,41210956511948513127189121255118159903),(35,14362787926),(36,3772978842397303845547785587269680),(37,96723363845181756778397774),(38,1058456975187476648),(40,39187862002565851698234421603996778570503388545030),(42,626470506329796635004422856759),(43,4462669911486872341406305186078859),(44,581898014015761143380039688215),(45,1135026959375114318),(46,5030619483346628864107403937325087),(47,986406527370879090),(48,8486515705333084250312),(49,1058472920454709362),(50,1585335794821357645),(51,34759015656393339046174742),(52,9335137963375833579550),(53,104090216726616907735399078615213497996912494900929609628989653023),(54,139104395567159),(55,34759015660898587941142554),(56,76473708761182573486997692),(57,5050924178894925691513496209465404),(59,9335174024612539990130),(60,8671010166568364990578),(61,767611684168065468537604784168),(62,596756922703666286424050065455),(64,58034268863941053086089230),(65,40047557432676921934489658597338112031),(66,2535548817784198423378719775211526),(67,1393961290683678002416068064099287226940579889),(70,39881261899389527615290104970033422367),(71,86871284777103),(72,76473708761182572816007283),(73,1134992873239355453),(74,22655661819732338945923578910635430122605391495199),(75,1058472921126355058),(76,2398342468350616248334),(77,479138343840596640478675509683914249822223),(78,2398324453952576544793),(80,2687554254718995371944232663921240114725396511),(84,1787947744971800582),(85,309515236545769524621889232925),(87,1062978719373975691),(88,20771641890456880251348873668844732447),(95,1441220604597854264),(96,4464634540573453680695),(97,616563963000100890667562369176),(99,1823976541990764550),(100,116009685147786),(101,8338914727845095194738),(102,8671010164365583343730),(103,9335174030111171895410),(104,127008157278374),(106,8301872602766084071478),(108,9187577559523090161840),(109,1121528813869506649),(112,846837433184856283151939854367),(113,8670956121169920614514),(122,9335137998015349612658),(123,1917111),(124,76473745654662473360932978),(125,1035946122064060530),(126,1121523314097201198),(128,123705326419984),(129,36573216069578322816000014),(130,131956496613490),(131,1040455773166362759),(132,76171514199764861501964403),(135,596749967690404270428587040827),(136,126458670014677),(137,475406757596531714220217557023),(138,9187564043224904753297),(140,70730278001254219290083443),(142,8006751720835441393832),(143,37783396492972694656442394),(147,2821381867769869709623806368747497927811276855),(149,1121528814205796553),(153,14942272545964605792262),(155,5132046387855723482102448450854967),(157,123709487775768),(159,4612208486566060326968),(160,8117553798961654112403),(162,986374640459890766),(163,123700292845592),(165,1058466873409265803),(166,963853890725093465),(167,4868318102952823195198354429829142),(168,1121523312889266344),(170,8782565635006407006921443971874822),(172,1135043453391888462),(173,1966239),(174,76473450443706896271777906),(178,8892389116448727556210),(179,127008761258150),(182,71032509456158425533882522),(186,9187564043225575891120),(188,10201473048),(189,71032915135853724371771415),(190,71032915284528045936205938),(191,1302607),(193,111838699131638170830815282),(194,8523377665534265466995),(196,1013409982253522998),(197,53171574250566331846787305714336481286),(198,15053047625036465766440),(202,1400686012351053880),(205,106112603504664),(210,5111781294601472406989464989786182),(211,1117021365481447511),(216,91819019944070),(217,94018043199622),(218,98416089710726),(219,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,9298275986130812846194),(229,9187564043225642967215),(232,3357676757270472679446),(233,194620672491619),(235,276895188119542529707702894009510433681369394770706466),(238,252553672137058329290067755014),(239,299616249703454172812820275231),(240,1440709695088790153299303173598973423823714825737871835167),(242,9335174030110031011954),(245,819750800968704134),(246,1085497266796880017),(250,93695994163116321102151711),(252,4422040718792915483331490442633241),(254,37783396492990288788676637),(255,1008923974476439630),(256,10552573517247841296410),(258,41875712499089411993539923866178617458),(260,792357796619945127609552519280),(261,8486511197880870182991),(262,9335174025712856965339),(264,626472622171607635956560248947),(265,10994736874783114616842),(268,1139547611097399374),(269,7489787966576105086998),(277,18136064230721258181050390),(278,9335174030110500823154),(281,8855446079355464384624),(283,1085494517749375145),(285,23112760260770772417799782882279324776116856946719),(287,1121528813870252205),(288,9298244509318241820877),(289,963870386419859479),(290,96722773211589328304087096),(292,1085494517279613073),(299,390664928867130293351268452558588187312162),(303,1121525515335147634),(305,1139543212648317146),(308,344405803084271275222393875844391632347195),(311,3579082731498452017178),(318,2271877482961575959456478019256354),(319,1121531011081502901),(321,13651694059682269716535),(325,5132066196709777698117437411999896),(328,819741997224288271),(329,139104932995265),(330,1085494517749325969),(339,2066283061724846440473),(340,9150643533480057020530),(341,1053941280730898604),(342,11289920813158069854226),(343,1135033564565086301),(346,594258977182804472331392925718),(348,986406530055766216),(349,76171514199764864320847987),(350,837769598330101906),(351,4612122917624323760154),(352,1121528813869989997),(353,1040449725651321031),(357,1135039062123225181),(358,1135012671697158205),(359,5030631850959625708466891609333786),(361,972895731106128019),(362,115461137539186),(363,1072108970797933207916078424086),(365,66499000662538279307149450),(366,1058472916428152946),(368,139103657795805),(369,544759813944144032382082695302),(370,19109437506878732317551123123801366550),(371,106113140375580),(374,4125806661722910743014263376384913609589063714),(375,9335174026812368273522),(381,124252666609715),(382,1589839392301080624),(383,616566986015761324875837718642),(384,9335174027361318961352),(385,8154447287109207785622),(388,2213875024314985824278),(389,9187537021624724111406),(396,1085497268072161446),(402,34759975017706603835482143),(403,9187564043223428407410),(404,963853886832238615),(405,1121521114201645228),(406,9187564043225643016345),(407,136904634400937),(409,1121528811319795827),(410,1787984033285242952),(412,37783174906860529969782809),(413,995413179554685074),(420,3357577669831192469526),(422,7140032175111602569348910113071201),(423,14942074387581001416719),(424,9335137998015349604466),(425,1581135),(428,76171477279255116050219122),(435,11585073224685896048666),(440,4462672391594907445082475408384022),(442,96723400707168341942870071),(444,990912328974901402),(446,1085496717980836020),(448,72846451641947976275509362),(449,767579045237236939775961128998),(454,623997044324473749823011897524),(460,1058472913676066855),(464,29319698144468332349480982),(469,1139543212648169648),(473,5111783787106089102680144208855155),(474,120960977133715),(477,1058470172011749515),(478,9335137998014946959561),(479,1837523629186318408),(480,1040449724912812182),(481,66196141802114400809312278),(482,1032479775902164654429017956383),(483,1966314),(487,8670960626972396986483),(489,14228750536),(490,1139531116678127770),(491,119311240405195),(493,436896997912944662),(496,139103322218696),(499,118207701319704),(502,36272091640008665385730100),(503,15089702383366206349318),(504,14362820694),(507,299613227610234533879222730786),(509,36574249060222102396944409),(511,36574249087246450819522586),(515,2398342469450127876118),(516,9150404799260976144438),(517,1135044009322422387),(519,2398342472749400956954),(522,9335110970919221928151),(525,119311441690777),(527,8671010163816297185394),(529,1053963273782313099),(530,3579064714900919476255),(533,616566985867709923647262564412),(538,33853944816845430664527916),(539,132503030833198),(544,9298140903433980723231),(546,11437526309087280939033),(547,14942425704640249831496),(549,139103053766856),(551,16107618358),(555,37783396492985339442847800),(562,10552519497145680912406),(565,15052993577442286829597),(566,9335137998015416705212),(570,132505379938449),(572,1085494517279621265),(574,193132550029904561722414415878),(583,41875732783973988881666786822137716850),(584,123323420671525002857349199),(585,846853145309220564801958363154),(588,63145470000320874737957369572219166779),(589,120410819158130),(591,117112149532786),(592,120410953375858),(594,517249969361716922252418954640481151582236),(595,120410684416114),(596,981886983817388059),(597,8080637785666051260531),(599,68010194893611054520688790),(600,1139543212648169641),(605,76473598076213430681436333),(606,5111783787106089084667397584535667),(612,75264524642103368145567896),(622,73752592532275843088703636),(627,1085496718383653069),(629,3894673280372582757749171467730966),(632,11437499269896189689875),(639,123615579794298910191771654),(641,990912328974418034),(644,846816881335075775312286113862),(648,1058472919313989746),(654,9187564045425740357849),(655,269902967976462551764787347462),(656,9187564043226246914162),(657,1139547610761887925),(658,8560329705972183711912),(661,12618009843414642122777),(662,777492843671939859775008243771),(663,1044962122311319761),(665,1558366973212639306),(666,1932094823784398874),(669,132506252378321),(672,121510196510920),(675,1117024664621293736),(682,121510733349021),(683,4543799549295909006867944270192662),(684,869294793908731932),(688,916141522391061676920597569591),(689,9187446934790850691186),(692,539779337260333621221463228444),(694,136904298930380),(697,2398324453952106733582),(698,1121528812863414441),(702,71947000857817277339220382600986476566),(703,76171514199764863649734771),(705,75264192533143952200892568),(707,76171477279255118197964914),(709,9335174030110903509197),(710,76171514199764863985320051),(711,37782289463144991978414094),(712,986407080079573106),(713,9187564034978970435768),(720,136903762043084),(721,1139543212648243404),(725,15705333875),(726,129208120270962),(727,15705358563),(728,15436898419),(730,69823804974935439404499110),(734,9335174018015335997554),(735,9335137998015416770772),(736,14832836817),(737,76473708734155476956676211),(745,2398324455051618361358),(748,9335174031760506552529),(752,1085497268072161425),(753,9335174025161289031864),(755,1017933924591100018),(765,626470506329994801637519245342),(767,86871082655759),(768,708171222421128775677394935839),(769,8634112154476527411223),(771,9298140903433979682847),(774,136903761952921),(778,1035930179481075739),(779,129206643695786),(781,76171071428346056228438064),(783,12617969311018801094687),(784,1058470170803470504),(786,13429734148749316948012),(792,1058458625931321514),(795,26296534919090934823247901),(796,569510453373516878580994670634),(797,1135039063399170220),(802,226511274123324),(804,1425515),(811,114860939934229745460019260),(812,4612194978517769224241),(815,38386042735230309766337391595998986354),(816,1139543210836074669),(817,15436283928),(818,8043645209524696244251),(819,139103053611165),(822,986403230916870298),(825,990912328639144093),(826,5111781304270628294481474390442040),(832,134705409843314),(833,16644915320),(835,9335038901779036323954),(837,71032952232041246404968562),(838,134154512908402),(839,124258908258418),(842,710615365687965782955581202463),(843,16107405340),(846,277331515939561726010708000802),(847,42041521145599435150644288575350448242),(848,1441218405574606903),(849,139104933027954),(850,136905641074802),(851,136905640812658),(852,1139547609352282265),(853,139104664068210),(854,8744743097464490475634),(858,337598992448182840959775746479127970717783),(859,9298240006267967611082),(862,1135041810500321395),(863,8296436495377361965758123587502114),(869,792727004046802990),(876,1116998272918601785),(878,12987070842172886155325),(883,132503030603822),(884,9298167939323516395550),(885,1062974317032202355),(886,9335137989215363416119),(891,1139531116342493384),(892,131954280882240),(893,8276094731445308154166524626264086),(894,11843201539279130345503),(895,5131994359914743292633194414145591),(898,124256760250451),(902,3449143),(903,75264524664630714949877934),(904,3547451),(905,75264155635162102235725938),(908,15705047104),(910,9335174030110903435477),(911,3481873),(914,10469826588),(916,9187564045425672847533),(918,3449113),(922,9187564045425672822929),(924,9150404801458388541468),(925,3383583),(929,3514655),(930,3547423),(932,16912449583),(933,14794739135668052885538),(934,16643981359),(936,1121523865665069209),(944,1121528812326428718),(947,8117553798412569755763),(950,2066283061724846407694),(952,3547447),(953,1121528814205984976),(954,3416379),(958,15436824666),(960,711649014735487006),(966,3547457),(970,123707273224246),(971,8671010165468786425970),(974,1035926881885814886),(975,34759827313132582266462237),(976,1139539913509396685),(985,3383639),(988,129207784546474),(989,3514711),(992,1085491220020134100),(998,1116991675178483832),(1000,15436611648),(1010,72844901912760708811284618),(1017,9664061456),(1018,963853889651286094),(1021,3416435),(1022,3449203),(1027,136355147202680),(1030,1085495068646342832),(1032,15827824379233628250182),(1036,1139531664017686696),(1038,1040450275608019079),(1039,1441187618846343197),(1043,1139547609688113333),(1048,9003029041347177382002),(1049,616566985867709923647262564411),(1060,1139543212648112304),(1065,1017933926738837618),(1068,72846267147486191104483442),(1077,819734300642762767),(1078,126456119361560),(1081,4611951758295274070038),(1086,1139544862318362829),(1092,3209985700644520189978),(1095,3394610782210705539094),(1099,986406526230118514),(1103,1139544861982810317),(1104,9150296712870456139806),(1110,287236849089221411937397956634),(1113,1139544862318485692),(1114,37783212025555599678210098),(1118,8892344074404670046384),(1121,139104597278893),(1126,837768498281513018),(1130,80273610948686),(1131,10604134430),(1134,9335137998015349399721),(1136,711654509138894875),(1140,3394610782210705539086),(1142,1585320401054588943),(1143,9335169526510470668403),(1144,11678236702),(1149,98967590625448),(1150,1121523315238314134),(1151,12281446446),(1153,12618117929806504124441),(1154,986399382491603098),(1157,130306826453197),(1158,76473708761179823500034248),(1159,9187564043225575850098),(1160,126035128903319903525101618),(1163,990912325082046578),(1164,8892375602350840471697),(1169,1581102),(1173,69823546729544850863652978),(1177,1139547609620979900),(1183,9150593984536695742522),(1187,123709890977992),(1188,9187577559523358728417),(1191,9150670557827942711496),(1196,1585333595798208599),(1200,132503030800430),(1201,74960485185550224135405628),(1217,1139544860841803964),(1221,9335137998013873062076),(1225,1139531116543623282),(1228,8043744286519219970071),(1230,121510666264714),(1235,9298280537015010918515),(1236,1884207),(1241,98967926169768),(1242,9187514500331140153544),(1244,9335174030111171772494),(1248,34759975013187610843996191),(1250,98967590600871),(1252,10552519497138366046230),(1258,1085495068377948360),(1261,8670987648570161209459),(1263,1121523865665241272),(1266,1917158),(1267,1966310),(1268,262473513392659557448776220682),(1270,1414190210337841178),(1272,1884334),(1281,1116998272919207993),(1282,16644964472),(1283,76171514199764863985188979),(1284,1058472920589369458),(1285,16108011694),(1287,2398346976348290105366),(1288,9335169526510873321587),(1289,9187464955233519591538),(1291,1288079525166702614),(1292,1049465171511795922),(1294,3449209),(1297,72846488431799449416114232),(1298,1121523315976626377),(1299,1058473471284658290),(1300,9187564043223227007144),(1301,3247018815222519611406),(1303,9335137998014275797193),(1304,4464634536726706651192),(1307,3579064711049407315982),(1308,3383611),(1311,75264524637605817912795250),(1312,3579064711049407315990),(1313,1544798451580813362),(1316,990912328974811250),(1317,76473708761182572748939379),(1318,136355549855864),(1321,10551947485560669921311),(1322,8855301932278463569979),(1324,131956831895610),(1325,8634089656823047585906),(1326,1040450275608043655),(1327,16108011627),(1330,1139543212648005808),(1331,11437526296992653131814),(1332,9187577559522083528914),(1333,846816880043695580120248672326),(1336,75264524642104469267742834),(1338,4611978784842518511658),(1340,8154325639884241059904),(1341,1139543212648366288),(1342,9335137993614417010803),(1344,1044962122311065775),(1345,1121523864993988761),(1346,1139547609016713330),(1347,1139543212648317130),(1349,37783396492990289057349692),(1352,15436873824),(1355,3514721),(1356,2892097),(1358,3579082724898160951313),(1361,76473745654671270729228504),(1365,2580767),(1370,194068164870192),(1371,9335174030110903435433),(1372,3383607),(1374,71032730754029767500349595),(1375,37783174906860530037088278),(1377,1441253593973268539),(1378,2810167),(1380,1035951616198672408),(1381,3449175),(1383,3247018808625449877526),(1390,3416445),(1391,1121530462063755417),(1393,1540340479806816278),(1394,16107421726),(1396,12885827648),(1397,16107700288),(1398,986407080079843475),(1400,1035946675981140177),(1401,67705675465907278910275598),(1402,128658297323616),(1403,1062978720179241074),(1404,3416411),(1405,1040450275608289415),(1407,1139547610493419634),(1408,75264635291046463315312792),(1410,1085494517078286505),(1412,4464634536726975143992),(1413,15436333086),(1414,15704768542),(1418,12885426223),(1421,1058472916629209118),(1425,132505111175335),(1428,1139547609419653289),(1431,124259109585010),(1434,1135030266030686301),(1436,1917121),(1438,284755830743754298146871984154),(1439,3383667),(1440,1445719259778662482),(1441,1445719259778662450),(1442,7084369466306188484638),(1443,1116998273120780461),(1444,7084382987553988771984),(1445,4612208495362153349176),(1447,1121528812863619241),(1450,226503757889592),(1451,1917102),(1453,66499000698567076326113426),(1454,16107913306),(1456,9298275992726473170974),(1459,175934544551992),(1460,1062978719844090065),(1462,1032495794575179479080858001434),(1463,1121522765482598514),(1464,1139539913106604205),(1467,8670983144970533838963),(1468,129207784136843),(1469,8892393616199057277072),(1470,864776895597092923),(1471,1139543212648317098),(1472,111834973429807369564209202),(1474,1139544862318485724),(1483,139104060407989),(1484,11585073225236054728730),(1486,9187564043226314383574),(1487,15704719384),(1488,1085496718383489169),(1489,1531950),(1491,9298244509318174744777),(1493,1058469622188712090),(1494,120960977551507),(1495,1053963273782337650),(1501,136904768463029),(1503,7084401006900703273116),(1509,8670987639222433071242),(1512,75264635322574959376261330),(1513,864777994169081871),(1514,9298280537014675341427),(1516,8117553800061971415155),(1521,1085496717980688557),(1522,1017933926604423282),(1523,1139544861244612796),(1524,136905573990569),(1525,118211594494102),(1528,8560329705972183736494),(1529,1139547609419391129),(1531,1013393482733314071),(1534,127007620407462),(1535,1099007517198532722),(1537,1121520016703504534),(1538,1053963273782313164),(1539,1441220604597829661),(1540,4464634531777360658488),(1543,1121528813870252208),(1544,9298280541962477576307),(1545,3579064714900919279638),(1551,3579064710499651502097),(1552,1288061931101593622),(1554,12765709902292852490266),(1556,1139539913106628796),(1557,981886983951990811),(1558,2271877479334687806636249575604240),(1561,9298244509318241714380),(1562,3247018808627060531226),(1565,1585333595798102089),(1566,120960977616923),(1567,131956831862838),(1576,9187577559523492823249),(1577,5718783429814847266838),(1578,1008925627905581208),(1579,1288077325875011610),(1580,1121520017039089872),(1582,118761685926023),(1583,1139540462795399282),(1585,9150670557827942441133),(1586,130307229155533),(1588,921139219441970303187357958226),(1589,1139539913106366621),(1590,1121523315976634537),(1592,1121523315976364201),(1594,1441220604597854256),(1597,8671014676764995158130),(1599,123617277192009961460531234),(1601,123709823778905),(1602,1121530463808970968),(1605,1139547610761887858),(1606,9298276030116244635762),(1608,1121523865061171353),(1609,1711502556964552764),(1611,1058466873409683661),(1616,9187514500331140169928),(1617,1139547610493149365),(1618,9187514494833447813320),(1619,8043645190834743615543),(1621,1121530461929537689),(1622,3514715),(1624,1121523315976298665),(1625,11437373169657520209951),(1626,837756402579759239),(1629,1062978719844090060),(1631,1139540463198052466),(1635,1017931725836279922),(1636,1139544860908757149),(1637,1044962122311000233),(1642,72846488431799447537066040),(1644,623978001565770236149292228686),(1645,284752808613717738307371589654),(1646,7084346957107501006992),(1647,26296534905579585715617823),(1648,284752808613717738307371589657),(1649,1121520016703463627),(1650,1288079523287638030),(1653,1040449725516537879),(1654,9187564043226247241842),(1659,1139543212648267957),(1662,1966127),(1668,1139531116342124698),(1669,8265127751551800180850),(1672,14020088512500852293692),(1674,1085494515601842257),(1675,11806479223652350386231),(1676,1139539913509404845),(1679,5050894460773731803735194545209366),(1680,1044962120432017577),(1683,963870379506655255),(1684,1666456664415027250),(1685,1085496717980950733),(1688,1288077325875011598),(1690,8043753311868605218931),(1692,277331515939561726010775109666),(1694,1085494518957662409),(1698,11437373169657520111647),(1700,3209985700644520189966),(1702,1058466873409249419),(1703,1139531664151781490),(1708,15705260122),(1709,1585333595798167632),(1710,127006882013353),(1712,1121523315305160857),(1714,12618090910408166268950),(1720,1139547609419415733),(1723,1008921229120831632),(1727,9187537018878160076914),(1732,131953609793590),(1734,15704965174),(1735,12214255663),(1738,1013428126947156118),(1743,1884353),(1745,14020088505352482938909),(1746,126456051654710),(1747,15436529718),(1748,9335137998015349252265),(1749,1932106369059192849),(1754,1121523315372531878),(1755,122105197422654854925770786),(1756,128658296979510),(1758,37782289463144991978414102),(1759,1035946125889290374),(1762,8707921672960638025775),(1766,8523413684433464967302),(1775,11437499272096421175334),(1781,1121528813870399654),(1782,9150666051479267508390),(1783,837756402579128347),(1784,8855274911783164182555),(1785,16107962464),(1788,810742502202261534),(1793,9298244509318241452204),(1796,1058473471284396146),(1799,1139539913509036205),(1803,1139543212648366256),(1804,1121528813870227632),(1805,1139547610761625714),(1807,8707921672960638042284),(1810,1085496717980590253),(1811,123159598211216),(1814,1085494518957547689),(1817,10469908508),(1818,1121528814205984944),(1820,7084401006901038776476),(1821,10603585566),(1823,9298240006267967209642),(1830,124806650757288),(1832,1135041810433212531),(1840,1044962121572728967),(1842,136903225057464),(1844,8523413693229625057414),(1845,1040418382992457758),(1847,11437499272096421175318),(1848,94905288935630121780789279),(1849,9335137998015349203089),(1850,98967590600782),(1852,9187564043226314358957),(1853,128658297012282),(1855,1139547610493157490),(1856,75264524642109965081100456),(1857,16912736380),(1863,436896997912600601),(1864,9187564043226314358960),(1865,1441187618913443865),(1866,777516413555760094553181634604),(1867,12886401088),(1868,15033172015),(1870,2398328957001978265617),(1871,1916975),(1880,1058470171944280203),(1882,16107372568),(1883,86742604520875811462660118),(1886,123617129618052973334986786),(1887,1666447868389384290),(1889,1085496717511073962),(1890,12482723887),(1891,871582634144947686614732644408),(1894,2398346975798534291481),(1895,16913350780),(1898,1121528813870317752),(1900,626472622171535567917967384691),(1901,1121530463808970936),(1905,8154023894309080105016),(1906,76171514195249168588603507),(1907,626472622171607639805522198643),(1908,113643491624268673533354039),(1909,1116992768381034553),(1910,74960116241692341310070841),(1911,1116976276981882958),(1914,74962293205176722878677106),(1915,616566986052654815771297906832),(1918,97024930938033243708383254),(1919,1013416022721683479),(1920,1288061931101593614),(1921,1139535513248047272),(1922,9335110967620351402099),(1926,1139547609419407541),(1927,1134992874514653262),(1931,76473450479738993033724076),(1932,9298140900131283918875),(1935,8265123232005697019962),(1936,11585046203638290464813),(1938,7896044216647773003834),(1940,8043618171438351753274),(1943,1499182),(1944,138554170458236),(1945,16913318012),(1946,1035907084434268175),(1949,16913399932),(1952,15705309280),(1954,15705358519),(1956,131951194357894),(1959,981871590654828571),(1960,9298240006262598221958),(1966,15436562490),(1973,76473450479738993235148974),(1976,138554572243023),(1977,16644882552),(1978,11879669806),(1982,8560329700476840386743),(1984,990912328639283339),(1987,37783396492987538466111544),(1989,16107651130),(1991,5050916748232006472816148891484312),(1994,1302574),(1996,15704997946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ac5a380c50085 0x68c1c58b5b196a 0x11ec2a1815f177e 0x1bd42d384c5099a) (w 0x292c0488b8519ee 0xac44d40438c4e 0x95a029c87f0e72 0x5c404c827304ee)) (q (w 0x1a4c23d886b106a 0x231c01189370b4e 0xb34029812507fe 0x116c0d240538ca6) (w 0xa9455f8d49132e 0x64c0c48a030652 0x284022804300a6 0x181401483f1004e))) (q (q (w 0x1740b580030026 0x109c0648bfc804f 0x15142a184af0b86 0x11620a85a707aa) (w 0x113a029c0271f15 0x1a5c166812507fe 0x26600185710ade 0x36241ff864114a9)) (q (w 0x64c1fd813a813f 0x2df41ff40a18312 0x484050809f1242 0xffc6c44045808a) (w 0x27e34b82cd024a 0x3d42050cabf1ee1 0x14541f584e50946 0x28406f8bf71b2a)))) (q (q (q (w 0x27c0c48d4d062e 0x1b82053c0030026 0xd9456e80c10caa 0x12c0ac89970f0a) (w 0x11405389911242 0xc00980530132 0x11602e8027140a 0x2224320801500d5)) (q (w 0x3e2c6c48317054a 0x1714502804507e2 0x56001805d004e 0xec40cb827b1079) (w 0x39bc4438ab90f06 0x248436c80f30f3e 0xfc47c580151322 0x4c02e8027008a))) (q (q (w 0x3cc18b80a0802b 0x265a029c09f0312 0x14c49086d90056 0x1141f88f8b002a) (w 0x4c02e8027140a 0x20c03e85a6802b 0xf4762864f132a 0x1e41f88381073a)) (q (w 0x9e0018013002a 0x120473481971969 0x14bc20685470d0e 0x15bc3d08a090b4e) (w 0x161a015c0790b5a 0x16b42b586b70676 0x8140e38e1e808b 0x10840f481671bda))))) (q (q (q (q (w 0x179c03c8bcb1ea2 0x1141dd839d0b5a 0x1e42f380270056 0x16b40b580030026) (w 0x9744064027802a 0x251c2b585ef02ce 0x126c16e80188057 0xe8a00cc5ad17ca)) (q (w 0x32c1c087c10056 0x14ba015c0190b5a 0x28241e985a7081a 0x14e2d6856f0f42) (w 0xb343208df1059d 0x1ecc571405d82d6 0x8240f387830a22 0x3d4467e8641007a))) (q (q (w 0x129c022805d1a9a 0xac02985870906 0x32c1f880590032 0xc00a80270b5a) (w 0x136202ec01302d6 0x2ae43d98d450732 0x248436c804b0f06 0x14c2c3848300ba)) (q (w 0x32c1f880590032 0x4c00a85ad004e 0x9e58a80158006 0xc00980290df1) (w 0x220a014c01502d6 0x15c453c805390e6 0xb9202ec5970a62 0x25ac42f8a0309f6)))) (q (q (q (w 0x25b2035c91d01e6 0x5ac021819300a6 0x24e448e82a500ba 0xfc4079806b0df2) (w 0x9c47f891d0052 0x255c49c80130006 0x5474b4027802a 0xa401586f88053)) (q (w 0xc0098957004e 0x3dc009c01502d6 0x3a7c0d38094802b 0xfc4013cd8d1e82) (w 0xc5c7c3402982d6 0xb346c686831d9e 0x3e640148d3d0896 0xc2a580130b56))) (q (q (w 0xa600983c7002a 0x16ac2f78a8116ad 0xfc40138f988057 0x16ac0b58d3d0056) (w 0xa42aa83c70026 0x3012013c0130006 0x16ac69e88ef0572 0xfc427a80948053)) (q (w 0x239c042402b82d6 0x2c4767404393a6 0xa9418b802b0052 0x3e6474f80f71b1a) (w 0xc1e386831e82 0x1242013c0270026 0x19461d83bf09fa 0x4c01387188057)))))) (q (q (q (q (q (w 0xda475e846a804f 0x1dd43e78b9912b2 0x290439e873b07e6 0x4943cf8c21186a) (w 0x1a0a029c0f309ea 0x2c140ae405d8026 0x3e62032c57b0746 0x6dc429406b8026)) (q (w 0x15ec48b8423036a 0x13b447640798942 0x1cec54b869f1e02 0x3b343c1878b10de) (w 0x224c0928363103e 0x20e323831702d6 0x32c03c83eb00c9 0x335421e86f680cb))) (q (q (w 0x1ab45f584ed0836 0x283c43180df0d3e 0x5ac6f78b7d1d9a 0x19404183170942) (w 0x5ca032c03502d6 0x26c1f7807981de 0x3bc07584fe8107 0xac0418a0f02e2)) (q (w 0x191c61d89d311ce 0x1e0c39d8365062e 0xae68b878b152e 0x3c3c6d18609081d) (w 0x20e0b588871bde 0x283a042c34d0a05 0x214090814519d6 0x2a5c015898f0106)))) (q (q (q (w 0x345c3c2878b15ba 0xc5c0328ecf06ca 0x39d2015c0350942 0x353c37f82ab1a2a) (w 0x18dc60988870af6 0x363418b80f30dda 0x1ac01583f109ea 0xc0098027002a)) (q (w 0x1ad4767406580ba 0x1ac01583f100ca 0x9c009800302d6 0x4c5ab801500ba) (w 0x4c1e380131e82 0x18d43558eec804f 0xf4a015c6f50de6 0x3bb44c986ab10fa))) (q (q (w 0x8dc01586611032 0x4c38c402b8896 0x2e9c4a34027804e 0x4c01380030ade) (w 0x37bc22d84ea80bb 0xc5c1ff810301e6 0x1a0c7cc8d8d054a 0x120c2628be706ba)) (q (w 0xa4602811907e2 0x4c001816b11de 0x19602e8027002a 0x1e1409289111125) (w 0xa9435083ff0d26 0x1a0c7cc8d8d1d9e 0x540098065059a 0x1ae77e83ac80cb))))) (q (q (q (q (w 0x2f9c60284c50231 0x3b3a014c8ef0052 0xd740148f99157e 0x64c5018bf700d6) (w 0x9c00180650312 0xf1c02e80150026 0x97406840298026 0x1763e088bd07a6)) (q (w 0x1bd466a86610f99 0xf2c319802b172e 0x14ec276823700ba 0xae2b78baf0f82) (w 0x12843d9861f07e1 0x345c48587830906 0x3634767831719aa 0x14ec27686831f32))) (q (q (w 0x296c4a383d30f82 0x4c1d1802b174e 0xc0148015004e 0x1c6400983c702d6) (w 0xe7477340038026 0xc6d380030b62 0xe2a00ac00313ca 0x11d429e8cb505c6)) (q (w 0xeac1088a6516f6 0x3d72013ca4b0c4e 0x9a431c40298006 0xa14144823b1522) (w 0xba40b5802704ce 0x2bc00a806d0f42 0x189c30c82631dce 0xc2d88b7f041e)))) (q (q (q (w 0x1547b940278052 0x15ec67b88fb050a 0x3b9c5bf8263004e 0x5403680030b62) (w 0x14da00ac00313ca 0x9e4a084a91e3e 0x54015c00313cd 0xe746d2804a802b)) (q (w 0x4fc41283170f1a 0x1a4c4d4803d1a22 0x3d7479983651ee6 0x1964d48f2e80bb) (w 0x24b40f08317010d 0xd9432589cf11c6 0x171c55c8a6680d7 0x24844b18783054a))) (q (q (w 0x194035804b131a 0x1a4c1b2805d055e 0x3d747998f731522 0xac32980150006) (w 0xc00a8f310057 0xc0158806802b 0x3bc488804280bb 0x1e1409a813107fa)) (q (w 0x30422b8abf027e 0xa9418b8d17023e 0x1743498f451b72 0xac73d801506ca) (w 0xc0158af50006 0xae0018f72802b 0x1c437a83bd1339 0x3422021c21d0c4e))))))) (q (q (q (q (q (q (w 0xe2c2628b6902be 0x2e1467b80910b4e 0x38942d1804305c2 0x3b9c5bf8a871422) (w 0x5400185b10c4e 0x2792021c0031e66 0xc4f380430006 0x1763118b4a8087)) (q (w 0x1ae191886d1405 0x55c4f681390949 0x11ec1fe81a3086a 0x2b7450e85a70d8a) (w 0x12dc2dc84391472 0x1e0c3c287870a96 0x2fc09f8b4b09da 0x165c0b5806b08ae))) (q (q (w 0xd9434986050ca6 0x1c6641810e80d7 0x10e431c81ab0d39 0x1e1456e86e10dc6) (w 0xd94349865318ea 0x27a2041c321063e 0x3cd402782251312 0x26a430a8171068a)) (q (w 0x2163a2871102d6 0x188c370819d104a 0xd9434986050cde 0x21e1338321063e) (w 0x34e40d681af0cf5 0x1b843718439045e 0x11ec0428801104a 0x194c0b58083010e)))) (q (q (q (w 0x1ac1b286930c0a 0xc00a80430052 0x20e0158321063e 0x6b415083f70401) (w 0xd0c362847b13da 0x28e450e80710c2a 0x1e1c2a584390e76 0x4fc5a584b70f06)) (q (w 0x64c0418457017e 0x1a4c014836500d6 0x54001816b0056 0xae00189e50086) (w 0x293418b839d187d 0x4942b3406b9416 0xcd44f687cb0272 0x1b1432a83fd086a))) (q (q (w 0x16e421c8a39143a 0x2d2c25b87830f0e 0x1ac22b80bf027e 0x1a4c52c836514be) (w 0x165c021802b149a 0x1f4200ac003002a 0x5600a802b8006 0x1b7c077804f0a3d)) (q (w 0x5bc0b88347184a 0x1d143888cad1036 0x154440087ff167e 0x1ae03a818a8087) (w 0x342c3138a2f129d 0x16ec2dc86e080e3 0xb8465f87c080eb 0x1540118af08107))))) (q (q (q (q (w 0x1a041c582850962 0x33dc5c286f51c9a 0x26a401e8627005a 0x1b62016c9e504c6) (w 0x22ca02ac3171b4a 0x1f64348878d16ce 0x335422f8d5b1462 0xb41f884f500aa)) (q (w 0x2a44313803d18c6 0x5403289e51352 0x1ac41a402d8006 0x3b4078878d118e) (w 0x28dc3ec85bb01e6 0x117c6ad8a311482 0x2432035c4f519aa 0x20c29d85bf0822))) (q (q (w 0x2794041c627197e 0x279c00a8003005a 0xc79980031ee6 0x1c62508070805b) (w 0x1ac042c1210081 0x1c41f8805909ea 0x2a440f68269075a 0x189c041803d18be)) (q (w 0x27944d4806500aa 0xb400180291ee6 0x3ccc00189e7002a 0x1e14025402d8006) (w 0x11041b2839d078a 0x1df409c826f002a 0x1b6c00182af0052 0x64c3924065805a)))) (q (q (q (w 0xab47668bf71592 0x1d643b28213037a 0x13c01980a9000a 0x39c41a281ad0166) (w 0x36f43c1801b1472 0xe7402a80bf0b1e 0x1df409c80651522 0x3dcc4d484410c0a)) (q (w 0x1b6c00a800313ca 0x194c014802d06ca 0x1652002c00313ce 0x38c5ad8ec30222) (w 0x36250800d00be 0x140c346854b1925 0x283c17981210536 0x14b4604401b8942))) (q (q (w 0x36fc65a84ed0aaa 0x37c44b859117d6 0x5ac25080350036 0x1e0c51c8ab906ca) (w 0x6e05f878515ba 0x13d4019c085141d 0x2fc00d83f100b2 0xd94548839d00aa)) (q (w 0xa401680051ee6 0xf0a01ac003002a 0x27c2027c16f0242 0xca01ac003006a) (w 0xc5c1f884f50c06 0x3d146dc80cb1a2e 0x3dcc01a85af15ea 0xb41b2800302d6)))))) (q (q (q (q (q (w 0xce00a80050052 0x3cd4241890310c5 0x64c2b881970a86 0x283c0b981210c2a) (w 0xfc439d87b300b2 0x15405f801b0f06 0x3dcc4d4803d073a 0xa401683650006)) (q (w 0xcc0b58015000a 0xe015800313ca 0x265c4288f19183d 0x1abc23a4005939a) (w 0x563138a7b0bb2 0x2d2200dc0a302d1 0x2e746078ed50396 0xa62f6852f1cf2))) (q (q (w 0x303c591825d0531 0x328c740402b847e 0x303c14a8a290512 0x1c72016c5ed047e) (w 0xb423a852f0a1a 0x18ac4e2402d8bda 0xdf45048cbb18da 0x17b412f85ad1c12)) (q (w 0xd65a78a708067 0x15635383310da5 0xec202cc6af07a5 0x1e202fc31304f2) (w 0xfbc1df40658112 0x18a42fb856280d7 0x11d4038c66f0ce2 0x189c64540798512)))) (q (q (q (w 0x281c28b858c8107 0x22621085a0810f 0x21c2a185450afe 0x2560f48e608123) (w 0x3642d08e5109c9 0x2540a240999c32 0x2dc204fc5ed0122 0x18b444f40a1884e)) (q (w 0x3932051c5a10d9a 0x2bb478681b70142 0x17d422580a315f6 0x1adc2a240a18be6) (w 0x34647868e74814f 0x17d405080a30896 0x178c69040a18be6 0x1bac73a832b0c5a))) (q (q (w 0x328c213854516e2 0x2bb40448bac8147 0x28c63886208113 0x328c04488d5084e) (w 0x3df2044c0a1012a 0x284044844b0a2e 0x4840b68dee8113 0x1de2de8076812b)) (q (w 0xf2c1e685171255 0x3c5c11a8a648143 0x3292051cf6b16fe 0x145c60840a9892a) (w 0x1a8c2de8a68815b 0x16ac01640b18942 0xfa016c5ed002a 0x160c1988e350c6a))))) (q (q (q (q (w 0x8c55b8ed50396 0x17471a403f8bda 0x72c1b2830d0d22 0x8c49b8ed5190a) (w 0x1b5c2c98a1880bb 0x7542418d1e8167 0x23f42ed84e101be 0x38e205ac5f307ca)) (q (w 0x133c31786d502c6 0x1abc49983d5092a 0x2de22583d30602 0x1e842d087a1144a) (w 0xed47c081b68173 0x2f442728c5d0996 0x17cc1e940bb892a 0x3bda05dc0bb17aa))) (q (q (w 0xe8c4858a49022a 0x12842f687130482 0x32c2d680a100ee 0x28650981b680ef) (w 0xa241248c7b091d 0x6a40ee40c18bda 0x6646f740c583e6 0x34e05582e68193)) (q (w 0x139427484950585 0x4c406282f681af 0x32aa062c2a51cde 0x156412140d98d4a) (w 0x5ac1c881731e02 0x10cc035834681bb 0x256412881d907e6 0x1f3c0fa84d70b3e)))) (q (q (q (w 0x12143ba870d1596 0x28ac39e873f0e76 0x13d415280f31a62 0x1d0c3dd80e080d7) (w 0x11e417b85550ede 0x1ac2ff8255052e 0x3cc15284f5110e 0x234c490899500a6)) (q (w 0xe443278cfd1312 0x36ac3b7405382d6 0x4c409a80c508fa 0xfc4029892280d7) (w 0x246c49f842480a7 0xe442cb8053127a 0xda4115405387e2 0x122c229803904fa))) (q (q (w 0x19045158acf0076 0x216c20481250c9e 0x1c7c1b3819f0486 0x1cfc3a087750e5a) (w 0x21fc06e81250e7a 0x68406a886b106a 0x24a44638935124e 0x5ac1c883a51242)) (q (w 0x3241fd403987e2 0x261c0cf88630077 0x248c0b5864f132a 0xd4c49e40398072) (w 0xe60298039018b 0x1a2a029ccfd1245 0xf4c064c5ef1c5a 0x3a7c2d680191a56)))))))) (q (q (q (q (q (q (q (w 0xe440298393007a 0xdac79086e081ab 0x1cf475e877515ba 0x35a06ec1730eda) (w 0x7f417340e18836 0x218c07088ef132e 0x24844ca80df01ca 0x1fec0c140e38722)) (q (w 0x5cc06e873d0fbe 0x2540b740dd854a 0x11e43b785550e86 0x17fc12a829705ee) (w 0x265c0fe888701ba 0x234c4c485c502b2 0xe4449082a5132a 0x35401c805301c6))) (q (q (w 0xf474f864902d6 0x3c0c1db8a64812b 0x3a7c04a8ee711ba 0xe4c02980d5007a) (w 0x26240698996812b 0xe4449082a511a6 0x3b640f5831881a7 0x38473a8f0301fe)) (q (w 0x1b43138ee711ba 0xf474f80d311de 0x248404a8eef00a6 0xe4c06a80390722) (w 0xf9a04ac353127a 0x26544c3819f0076 0xe404a83911242 0x3141a9816b01aa)))) (q (q (q (w 0xdac3b881d68073 0x2a2c02183110fb2 0x5644cb86750b36 0x2654469898900b6) (w 0x218a01dc2a5130a 0x5ac61583fb0322 0x26541c889210072 0x10e01e864f127a)) (q (w 0x30ac49e8eb71391 0x2e0204ac16b0c9e 0x1442d48f030ffe 0x221c31388dd04c6) (w 0x19242e280430076 0x265446989891d3e 0x33f40b58c2b130a 0xa9404a80ef01d6))) (q (q (w 0x193c4908039127a 0xd1a01dc391007a 0x144474877b04a6 0x120c0c888870aa6) (w 0x3bc01d84ed09ca 0x218c04a80df01d6 0xa940ef83fb07e2 0x24844ca89851856)) (q (w 0x193c4c4893d11a6 0xe40b58391007a 0x1c14447403b8726 0xd4404a805b0536) (w 0x261461585ad02f6 0x193c67e8e9f1242 0xe4401d892302d6 0xd4c4c3403b8072))))) (q (q (q (q (w 0x2482028c03b0087 0x252062c39106a6 0x31415289231dfe 0x1afa028c03900a2) (w 0x189433587f10bbe 0x1b8c21886230462 0x2b7450e85370dbe 0x119439e873f15f2)) (q (w 0x3bfc0cc84a91e52 0xa1c09b89530d26 0x3e64323864f007a 0x250449e891b1286) (w 0x1444a288cb12a2 0xe41c880530ca6 0x4146f940518076 0x10c04b8b38818b))) (q (q (w 0xe601c803b00a2 0x183429489d5079d 0x35da021cc910077 0x1dcc71a840b052e) (w 0x19ea028c2930c22 0x1fec3e78b990dba 0x48439e873b0eea 0x7fc02883c3009e)) (q (w 0xa4c4cb85a9130e 0xe4449080f3054a 0x21cc44380430332 0x17b429283f101e6) (w 0xa4c4cb8e9f0666 0x2484152803900a6 0xf4327893d0722 0x38643f28ec28087)))) (q (q (q (w 0x221c24a8d4d07a6 0x261c02880ab0a7e 0xa944cb88d31312 0x21c49e83911242) (w 0x3362027c293015a 0x10c027819f0332 0xf4292864f1d3e 0x17b4149816b0722)) (q (w 0xe4c01c80530666 0x218c28d8c908087 0x25407980e507e2 0x193c49e8921054a) (w 0x17b402189230722 0xbfa021c03900a6 0xf474f803302ca 0x10c0298393009f))) (q (q (w 0x16b406440398072 0x6469583d28087 0xe46cf40518b5a 0x14e2d080b28073) (w 0x2de204ac4a305a5 0x14fc2a284831a52 0x2ce04a8781084e 0x32625183b509c9)) (q (w 0x34e4ca805b12b1 0x23c2059ca5d0165 0x7fa01cc0390726 0xe5401c40d58416) (w 0x37612381ea8073 0xa62071c2150079 0x91c1d140ed848e 0x3de130803c81e3)))))) (q (q (q (q (q (w 0x149207fc2471691 0x91c55e4103848e 0x42e1238bca820b 0xf2086c2471b99) (w 0x91c740410f9c4a 0x28e12380a28223 0xf208cceb10079 0x246401e411f85ae)) (q (w 0x496658803c8247 0xf2083c1070079 0x91c66e412f8492 0x4de707803c826b) (w 0x1c3a0a1cccb0079 0x91c32f4145848e 0x54e1238bf08293 0xf20abc1cb0079))) (q (q (w 0xaac01e4115822a 0x57e0be803c82bb 0xf20b1c3b30079 0x36a401e40af815e) (w 0x13e123804e82cb 0xf2021c2470085 0xfc01e40c18182 0x17602e803c807f)) (q (w 0xf4a01ec0790079 0x16436a40798bee 0x39342da40598be6 0xe40018b0a82d3) (w 0xd94374813e82d7 0xe43e8416d9182 0x26a47ca816a82ef 0x5f632c806e82d7)))) (q (q (q (w 0x3c820c1c315054d 0x39c20c4c4351472 0x12620c5ca531556 0x28e454b87831036) (w 0x1e436b41918ef6 0x300a03cc60d01b2 0x22ca06cc04701be 0x26cc0ccc35d0d62)) (q (w 0x83c424834112c2 0x34ac3138b7f0602 0x304405483d2833b 0x3dd4424419f8b42) (w 0x34ac3138b7f0602 0x17e43598e748343 0x1b5460886d707a6 0x1e720d2c8630c1a))) (q (q (w 0x1b5c1e985f90d66 0xe8427686d51822 0x2afc18681a50c96 0x3ccc023833901e6) (w 0x1f4458581a1033e 0x5ac01c8f5d1522 0x16c469582e9021e 0x644738410f93ce)) (q (w 0x2c2c3be82af1e66 0x3d7415281771522 0x16c4087826302d6 0xd74459410f93ce) (w 0x26cc0cc83ae833f 0x21243c1826712c2 0x2dfc0ce83011472 0x2afa0cccd2b0c4e))))) (q (q (q (q (w 0x43a0cec31501d2 0x3ec050410f9f2a 0x3606780cb001a 0x1ec2050c6fd0759) (w 0x172c0ed849307de 0x1e0c55c87b31a8a 0x3ee07983ad141e 0xc2433781210cd9)) (q (w 0x18a4210820f1eea 0x26320d0c3cb1d86 0x34c403a84f30136 0x2b7454b804101f6) (w 0x48409881ad0e76 0x2843c187850f16 0x1e418683ad141e 0x3402380f30342))) (q (q (w 0x14c47ca8b0b1522 0x279c0678f3306ca 0x1f440b5810f05d2 0x14a006cf5d0072) (w 0x3dd47268ec305aa 0x342c1978071086e 0x2dbc06584a1007a 0x3a4c0428ecc807b)) (q (w 0x3541218c1310c6 0xd94006803d008e 0x2a4417480cf1e66 0x2c2c7ae80390fa2) (w 0x5ac4f3810f1f2a 0x1cec3228072801b 0x322c70d8a5306ba 0x79431386a3008e)))) (q (q (q (w 0xbac0b7403d85d2 0xd0c3c2873d017e 0xabc1b28191078a 0x1df409c803d1e66) (w 0x1f447ae8b0b001a 0x43c7ca80391522 0x364d4816b13ce 0x2da201ec19904c5)) (q (w 0x1f0405484c518a2 0x2b403089b51942 0x16c4152803d0a26 0x2b2432581468083) (w 0x186079887280a7 0x198c02981871616 0x104023819d00e7 0x3d74152803d1e66))) (q (q (w 0x279c0b582e902ee 0xf64d485b1001a 0x186a020c22d0105 0x1c42a5812b04ce) (w 0x144c51f8859136a 0x282038c0410072 0x1ce1b28073062a 0x224439d81970c01)) (q (w 0x3ec31b8783131a 0x198a03ac2e9075a 0x1d4186831500f2 0x68403981ad0546) (w 0x10479983650a62 0x1ce7ca88d701e6 0x1cf47668b6d00a5 0x62c52981390536))))))) (q (q (q (q (q (q (w 0x1c402380730efa 0x1f4446b8f3306ca 0x10417480391f2a 0x5ac4f3800d007a) (w 0x2b92006c9a91eba 0x3e5401c800d0026 0x1065b0816c807b 0x37e2029ca991d8d)) (q (w 0x1b40b28127070e 0x2ca038c8a7117e 0x13b44508b3f0a96 0xd9422b8783027e) (w 0x23045b080411a2e 0xba445f8b4500e2 0x10645882a5114e 0x2304313805306e9))) (q (q (w 0xf4a029c4f508ae 0xf04761830306f2 0x299c1a081d5041e 0x4847a78ab91472) (w 0x19c1ff878301be 0x10443c8363103e 0x22fc5a28053008e 0x22c415288a705d2)) (q (w 0x16140b285fa8083 0x10e40c4405380da 0x4fc3c184b70a0e 0x345c1b284571696) (w 0x215402988c116c2 0x22fc32986050326 0x6ec74a4053854a 0x31c3aa875b00f6)))) (q (q (q (w 0x2ae451c8a670042 0xffc3c1812d0252 0x21e41b1881f00ce 0x22fc2e2860500a6) (w 0x229c02082a5113a 0xba445f8b45114a 0xf401c800d0026 0xf667e80219f2a)) (q (w 0x10601c8b150041 0x944348819f0681 0x28e459f8a670cf6 0xa941ba87831572) (w 0x10405185a9132a 0x8401e864f127a 0xd041288a66807b 0x1e0c1b28ab91472))) (q (q (w 0xba401c804b132e 0x265401082a50c9e 0x193c020893d007a 0x3e5458d40218042) (w 0x8400680390026 0x18c0668148807b 0x33f2020c5ad000e 0x8401e85ad0146)) (q (w 0x56c58d403d801a 0xe400680130042 0x72415e83588097 0x161c2f784a70206) (w 0x3e542d6801900a2 0x14601c80131636 0x4c58d8b151f29 0x127c15e40538072))))) (q (q (q (q (w 0x1a440818bff0392 0xc5c77486c70bbe 0x2c6c020804709ea 0x2cbc17480390026) (w 0x19e010800d0b5a 0x1dc41d8824d05e1 0xa6c03388150f1a 0x2c6c7ca85ad165e)) (q (w 0xe400680210026 0x16c5844067862e 0x16b403388310d22 0x193c0288041008e) (w 0x2c6c174803d1f2a 0xe400680210026 0x193c0298987062e 0xe40098b1b1f2a))) (q (q (w 0x1d3400680210096 0xe40098b1b1f2a 0x169a025c00d0042 0xfa40f18a270a8e) (w 0x10843cb83d302ce 0x1140a5810b038a 0x640288587094e 0x3e54020804b012e)) (q (w 0xe40098b1b007a 0x84174800d0b5a 0xbc417d86c68027 0x1f643e98771143a) (w 0xf656282f48043 0x34d2020c03915d1 0x2b7c54186af0b9a 0x1044b340458a36)))) (q (q (q (w 0x18345f940418072 0x209c10685828097 0x174c00f806a80a3 0x218c1528cdb0306) (w 0x304c7c5823311a6 0x12c028801f89da 0x1042e280f302a2 0x1e840788137024a)) (q (w 0x4c00680b9008e 0x14e57282e90072 0x4e415281831d69 0x5445ae8f8b0d52) (w 0x42033c00d0026 0x3e2a035c8cd1382 0x2fcc2768b5d064a 0x7e442e40718026))) (q (q (w 0x1ce02380391e4a 0x26bc46d805f05d9 0xd8409c87fb0f06 0x284444876b1572) (w 0x1c403982a51cde 0x3cc0a7806b058a 0x18141748067008e 0x49436d86c10b8a)) (q (w 0x2b9409b800d0026 0xe4078804100a6 0x304c431405385d2 0x5446b8804b09da) (w 0x17e006801301e6 0x17c6fc804b10a9 0x49405c87a1008e 0x4c00680f1026e)))))) (q (q (q (q (q (w 0x86a035c2e90072 0x2334008804d0912 0x329c19280728023 0x446b8807109da) (w 0xe4033804701e6 0x34009812505d2 0x1ac572830d026e 0x3c4029830d062a)) (q (w 0x4602082e90072 0xe42d080b5016d 0x3f2026c00d0026 0x2dc40db8e4d07d6) (w 0x2bc5cb82db0282 0x13431685770842 0xe4009800d01e2 0x3e2a029c5a905d2))) (q (q (w 0x17cc40086d10506 0x18bc0718301023e 0x4c025860d02a2 0x171400f4067801a) (w 0xba402380f3001a 0x17cc3178300803f 0x7c028858302a2 0x3cc78285a900ce)) (q (w 0x1040088053008e 0xe4009800d01e2 0x53466d401f85d2 0x178c19b8f8b0466) (w 0x7c2fa80fd07b2 0x14c02380f31e0a 0x4c00680f10022 0x218a00fc2e90072)))) (q (q (q (w 0x1b5c276860d0742 0x3cc31783010be6 0x17d42f180fc80a3 0xc3418a805100be) (w 0x4c00680f1003e 0xba402380410072 0x2b9400880531e0a 0x209c2a08bd0803f)) (q (w 0x14635885a1030a 0x12a40468ecd02f1 0x2e5c378866706ba 0x1aa402883cb0c5a) (w 0x3400986050d62 0x230c2618bd080a3 0x16840c283d30d5e 0xa943488b4280bf))) (q (q (w 0x110c7c588c3048a 0x38c30e805f087e 0x16a400680130c5e 0x168459483d280cf) (w 0x3ad428d8d6080d7 0x3e2c09c82a50306 0x1c6009800d16ba 0xc3418a80451d69)) (q (w 0x1440388e4d00ce 0x2222022c00d0026 0x162466440519856 0x1cc244804b0aae) (w 0x19e35880471282 0x3cc0a7864100a1 0x222c3338cc880a3 0x1b4c27685f3064a))))) (q (q (q (q (w 0x101c028830d1ae2 0x3cc3588067054a 0x4400f8045008e 0x4c00680f10082) (w 0x31aa033c2e90072 0x250401384890a66 0x9c1528050804f 0x11c079811f0f92)) (q (w 0x38c317861d082e 0x10400f8011008a 0x146174803901e2 0x31a46b284b90cf1) (w 0x1f144018acb0ffa 0x2504013874b0912 0x88c36d88cb128a 0x183402c86d6804f))) (q (q (w 0x10fc635888680b3 0x329c24481d080e3 0xa94203807100b2 0xc3c0008641004e) (w 0x105c028830d0626 0x1b0431780e30c3a 0x11402380f30b52 0x3c40208011003e)) (q (w 0xba401c8013001a 0xd7c3fd82ec8003 0x1dac4d788db06c2 0xa9473780170142) (w 0x1b042e286051f16 0x11402380f30db6 0x3f41ec81ef05d2 0x290a013c00d0026)))) (q (q (q (w 0x13b47c58a6b054a 0xc3436986d70d22 0x17d407e83d9004e 0x11c03380011c9a) (w 0x4c00680f1008a 0x16a402082e90072 0x37cc572801f0022 0x28a435885d88003)) (q (w 0x1b4313816514f6 0xe407880010bda 0x6006801305d2 0xe405c85a90099) (w 0x2008c00d0026 0x80c2f1401f82b6 0x9e2fa85d70baa 0x1162d0818500d5))) (q (q (w 0x3a642cf8ab51629 0x3b54276846d06ba 0x54133845f01fe 0x17b40368e1714f6) (w 0xe40008f95003e 0x5a2000c00d0026 0x15b40138827138a 0x15bc3d080b91a32)) (q (w 0x10a431040158072 0x17cc1f0401f801e 0x1ac441386d1009b 0x7e2b68027003e) (w 0x37145cb812511f5 0x7c31685810f72 0x1340814015802a 0x540e381371a32))))))))) (q (q (q (q (q (q (q (q (w 0x2e5c316856c802b 0x2ff41e9401f904e 0x2fa42d382030d5e 0x9e2fa856d13be) (w 0x30a4029813d0715 0x39340138b771756 0x7c17480150072 0x4c00680010ade)) (q (w 0x19ec1528f8a804f 0x7541c1876b0ff6 0x11c5fe8187061a 0x17cc2d385830dae) (w 0x10841e9856d0022 0x230c5b886910d5e 0x15bc01381c700da 0x400a85a90072))) (q (q (w 0x46174800d0026 0xf842b6804b0185 0x7e726801f0b02 0x3e2c75a80e9002d) (w 0x80c2ed83d916ba 0x277c55b8d61008e 0x400a856d008a 0x4c2fa801105d2)) (q (w 0x2fdc1a44027801a 0x83c5ae8f8b15ca 0x338c0c08d610c3a 0x17d427380110a26) (w 0x30a41c5835d0c5a 0x7c01381c90b02 0x340098001002a 0x3e2a022c03905d2)))) (q (q (q (w 0x35841218b5d002e 0xba40238013001a 0x3c407e83d90a12 0x1eec2fa84e70072) (w 0x1a4402385610ffe 0x9c2c0862d0dde 0x400a85a90022 0x60400982e9001a)) (q (w 0x16040e48c290716 0x4c00a801f004e 0x401c82e9001a 0x23844564017808a) (w 0x2d747c58187003f 0x1a441ae84bb0b06 0x31ac46186f50b4e 0x18bc03681c70072))) (q (q (w 0x5c02f80470ada 0x4c00080150022 0x14d2013c2e9001a 0x1ffc7ca848911c2) (w 0x158467e8b5d1f16 0xf842f986d10d22 0x11c013854b0b0a 0x542d4856d00be)) (q (w 0xba400680130002 0x5600b806d0022 0x2d747c58f95003d 0x1a44671804719fa) (w 0x31ac4618b7106ba 0x1b400a85811852 0xba40008011002e 0x29d444140018026))))) (q (q (q (q (w 0x137418688730aaa 0x1b547a880df017a 0x4642d0810701ae 0x13dc75a401187a6) (w 0x56186833119b6 0x130461a8b011879 0x5436a84ed0c1a 0xa94008804701e6)) (q (w 0x37cc79d8f8b15ca 0x59c1ec83d30d66 0x49407b88fb0bba 0x18ec1078dc51f2a) (w 0x4c17480391c7e 0x6c2008c00d0002 0x168404880c916f2 0x175415d8037010e))) (q (q (w 0x4c00885ed1bd6 0x6ca008c00d0002 0x2eb45bc8105020e 0x1ee44ed80a70d6e) (w 0x340088d2b0842 0x29740db40118002 0x168405d4015812a 0x39342f9827e802f)) (q (w 0x18346b086d70daa 0xce40508eb5061a 0x2bac57282a506ca 0xe47ca8f3b1f16) (w 0x40088017008e 0x33f4174800d0026 0x102c373847e803f 0x3932013c7731c6a)))) (q (q (q (w 0x358476a8c8505be 0x3cc1d0885d09da 0x250c49e88a51d1e 0x14fa01bc013001a) (w 0x36d2022c57f0b1a 0x27542e0812f0056 0x9c308804517b2 0x11fa013c0170bda)) (q (w 0x1dcc71a840b014a 0x340098001003e 0x58400484aa8057 0x36d4591859501ba) (w 0x2f644ea85c1098e 0x9c0158611008a 0xe400f85ed002e 0x34000801305d2))) (q (q (w 0x146c00a40098022 0x2bac57283391d6a 0xe47ca8f3b1f16 0x56000800d0026) (w 0x3cc0308e330569 0x3e2c57282a5003f 0xf3c2bc8f951e76 0xba40578015008e)) (q (w 0x5600480110002 0x2bac15283651679 0x15140908f3b1f16 0x5448584490906) (w 0x442d480010072 0x4667e80090842 0x325c3b384db1ab9 0x281c0228f75026a)))))) (q (q (q (q (q (w 0x17b47618e191742 0xf2c1e884210022 0x3400980390012 0x4e40be40098002) (w 0x2b941658113011a 0x2d746f98f3b15d6 0x47c586050072 0x33f400480119f2a)) (q (w 0x303c266801a802b 0xf4c0ab8c8502c6 0x6e05680870b42 0x99c276851b0091) (w 0x6c1e88e1917aa 0x10ac166835d0bda 0xaea00dc0390aa2 0x48400d8047006e))) (q (q (w 0x3417488a504de 0xe449c80150026 0x254c4a18551127a 0x3e5400489410002) (w 0x255c33282be8037 0x229c4ae896d12b6 0x63c0b140278072 0x183408a80048057)) (q (w 0x2cd443b802b09da 0x26f478c826f0306 0x5446089cd132e 0x9c00d82a5001a) (w 0x1600980010012 0x146c02389990741 0x222c433802b09da 0x236c4c280ab0672)))) (q (q (q (w 0xba44d788af135a 0x15444194037854a 0x1e0c5618a82808b 0x62c51c8869008e) (w 0x1144588e710672 0xba40138005006e 0x542f680090002 0x6c1528013001a)) (q (w 0xcc451440059f2a 0x6e3068ed51ac2 0x1d22013c57f09c9 0x2f5201bc0050002) (w 0x17b400d851b07a2 0x261c02d88328093 0xdc58a8ec50c9e 0x4009800d0072))) (q (q (w 0x1600280150012 0x4642138631002d 0x146c04a8a5d0386 0x3e5457283391d6a) (w 0x3cec67e8aeb01c6 0x4c00080051f16 0x195a004c039001a 0x1ef43ec88250df6)) (q (w 0x2624469857d003a 0x28418780f30c82 0x2a7200ac2a506ca 0x6fc1ed8c2d088e) (w 0x23ac4eb899103c2 0x2841878313002a 0xd94152860501e6 0x547ca8ae4802b))))) (q (q (q (q (w 0xba400480470446 0x3e2c5758df31e76 0x3400080050b8a 0x42004ccfd0072) (w 0x3b6a004c00919fa 0x389c5ea86bd023a 0x17b411f8729051e 0x4c17480390012)) (q (w 0x71c0e68001001a 0x2afc79d4005800a 0x3d4418a881d01be 0x353428980c90276) (w 0x169a004c1930ae2 0x245bb856d1dca 0x2ea004c571032e 0x3d2408c80af18ca))) (q (q (w 0x144c1f3809514ba 0x7c02340118b2e 0x3cec57283390022 0xba47c582a50012) (w 0x140008013001a 0x9ec08040098082 0x4e43208eb500de 0x2b941b2808d0672)) (q (w 0x18147c58b5d1e76 0x2402080050002 0x56c174803901e2 0x352406c876c8013) (w 0x22d2008c2e900fe 0xb3410385a90582 0x61c0c085831f1e 0x20e41528011114e)))) (q (q (q (w 0xe449c896d12ae 0x15fc4a4869105d2 0x11ec76a830d17aa 0x147400089a70b4e) (w 0x24009800d0bda 0x23c0e04011800a 0x14fc365803100ae 0x3f40d186130c22)) (q (w 0x54400d81250406 0xe340ab87291c6a 0x13342d3847b0072 0x252476a82df17aa) (w 0x139c00089a70afe 0x242f680050a3a 0xba4078800d0026 0x2d2c74140158072))) (q (q (w 0xb341038e350c46 0x540c381810b06 0x1a4476a830d0022 0x242f689490a3a) (w 0x400682e90072 0x2d2a000c013000a 0x17cc31186d7061a 0x38c3cb83d315ee)) (q (w 0x35fc0a886910842 0xc2c2d6825f005e 0x640af8f3b06ca 0x4c1778f8b15d6) (w 0xe4174800d0002 0x3cec34a8a16800b 0x2bac00280c516ba 0xba400982ef0072))))))) (q (q (q (q (q (q (w 0x18147358f8b02f6 0x3e5467e800d0002 0x100c01a400599fa 0xdf43528a0907a6) (w 0x17b412f802f144e 0x4c00085ad000a 0x252000c2e9001a 0x41e340058a36)) (q (w 0xe40018b0c8013 0x3a7a006cf950002 0x1322006c00d0002 0x2adc10180590b42) (w 0x51408881530c66 0x792008c5ed0bae 0xc3476d40138162 0x28a40ea86b11bbe))) (q (q (w 0x1b42d581250bae 0x44f240158bda 0x3a401e852a802f 0x219a00cc94310ba) (w 0x54670876f1022 0x18cc2d080470032 0xcc44c189d50a46 0x3b6c2768405061a)) (q (w 0x28a43588bbb190a 0x17540a181d507b2 0xba42d585d70022 0x342f6806d0002) (w 0x47cc40158012 0x401c87188033 0x13044ea80f8803b 0xa6c0ea8a8501a2)))) (q (q (q (w 0xc3457f8cb31a8a 0x4c02385ed1cfe 0x150c2b4401f85d2 0x12cc1f9854b0866) (w 0x166c2cf81210906 0x294c62b861f09ae 0x1dbc3a187bb152e 0x740798637003e)) (q (w 0x1b436d8f9500d2 0xc3457f84ed0d82 0xba400980471e82 0x5473f80010032) (w 0x3400480170bda 0xa2a009c0011d3e 0x17b42c5856d0036 0xba401c8013002e))) (q (q (w 0x4e006800900da 0x26200acc7f0319 0x144c0ba8f8f0236 0x17b47488109101a) (w 0x28a402a8c548033 0x8fc01a87611866 0x146c015401d8bda 0x7c2bf8b5a803f)) (q (w 0xaec5cf851b000a 0x5c00685ab0672 0x2c340098ecf0012 0x47cc80390e32) (w 0x1a0470c8c04800b 0xdc200fcc8502ae 0x117c00f84ed07ae 0x30400e80f30052))))) (q (q (q (q (w 0x1403b8baf008e 0x1144198d590a96 0x2c3438c8f411f32 0x417480391d9e) (w 0x3400b80130012 0x160008e9f1f2a 0xaec28981570031 0xfd41f640198b56)) (q (w 0x1b8408b84d7096a 0x1ecc56e872d09aa 0x31d43c187850f0e 0x2e7c18a80e906ca) (w 0x149c1628623008e 0x1dcc21684ed0a26 0xf4c133815702ba 0x14846768e030a76))) (q (q (w 0x3b3c38c8f990032 0x17b40028ba71d3e 0x4c00b800d0d82 0xe417480010012) (w 0x479788a28003 0x113a002c0390006 0x2667e80011e5e 0x2c52006c0011b4d)) (q (w 0x193c00240138072 0xe01c80031156 0x164d48f2f0019 0x360008f2f1235) (w 0x401c88ff1239 0xe4797803e802f 0x17200cc0090002 0x3400b80191e5e)))) (q (q (q (w 0x4c006c0090002 0x2bca009c003000a 0x22427680179856 0x29ec490821908be) (w 0x17b40008e9f0c9e 0x34004802d0bfe 0x13b478280168033 0x29ec10c89b908be)) (q (w 0x17fc2f68e9f0c9e 0x140068009005a 0xc00280190006 0x13b419687f4802f) (w 0x6600089210012 0x117c13382fd0b3d 0x12f430887731c6a 0x152c04f82bb0032))) (q (q (w 0x261c4cb88331e1e 0x3a7c303864f1242 0x347628013002e 0x1400180010072) (w 0x3cbc01140178012 0x66004800102ae 0x14bc2d68f2f1b19 0x400c8c0f121e)) (q (w 0x5c02780090bda 0x5e00280030012 0x3b5439d830d16a9 0x21fc01183631e02) (w 0x247448d87950522 0x3400480010072 0x2a8c31a8a288033 0x328c2c5856d0aea)))))) (q (q (q (q (q (w 0x3a743f9401d8bda 0x11ec1868c0301be 0x144c62c8ed50afe 0x6400e800d010e) (w 0x240018005002e 0xc34629401f8026 0x15fc1b280e70a86 0x24f4431807d1daa)) (q (w 0x16ac32786070a3a 0x7c1f882bb0e92 0x643a8801d0026 0xc2f68039001a) (w 0x4e00b8009000a 0x68c51483270f29 0x401c81230ec2 0xd429385210bda))) (q (q (w 0xc0048ced0a76 0xc00b8013009e 0x32004c009000a 0x22ac00180050c9e) (w 0x24840bf80038012 0x6001839f0002 0xdec0004003867a 0x2610b8000800b)) (q (w 0x2006c21f0001 0xe5c000401386fe 0x665d18000802f 0x200ec39b0001) (w 0xe3c000401f86ae 0xa61a580008047 0x2015c6730001 0x331c000402f97c6)))) (q (q (q (w 0xe00181548003 0x351400180650db1 0x62001c0f30ee2 0xff400a40319352) (w 0x202c35086c50d8e 0x13c200ac3170f06 0x93417a403581d6 0xde07283150ae6)) (q (w 0x5201cc1fb0761 0x3a7c00c40158d26 0xfe71d8018807b 0x193c39d87830049) (w 0x292c06b404182e6 0x4c093404591de 0x1e0c39d8ce5110e 0x8c4ca8025130a))) (q (q (w 0x3cc02380450c9e 0x64011804101be 0xc40118019162a 0x288a009c03d007e) (w 0x189c459898b0d22 0x147398e74804b 0x265436c85e1004a 0x4c0458bd30bfe)) (q (w 0xfc01880230032 0x1601e862700da 0x39941e980290c2d 0x3b407f86af14fa) (w 0x1dcc2f6802d0bb2 0x189c00280111c6a 0xf4011801900da 0x1600c8cfd0062))))) (q (q (q (q (w 0x62008ccfd0031 0x1600280139b1e 0x912012c51b004d 0x243158729047a) (w 0x218c5418049061a 0x1cec3868783006e 0x2632785ed0e7e 0x37c072802510c5)) (q (w 0x64327800902e6 0xc3460388868013 0x16342bf8ed50056 0x962f6803b132e) (w 0x12246b280db0cf1 0xdc4318025130a 0x1c3456587830c9e 0x1cf439f873b0ff6))) (q (q (w 0xaec0798d310b52 0x8c58a8009008e 0x8c58a40098032 0x9ac00a40258032) (w 0xe940b980810e76 0x1b12013c8d31312 0x28743c180150072 0x3b8a00ac73f0e76)) (q (w 0x108448285450126 0xa64cb80e10796 0x36dc2418b410761 0x4fc276836f09ca) (w 0x74c4c385510cea 0x4cc44387dd0326 0x64014898519ca 0x234c4c486050b8a)))) (q (q (q (w 0x4844ca8159132e 0x218c00a8d2702e2 0x9c06f80e501de 0x265c7758159132a) (w 0x94327898911a6 0xc42e280190012 0x38ec0088653000a 0x1cd400d40098032)) (q (w 0x954127809d10c6 0x255c67e85ed1742 0x22c2ff80310046 0x3afa00ac0090032) (w 0x13b43ee84e503a6 0xbd4363834f01be 0x2ae459f8a1d006a 0x1b641d887830f0e))) (q (q (w 0x18142e2802312ae 0x6e045899511a6 0x964ab86d919bd 0x111427d831b0329) (w 0x6c02380250336 0x5644ca8255049e 0x14018808b002a 0x38ec00c80090bfe)) (q (w 0x4c00c8e9f0032 0x5ca002c01d002e 0x1ef43a280030522 0x4340ea83d909ae) (w 0x642d68b1b083e 0xd42001c047000a 0x444d4800501ea 0x17c463d40098032)))))))) (q (q (q (w 0x323415483cd0016 0x2cba005c5ad005e 0xf4a009cbe5003e 0x4c00c8d2b0086) (w 0x4e00880050b5a 0x2a00ac031002e 0x2c6c0018a2b0906 0xca001c047000a)) (q (w 0x5400889a9000a 0x16c36f400b8032 0x2b743278987132e 0x38240ea82f70ed6) (w 0x3c14d86230be2 0xaa43478af70d22 0x3bd426f800d17fe 0x1c00080df021a))) (q (w 0x16b4017801900c6 0x9540104001800a 0x265427a80d30006 0x3cc32789870db2) (w 0x5400c8001008e 0x16b400580090022 0xc400c8d8f000a 0xc017007e)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,129207650222238),(2,115),(9,129208120205494),(11,183),(14,159),(17,193),(24,230),(30,234),(75,1058472921126355058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568861 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0xc2001c0130061 0x40028003012e 0x8c00e803d002e 0x0) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h55 h59 h80 h95 h97 h103 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3841,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z997 82),Z4167,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1824,Z2697⟩,⟨⟨Z310,Z3945,Z310,Z310⟩,Z1212,(R Z2060 u103 103),Z2946⟩,⟨⟨Z548,Z4020,Z548,Z548⟩,(R u95 Z1373 95),Z2240,Z3321⟩,⟨⟨(R u80 Z807 80),Z4101,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1539,Z2369,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,Z1886,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u80 Z393 80),Z3963,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1242,Z2102,Z2991⟩,⟨⟨Z618,(R Z4038 u103 103),Z618,Z618⟩,Z1412,Z2265,Z3399⟩,⟨⟨(R u80 Z823 80),Z4118,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u127 (R u95 Z1599 95) 127),(R u80 Z2474 80),Z3670⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3909,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1120 82),(R u98 Z1937 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z440 65),Z3980,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,(R u98 Z2145 98),Z3071⟩,⟨⟨Z651,Z4055,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3464⟩,⟨⟨(R u82 Z901 82),Z4134,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3926,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1166 95),Z2013,Z2897⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u80 Z701 80),Z4072,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1502,Z2344,Z3547⟩,⟨⟨Z952,Z4151,Z952,Z952⟩,Z1763,Z2652,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u98 Z1829 98),(R u55 Z2704 55)⟩,⟨⟨Z318,Z3950,Z318,Z318⟩,Z1218,Z2076,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z558,Z4025,Z558,Z558⟩,(R u95 Z1384 95),Z2247,Z3327⟩,⟨⟨(R u80 Z811 80),(R Z4106 u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,Z1546,Z2375,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R (R Z1900 u97 97) u103 103),Z2782⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,Z1254,(R Z2112 u97 97),Z2997⟩,⟨⟨Z624,Z4042,Z624,Z624⟩,Z1427,Z2269,Z3424⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4122,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R Z1627 u16 16) u31 31),Z2488,Z3691⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3913,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1132,(R u98 Z1948 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z447 65),Z3984,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),(R u98 Z2157 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3489⟩,⟨⟨(R u82 Z907 82),Z4138,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 (R Z1729 u2 2) 34),(R u55 Z2607 55),Z3741⟩⟩,⟨⟨⟨Z261,Z3931,Z261,Z261⟩,Z1184,Z2020,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3221⟩,⟨⟨Z722,Z4076,Z722,Z722⟩,Z1508,Z2354,Z3572⟩,⟨⟨Z963,Z4155,Z963,Z963⟩,Z1782,Z2668,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u98 Z1839 98),Z2732⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,Z1225,Z2088,Z2965⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,Z1398,Z2254,Z3339⟩,⟨⟨(R u80 Z815 80),(R Z4110 u103 103),(R u80 Z815 80),(R u80 Z815 80)⟩,(R u127 (R u95 Z1586 95) 127),Z2379,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),(R u34 Z1911 34),Z2789⟩,⟨⟨(R u1 Z417 1),Z3972,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R u34 Z2119 34),Z3004⟩,⟨⟨Z630,Z4046,Z630,Z630⟩,Z1436,Z2276,Z3439⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4126,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2538 u97 97),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3917,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1142 55),(R u55 Z1961 55),(R u55 Z2829 55)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u18 Z1305 18),Z2170,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z664,Z4063,Z664,Z664⟩,Z1479,Z2332,Z3496⟩,⟨⟨(R u82 Z914 82),Z4142,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z1739 98),Z2630,Z3759⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3936,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2034,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z530,Z4012,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),Z2226,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4081,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1514,Z2359,Z3579⟩,⟨⟨(R u18 Z971 18),Z4159,(R u18 Z971 18),(R u18 Z971 18)⟩,Z1799,Z2680,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1059,Z1854,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z374 u16 16),Z3959,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1229,Z2094,Z2971⟩,⟨⟨(R u80 Z596 80),Z4033,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1403,Z2258,Z3384⟩,⟨⟨(R u80 Z819 80),Z4114,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u127 (R u95 Z1594 95) 127),(R (R Z2456 u47 47) u64 64),Z3639⟩⟩,⟨⟨⟨Z146,Z3903,Z146,Z146⟩,(R u82 Z1109 82),(R u34 Z1922 34),Z2804⟩,⟨⟨(R u1 Z424 1),Z3976,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,(R u34 Z2131 34),Z3013⟩,⟨⟨Z634,Z4050,Z634,Z634⟩,Z1441,(R (R Z2302 u47 47) u61 61),Z3456⟩,⟨⟨(R u18 Z886 18),Z4130,(R u18 Z886 18),(R u18 Z886 18)⟩,(R u80 Z1644 80),(R u34 (R u18 Z2560 18) 34),Z3721⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3922,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,(R u55 Z1974 55),(R u55 Z2863 55)⟩,⟨⟨(R Z484 u2 2),Z3996,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1322 82),(R (R Z2196 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨(R Z694 u16 16),Z4068,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1490,Z2339,Z3521⟩,⟨⟨Z934,Z4146,Z934,Z934⟩,Z1746,(R Z2644 u123 123),Z3764⟩⟩,⟨⟨⟨Z305,Z3940,Z305,Z305⟩,Z1200,Z2056,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,(R u95 Z1368 95),Z2231,(R Z3229 u128 128)⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z4091,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,Z1530,Z2364,Z3594⟩,⟨⟨(R u18 Z982 18),Z4163,(R u18 Z982 18),(R u18 Z982 18)⟩,(R u34 Z1811 34),Z2691,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3847,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z998 82),(R u98 Z1826 98),Z2699⟩,⟨⟨Z314,Z3946,Z314,Z314⟩,Z1214,Z2064,Z2947⟩,⟨⟨Z551,(R Z4022 u103 103),Z551,Z551⟩,(R u95 Z1378 95),Z2241,Z3323⟩,⟨⟨(R u80 Z808 80),(R Z4103 u103 103),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1541,Z2370,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z1887,Z2753⟩,⟨⟨(R u80 Z394 80),Z3964,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1247,Z2103,Z2992⟩,⟨⟨Z620,Z4039,Z620,Z620⟩,Z1413,Z2266,Z3412⟩,⟨⟨(R u80 Z824 80),Z4119,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u95 Z1600 95),(R u80 Z2476 80),Z3680⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3910,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),(R u98 Z1938 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u65 Z441 65),Z3981,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1287,(R u98 Z2148 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z652,Z4056,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3465⟩,⟨⟨(R u82 Z902 82),Z4135,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3928 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1169 95),Z2016,Z2898⟩,⟨⟨Z517,Z4005,Z517,Z517⟩,(R u82 Z1332 82),(R Z2218 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z703,Z4073,Z703,Z703⟩,Z1503,Z2345,Z3553⟩,⟨⟨Z953,Z4152,Z953,Z953⟩,Z1769,Z2653,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R u98 Z1836 98),Z2710⟩,⟨⟨Z320,Z3951,Z320,Z320⟩,Z1222,Z2080,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z559,Z4026,Z559,Z559⟩,(R Z1391 u123 123),Z2250,Z3328⟩,⟨⟨(R u80 Z812 80),(R Z4107 u103 103),(R u80 Z812 80),(R u80 Z812 80)⟩,Z1547,Z2376,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R (R Z1901 u97 97) u103 103),Z2783⟩,⟨⟨(R u1 Z408 1),(R Z3969 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,(R Z2114 u97 97),Z2998⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,Z1429,Z2271,Z3432⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4123,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R (R Z1628 u31 31) u64 64),Z2511,Z3697⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3914,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 Z1133 55),(R u98 Z1949 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z449 65),Z3985,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R Z3097 u64 64)⟩,⟨⟨Z659,Z4060,Z659,Z659⟩,(R u95 Z1475 95),Z2329,Z3491⟩,⟨⟨(R u82 Z909 82),Z4139,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 Z1735 98),(R u55 Z2613 55),Z3745⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3933,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1187,Z2021,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z524,Z4009,Z524,Z524⟩,Z1344,(R (R Z2222 u111 111) u123 123),Z3222⟩,⟨⟨Z724,Z4077,Z724,Z724⟩,Z1509,Z2356,Z3574⟩,⟨⟨Z964,Z4156,Z964,Z964⟩,Z1792,Z2670,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3863,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1046,(R u98 Z1841 98),Z2733⟩,⟨⟨Z354,Z3956,Z354,Z354⟩,Z1226,Z2089,Z2966⟩,⟨⟨(R Z588 u16 16),Z4030,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1399,Z2255,Z3341⟩,⟨⟨(R u80 Z816 80),(R Z4111 u103 103),(R u80 Z816 80),(R u80 Z816 80)⟩,(R u127 (R u95 Z1588 95) 127),Z2380,Z3633⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1095 18),(R u34 Z1916 34),Z2793⟩,⟨⟨(R u1 Z420 1),Z3973,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,(R u34 Z2122 34),Z3007⟩,⟨⟨Z631,Z4047,Z631,Z631⟩,Z1438,(R (R Z2297 u47 47) u61 61),Z3445⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4127,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u95 (R u80 Z1635 80) 95),(R Z2539 u97 97),Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3918,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1145 55),(R u55 Z1964 55),Z2859⟩,⟨⟨Z471,(R Z3993 u103 103),Z471,Z471⟩,(R u18 Z1306 18),(R (R Z2191 u47 47) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z665,Z4064,Z665,Z665⟩,Z1481,Z2333,Z3498⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4143,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 Z1740 98),Z2636,Z3760⟩⟩,⟨⟨⟨Z300,Z3937,Z300,Z300⟩,Z1196,Z2051,(R Z2911 u128 128)⟩,⟨⟨Z531,Z4013,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),Z2228,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4083,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1515,Z2361,Z3589⟩,⟨⟨(R u18 Z972 18),Z4160,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u34 Z1800 34),Z2681,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z1866,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z377 u16 16),Z3960,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1235,Z2096,Z2977⟩,⟨⟨(R u80 Z597 80),Z4034,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1404,Z2259,Z3385⟩,⟨⟨(R u80 Z820 80),Z4115,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3641⟩⟩,⟨⟨⟨Z158,Z3904,Z158,Z158⟩,(R u82 Z1113 82),(R u34 Z1923 34),Z2805⟩,⟨⟨(R u1 Z426 1),Z3977,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,(R u34 Z2132 34),Z3015⟩,⟨⟨Z643,Z4051,Z643,Z643⟩,Z1442,Z2307,Z3460⟩,⟨⟨(R u18 Z890 18),Z4131,(R u18 Z890 18),(R u18 Z890 18)⟩,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3923,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u95 Z1157 95),(R u55 Z1977 55),(R u55 Z2865 55)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R u82 Z1323 82),Z2198,Z3177⟩,⟨⟨(R Z695 u16 16),Z4069,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1498 u125 125),Z2341,Z3524⟩,⟨⟨Z937,Z4148,Z937,Z937⟩,Z1751,(R (R Z2645 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨Z307,Z3942,Z307,Z307⟩,Z1202,Z2057,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,Z1369,Z2233,Z3317⟩,⟨⟨(R u80 Z804 80),Z4093,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1533,Z2365,Z3595⟩,⟨⟨(R u18 Z983 18),Z4164,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u34 Z1812 34),Z2692,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3848,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u98 Z1827 98),Z2700⟩,⟨⟨Z315,Z3947,Z315,Z315⟩,Z1215,Z2067,Z2948⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,(R u95 Z1379 95),Z2242,Z3324⟩,⟨⟨(R u80 Z809 80),(R Z4104 u103 103),(R u80 Z809 80),(R u80 Z809 80)⟩,Z1542,Z2371,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),Z1888,Z2776⟩,⟨⟨(R u80 Z399 80),Z3965,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1248,Z2106,Z2994⟩,⟨⟨Z621,Z4040,Z621,Z621⟩,Z1414,Z2267,Z3415⟩,⟨⟨(R u80 Z826 80),Z4120,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1606,(R u80 Z2479 80),Z3684⟩⟩,⟨⟨⟨Z194,Z3911,Z194,Z194⟩,Z1126,(R u98 Z1942 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z443 65),Z3982,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R u98 Z2151 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z653,Z4057,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3467⟩,⟨⟨(R u82 Z903 82),Z4136,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u34 Z1720 34),Z2594,Z3737⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,(R Z1178 u119 119),Z2017,Z2901⟩,⟨⟨Z518,Z4006,Z518,Z518⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z709 80),Z4074,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1504,Z2349,Z3559⟩,⟨⟨Z961,Z4153,Z961,Z961⟩,Z1780,Z2655,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R u98 Z1837 98),(R u55 Z2713 55)⟩,⟨⟨Z323,Z3952,Z323,Z323⟩,Z1223,Z2083,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z564,Z4027,Z564,Z564⟩,Z1394,Z2252,Z3333⟩,⟨⟨(R u80 Z813 80),(R Z4108 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1548,Z2377,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1088 18),Z1905,Z2787⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1259,(R Z2115 u97 97),Z3001⟩,⟨⟨Z626,Z4044,Z626,Z626⟩,Z1430,Z2273,Z3434⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4124,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2525,Z3703⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3915,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1136 55),(R u98 Z1950 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z450 65),Z3986,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3111⟩,⟨⟨Z660,Z4061,Z660,Z660⟩,(R u95 Z1476 95),Z2330,Z3493⟩,⟨⟨(R u82 Z910 82),Z4140,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 Z1736 98),Z2623,Z3756⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3934,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1190,Z2029,(R Z2908 u119 119)⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,Z1355,Z2223,Z3223⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,Z1510,Z2357,Z3575⟩,⟨⟨Z967,Z4157,Z967,Z967⟩,(R (R Z1794 u97 97) u103 103),Z2678,Z3813⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z1053,Z1850,Z2736⟩,⟨⟨Z363,Z3957,Z363,Z363⟩,Z1227,Z2091,Z2968⟩,⟨⟨Z589,Z4031,Z589,Z589⟩,Z1400,Z2256,Z3352⟩,⟨⟨(R u80 Z817 80),(R Z4112 u103 103),(R u80 Z817 80),(R u80 Z817 80)⟩,(R u127 (R u95 Z1589 95) 127),Z2381,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R u34 Z1917 34),Z2794⟩,⟨⟨(R u1 Z421 1),Z3974,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1271,(R u34 Z2125 34),Z3010⟩,⟨⟨Z632,Z4048,Z632,Z632⟩,Z1439,(R (R Z2299 u47 47) u61 61),Z3451⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4128,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u95 (R u80 Z1638 80) 95),(R u34 (R u18 Z2551 18) 34),Z3718⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3919,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u55 Z1148 55),(R u55 Z1968 55),(R u55 Z2860 55)⟩,⟨⟨Z472,(R Z3994 u103 103),Z472,Z472⟩,(R u82 Z1316 82),(R (R Z2193 u47 47) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z670,Z4065,Z670,Z670⟩,(R u95 Z1484 95),Z2335,Z3505⟩,⟨⟨Z917,Z4144,Z917,Z917⟩,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z302,Z3938,Z302,Z302⟩,Z1197,Z2053,Z2912⟩,⟨⟨Z532,Z4014,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),Z2229,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4085,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1516,Z2362,Z3591⟩,⟨⟨(R u18 Z974 18),Z4161,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u34 Z1803 34),Z2682,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z1867,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z378 u16 16),Z3961,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1236,Z2097,Z2989⟩,⟨⟨(R u80 Z610 80),Z4035,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1406,Z2261,Z3392⟩,⟨⟨(R u80 Z821 80),Z4116,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3642⟩⟩,⟨⟨⟨Z159,(R Z3906 u103 103),Z159,Z159⟩,(R u82 Z1114 82),(R u98 Z1932 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1282,(R u34 Z2135 34),Z3016⟩,⟨⟨Z648,(R Z4053 u103 103),Z648,Z648⟩,Z1447,Z2311,Z3462⟩,⟨⟨(R u18 Z894 18),Z4132,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3724⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3924,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u95 Z1160 95),(R Z1980 u47 47),(R u55 Z2866 55)⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,(R u82 Z1325 82),Z2205,Z3196⟩,⟨⟨(R u80 Z699 80),Z4070,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1500,Z2342,Z3536⟩,⟨⟨Z940,Z4149,Z940,Z940⟩,Z1752,(R (R Z2646 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨Z308,Z3943,Z308,Z308⟩,Z1204,(R Z2058 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z545,Z4018,Z545,Z545⟩,Z1370,Z2235,Z3318⟩,⟨⟨(R u80 Z805 80),Z4095,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1535,Z2367,Z3596⟩,⟨⟨(R u18 Z985 18),Z4165,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u34 Z1813 34),Z2693,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R u98 Z1828 98),(R u55 Z2703 55)⟩,⟨⟨Z317,(R Z3949 u103 103),Z317,Z317⟩,Z1217,Z2070,Z2958⟩,⟨⟨Z556,Z4024,Z556,Z556⟩,Z1381,Z2243,Z3325⟩,⟨⟨(R u80 Z810 80),(R Z4105 u103 103),(R u80 Z810 80),(R u80 Z810 80)⟩,Z1545,Z2374,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1082 18),Z1898,Z2781⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,Z1251,Z2109,Z2995⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,Z1424,Z2268,Z3417⟩,⟨⟨(R u80 Z827 80),Z4121,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1617,(R (R Z2482 u111 111) u128 128),Z3690⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3912,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,(R u98 Z1943 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z446 65),Z3983,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),(R u98 Z2154 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z654,Z4058,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3488⟩,⟨⟨(R u82 Z906 82),Z4137,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u34 Z1723 34),(R u55 Z2601 55),Z3739⟩⟩,⟨⟨⟨Z249,Z3930,Z249,Z249⟩,Z1182,Z2019,Z2904⟩,⟨⟨Z519,Z4007,Z519,Z519⟩,Z1337,(R Z2220 u123 123),Z3220⟩,⟨⟨(R u80 Z713 80),Z4075,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1506,Z2351,Z3560⟩,⟨⟨Z962,Z4154,Z962,Z962⟩,Z1781,Z2656,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u98 Z1838 98),(R u55 Z2716 55)⟩,⟨⟨(R Z348 u103 103),Z3954,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1224,Z2086,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1395,Z2253,Z3337⟩,⟨⟨(R u80 Z814 80),(R Z4109 u103 103),(R u80 Z814 80),(R u80 Z814 80)⟩,(R u127 (R u95 Z1583 95) 127),Z2378,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),(R u34 Z1906 34),Z2788⟩,⟨⟨(R u1 Z414 1),Z3971,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,Z2117,Z3003⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1433,Z2275,Z3437⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4125,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2537 u97 97),Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3916,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1139 55),Z1955,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u65 Z452 65),Z3987,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),Z2166,Z3112⟩,⟨⟨Z663,Z4062,Z663,Z663⟩,Z1478,Z2331,Z3495⟩,⟨⟨(R u82 Z912 82),Z4141,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u98 Z1737 98),Z2624,Z3758⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3935,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,Z2031,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,(R Z1362 u31 31),Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z4079 u103 103),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1513,Z2358,Z3578⟩,⟨⟨Z970,Z4158,Z970,Z970⟩,(R (R Z1795 u97 97) u103 103),Z2679,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1058,Z1852,Z2745⟩,⟨⟨Z372,Z3958,Z372,Z372⟩,Z1228,Z2093,Z2969⟩,⟨⟨(R Z590 u16 16),Z4032,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1401,Z2257,Z3372⟩,⟨⟨(R u80 Z818 80),(R Z4113 u103 103),(R u80 Z818 80),(R u80 Z818 80)⟩,(R u127 (R u95 Z1592 95) 127),Z2435,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u34 Z1918 34),Z2795⟩,⟨⟨(R u1 Z423 1),Z3975,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,(R u34 Z2128 34),Z3012⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1440,(R (R Z2300 u47 47) u61 61),Z3452⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4129,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u95 (R u80 Z1640 80) 95),(R u34 (R u18 Z2557 18) 34),Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3921,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1150 u31 31),(R u55 Z1970 55),(R u55 Z2862 55)⟩,⟨⟨(R Z483 u2 2),Z3995,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1319 82),(R (R Z2195 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z671,(R Z4067 u103 103),Z671,Z671⟩,(R u95 Z1485 95),Z2337,Z3510⟩,⟨⟨Z922,Z4145,Z922,Z922⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨Z304,Z3939,Z304,Z304⟩,Z1199,Z2054,Z2922⟩,⟨⟨Z536,Z4015,Z536,Z536⟩,(R (R Z1367 u31 31) u59 59),Z2230,(R Z3228 u125 125)⟩,⟨⟨(R u95 (R u80 Z753 80) 95),Z4087,(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,Z1525,Z2363,Z3593⟩,⟨⟨(R u18 Z981 18),Z4162,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u34 Z1810 34),Z2690,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z1875,(R Z2751 u125 125)⟩,⟨⟨Z386,Z3962,Z386,Z386⟩,Z1239,Z2100,Z2990⟩,⟨⟨Z615,Z4036,Z615,Z615⟩,Z1407,Z2262,Z3395⟩,⟨⟨(R u80 Z822 80),Z4117,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3652⟩⟩,⟨⟨⟨Z161,Z3907,Z161,Z161⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1283,(R u34 Z2137 34),Z3017⟩,⟨⟨Z650,Z4054,Z650,Z650⟩,Z1464,(R (R Z2323 u111 111) u125 125),Z3463⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4133,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3730⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3925,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u95 Z1163 95),Z2011,(R u55 Z2869 55)⟩,⟨⟨Z512,Z3999,Z512,Z512⟩,(R u82 Z1329 82),Z2211,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z700 80),Z4071,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1501,Z2343,Z3546⟩,⟨⟨Z950,Z4150,Z950,Z950⟩,Z1753,Z2647,Z3774⟩⟩,⟨⟨⟨Z309,Z3944,Z309,Z309⟩,Z1205,(R Z2059 u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z547,Z4019,Z547,Z547⟩,(R u95 Z1372 95),Z2236,Z3319⟩,⟨⟨(R u80 Z806 80),Z4099,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1536,Z2368,Z3602⟩,⟨⟨Z995,Z4166,Z995,Z995⟩,(R u34 Z1815 34),Z2696,Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
