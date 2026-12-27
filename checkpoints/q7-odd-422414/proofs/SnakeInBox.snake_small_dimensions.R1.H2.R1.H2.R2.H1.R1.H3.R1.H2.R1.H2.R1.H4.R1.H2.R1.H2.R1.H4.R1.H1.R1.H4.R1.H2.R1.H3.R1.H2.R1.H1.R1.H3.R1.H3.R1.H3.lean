import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2525894 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342711) (lf 90119) (lf 90119)) (lf 1859747) (lf 106115557105825) (lf 136905372803241)) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (lf 8633913990596238000266) (lf 6241755211) (lf 136905641320661)) (node (node (lf 10403111059) (lf 133052584837166) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 63228026216531) (lf 3547567)) (node (node (lf 121508719730829) (lf 827478) (lf 121508719730829) (lf 121508719730829)) (lf 66524816023593) (lf 68725987057741) (lf 3178821))) (node (node (node (lf 4764852231) (lf 95667175669776) (lf 4764852231) (lf 4764852231)) (lf 30239724199943) (lf 11953940565911115726914) (lf 62129722712141)) (node (node (lf 87420906365067) (lf 10604027934) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 1695823) (lf 8121131065)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 14832804051) (lf 3375389)) (node (node (lf 87421577519247) (lf 128657893703776) (lf 87421577519247) (lf 87421577519247)) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3162451))) (node (node (node (lf 9740205152083120300038) (lf 10469212184) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670217) (lf 7047028807) (lf 1657386792527921232)) (node (node (lf 6420178585566483398790) (lf 13825064995) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96768768688270) (lf 53331750412361) (lf 2072763)) (node (node (lf 32437673631771) (lf 12885606464) (lf 32437673631771) (lf 32437673631771)) (lf 12685090997) (lf 53332287348821) (lf 3162407)) (node (node (lf 53330676293663) (lf 136355146301546) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860085) (lf 13060808269526108487714) (lf 3539297))) (node (node (node (lf 13624254603) (lf 16107044888) (lf 13624254603) (lf 13624254603)) (lf 58827026571307) (lf 1663051) (lf 64329148424243)) (node (node (lf 7674566190327676371080) (lf 16643981347) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783085) (lf 132506252353743) (lf 16980549821)) (node (node (lf 102814874558611) (lf 16107044931) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957911) (lf 51133398278219) (lf 3408183)) (node (lf 123708011454623) (lf 106115557073053) (lf 15571108038) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 106115490054304) (lf 1630362445917470794)) (node (node (lf 17043571204107) (lf 138548935098396) (lf 17043571204107) (lf 17043571204107)) (lf 3020251149) (lf 7315496973) (lf 136905641074869)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497287824) (lf 119860996235410) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 16241279062) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297269) (lf 123709890978005) (lf 3342661))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1745101) (lf 110016824868412175078228012)) (node (node (lf 96216999387271) (lf 133051511095326) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 1504246261309030414) (lf 13872496542763149099064)) (node (node (lf 47830836371475) (lf 12482953274) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 14564368533) (lf 3359007)) (node (node (lf 87971601760398) (lf 138553498501216) (lf 87971601760398) (lf 87971601760398)) (lf 1414162721943142426) (lf 1585320401323032608) (lf 3539287))) (node (node (node (lf 1138699) (lf 11677319192) (lf 1138699) (lf 1138699)) (lf 7046766601) (lf 7047159881) (lf 132507057660081)) (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 62127843434513) (lf 1925339)) (node (node (lf 32437539397643) (lf 15369502784) (lf 32437539397643) (lf 32437539397643)) (lf 16443220149) (lf 53332287348761) (lf 3195179)) (node (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311917) (lf 827491) (lf 3309923))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 58827026554891) (lf 99740291179273090748661770) (lf 16443662563)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 123709085556881) (lf 139104664527037)) (node (node (lf 102815008776331) (lf 13825130574) (lf 102815008776331) (lf 102815008776331)) (lf 101167352135830) (lf 1558295504352788506) (lf 3473723)) (node (lf 123708011454609) (lf 139100905906333) (lf 15168225446) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 614467) (lf 15906726115)) (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 13758980237) (lf 991287)) (node (node (lf 99516339626131) (lf 119858981978166) (lf 99516339626131) (lf 99516339626131)) (lf 32439284424723) (lf 7852433491) (lf 3522833)) (node (node (lf 17044242358287) (lf 14630559834) (lf 17044242358287) (lf 17044242358287)) (lf 136902151184565) (lf 139103322218709) (lf 3244363))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 11745419399) (lf 1630279) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 11678277678) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899417126) (lf 114363102478534) (lf 136905574121688)) (node (node (lf 100615985488019) (lf 15369453626) (lf 100615985488019) (lf 100615985488019)) (lf 7852204085) (lf 5973401683) (lf 3490079)) (node (node (lf 18144022470673) (lf 16241279077) (lf 18144022470673) (lf 18144022470673)) (lf 12550824091) (lf 123709890896033) (lf 3490139))) (node (node (node (lf 1812062219) (lf 548888) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 15638012103) (lf 132506990543024)) (node (node (lf 82209907429036952849055752) (lf 1876003) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622097) (lf 62127843385361) (lf 2072701)) (node (node (lf 32437673615371) (lf 136352327729216) (lf 32437673615371) (lf 32437673615371)) (lf 3825655859) (lf 66526963769417) (lf 3408175)) (node (lf 53328528744465) (lf 106115557187757) (lf 1876195) (lf 3309929))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (lf 96218878664843) (lf 113813212455051) (lf 1099011914909499570)) (node (node (lf 1812127763) (lf 113261375242286) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 132505178546321) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 15369617486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1515577) (lf 53332555817037) (lf 3350935)) (node (lf 1008911880453062800) (lf 9298010295745849426076) (lf 13282160193960214593576) (lf 3506545)))) (node (node (node (node (lf 1006706695) (lf 9663873040) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 630851) (lf 129207851638955)) (node (node (lf 25840603750407) (lf 113260301500446) (lf 25840603750407) (lf 25840603750407)) (lf 12684992683) (lf 15906611405) (lf 1684412238985347126)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 133602945179827) (lf 7852499029) (lf 3375385)) (node (node (lf 1288047087694561294) (lf 133055537627226) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1116998273120764072) (lf 139103322218653) (lf 3408207))) (node (node (node (lf 1122313) (lf 131951059927056) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 13893165191) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 12483584058) (lf 96217938911367) (lf 96217938911367)) (lf 1360112928808026126) (lf 113813011087502) (lf 136904768684216)) (node (node (lf 84628054252200188107210772) (lf 136351925076026) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622771) (lf 5839151127) (lf 3227941)) (node (node (lf 35736342749209) (lf 16912449637) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 123709823778976) (lf 3408225))) (node (node (node (lf 5033385995) (lf 15033171992) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 15638143177) (lf 7852679267)) (node (node (lf 114910844559503) (lf 16107044899) (lf 114910844559503) (lf 114910844559503)) (lf 62126769446957) (lf 114912858316945) (lf 1711436585662906428)) (node (node (lf 87421711769747) (lf 14630469699) (lf 87421711769747) (lf 87421711769747)) (lf 3691405335) (lf 136904298930377) (lf 3162419)) (node (lf 106113677910173) (lf 103916399599773) (lf 15638225095) (lf 3441003))) (node (node (node (lf 95117487743115) (lf 10469687324) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 129207314768011) (lf 68727329415221)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 106114751733905) (lf 8855446076609772716176) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 136353267253326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524279136281) (lf 68725718605901) (lf 3473729)) (node (lf 811043) (lf 1441187618913452064) (lf 16175145129) (lf 3342709))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (lf 368681) (lf 106115288670369) (lf 9150666052578913616040)) (node (node (lf 918820095555379338) (lf 131951865233436) (lf 918820095555379338) (lf 918820095555379338)) (lf 8633913991695749628042) (lf 7315529805) (lf 136905641320629)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320616) (lf 50033618214931) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 1876054) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524816023577) (lf 53332555702301) (lf 3195205))) (node (node (node (lf 2617434119) (lf 100065222246416) (lf 2617434119) (lf 2617434119)) (lf 10846928731713944436742) (lf 1679561) (lf 62129722712109)) (node (node (lf 96216999387275) (lf 15369224222) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 44535523139599) (lf 8121032793)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 14295916693) (lf 3391773)) (node (node (lf 720663361889681550) (lf 131956428636256) (lf 720663361889681550) (lf 720663361889681550)) (lf 1414163272303001642) (lf 1843297) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 10603446296) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 4899528713) (lf 1657386792527921200)) (node (node (lf 7600770206283894702214) (lf 13825761358) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96768768655502) (lf 62127843434569) (lf 1990891)) (node (node (lf 50029859676187) (lf 119859653066816) (lf 50029859676187) (lf 50029859676187)) (lf 12416622741) (lf 48934106603545) (lf 3211559)) (node (node (lf 18143888220177) (lf 138554169589866) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860077) (lf 16309379299) (lf 3162467))) (node (node (node (lf 10403045515) (lf 16241279000) (lf 10403045515) (lf 10403045515)) (lf 58827831877675) (lf 58829979623499) (lf 7718330451)) (node (node (lf 7674638247921714299016) (lf 16644333688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 123709085573265) (lf 16980484317)) (node (node (lf 102814874558603) (lf 16241279043) (lf 102814874558603) (lf 102814874558603)) (lf 101717107859607) (lf 1558296054712647754) (lf 3211577)) (node (lf 106113677893777) (lf 139101174472877) (lf 15571108006) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 106115489988768) (lf 1630362445917470762)) (node (node (lf 17043571204103) (lf 10603487262) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 14027432139) (lf 9298262528114529304756)) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827363070096) (lf 133055135768722) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 16643981398) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719529) (lf 123709890977997) (lf 3293511))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (lf 12282306727) (lf 1876173) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 136350046027806) (lf 113809185431687) (lf 113809185431687)) (lf 8707709976289488486540) (lf 1504245711217672206) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 119859250413626) (lf 30238650327047) (lf 30238650327047)) (lf 3557187605) (lf 16443482325) (lf 3408159)) (node (node (lf 87421510402190) (lf 15705350250) (lf 87421510402190) (lf 87421510402190)) (lf 103916399648923) (lf 1585320401054597152) (lf 3359067))) (node (node (node (lf 1006739467) (lf 12214255640) (lf 1006739467) (lf 1006739467)) (lf 11879653543) (lf 7047028745) (lf 132506789224625)) (node (node (lf 82208726765350394861289480) (lf 14631067738) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62125695688749) (lf 62128917192781) (lf 1925307)) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (lf 16443154581) (lf 66526426882073) (lf 3244331)) (node (node (lf 53328528777233) (lf 136355683172466) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311901) (lf 860261) (lf 3342691))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (lf 58827831861259) (lf 99740291233316286277107722) (lf 16443662515)) (node (node (lf 1543675923) (lf 102266258800686) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 120407194820747) (lf 119860592590926) (lf 120407194820747) (lf 120407194820747)) (lf 828762948696850582) (lf 990912328639266970) (lf 3506491)) (node (lf 864779649745649808) (lf 9298023808194401697964) (lf 1908841) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 680003) (lf 130307900334283)) (node (node (lf 43433863553039) (lf 102265185058846) (lf 43433863553039) (lf 43433863553039)) (lf 7315234829) (lf 14832771277) (lf 942167)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 92487031301390908245950482) (lf 5704933397) (lf 3277077)) (node (node (lf 10551681742394114621454) (lf 15369715802) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 136902151184553) (lf 123709890928797) (lf 3293515))) (node (node (node (lf 11208417415) (lf 9664503824) (lf 11208417415) (lf 11208417415)) (lf 12282290311) (lf 47834057990151) (lf 139104396091565)) (node (node (lf 96217938911371) (lf 12214255651) (lf 96217938911371) (lf 96217938911371)) (lf 11142049619144025096206) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 100615985488007) (lf 128655343566906) (lf 100615985488007) (lf 100615985488007)) (lf 4094074901) (lf 5973401671) (lf 3522847)) (node (node (lf 35736342749213) (lf 16242221170) (lf 35736342749213) (lf 35736342749213)) (lf 12550758555) (lf 123709622460577) (lf 3539291))) (node (node (node (lf 2885804043) (lf 13825064984) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 14564335817) (lf 132506722107568)) (node (node (lf 88520417992841) (lf 1335397) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446959) (lf 62128917192721) (lf 68726792364093)) (node (node (lf 50029859659787) (lf 138551351017536) (lf 50029859659787) (lf 50029859659787)) (lf 3825655847) (lf 53332287234073) (lf 3457327)) (node (lf 53330676293657) (lf 106115557187741) (lf 1908965) (lf 3342697))) (node (node (node (lf 9887797121270329483274) (lf 105563585773596) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361732267) (lf 129207314800843) (lf 2007157)) (node (node (lf 3422740499) (lf 11677646894) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 132506252353681) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 128656685744206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35737953558569) (lf 68725987057755) (lf 3375425)) (node (lf 319523) (lf 1581121) (lf 13282196222757233557544) (lf 3539313)))) (node (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (lf 1026919682631073954) (lf 696387) (lf 1062978719843958954)) (node (node (lf 43432789794823) (lf 10603905054) (lf 43432789794823) (lf 43432789794823)) (lf 11611234445) (lf 14832738445) (lf 2039929)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 102816619585683) (lf 6241820693) (lf 3424537)) (node (node (lf 1288046537603203086) (lf 136354072559706) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1531963) (lf 139103053717661) (lf 3457359))) (node (node (node (lf 13745036271623) (lf 133050571571216) (lf 13745036271623) (lf 13745036271623)) (lf 2751782921) (lf 113263121064070) (lf 9298226494919463764140)) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (lf 97318524477583) (lf 1712209) (lf 2072819)) (node (node (lf 84628054252200188107210760) (lf 138550948364346) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058227) (lf 5839052823) (lf 3260709)) (node (node (lf 53328528793625) (lf 16913309820) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 123709555343520) (lf 3473761))) (node (node (node (lf 9597722763) (lf 827416) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 14564270217) (lf 7852679251)) (node (node (lf 114910844559501) (lf 16107462768) (lf 114910844559501) (lf 114910844559501)) (lf 35737416572945) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 87421711769739) (lf 15033172035) (lf 87421711769739) (lf 87421711769739)) (lf 3691307031) (lf 123159866671304) (lf 3277107)) (node (lf 123705863954589) (lf 139100906021021) (lf 15638225063) (lf 3457387))) (node (node (node (lf 112709673787531) (lf 119857237147676) (lf 112709673787531) (lf 112709673787531)) (lf 129204361715851) (lf 1053962173263995018) (lf 68727597867061)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 1728595) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 138552290541646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542169) (lf 68725718605853) (lf 3506497)) (node (lf 1368227) (lf 1441187618913386528) (lf 16712016073) (lf 3211639))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 434217) (lf 869298094524989600) (lf 1925227)) (node (node (lf 918828891648401546) (lf 133051376877596) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 5436448781) (lf 139104933028053)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 102158438002440724053245970) (lf 3178761)) (node (node (lf 8117288054694580748428) (lf 15704342614) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94300641405253634983526424) (lf 68725987057693) (lf 3260741))) (node (node (node (lf 4764917767) (lf 102264245534736) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 1745097) (lf 68726792478765)) (node (node (lf 113809185431691) (lf 128653464518686) (lf 113809185431691) (lf 113809185431691)) (lf 12684992653) (lf 1504246261309063238) (lf 8121032761)) (node (node (lf 47830433718279) (lf 12482797626) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 14832836821) (lf 3490077)) (node (node (lf 87971601793174) (lf 133055940280416) (lf 87971601793174) (lf 87971601793174)) (lf 1414163272303001626) (lf 1585320401323098192) (lf 3424599))) (node (node (node (lf 92368641532038) (lf 286744) (lf 92368641532038) (lf 92368641532038)) (lf 3825541129) (lf 5973352521) (lf 1657386792527724592)) (node (node (lf 7600842263877932630150) (lf 704547) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96218677297294) (lf 62128917192783) (lf 1990875)) (node (node (lf 32437539397651) (lf 123158187999296) (lf 32437539397651) (lf 32437539397651)) (lf 16443187381) (lf 53332287348809) (lf 3309863)) (node (node (lf 35736342732825) (lf 133057014022256) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 1089999767986790562) (lf 3195235))) (node (node (node (lf 11476787339) (lf 16643981336) (lf 11476787339) (lf 11476787339)) (lf 32438747488267) (lf 58829979639883) (lf 7718330419)) (node (node (lf 7674638256168252850316) (lf 16912449571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 132505178595473) (lf 16980484285)) (node (node (lf 102815008776339) (lf 16643981379) (lf 102815008776339) (lf 102815008776339)) (lf 100617327796375) (lf 1558296054712647706) (lf 3359035)) (node (lf 123705863938193) (lf 139101174472861) (lf 127558517047462) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 106115221553312) (lf 1630362445917274154)) (node (node (lf 25839664226311) (lf 10940039198) (lf 25839664226311) (lf 25839664226311)) (lf 7315267629) (lf 14832738507) (lf 991347)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 1744981) (lf 3293455)) (node (node (lf 8117414157133615890572) (lf 16912449622) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184567) (lf 139103322218715) (lf 3162443))) (node (node (node (lf 10134610055) (lf 9664380944) (lf 10134610055) (lf 10134610055)) (lf 100617059360903) (lf 1876181) (lf 132507057873101)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 114912858300615) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 7852171315) (lf 14832803989) (lf 3440927)) (node (node (lf 1318945) (lf 16107044965) (lf 1318945) (lf 1318945)) (lf 12685107379) (lf 12986944727638820388896) (lf 3391835))) (node (node (node (lf 1812045835) (lf 12482723864) (lf 1812045835) (lf 1812045835)) (lf 12416524455) (lf 14027399367) (lf 132506990739664)) (node (node (lf 82209907429036952849072140) (lf 15033172003) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622121) (lf 62127843418129) (lf 1794235)) (node (node (lf 32437673615379) (lf 131954281152576) (lf 32437673615379) (lf 32437673615379)) (lf 9002857885867424759956) (lf 66526963769429) (lf 3375405)) (node (node (lf 53330676293661) (lf 138554706460786) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 893029) (lf 3178857))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 120410416455883) (lf 134706483716275)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 106114751783057) (lf 132506252353737) (lf 3162371)) (node (node (lf 120409073901723) (lf 123159127523406) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 1810525) (lf 3522875)) (node (lf 1008894837821505680) (lf 9298023808194401697948) (lf 66528037642281) (lf 3457393)))) (node (node (node (node (lf 89070240874630) (lf 3539325) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 811075) (lf 15906726091)) (node (node (lf 25840603750411) (lf 105563719991326) (lf 25840603750411) (lf 25840603750411)) (lf 90673421238059478307651596) (lf 15906513101) (lf 942135)) (node (node (lf 117110136348821) (lf 12214640694) (lf 117110136348821) (lf 117110136348821)) (lf 102816619602099) (lf 7852466261) (lf 3211543)) (node (node (lf 1288047087694594070) (lf 128657491050586) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 864792845495992488) (lf 139103322218701) (lf 3342667))) (node (node (node (lf 13355901063) (lf 15369109520) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 12027628456416746422278) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 12215148598) (lf 113810124955787) (lf 113810124955787)) (lf 1360113478899417102) (lf 114363102478478) (lf 136905573990584)) (node (node (lf 86871553228934) (lf 131953878499386) (lf 86871553228934) (lf 86871553228934)) (lf 7852236853) (lf 5973401623) (lf 3178789)) (node (node (lf 53328528793629) (lf 16643981413) (lf 53328528793629) (lf 53328528793629)) (lf 846779546229620890) (lf 123709823844560) (lf 3318163))) (node (node (node (lf 5033287691) (lf 704536) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 15638077641) (lf 1085497268139327664)) (node (node (lf 97317584773263) (lf 1876131) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688721) (lf 123709085573325) (lf 1711436585663037532)) (node (node (lf 50031738740763) (lf 13825065027) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 66526963769369) (lf 3506479)) (node (lf 53330676293649) (lf 139101174472891) (lf 1941733) (lf 3359083))) (node (node (node (lf 9887797121271134789642) (lf 10469531676) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102815948431499) (lf 120410416439435) (lf 68727597867123)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 8265082710607389065360) (lf 3260675)) (node (node (lf 1286173) (lf 131955220676686) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 53332555816989) (lf 3408193)) (node (lf 352291) (lf 35738222010417) (lf 16712081641) (lf 3277173)))) (node (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 630857) (lf 1941613)) (node (node (lf 43433863667727) (lf 119857371365406) (lf 43433863667727) (lf 43433863667727)) (lf 15906218155) (lf 15906480269) (lf 8121131113)) (node (node (lf 47830433718291) (lf 133053121708086) (lf 47830433718291) (lf 47830433718291)) (lf 133603213631667) (lf 7852433429) (lf 3522841)) (node (node (lf 88521357615255) (lf 138553095848026) (lf 88521357615255) (lf 88521357615255)) (lf 33539064487963) (lf 139103053652125) (lf 3490127))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 7046766631) (lf 1646665) (lf 9298240007367613317292)) (node (node (lf 113811198697607) (lf 12886237248) (lf 113811198697607) (lf 113811198697607)) (lf 96218744414351) (lf 53331750412365) (lf 2072811)) (node (node (lf 84628054252200188107194376) (lf 12885450816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148170901) (lf 12617969311018801217558) (lf 3309861)) (node (node (lf 35736342749201) (lf 131957099724906) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026781) (lf 1013430876934635680) (lf 3490145))) (node (node (node (lf 10403029131) (lf 1875992) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 15638012041) (lf 7852679219)) (node (node (lf 114910844690577) (lf 16241279011) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 132505178595529) (lf 16980549869)) (node (node (lf 102815008792731) (lf 1876035) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 136354006204616) (lf 3309875)) (node (lf 106113677910161) (lf 106115557138589) (lf 15637995687) (lf 3506539))) (node (node (node (lf 95118293049483) (lf 123155772080156) (lf 95118293049483) (lf 95118293049483)) (lf 6862972516324592599178) (lf 1679437) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 128654538260526) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 50033618231379) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 14630469718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023605) (lf 68725987057749) (lf 3522881)) (node (lf 1400995) (lf 1441187618644951072) (lf 16712016041) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3187075) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 106115490054320) (lf 59930564976683)) (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 4094009387) (lf 6241755149) (lf 139104933028021)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320592) (lf 133604958691475) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 16107044950) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 68725718556701) (lf 3293509))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 11745435815) (lf 1876169) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 131951999451166) (lf 87420906365063) (lf 87420906365063)) (lf 15906349229) (lf 1504246261309063182) (lf 8120901689)) (node (node (lf 47832447000599) (lf 113262180548666) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 16443449557) (lf 3522845)) (node (node (lf 87971601793166) (lf 136354475212896) (lf 87971601793166) (lf 87971601793166)) (lf 1414163272302936090) (lf 1585320401323098144) (lf 3473751))) (node (node (node (lf 109962438189190) (lf 1335320) (lf 109962438189190) (lf 109962438189190)) (lf 7046897705) (lf 7047094345) (lf 1657386792259289136)) (node (node (lf 7600842271574514024582) (lf 1335382) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1450033) (lf 53331750412305) (lf 1990843)) (node (node (lf 50029725442067) (lf 12885729344) (lf 50029725442067) (lf 50029725442067)) (lf 12685058197) (lf 66526963769431) (lf 3162411)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 1876069) (lf 3260771))) (node (node (node (lf 13624270987) (lf 16912449560) (lf 13624270987) (lf 13624270987)) (lf 58827831894059) (lf 99739700883462732043010058) (lf 7718199347)) (node (node (lf 7674638256168252833928) (lf 16912769148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 132506252353741) (lf 16980353213)) (node (node (lf 120407194820755) (lf 16912449603) (lf 120407194820755) (lf 120407194820755)) (lf 101167352135846) (lf 1558296054712582170) (lf 3391803)) (node (lf 123708011454621) (lf 139100905971869) (lf 15570878630) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 581699) (lf 1630361895557480490)) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 15906480331) (lf 991319)) (node (node (lf 10182981059645553156114) (lf 12214517814) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284441139) (lf 6241820755) (lf 3457297)) (node (node (lf 1302559) (lf 123159932829786) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 123709890977949) (lf 3195211))) (node (node (node (lf 11208351879) (lf 119856431841296) (lf 11208351879) (lf 11208351879)) (lf 12282355879) (lf 125358554317000) (lf 132507057873069)) (node (node (lf 113810124972175) (lf 11677319203) (lf 113810124972175) (lf 113810124972175)) (lf 26941189316623) (lf 114912858267791) (lf 136904835801273)) (node (node (lf 84023517546404981246148614) (lf 12483076154) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094107701) (lf 16443416725) (lf 3473695)) (node (node (lf 18144022470681) (lf 16108003440) (lf 18144022470681) (lf 18144022470681)) (lf 12550824107) (lf 123709890961617) (lf 3473755))) (node (node (node (lf 2885787659) (lf 12885426200) (lf 2885787659) (lf 2885787659)) (lf 11342766217) (lf 14564270279) (lf 132506990739632)) (node (node (lf 82209907429036952849072136) (lf 15033720928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 62128917192777) (lf 1135040162709586106)) (node (node (lf 50029859659795) (lf 133053792796736) (lf 50029859659795) (lf 50029859659795)) (lf 1499191) (lf 53332287332377) (lf 3359023)) (node (node (lf 35736342700049) (lf 138555109113976) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187765) (lf 958565) (lf 3211625))) (node (node (node (lf 7453250302387237781643) (lf 100066027552796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 129206509478091) (lf 16309313715)) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (lf 132504104607919) (lf 123709085524113) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 13825253454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 100617260679318) (lf 53332555817045) (lf 3277117)) (node (lf 1008911880453079184) (lf 9298023808194401632412) (lf 62129453998121) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 598083) (lf 15772442795)) (node (node (lf 43432789794827) (lf 10603749406) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 14027432077) (lf 712759)) (node (node (lf 116560313360530) (lf 15369420854) (lf 116560313360530) (lf 116560313360530)) (lf 100617462112403) (lf 5973385237) (lf 3277079)) (node (node (lf 1288047087694594062) (lf 131956025983066) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1116994424628740264) (lf 123709890863261) (lf 3359055))) (node (node (node (lf 13356032135) (lf 128652524994576) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 13893181639) (lf 9298240007368016167116)) (node (node (lf 113811198697611) (lf 12482723875) (lf 113811198697611) (lf 113811198697611)) (lf 1360113478899384334) (lf 114363102445710) (lf 1121530463204868280)) (node (node (lf 100065692762246) (lf 133053390143546) (lf 100065692762246) (lf 100065692762246)) (lf 7852171285) (lf 5839151175) (lf 3195173)) (node (node (lf 18144022437905) (lf 16644874360) (lf 18144022437905) (lf 18144022437905)) (lf 1548349) (lf 123709823844512) (lf 3375457))) (node (node (node (lf 2885902347) (lf 14630469656) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 14027399305) (lf 1990771)) (node (node (lf 114909770817679) (lf 15704809578) (lf 114909770817679) (lf 114909770817679)) (lf 35737416605713) (lf 132505178595533) (lf 1711436585663037500)) (node (node (lf 85232590957988797898440714) (lf 704579) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 3691405351) (lf 136904298930389) (lf 3522863)) (node (lf 88521357631633) (lf 103916399665309) (lf 2007269) (lf 3391851))) (node (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 129206509461643) (lf 68727329415253)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 8855378520966094717072) (lf 3293443)) (node (node (lf 51131384569883) (lf 133054732320846) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023607) (lf 68725718605909) (lf 3440961)) (node (lf 417827) (lf 1441187618913452080) (lf 16175145161) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 696393) (lf 68727060930667)) (node (node (lf 81605370651179753903570950) (lf 123155906297886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12685025453) (lf 8707854109071898132620) (lf 8121131097)) (node (node (lf 17044108140551) (lf 136351656640566) (lf 17044108140551) (lf 17044108140551)) (lf 133602945163411) (lf 14564368595) (lf 3277083)) (node (node (lf 88521357582479) (lf 15369764960) (lf 88521357582479) (lf 88521357582479)) (lf 33539064422427) (lf 9298167940976811344076) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 138548129792016) (lf 40134926082057) (lf 40134926082057)) (lf 3825606697) (lf 5973286983) (lf 1974385)) (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688294) (lf 62127843434573) (lf 2072795)) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (lf 16443154611) (lf 1777753) (lf 3326245)) (node (node (lf 53328528793617) (lf 133056611369066) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311931) (lf 1859683) (lf 3514795))) (node (node (node (lf 11476770955) (lf 15704342552) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 8560262142083443769480) (lf 64329148555315)) (node (node (lf 6493974569610265067656) (lf 16241680498) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 114912858284177) (lf 16980549853)) (node (node (lf 120407194837147) (lf 15704342595) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957927) (lf 1794139) (lf 3326259)) (node (lf 123705863954577) (lf 139101174472885) (lf 15235342503) (lf 3539307))) (node (node (node (lf 95118293082253) (lf 15369207836) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 5436448843) (lf 139104933028083)) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 47834460741651) (lf 3514795)) (node (node (lf 121508719730843) (lf 15033172054) (lf 121508719730843) (lf 121508719730843)) (lf 35737953443865) (lf 53332555767837) (lf 3547567)) (node (lf 1466531) (lf 106115557171377) (lf 136905372803273) (lf 3309943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x274641882d511ed 0x23b2314c5cd0c51 0x209a4e9c2d505be 0x27564e9882105a6) (w 0x10ba4ebc4c50949 0x113425a49d988a6 0x205c39449db8972 0x6544efc77313bb)) (q (w 0x278e40b877293c3 0x6524f2c9df07f5 0x136425a49e782aa 0x1df6380877c93d3) (w 0x1bfc3bd49eb87fa 0x200a4f6c73107fa 0x5544964803900a 0x27c62e185e093df))) (q (q (w 0x16aa4f9c8170e9d 0x27743db49f58382 0x27d24fcc19913ef 0x205c3b249fb93ee) (w 0x20724fec7b70ecb 0x1d3a4ffc8a709a6 0x155442a474f93c6 0x280e1b883689403)) (q (w 0x281625b848b13b1 0x10ba503c8170fd1 0x270226fc4d909be 0x1c043994a098d1e) (w 0x9e613c82c48e67 0x2162505c9f30fd1 0xb4c1fe454b8a96 0x265c2ba8882941b)))) (q (q (q (w 0x1d4c3f7872e941f 0x284e1de88829423 0x69a50ac12310ad 0x1a3c4e34a178202) (w 0x286e34789a69433 0x254250ec11906d1 0x7442d54a1f8d1e 0x5540cb4a2189a6)) (q (w 0x23ca512c1c11447 0x28a64818a278d1e 0x28ae3478697123d 0x28ac4c58691121d) (w 0x281650284b8945b 0x224c517c2670569 0x6f44184a31911e 0x77c0d44a338382))) (q (q (w 0x1cd44038758946b 0xfda3acc2070626 0xf0436b4a37877e 0x17b43214a398cf6) (w 0xac02345ed859e 0x28ee50881968057 0x28f60dd81210331 0x6a251fc7650ee5)) (q (w 0x18ac3264a4183c2 0x1bf43a982b69487 0x664523c72f148b 0x292e11785e29493) (w 0x29361fd89df0331 0x108438987e70f09 0x203440787b88e27 0x293e27085ba8f0b))))) (q (q (q (q (w 0x52528c0bf034d 0x1c0c4054a53918e 0x29563df87bc8e07 0x29662d48a578ef6) (w 0x1fbc3cd4a5b87f6 0x297617d840c8f37 0x1d5452fc7bf0f39 0x1c0e381872894c3)) (q (w 0x64c531c9f70b51 0x2034407877494cb 0x29a640b87aa94cf 0x1bfc3b54a6b8f6e) (w 0x29be407876694db 0x29b43d84a718e56 0x232e465801494db 0x52539ca691015))) (q (q (w 0x22f400a4a7591ce 0x233e4678014917b 0xfc245cc8b90029 0x29de204840d053e) (w 0x1cfc21086fb0f11 0x29ee26d842e94f3 0x16dc2dd85950b22 0x29ee2c58a7a94fb)) (q (w 0x16562ca8591085d 0xafa53fc2671149 0x295c1fd4a81845e 0x2a1637e87529507) (w 0x10ba522ca450ef1 0x235400a4a8789aa 0xc341d248d5885e 0x1e9640287a49513)))) (q (q (q (w 0x273a3d1c8170f45 0x1ca2545c98d0d1e 0x1c043f94729940e 0x1a5c44d4a8d8c8e) (w 0x22d400a4a8f9122 0x2a463808756916b 0x102a549c2710581 0x1a5c4904a9585c2)) (q (w 0x2a66117836e952f 0x203254dc7a30f6d 0x1bfc3984a9d901e 0x286e50d897e8e63) (w 0x86a54fc0b5034d 0x2fc1604aa185c2 0x260c463821a9547 0x2a963c08420918f))) (q (q (w 0x239e4dd88e70435 0x2a9e494868f1271 0x2aa644d868f1155 0x1bee10386fb0e7d) (w 0x2a8239fc67f0d69 0x27cc3db4aa185ce 0x22f2556c2b71557 0x7fc1b74aaf816a)) (q (w 0x5944654ab183f6 0x24fa559c16d02d2 0x2fc0d54aaf955e 0x24243488950956b) (w 0x244c34889a6956f 0x2504349894e9573 0x25fc34989a49577 0x2afe1778406957b)))))) (q (q (q (q (q (w 0x16b23b0ca6f0ec1 0x29141fd4ac18f0a 0x4c40b381a49587 0x2b1e40b8796958b) (w 0x2b2e2548ac98f6e 0x1652566c80f0f59 0x2b3e27084ed12e2 0x2262568c67f0d61)) (q (w 0x1e6c3974ad38952 0x261a56bc4a915ab 0xbd42054ad98bea 0x7ec0ff836695b7) (w 0x2b7e56b819895bb 0x1cbc3ce819915a5 0x1d4c3aa86fd0dfe 0x12c403380c08dff))) (q (q (w 0x12342174753896e 0xd9a3cec5b90962 0x13543ce4ad38676 0x8bc5698aa095c3) (w 0x1a3c4c14aa195ba 0x8bc2f34ad3936e 0x2b8e11782c495bb 0x2b9605b84b500da)) (q (w 0x2b9e1df83bd1111 0x2ba644283bd126d 0x2ba2575c2770589 0x2b9c43c86bb0d26) (w 0xafa576c3bd0736 0x13841728651053a 0x2bc64f6819895df 0x52458c8b10029)))) (q (q (q (w 0x230c00a4ab19562 0x2bce31a864c9187 0x2bd619f866b0645 0x2bde2e985d70d65) (w 0x2be622984590ca5 0x114c57dc48b09f1 0x1fb257ec4b70972 0x15ec4c74aff8dfa)) (q (w 0x13e2580c87d1352 0x1f52581c4250852 0xa5c1854817902e 0x2c1e21c84b6960b) (w 0x2c261e28267074d 0xff2585c2d107f9 0x282c3214b0d948a 0x12e4245847a961f))) (q (q (w 0x281c3ea4b11896e 0x1f564f187d49627 0xfe258ac2530601 0xd041f84b1794ce) (w 0x12ec32889869633 0x2c762ea863a9637 0x2c7e1fc8a3f0749 0x1bb2590c1d310a9)) (q (w 0x1c39a8b23900e 0x9841348b25840e 0x2c9e163865084d3 0xfea594c37510a9) (w 0x1a595c2b50e9e 0x1faa376c6ef0dda 0xd425b46ef953a 0x2cbe33986d6965b))))) (q (q (q (q (w 0xa02598ca850561 0x203c3a84b33852e 0x21923b3c767166b 0xe9a1bbc37506ee) (w 0xfc42034b37947e 0x83c10882fb1673 0x24e413389029677 0x2cfe26e842e967b)) (q (w 0x1b6a380c7010ed9 0x1d94405476d8c3a 0x2d0e05d81a89683 0x1e5a5a2c4730971) (w 0x1bf43bc4797940e 0x1940d346fd8fda 0x2c3c15a47ed80d2 0x1f6e3f787da940f))) (q (q (w 0xa7c1604b0f8ed2 0x99c3064b478532 0x183458783a69693 0x2d2e40787d6961f) (w 0x1932324c6490c71 0x282c15a4b4d8bee 0x1f5e59a87d69417 0x1e863c088070f41)) (q (w 0x1e043c6c8070f19 0x69259ac42108ce 0x162453d4b4f83c2 0x2d4627085b494f7) (w 0x2d4e05d80bf1161 0x20e222dc45b01cd 0xb4c5aac8ff05a2 0x27545aa4b57855a)))) (q (q (q (w 0x2d6630f86da96ab 0x19121bcc37912a1 0x162c2174b5b8c3e 0x2d7e1e2887296bb) (w 0x12d25b0c525085d 0x2ec5574b63817e 0x8541854aaf927e 0x2d9e293842e96cb)) (q (w 0x10ba5b4c1db0b71 0x18745934b6b8ab2 0x2db6186836e964f 0x248a5b7c20f0731) (w 0xd143454b7184ce 0x2d725b9c6b10d72 0x83c18345898b12 0x12bc0d543078612))) (q (q (w 0x2dd633986b08613 0x2dde1b885eb0d71 0xb125bcc2570d71 0x136c5434b7b84f6) (w 0x1da454282b4950f 0x1d5e546875696fb 0x102a423c8470029 0x382546c40d0682)) (q (w 0x28407282f9008e 0x1c591878096ff 0xc4459247818842 0x82400a430f861e) (w 0x102412983968413 0x13b421743978816 0x1ac42eb8b729647 0x2e0e05081a69703))))))) (q (q (q (q (q (q (w 0x2e162dd84930b6d 0x2e1e21184290aba 0x29025c4c5eb0d65 0x81a5c5c1a70202) (w 0xa7c2044a7994f2 0x114c2db4b8d881a 0x95c1824b8f8b72 0x52c43c4b91971a)) (q (w 0x77c0d34b9392fa 0x113c21d4b958142 0x2a0e54185a6972f 0x1fc25ccc4d30b55) (w 0x27dc2d34b9b8f7e 0x6525cfc195173b 0xc5c1b44ba18246 0x2e96407872a9747))) (q (q (w 0xe945d3ca71032d 0x16e25d4c3bf037a 0x179a5d5c1e909d2 0xe9a5d6c455089a) (w 0x5045d08baf94e2 0x2ece1e583f89763 0x16d42db81e509ed 0x18ea5dac429084a)) (q (w 0xbec327463b8932 0x2ee630f8608976f 0x1eb25ddc5f50ca5 0x159c4f387ad974a) (w 0x13f43c04ba582aa 0x155c5b54bbd8a06 0x2c8e2738b2296d7 0x2efe23281430acd)))) (q (q (q (w 0x194c32682a30c75 0x193c31a842e8c77 0x27dc2d54bc195f2 0x131c5e2c1971787) (w 0x5040ca4bc78122 0x1ac42ec86709793 0x20640d888408bb3 0x39401380469797)) (q (w 0x15cc2b34bcd81ce 0x12dc0178752979f 0x1ac03184b497a3 0x159453585a697a7) (w 0x1be43b8879497ab 0x1ef25ebc00708d2 0x57c0d347bd9736 0x16ac56484a49737))) (q (q (w 0x2f6e5e1819497b3 0x2f7611585f90bc5 0x10825efc3e50811 0x2d40d547898f12) (w 0x2f8e53386da97c3 0x2f961df81d307f2 0x6525f3c5491091 0x1df45d94be993ee)) (q (w 0xc42584beb8f82 0x2f9c4794bed896a 0x2fae5f585a697cf 0x16925f7c3c50749) (w 0x2fb25f8c6410f7a 0x203436d4bf389c2 0xbec203480d901e 0x2fde0aa8bda97eb))))) (q (q (q (q (w 0x2fe601b803506d9 0x19125fdc38f0d71 0x29ac2d44bfd898a 0x30061c5836697ff) (w 0x17f42f1824d0d71 0x301634b88e89807 0x17f4603c22b0bc5 0x190437786d49813)) (q (w 0x178c01b843a9817 0x17ac607c5e1181b 0x304e21c85e89823 0xdb260ac5f50d61) (w 0x5541d44c17871a 0x306e1c688ec9833 0x108260ec1550acd 0x2b242d447878f0e))) (q (q (w 0x131c0df8091094e 0x1e863d084209593 0x1ec2565cacb0b55 0x278c3d547b18f7e) (w 0x14942dd47ab87f2 0x2d0436c49e38b72 0x30862fa864c983f 0xd9a611c091032d)) (q (w 0x65a612c3690066 0x208256bc09115ae 0xe3435a4c278122 0xae127802a9853) (w 0x8d2127c1ff0645 0x175c345423583f6 0x171610085c48647 0x9f2190c1ff0641)))) (q (q (q (w 0x7f4140427d83fa 0x9fe0fe827e8503 0x18e2141c1fd0505 0x174c30146398baa) (w 0x18f62ea863c8c07 0x2bd231bc5d50c6d 0xfcc5aa468b83fe 0x2d4e05a8b5295eb)) (q (w 0x17c2599c1fd1665 0x104423545f18b96 0x11a6208846888d7 0x9b2233c41108cd) (w 0x172c2f9426d83ea 0x19f62e7867c8be7 0x189a189c1f70625 0x104c28246278b9a))) (q (q (w 0x88e0f982228a0b 0x170221ac40f0869 0x175432441f983f2 0x19260598b7a8b83) (w 0x2a823acc1f70eb1 0x164c5da4aa187fe 0x2dee2088bd696ab 0x2ef2134c1f504d1)) (q (w 0x108c5704bb58826 0x2ef60db89e695c3 0x1a37bc6f7000d 0x1bc400346f98df2) (w 0x1bce37980068de3 0x81a003c6f5000d 0x1cdc10346f58e6a 0x1cde39c82068e6b)))))) (q (q (q (q (q (w 0x81a39cc73b040d 0x1d3414a42078e7a 0x10863c18420852b 0x1a6239dc7fb0d31) (w 0x200434c473d8ffe 0x1c8e40787228d33 0x1c3a38dc8050e35 0x1efc392470f8fde)) (q (w 0x1c463bf87108e4b 0x1c9a38ec77f0e39 0x201c3e147278efe 0x1d0640387408e9b) (w 0x1f123a3c8070e8d 0x20243a4477f9012 0x1e0e404878e8e93 0x1cd2378c8090de1))) (q (q (w 0x202421047359012 0x1bce3fe86f28843 0x1f1a39bc7fd0e6d 0x1f9c003478f8fce) (w 0x1ce63f38738800f 0x1c32384c7b50e11 0x1ed43c5470d8f6a 0x1e4e3da87928f17)) (q (w 0x1e1a37bc7b50ded 0x1dc43af47878f6a 0x1be63b886f88ebf 0x520fdc1fb0029) (w 0x80400a420d841a 0x7f60fe80148403 0x520ffc1ff0029 0x22fc00a420b8416)))) (q (q (q (w 0x1ed646980148ee3 0x523dfc88d0029 0x236c00a47c391be 0x1f1e43580148f8b) (w 0x523f3c8e30029 0x207c00a47ef91ae 0x36006821a802b 0x86a008c0110435)) (q (w 0x10540fc40138026 0x17442e241f98b92 0x170624a85c08437 0x2f1a2e2c1af1761) (w 0x10ac57047fb837e 0xd361a680128ffb 0xe923ffcacd0f31 0x52c5f7480194de))) (q (q (w 0x1fcc3998bbc900b 0x4400681fe900f 0x223c0aa8ba09013 0x203e0d681db1092) (w 0x191240fc3bd07f1 0x65a435c3fb0dfa 0x1bdc3ae488d8f5a 0x8741b648bf8626)) (q (w 0x235e0ae818691a7 0x65a400c8010e55 0x4fc0d348db95aa 0x19c23d48df810e) (w 0x28a2033c4b70962 0xa8c58e48e396d6 0x15a2570c64d0ca6 0x27543224bb18f5a))))) (q (q (q (q (w 0x1bea5dec4bb09c6 0x29cc2b34bc78792 0xf142bd814b0db6 0x21b44718b5497af) (w 0x23ac47f861f17ae 0x1b1447a88f108ca 0x10bc36386bb120a 0x2d5636188fd11f6)) (q (w 0x21242bd81231749 0x79c0f0886d111e 0x1a0460a4bef835a 0x612616ca291857) (w 0x30be0ad81a700b6 0x30b2618c3e10815 0x23ec2178b5511c6 0x12c41c68bbc96ab))) (q (q (w 0xc3447485d90d6a 0x2bfc40286971452 0x1b6c40a88110e02 0x23cc1e288ff0c3e) (w 0x15b461688fd08c2 0x21b448285210a56 0xfec47645218b26 0x19440d68bef058e)) (q (w 0x23fc3be84e10b76 0x159c30e861f0f66 0x52c479852117ae 0x15b42c9886d078a) (w 0x1b6a290c90511fa 0x52c5d085d98e06 0x223c42483c50af6 0x6b40f381e110da)))) (q (q (q (w 0xefc37e83fa8e07 0x23b44ea8bbd185b 0x1c0c4794bbd89c6 0x6b447f861f177a) (w 0x14842da85b716a2 0x2d54471890511fa 0x1aec47d842f0d86 0x1b1447a86c711d6)) (q (w 0x1c0e61384a68a43 0x179a5aac57b177d 0x2f8c1fd4bbd97a2 0x19042df8c10984f) (w 0x2b1c5a587e91772 0x1422608c61f0f32 0xd1c08b4105820a 0x6940c2818901f6))) (q (q (w 0x7e437c87ca9867 0x13a40f285b8986b 0x4fc0c44c378b2e 0x30ee16383fa9873) (w 0xc4a61ec23f0eb1 0x2e9c1d34c3f865a 0x4c00688b0974f 0x129a621c0111883)) (q (w 0x311604888db91b6 0x236a623c00b02e1 0x1c0a624c0910992 0x2e82381c4bb09d2) (w 0x6dc6244c4b8286 0x4c41b44c4982aa 0x4cc4584c4d863e 0x30cc0d4815b0202)))))))) (q (q (q (q (q (q (q (w 0x1a5c447808711d2 0x23cc6088703094e 0x125c24984bb0852 0x23c42328bd710da) (w 0x187c36388eb09aa 0x241429084e711fe 0x1c0e36188fd0d76 0x76c4478c491091)) (q (w 0x11945eb886d0e06 0x208447f88f10c3e 0x23f427484e709aa 0x1b1c47589050d86) (w 0x1762381c5210d76 0x6bc2e281970c0e 0xe3462645d9878a 0x313e2fa863a9823))) (q (q (w 0x304447689d307f5 0x2bc5a988210386 0x12d404385d9111e 0x1df40a5846511e2) (w 0xf1430f86db102a 0x1a5c4748bd713a7 0x21b462788ff0c3e 0x12342cb884911e6)) (q (w 0x23f447d85b90ada 0x274c4244b53920a 0x21b447f869711d2 0x23ec2b68597189e) (w 0x118447e88f3120a 0x280e1868a029823 0xefc5d483f9026a 0x208406088ed001e)))) (q (q (q (w 0x17644368c3703ce 0x1dcc474853d0ac2 0x1cb44ee86970f4a 0x223c0aa8123032e) (w 0x212404388f3035a 0x18741638c268ac3 0x17662fa864d0ca6 0x176447f89d31809)) (q (w 0x23b443683bf0af6 0x21242b081e103b6 0x10c460885b50a7e 0x23cc25a84b117da) (w 0x23f4230846511e2 0x15865a981ad120a 0x2f5c2ec861f11fd 0x1d624e9c3bf0af6))) (q (q (w 0x140c1ba837b06fe 0xe942b483f904c6 0x29bc5668773074e 0x223c39589dd02aa) (w 0x274c43681db101e 0x21245f788ed077e 0x2d4c0d6856111e6 0x24144758a290e06)) (q (w 0x195c47c86bb0d8e 0x148629086c311fa 0x14842b0c6c511e9 0x1c0e2ab8c2a8a43) (w 0x203e16383b70815 0x15924e9c77d07f1 0x1ec42b24b5394e6 0x301634988f297df))))) (q (q (q (q (w 0x309e2908c119202 0x1b623d6c7ad0ac9 0x2d4e1e2814b16a6 0x1b6440286610ac9) (w 0x6544ef83f88cc3 0x19043cb84a498a3 0x315601781fa98a7 0x1f8a50ec30d1439)) (q (w 0x6a2313c6270f0e 0x12ec2dc47e3814e 0x2d4e2bd8b5298af 0xbe414f83dd1881) (w 0x310647d840d0812 0x1034204829f0609 0x316e30f864098b3 0x199c32d8c1f1009))) (q (q (w 0x17d46074c1f8af6 0x15ec0a5866098bb 0x317e37e86468cc3 0xd8c2f14c6187fa) (w 0x50c2bd856498c7 0x62407e811698cb 0x66c4474c67831a 0x310e47d8c4298d3)) (q (w 0x1412635c1cd1505 0x8742f145058f42 0x166c2ce842e8f43 0x16760e983f88b37) (w 0x102a636c61f0da9 0x86c2f04c6f85fe 0x1144226864c98e3 0x194422a864e98e7)))) (q (q (q (w 0x31de17f865298eb 0x14401080f71869 0x129c2b385630c12 0x2b1c5348817094a) (w 0x8623285a50f6e 0x103261ac22b06d9 0x11aa63cc1e305fe 0x15625484a500aa)) (q (w 0x169a63dc6fb0fa5 0x169a63ec6d90f0a 0x1f0263fc3f914ae 0x178a4e9c3bf13a6) (w 0x652640c5e908a2 0x31aa641c1190e66 0x298c0ca4c6b877a 0x114c22c8a42990b))) (q (q (w 0x321e08383689487 0x2b82644cb230b71 0xd9a645c4230bee 0x2b542534c8d863a) (w 0x1eb63d6819495ab 0xfe2647c6fb0ff1 0x19cc3594c9186e2 0xfe436c83711927)) (q (w 0x1f043dc877d153a 0x17d42ec84bb0b52 0x129c3cb86448bb3 0x325e1c68406992b) (w 0xf142d487850db5 0xdc11a47858b0a 0x93a01bc5e30bc2 0x32661b7836d0672)))))) (q (q (q (q (q (w 0xff264dc1330466 0x17fc2174c9d86e2 0x32862fd85e0993f 0x328e2f0844f181d) (w 0x2f6a64ec77d1939 0x14ac5b94ca58246 0x32a62fa8c15194f 0x2766292849313b1)) (q (w 0x32ae21285ff16e5 0x310a656c62d0c99 0xefc1fc4caf84a6 0x32ce1df83fa9963) (w 0x1aca65ac5f51945 0x1d1265bc6870712 0x11545b94cb98dee 0x17ac2f04cbb884a))) (q (q (w 0x32fe18d836e997b 0x2fea660c3890d69 0x94c35c4cc38bfa 0x331631586010c9e) (w 0x1592663c425184d 0x30b43234cc994da 0x332e1df8a82985b 0x32b2666c035172d)) (q (w 0x1b0c6084cad9646 0x33063418cc0999f 0x1ac258bcb170db1 0x187c5f84cd18bf6) (w 0x17d447f4cd3898a 0x23f451485eb19a6 0x1eaa669c5730a7e 0x187c01047ab877e)))) (q (q (q (w 0x1762010c573098a 0x21240e98cd5877e 0x23ac359838d11da 0x28a460886c70cd2) (w 0x33662298c8a99af 0x335a66dc6810ab6 0x328c34b88e90ae6 0x23f429f802111fe)) (q (w 0x334c47788af0cae 0x333c48288f31822 0x158a010c4a111ee 0x2b1c53489d70a6e) (w 0x275e26285a50f6e 0x8660886bb0041 0x187c4eb853318a5 0x17ac2fa88ff098a))) (q (q (w 0x23aa4ebc57308ca 0x74c58b83bf0d8e 0xdc41c6884911da 0x304435886b90ce6) (w 0x23a44eb85731452 0x28a448288f30d2e 0x304401086bb11fa 0x17ca010cccf11ee)) (q (w 0x1fd43e7867d083e 0x107e14587390e6a 0x156a4ebca550fb9 0x16aa629c4230852) (w 0x842b04cd383a6 0x131462d40219822 0x335e03f80de8ac3 0x1934329862f195d))))) (q (q (q (q (w 0x21246248820995f 0x11940ed81e5111e 0x16d447588fd0b42 0x108c36386c30b76) (w 0x1482624c55f0a42 0x28a460880210bf6 0x337e1e8840699bb 0x3124226c44d0bc1)) (q (w 0x33743588cc70cd2 0x8460885210ab2 0x3042624c8f51452 0x31266248cdd8d8a) (w 0x1ae43418caf1915 0x23fc59185ff0d62 0x156466388fb1892 0x28a40108c110a42))) (q (q (w 0x32be3a686f49893 0x1564624867f19a1 0x28a460880210a42 0x19861e286608043) (w 0x312605781d7034d 0x5540a5888f10da 0x30bc6204cd1827e 0x223c476886d1042)) (q (w 0x71c0e885250a52 0x21242ad81bb03a6 0x10ba447c1ad11ee 0x2bc0d34c418c5a) (w 0x2a943c6846899c3 0x1e363de864488d3 0x1b62671c0650969 0xb7437d4ce58cea)))) (q (q (q (w 0xc9c3ac4ce785b2 0x8d6017823499d3 0x17ac675c2c70c85 0x107a676c6b3080e) (w 0xcd432086450486 0x107e0f184088487 0xf14476886d071a 0xedc36388eb077e)) (q (w 0x23a4269882110db 0x23e447986970486 0x2bfc4818657115e 0x2a7436d86d50f76) (w 0x241447e861f0f72 0x22be1c684088487 0x12d404380af18d1 0x15942b3853908c2))) (q (q (w 0x2054405873314d2 0x1a5c474886d0db6 0x23d436388eb19a2 0x21b601088f10d8a) (w 0x1fde3c387f70cf9 0x23f430f886d1205 0x134c41088f311fe 0x333c12185a50976)) (q (w 0x23fc60888f7120a 0x2d82121cc110d76 0x289c121486d891a 0x23e635d8c108487) (w 0x1fda47ecc8f0cf9 0x12d219ac3350a2a 0xcd436a451588ee 0x2f9c47b43358db6))))))) (q (q (q (q (q (q (w 0x11bc4f442438486 0x23fe247864c88df 0xe3435986810ab5 0x17d447b8cd511da) (w 0x223c0e98c1a93d3 0x33644f488f71092 0x23a436388eb0d86 0x304448288f30d2e)) (q (w 0x135c59f48498486 0x13742ff8ae0911f 0x135c57948eb885e 0x330436188eb1886) (w 0x23a42fa8c2b1986 0x212447988fb0d2e 0x90c608802111e2 0x27ac3e042439206))) (q (q (w 0x240e12986529093 0x90e60886bb0485 0x90a4f4c06b034d 0xd242044243944e) (w 0x289e1df86d893d7 0x102a47fc8ff15c1 0x17e45db4af383b2 0x19c2288ae0967f)) (q (w 0x137421186c50d86 0x19043de85aa96c3 0x15cc66e88f497cf 0x90e47b8243120a) (w 0x179a47ac2331825 0x328247bc2330872 0xe3c3594905886e 0x23e41214c138bfa)))) (q (q (q (w 0x306e3de86468487 0x238a634c4d31732 0x331c54385bb186e 0x79447d802111e2) (w 0x15645144c8f8486 0x301448085211943 0x331c54385b50486 0x23ec01088f10486)) (q (w 0x334609881a4999f 0x331c54388e30b75 0x165c47d802111e2 0x2ef2471c243199e) (w 0x76c51484370bf6 0x331c5438c2711c6 0x23ec01088f10486 0x29b41d348e3991e))) (q (q (w 0x168465085b49453 0x844788cc7150e 0x148421188e311f6 0x861218c051202) (w 0x82121c1230331 0x8660289010d8a 0xd9a290c44f00cd 0x290c03348e3861a)) (q (w 0x8247dc423089e 0x1a1c35a402191f2 0x290e34386ea91f3 0x1652536c52b085d) (w 0x2ef62dd85b90ab2 0x301621784990c99 0x2daa613c5f50bc1 0xe4c35c4c8f89aa))))) (q (q (q (q (w 0x331e30d86ce9943 0x1acc667c5270645 0x134c3c68b9899bb 0x16140e58c7c8f1b) (w 0x33be60d85aa98fb 0x1592678c0af0351 0x8c41614cf38296 0x332e2b98cca99eb)) (q (w 0x16aa67bc1591169 0x1f0467cc4a90a66 0x16145f54cfb8f3e 0xf2c2c28a8297d7) (w 0x33fe1c1891e99fb 0x34062b98a591965 0x212a681c1c71095 0x136423d4d05838a))) (q (q (w 0xf1436d44d98972 0x342612f82c09a0f 0x212616f88491731 0x32ca67bc15b19ed) (w 0x1bf45ad4d0b97c6 0x17c62f886a89a1b 0x1aa62aa838318fd 0x343e0a681510df1)) (q (w 0x34461be83c707f1 0xf1c1fc83310db1 0xb2416686f49a27 0xefc59b8cb29a2b) (w 0x53c0a986f69a2f 0x165c2c9842e9a33 0x31aa68ec5b51a37 0xdec1fc4c6b8aea)))) (q (q (q (w 0xb341034d1f8772 0x4445a4d218592 0x22d600689170026 0xb0a65ec5bf1979) (w 0x48c4254d238152 0x349e17882c09a4b 0x34a60ea82d11a01 0xb125aec52516b9)) (q (w 0x2daa695c2c31666 0xb0a696c557195a 0x76c0d34d2f85e2 0x412699c15d1a63) (w 0x29ac2b141058a3e 0x245c45a4d358b4e 0x34de27185b8916b 0x1022618c2f31861))) (q (q (w 0x2c41614d3987ba 0xf841ee88b49a77 0x62407e818c9a7b 0x96c22e8bcc81fb) (w 0x77420640e781ce 0xf441e788b49a7f 0x350e00781369a83 0x3026a2c14b1611)) (q (w 0x3c00582e105e6 0x35260a181969a8f 0x2d626a5c0c10969 0x2d061e28b091682) (w 0x2d626a6c21d056d 0x1ac2560c4d31582 0x1d5c15b4ca7994e 0x2d6c1338a0a8eaf)))))) (q (q (q (q (q (w 0x353e59b83fa9417 0x7c26a8c10303fd 0x1a46954d5385de 0xa1c5924d55858a) (w 0xb7c6868cb29aaf 0x3566117836c9a1b 0x356e0fe81fb0589 0x26826aec767074d)) (q (w 0x1b0c4d04d5f84ce 0x268c27288309ac3 0x4da6b1c2d305a2 0x1d9c1d14a17942e) (w 0x1f5e3eb860c9acb 0x16b26b3c16b034d 0x2d022d6cb5b0f7a 0xb544124d698b0a))) (q (q (w 0x35b657b89b69ad7 0xac26b7c49309f1 0xbd466f4d718e9e 0x35d604982b69ae7) (w 0x1c1e379870700e5 0xa0a6bbc3c51105 0xc42f4428380ca 0x4c45294d79805e)) (q (w 0x246a14d7b8266 0xe8c10e88e29a87 0x2a4438088e38562 0xd9c0998d509afb) (w 0x86c2f44d7f86da 0x2b8422884b69b03 0x17d42f1445189ba 0xb1c10e82b089bb)))) (q (q (q (w 0x16ec2c98a869b07 0x361e05d8b069b0b 0x31026c4c86d0b71 0x11c45b54c4195f2) (w 0x56c0d34d8b896a 0x51c085817a9b1b 0x51e2ff864c8217 0x2072503c2d3140d)) (q (w 0x20aa6c7c093013a 0x363e6c78899011e 0x2f9a6c8c4c90c8d 0xb4c5784be7898a) (w 0x22540df88269b27 0x50443b4d95928a 0x220a6cbc9271132 0x366649a88a70282))) (q (q (w 0x25f26cdc5850b4d 0x26326cec9110d2e 0x27444a4a97952e 0xbb44a74d9f927e) (w 0x343e14da19076 0x326d1c9b30022 0x20226d2c2e705c2 0xa026d3c2e705c2)) (q (w 0x22e26d4c2bf0532 0x36ae4988011001a 0x129a6d6c0b90351 0xafa3ffc5670ffe) (w 0x4400681fd03f6 0xafc0318c549b5f 0x4c6d54c558582 0xed436383209b57))))) (q (q (q (q (w 0x36be0098dae8643 0x228c00680110f7d 0x2d6c3cb84a69b63 0x4c6d8479788ca) (w 0x4c45e4db19146 0x36ce4a4800d0022 0x2c726dac0b91179 0x193c3298b1d892a)) (q (w 0x2cc05c820c9b6f 0x36d60598db49b73 0xb0c13880b903f9 0x22f26ddc2e5057e) (w 0x10ea6dec16502d2 0x170c2f44dbf9902 0x94c12682be9b83 0x3716083836e9b87))) (q (q (w 0x371e16282731a55 0x372626384d312e9 0x372e2b985751111 0x129a6e6cb230ca5) (w 0x18ac3274dcf958e 0x1bec3e581f89ba3 0x129623284a49ba7 0x6326eac465094d)) (q (w 0x375e2cb85b9092e 0x2e405680b30029 0xe441c9800c9bb3 0x377606281aa9bb7) (w 0x372c43d85851339 0x377e33a89be9b97 0x37862db8b850b41 0x2a1a6f1c6cb04fd)))) (q (q (q (w 0x40c1904de58d02 0x1d043e64321876a 0x37a60e188229bcf 0xb126f5c3cf0811) (w 0x17ac2f143b38766 0x61c24d80849bdb 0x174c60740858306 0x16826f7c5d1084e)) (q (w 0x2c022d0c423084a 0x16845c74b019b96 0x372e2df8dec8b43 0x22926f8c3930819) (w 0x7443c64df38c3e 0x35e467a4df58aaa 0x1b1c10d85e299eb 0x13bc2174df78d96))) (q (q (w 0xcc1614df989d2 0xb946d84dfb805a 0x10a427a4dfd85d6 0x380626285a89bff) (w 0x380e16180650501 0x94c126820f1b86 0xbdc17e8db09b87 0x381e1ea84069c0b)) (q (w 0x38262128b231915 0x193a705c6931151 0x52c6644e0d8bea 0x383e0e988429993) (w 0x1aca37fc6ff056d 0x13940f64e118726 0x3856232889c9c27 0x10ba70bc4650acd))))))))) (q (q (q (q (q (q (q (q (w 0x17d45544e1989e2 0x2dc05e8d509c37 0x3876161836706da 0x384e32884e11c25) (w 0x37862db852b1bc1 0x1abc12c84590c05 0x88c10283129c3f 0x3d437b87450eba)) (q (w 0xad41d183a7003e 0x1dcc4f987650562 0xe9a710c26707ee 0x27cc3b282b500a2) (w 0xfdc71087731c47 0x99c7114e2184ce 0x3896133860a9c47 0x210a713c5731139))) (q (q (w 0x178a714c869038e 0x1ac0b94e2b8bfa 0x138c05884b480d7 0xfb410a83ee9c5b) (w 0xfbe1c68cde87db 0x38be2cd83e90dd5 0x1ae2718c38d06cd 0x7ec6bf4e33871a)) (q (w 0x152e2a3854a9c6b 0x152c4328549134d 0x2806500897e9c6f 0x334271cc38b0819) (w 0x29b26e2c1311b8a 0x16ec5c285b708aa 0x38f657f8d909c77 0x38fe212842909ed)))) (q (q (q (w 0x39066538b730b6a 0x390e71b8a011315 0x25a2722c4651385 0xd9a723c8530a92) (w 0x152442f4e49867e 0x15244d24e4b9342 0x440fd4e4d90c6 0xb841f184069c9f)) (q (w 0x394e03282be9ca3 0xdb41b38103049d 0x164431c86ea9cab 0x170437545918852) (w 0xf746d845c18b6a 0x394c1614e5787c2 0xbec17a8db09ca7 0x13842798d8e9cb3))) (q (q (w 0x397636188a89cb7 0x149c6204e5f8d1a 0x310635c8db70d66 0xd9a093c1271085) (w 0xb0a1d6ce55075a 0x1142730c25704a2 0x73468044238846 0x398e3008db688a3)) (q (w 0x399629f86b91c85 0x10b42e9855b0d61 0x88a733c4270bae 0x1f3c3a08421000a) (w 0x172c11e85f30f9a 0x20740ea889e800b 0xbd445a4a339466 0x13144864e6985f6))))) (q (q (q (q (w 0xbe445a4e6b9236 0x37e41824e6d85e6 0x2744864e6f9646 0x3496692890e9ce3) (w 0x296a739c4c50b55 0x365252dc3bd039a 0x152c5004a339466 0x202600988088a97)) (q (w 0x312a500c4271955 0x114c47d4c4b835e 0x1ff621487fc91f7 0x326a282c4130a09) (w 0x173c3fb4c9b8016 0x11a620884688fef 0x33f2655c5d31c75 0x85c7174cfd839a))) (q (q (w 0x38be1078e629b2b 0x2f025bfc00916fd 0x7745bf4bc1842e 0x307e1e28c1e96ff) (w 0x36aa354c1d30d51 0x8b464c4dab9262 0x398e1788dcc9c77 0x21273ac0330351)) (q (w 0x3c1ee811102b2 0x27c42e18c0c810b 0x303624a84f48223 0x169a623c009188d) (w 0xf7c2034e7794aa 0xa741404e79870e 0x227273dc2bf1ca6 0xe1c2034e7d8d8a)))) (q (q (q (w 0xe2c1c38dae9cff 0x3a0e5b58c289d03 0x2e8a742c46517ad 0x1e144c64ba38262) (w 0x310a743c87912fe 0x193a744c38b070e 0xda2745c5d30baa 0xb41b64e8d8676)) (q (w 0x3a460ac8cd09d1f 0x4c4749c31f06dd 0x182a6dacdb51d2b 0x71c4394e978c3e) (w 0x31560348c549d33 0x180a74dc6170435 0x4d2301c5e31902 0x7a440e4e9d8012))) (q (q (w 0x2e8c0094e9f913e 0x4c46438cd09747 0x3a8e0598d8c9d43 0x2f7a752c575105d) (w 0x31ec2f94bdf83b2 0x3a9e0ec8d3898f7 0x38d2754c05d16fd 0x8b40fd4e358266)) (q (w 0x4cc6ad4eab9afe 0xd243594ead8262 0x20c4264896c9d5f 0x28d60568a349d63) (w 0x3ace05e80b70f7d 0xd9a596c0bd1659 0x7444214eb59aa2 0x1acc19f83689d6f)))))) (q (q (q (q (q (w 0x16c435e85c09d73 0x16c61ef84090b66 0xc642e0c22f06cd 0x3af60098d5a9d77) (w 0xb841738da50022 0x4400987e69d7f 0x3b0e4db8ec1801a 0x321a6dfcdbf0bd1)) (q (w 0x3ab455a8c878262 0xc2a762c0bf1d56 0x19bc10d4ec79812 0x3b2e09881aa9d93) (w 0x15a2766c61f0f19 0x2c0c2ad4ecf88ca 0x36fc3258b629da3 0x1194307464b8bc6))) (q (q (w 0x193424e8ae09da7 0x3b562b98952893b 0x64e0c9846515a9 0xfba22ec45d008d) (w 0x378c1da4ad585ea 0xaaa6f1c00f0202 0x802041c6370106 0x174400680110026)) (q (w 0x3b6618a88089daf 0x4476dc01303f5 0x3b7e1708cde9dbb 0x3b8641d84c912ed) (w 0x3b8e443857b1335 0x2d6a772c7390edd 0x2d6a377cb590dde 0xc541da4ee795fe)))) (q (q (q (w 0xbe476c4ee987ae 0x5841da4eeb85e6 0x8a476c83689ddb 0x1ef45ad42298066) (w 0x1b2c10d4eef8b52 0x1efe03187be9de3 0x1ae2747c02f1d1d 0xc8a779c45508a6)) (q (w 0xb1277ac31d062a 0x4041b44ef7845a 0x1efa77cc31b076a 0xb5440e47bf805a) (w 0xdb41158ed89df7 0x1a4c44d4efd86d2 0x3c0666e8e329dff 0x1b0c4524f038c02))) (q (q (w 0x1ae2783c8a91e0b 0x17f4784c6b3199e 0x12ec3774f0b8726 0x34ac036864a9e1b) (w 0x36fc05f8ae30586 0x192e10d8c9b045e 0x3c3e232814b0ffd 0x1acc70883911dad)) (q (w 0xe241c78ed69c23 0x4c409988469e23 0x4400988469e27 0x3c5642e800d10ba) (w 0x1fba78bc53b0331 0x26ac0098011001a 0xad43a783f69e33 0x4c00681fc8e9f))))) (q (q (q (q (w 0x4400688c29e37 0xd9a78ec9710026 0x50443d4f1f862e 0x3c8e0cb8a231e43) (w 0x28ba792c5f50d65 0x39a23ebc2670fae 0x17d401b4f2786ce 0x7ec34a8f269e53)) (q (w 0x4c008800d1b46 0x175c33f86871012 0x101c17a8bf51e4a 0x324e2f58c9297eb) (w 0x4c35d86951b45 0xf7c1f1869b1ada 0xd9c45a4f2797ea 0x4c00681fb1e4e))) (q (q (w 0x1a6c6b680111012 0x3c9e5fa83df07c6 0x2cfa795c1411101 0x2fd430086b30dd2) (w 0x19fc35946e99e4e 0x2c3e1338b0e967f 0x2fd64b68465131d 0x22d2793c1551e41)) (q (w 0x343e1838d0d2a 0x175435d80110026 0x1ba41c983910c66 0xe341568f289e5b) (w 0x1ba41c883931dae 0xbbc7458dae9e5f 0xe4c1c88f2f1886 0x1a544874c438dd2)))) (q (q (q (w 0x24c4bb4f2f9312 0x4b409088549e63 0x1d863b083a89e67 0x3cd648382671231) (w 0x3cb462182f51c19 0x1f0c34687e69887 0xd140088013001a 0x193c37582f50bae)) (q (w 0x3cb635d8c43176e 0x86c7608387006d 0x3cde10d80369d83 0x3ce6009868d1b45) (w 0x3b067608f37070e 0x44009800d119d 0x72c0e388189e77 0x94c1778ec09e7b))) (q (q (w 0x9342f14f3f8baa 0x247a760c21b1d82 0x24727a0c9cb0d2a 0x3d067a0868d0d22) (w 0xb027a1c68d10c5 0x1a344d34f458502 0x3a047a049a7934a 0x21a2740c5d51d82)) (q (w 0x266a760c14b02aa 0x21c27a3c9990d1a 0x48c4944f498286 0x34927a5c84d1126) (w 0x3cfc7404d259e66 0x1af46218f2d0c66 0x1b943274e818d76 0x2efa1ffc3ff1e5b))))))) (q (q (q (q (q (q (w 0x264c43f8751159a 0x2b3c72d8595056a 0x2efe2b684ed0b32 0x3cce0db81bb1061) (w 0x3cfe15a8a111445 0x23c41a8f391079 0x2efc7998f471e7e 0x1aec35f8c431cb2)) (q (w 0x99c78a82ff058e 0x1b046d586bd1e32 0x4400a4bbf85ea 0x21c63181a89e73) (w 0x3cee4cf8f3a98c7 0x318c2d28aab0569 0x318e25d856d0aaa 0x11940a580930ffd))) (q (q (w 0x16544c9887f106a 0x3cec2768599159e 0x99c5df8ec318c6 0x3a2478c8dab1e2a) (w 0x1afc3608c43070e 0x15b435d86bd0436 0xbfc20182c7176e 0x12ec32782f505de)) (q (w 0xffc74086e30c9a 0x2edc32782ef006e 0x86c1ff8e810dc6 0x101a1ffc6bb0d7a) (w 0x1022276c3ff1e5a 0x4c6d147ff87be 0x396c5be83a6959f 0x129a5bec2671d82)))) (q (q (q (w 0x3cda530c2b514c2 0xbbc17d86bb0d7a 0x11843064bb789da 0x24dc3468938977f) (w 0x23c5238d4898c7 0x7840f3889310e2 0x36ac1ef8409035a 0x288c53f4da3904a)) (q (w 0x1d5453787310752 0x261253fc2b70ea2 0x99c4df8e818d26 0x3a263a88a6f0752) (w 0x99c41b808f1149 0x29fc74482b11e5b 0x368c0d681e71d82 0x1af410d85e3043a))) (q (q (w 0xbd417780210d76 0x13b416382fb05fe 0x193253fc6c107fe 0xf7c3728f1916fa) (w 0x10245bec3b707ca 0x178c10e8da314fe 0x8435d86bd0436 0xbec17f82f505de)) (q (w 0x1b041ff84ed058e 0x16dc2708ca294ff 0x102437286e70c9a 0x1af410d83ff03c2) (w 0x1af45be46e58d76 0xbbc01082f5058e 0x1bfa373c4ed05f6 0x1bfe25d84e11cb6))))) (q (q (q (q (w 0x157409a85290699 0x1b8c36e85b5089e 0x6b437f864d0baa 0xda408c86e70812) (w 0x368c3728a7f061a 0x178410e82330862 0x1af410d8c430bc6 0xbd417f82c70d76)) (q (w 0x13b417d82ef0042 0xe9a1a6c6c107fe 0x1b761db83e51e42 0x10240d681e71e45) (w 0x1d5453787310dba 0x22740478a2f0ea2 0x24ac41782670dca 0x1b04010834d132a))) (q (q (w 0xb1c1ff86bd0d7e 0xd3627682ef05fe 0x269a36ec08f1e7d 0x1aec6218bb7069a) (w 0x1b963498968869b 0x1e8415846e792ee 0x99c3b48a850dff 0xac473b87548f43)) (q (w 0x102410e81ad1cca 0xe9c18683b706ce 0x99c2d187a10752 0x221c34688848f43) (w 0x1e863d08575134f 0xdc3d0814b134d 0x26fc34689c08f43 0x1af410d8c430f42)))) (q (q (q (w 0x8417d82c70d76 0x2f7c27682ef069a 0x1aec6218c6307fe 0x1afc6218f470d82) (w 0x6fc36e43ff8d76 0x20ec45487a184ce 0x1e8445549a7937e 0x269c34689c1107a)) (q (w 0x3d1c63182ff058e 0xbbc1a6802107fe 0x1b0435f86bb09da 0x194a1a6cc430d7a) (w 0x2744fc43ff89ca 0x12aa3d0ce0109db 0x77420549a7813a 0x2df601681a494ff))) (q (q (w 0x21625dbc2d307f5 0x6e41fc4c638372 0x8f42f9437586ea 0x396e2fe8ca09b47) (w 0x2922744c09d12d9 0x23c5784f21813a 0x24142174f2385a2 0x19f43af87f89e6f)) (q (w 0x25f23afc32d0626 0x3d1e4c687f98d7e 0x1a5634a86971311 0x3d362eb85d30d61) (w 0x3d3e5ab89d51299 0x1b7e2db86df1bc1 0xc0a5f1cbe3146d 0x187c7124de184a6)))))) (q (q (q (q (q (w 0x2464361891c9ea3 0x3d56176840a9ea7 0x102a7abce531afd 0x8545b74f5985e6) (w 0x28a6514856696df 0x3d1a7adca8906dd 0x21e452d85750b0a 0x26327a3c4bb0312)) (q (w 0x21e43be859b1966 0x15b42d48a5b0f82 0x23c0cb4a5b9306 0x69a7afc1551ebb) (w 0x99c36e4f6183c2 0x3d8e047889a8dbb 0x1e1a7b2cd7b0349 0xf1c5e34f678afa))) (q (q (w 0x3da6029826c978f 0x3dae17182e9118d 0x3db62c0857d0f11 0x3da61588f69056d) (w 0xac27b3c5811ecd 0x195c72a4d659aca 0x19d433d8dd29edf 0x91c63d46758dae)) (q (w 0xad400f82229ba7 0x11242d54f718562 0x226a7b9c4cf0c82 0x5746244f759a4a) (w 0x15f42628b349eef 0x2d6c7b985730b02 0x2a7457f8a5516b2 0xfec3ba87790ef6)))) (q (q (q (w 0x5845294b358c3e 0x196c07b850482c3 0x2f3c2b186d90a22 0x25a4239897d0ae6) (w 0x11844c084cf098a 0x1dd454e877314d2 0x196e0dc885488e7 0x1bd47bcc7411ee1)) (q (w 0x3df60558b069ef7 0x34aa7bfcb2112fd 0x2b40d34f8195ca 0x3e1613d82c09f07) (w 0x16a25b7cb6f0501 0x2dc1604f878ae6 0x3e2e6bc8dbe9f13 0x21527c6c6f91ed9))) (q (q (w 0x56c5c146a98d52 0x3e4634f86d89f1f 0x2c5c40986a71ced 0x1a7c63f4f938db2) (w 0x2dba34fcf930d42 0x2152350c2bf1ca6 0x5443764c7f86ea 0x38ae1138e2a9f27)) (q (w 0x36da7cac14110f1 0x2b647cbce0d053a 0x13cc3284f99930e 0xb944634f9b905a) (w 0x138c2dd4f9d85d6 0xd6432d89e69f3f 0x1dcc4ee8765074a 0x5541df890f18fe))))) (q (q (q (q (w 0x226c4a086c512fa 0x3e86364897c98ff 0x31fe4948c7f1e5d 0x3cbe09f8d311725) (w 0x36427d1c5d9130d 0x73c42a4fa585be 0x2b47d4c82d1f4f 0x3eb60348a529f57)) (q (w 0x21e47d7c1c510a9 0xb046fd8fac9f63 0xaec2f34fad8202 0x132456c89870ca6) (w 0x129c51684310976 0x20b44b484650956 0x25f404380ad017e 0x2d647d142bb958e))) (q (q (w 0x181c2b34fa38ae6 0x285c0d44fb38db6 0x3ecc2bd887903b6 0xe9c12f82c50462) (w 0x28b47d1897f1e5e 0x1d945348a9d0576 0xefc1fc87730eea 0x25044878b2912fa)) (q (w 0xaee36189850d8a 0x2bfc4bf8c5716b5 0x2f8c3bc856d0ae6 0x285e30f83bf146e) (w 0x20b417889871652 0x69c7d682c71f4e 0xaec0d68fab0352 0x1b14361897d130a)))) (q (q (q (w 0x31fc4948941121e 0x279a15dc90f0d2a 0x1c0c5914b299a4a 0x3e8e1f088c698ff) (w 0x3422188c3110751 0x34260cb83a7010e 0x120c222851d0fed 0x1b6c2d4817b0db2)) (q (w 0x1bba7dac5850b4e 0xbb44c3882d09a6 0x34227dbc2c705de 0x30527dcc7330e02) (w 0x28b429f89870ce6 0x20542d38b590db2 0x15cc7db8fb90f82 0x201c3214fb782aa))) (q (q (w 0x1acc2f588551a4a 0x187c51686830722 0xb844c3882d118e 0xb1c17782e705da) (w 0x3eee2708bba900f 0x102c5468df11f45 0x261a7dfc1e71f7b 0x15ec4b48b591f76)) (q (w 0x28b47df887916aa 0x201c7dc87b3102a 0x5544c28fb712fe 0x201e36186c512fa) (w 0x187430f8c21130d 0x12ec5168691066a 0x169c2d48463088a 0x26044ab8573179e)))))))) (q (q (q (q (q (q (q (w 0xe445164335921e 0xb9c17088c71f6f 0x25fc0f3840b0812 0x2b3454e87b7066a) (w 0x21e4594872b13ba 0x55440383b7078a 0x1b14361897d130a 0x226c15d89290cae)) (q (w 0x201e1ee8fa2866b 0x79c205840d1b86 0x243c19a86949653 0x3e8e0dd8854866b) (w 0xe9c7ddca710335 0x3f0e0db88549f83 0x2ca27e2c2ed105a 0x21540d788790d86))) (q (q (w 0x226c7e28fa312fe 0x243c34a83350576 0x1a0c1c886b4866b 0x25fc3c68a2d0a7e) (w 0x4dc0198d2a9653 0x36e47b08a4102b6 0x3c327d1c1e1010a 0x11944b48b63078a)) (q (w 0x21e42bd8bd708c2 0x261430f8b291f46 0x24a436286c312fa 0xbb441682c7066a) (w 0x261c17382e1118e 0x3e1a594c2bb05de 0xe447534f0d89a6 0x243c59486949f0f)))) (q (q (q (w 0x201c1c98a2c9653 0x3c3a7e2c40b081a 0x21c05f8969098e 0x134c30f8e869e1f) (w 0x261478782c11f32 0x161436286c312fa 0x20b443c8a2d0d2a 0x7840ee81d912fe)) (q (w 0xaec49486d1121e 0x2c6a787cb29066a 0x1e6c40584a716b2 0x11942b387af14d2) (w 0x15ec04380bf12d2 0x21e45c982a7168e 0x26146e18807118e 0x24a436286c312fa))) (q (q (w 0x10345468695076e 0x243c5948f0f0816 0x3f1258dc3350576 0x2b44164b29835a) (w 0x21e41f881c3168e 0x25fa594c8551652 0x70c0e888791f46 0x2c6c19a86c310aa)) (q (w 0xb8446382ed105a 0x243c34a82bb05ce 0x102c5468b289e1f 0xcd458d81ad1e1e) (w 0x16ea15dc6d10576 0xbc47d643359bf2 0x3e9c0d381a9105a 0x1b0c4c24b1b9f56))))) (q (q (q (q (w 0x3c3e3628b929653 0x3ac00e84450f01 0x1b64242804b0a3a 0x65c0ca85a70b52) (w 0x2954405817d02f6 0x1dac3b287250e62 0xf140a08585074a 0x5542b98c84803b)) (q (w 0x3ae362897c8097 0x6bc42a448582aa 0x37c45164f9990f2 0x5ec0868fb49f47) (w 0x1d943928a551016 0x74442a410d8ed6 0xfa44634725905a 0x1d9468443e787ce))) (q (q (w 0x1aec4c64d0993ba 0x3f162ba8cf29f6b 0x1a527e3c633118d 0xaee15d890f1f6a) (w 0x3ed664485570b6d 0x3eb60d48fad034d 0xe927e4c5290319 0x12d27e5c3f906a2)) (q (w 0x370a6b7c9db1ade 0x37467e382591ba2 0x30827e3c3e3118d 0x1b5c4fa861d0976) (w 0x3c9435c86730a7e 0xe8a7e6c98715b2 0x30527e7c2b106ae 0x1b5c4fa86730a7e)))) (q (q (q (w 0x3834329861d0976 0x2f027e8c98715b2 0x310435c8fd38a4e 0x261c56c8e0d1e4a) (w 0x99c5944fd59306 0x2b643818dcc9faf 0x1a527ecc983130e 0x3f3a7edc90f0d86)) (q (w 0x35927eec9f30eca 0x1dcc51b835106a6 0xe521a9c3bf1fba 0x2b647178db7042a) (w 0xb1c1698fd5130e 0x3f6c4c2826706a6 0x23cc4878929145a 0x35964a0898d0576))) (q (q (w 0x194457c8499085d 0x3f7e0fc8e249fb7 0x19527f0c6c31311 0x2dac24c849b01ce) (w 0x77c27985bb0b72 0xb4c1688987105a 0x2152073c983058e 0x1dac51ec731147a)) (q (w 0x28f651e87549fc7 0xae41ab8fe30745 0x2b641ff4fe3947a 0x1e4c2334fe5930e) (w 0x12042b987938f92 0x3d443068b5903f2 0x1da43b287db1016 0xb2c167830f0746)))))) (q (q (q (q (q (w 0x255c1638fe50c3e 0x3f9e4b488c51302 0x121c2b9879303f1 0xa5436d8e250c1a) (w 0x31ea14ac80b0c4a 0x2d6c3218325099e 0xbcc4c388c70c3e 0x23144c082ff05f2)) (q (w 0x3d446e586428f27 0xa543c98fe50c3e 0x87410f87690fb6 0x195c34d82b11f9e) (w 0xa567ee87e912d2 0x1d445378485074d 0x23c4168fe7052a 0x3f8c04a8099013a))) (q (q (w 0xaec47986c3130a 0x195c6b28929131a 0x5347c94295921e 0x372c7dd83a89b97) (w 0xd6c1ab821f0dea 0xd640cd42218442 0x28f415c439d873a 0x23144c089570442)) (q (w 0xf041e1890f11e6 0x372c3b0835c947b 0xb3c69286f5061e 0xb1c2028fe506e2) (w 0x23144c089570562 0x3d447f2430f921e 0x1da457f87db0f26 0x1d346e581f90752)))) (q (q (q (w 0xd5c10f82af0dea 0x1a6c462898112ae 0x20b404e89690132 0xbfc7f2421f811e) (w 0x343c18842af930e 0x7e43e487cb0dee 0x29bc5a582af1ea2 0x78c10f830f0ea2)) (q (w 0x2740478969105a 0x261451e80950132 0xf0c1e088790d86 0x255c14a83b7078a) (w 0xaec479890f118a 0x195c6b28929131a 0xaec47989291fae 0x372c37a421f92fe))) (q (q (w 0x28b410f8694852b 0xae210fc89b121e 0x3f043b4835b150a 0xe741d442af874e) (w 0x1d443aa8a6f0e62 0xf0c1e082210572 0x12345b54221855e 0x138c7cf84b50b72)) (q (w 0x23c4b4882d03d2 0x255c1108087013a 0x243c46289831302 0x28b47eb889b090a) (w 0x359410f898d11e6 0x243c34a89290576 0x231c1c88408843f 0x3ef417d82f5100e))))) (q (q (q (q (w 0x15cc5ac89870443 0x3c3a157c97d1726 0xb1c7ee430f83b2 0x2e4c1578fbd1016) (w 0x243c18789850d8a 0x15b40e88eee855f 0x261c0c4882d09a6 0x231c17a82a105e6)) (q (w 0xb1c1c8839310aa 0xf14205840910f2 0x261413382af076e 0x24a409f830f0d86) (w 0x359410f82bb11e6 0xabe516898d12fe 0x2ca2086c5850219 0x21541e2810d1612))) (q (q (w 0x255c0d681d910f2 0x15cc36c410d8cae 0xbd47088036861f 0x261c56c8e0d05f6) (w 0x1b6c5ac86730c3a 0xb1c15a40378db2 0x21e45cd8fbd010e 0xdc2b9858512fa)) (q (w 0x2a1440586c3130a 0x23cc1d387690eca 0x25f2188c8f31fae 0x21c52a8b9b1e1a) (w 0x7445ad8a0b0fe2 0x1b0c41684d3130a 0x231c17a82f3130e 0xb1c1c8839310aa)))) (q (q (q (w 0xf14205840910f2 0xabc0868311076e 0x263415d88f31252 0x1a6c4bf8d65043e) (w 0x1874706410d945a 0x243c0868694855f 0xc465b585ba821b 0xd6e2c98597150e)) (q (w 0xa94416802901bd 0x2e2c58c82d5026e 0x102c2068fd91482 0xae416380871f7e) (w 0x261413381e10562 0x4346b28a2d0d86 0xaec4798929043e 0xd7616a8b5a8053))) (q (q (w 0x139c2748987105a 0x16dc2dc8b6b0976 0x2bfc40580370ada 0x23cc4c187690eca) (w 0x350c27480c4873b 0x16dc2dc8b6b191e 0x1d4454e80370ada 0x3d845a78029005a)) (q (w 0xe9c1d1813f06ae 0x7844c68983073a 0x28b4361898504ce 0x87c0868d65121e) (w 0xde15d88f31252 0x16e42dd859716d5 0x4fc1ab83a8873b 0x2a443808f610052))))))) (q (q (q (q (q (q (w 0x2d6c50587f3010e 0x8844c3839d0976 0xf142058879058e 0x26141338037076e) (w 0x243c4c18a2d0d86 0x24a44c682bb11e6 0x87c0868d6503c2 0xde16a882c8053)) (q (w 0xa648780290d29 0xa2086c631085d 0x1a1444740298d76 0x243c0148694843f) (w 0x8861ef8fc68053 0xaee04c80950ded 0x191432184470be5 0x16e21abc28b0522))) (q (q (w 0x3f6a1e1c1df09e6 0x1fa46c844858a4a 0x1d3627086528b2f 0x3f43758687022d) (w 0x155c6eb8497092a 0x76c1ce85b716d6 0xedc1de88790b32 0x16542db40fd9306)) (q (w 0x1e4e50882b48ec3 0x1aa251ec25f1a2d 0x25fc362897d0ae6 0x1aa64c58929077e) (w 0x26326b2c4651451 0x1a344c546a98d52 0x1aa63548dd79312 0x3482708c5c31b7d)))) (q (q (q (w 0x3ecc1d34eef9ece 0x29a47c9ca9d1e1f 0x3ece3b987750eca 0xdc4163822f1c39) (w 0x5547d983f91966 0x1b144c2897d0ae6 0x24a44c683bf0d86 0x3876014897f0382)) (q (w 0x5542b98fb31651 0x1ecc2328c1c9f7b 0x5543618fb9130a 0x3ef465982c71252) (w 0x24a44c683bf0ae6 0x38744b4897f0382 0xbc43284e1d81d6 0x12ec263861d105a))) (q (q (w 0x38042d486db130e 0x1dec52a8775153a 0xe241c788c69f73 0x3efe64986d69f7b) (w 0x335270ece1d1135 0x25fc0e08fc78ae6 0x2634354889b01d6 0x2cd430640eb9252)) (q (w 0x205c133861f1c46 0xefc16983fb0ee6 0x261c7e7cb29166b 0x26344c0895701d6) (w 0x25fc44d81c11252 0x3f52075ce1d11e6 0x32cc1b882c705a6 0x3e43af4e1d87f2))))) (q (q (q (q (w 0x194c31a8c9e9faf 0x13ac70c46358ca2 0x3f5231ac63509d7 0x99c1d14c9f86e2) (w 0x1b147e3897c9c33 0x1aa4494898d12fe 0xe8c07a8ce89fb3 0x2c847ec4ce9874e)) (q (w 0x2d645944fd992fe 0x231a594c775153a 0x376411282c104e2 0x3aec6268f571d56) (w 0x32cc1b882c705be 0x24a41df8b2907f2 0x25f42b98fd9130e 0x25fc01480eb0d8a))) (q (q (w 0x3f3c47940eb931a 0x24a44c0895701d6 0x3f644c3898d12fe 0x3f32075c97f1642) (w 0x1dd43bd8a9d14aa 0xb941fd8fbd0583 0x26341df897f058e 0x18fc01486a91252)) (q (w 0x2a7452a8fd09653 0xefc4bf87750ef6 0xfe27e7c63f1bb3 0xefc5948fcf193e) (w 0x23cc3548929131a 0x8bc3244b298c7e 0xbac7de8ba31d56 0xa4354898305ca)))) (q (q (q (w 0x3f3e3178e0c993f 0x2e8c6dc8f851d55 0x3ef47ab8225118e 0x1aa44c18c9f1f9e) (w 0x192c0144c9f8052 0x2ca444d8c9f01d6 0x3c347d0464b91e6 0x2a044bf82e3105a)) (q (w 0xfe4139877b14aa 0x26341df83711f7a 0xa447986a91252 0x279a540c64b130e) (w 0x97c5714b298232 0x29341d18c9f810e 0x35641b38119061a 0xfec3b98765045e))) (q (q (w 0xa4494898d077e 0x3c7c6fd8a529b73 0x8bc6ac8e551ca6 0x3ac5408db9058e) (w 0x392540c02911e6 0x2b40eb82e300fe 0x16a441688790976 0x2a7452a8f0d0cc2)) (q (w 0x1dd43bd876514d2 0xdc47de83f90ee6 0x1aa449483bf0052 0x25fc2b980eb1312) (w 0x11dc7624db9931a 0x3ee425d896916c6 0x24a41df83fb1a02 0xa4364897d0ae6)))))) (q (q (q (q (q (w 0x3d5a23bc98d12fe 0x36e423b82c7045e 0x2a0444d86c912fa 0x192c4c388f30052) (w 0x17ac673864288ef 0x3dcc52587890cf2 0x29542c0857d0dae 0x1dec5f28a9d15fe)) (q (w 0xfe442a87750ef2 0x23144c0895706e2 0x26240148929077e 0x2a062f58a4a8cf3) (w 0xfec3bc8aff0c86 0x23cc0148929077e 0x261430f80eb0436 0x192c4c3898d08ee))) (q (q (w 0x394c6fd8d5097cb 0x36e61178d5906ce 0xa4479897f0cf2 0x261430f80eb0436) (w 0x2f94163898d08ee 0x335223bc64b130e 0x50443c81890ada 0x7bc0478197027e)) (q (w 0xbdc14f82a1105a 0x11dc35480291f7a 0xfec3b989dd1136 0x24a44c683bf058e) (w 0x29547e6894112fe 0xfec3ba877b153a 0x26341df897f058e 0x226c4a086a91252)))) (q (q (q (w 0x3f3c7de464b930e 0x192c7ea86a90052 0x192e4a086a9130e 0x25407984cb16f5) (w 0x307470083a50132 0x55451189e71a02 0x29a43b289dd0ae6 0xfec3bd8a550ee6)) (q (w 0x192c7d083bf05a6 0x26344bf88c50c0a 0x226c4a084771252 0x19e6047882c8c97) (w 0x27cc16382f7145e 0x3ef41fc87731bb2 0x26341df802906e2 0x2dee4c386a91252))) (q (q (w 0xefc4bf82c107f5 0x2f961638fd48583 0x1aa44c68b7b0582 0x2cd423b8929130a) (w 0x255c44d864b130a 0x26344bf89291302 0x12d2160c94108ee 0x11cc416864b815e)) (q (w 0x131426584d312d2 0xb4c1fd8d010976 0x25f42b98cd5130e 0x11dc4bf83bf0d92) (w 0x11ce49486a9131a 0xd8c15c80870355 0x2b6409f85e3043a 0x1dcc4f98765074e))))) (q (q (q (q (w 0xa41df837107f2 0x3ac10d86a9131a 0x24a4239898504ce 0x2b6437f4b7b88ee) (w 0xefc1fd877313e6 0x1aa44c68b7b17ca 0x261413380eb0436 0x2cd423b892908e6)) (q (w 0x11dc1608473130a 0x25fc494898112ae 0x25045908941131a 0x327c1d340eb92fe) (w 0x11ce0aa8a230583 0x1d944f38a1d0749 0x5541fd877313ba 0x1aa6346898888ef))) (q (q (w 0x2dee4c58a1d8d76 0x15d43fc4be581d6 0xfe43bd8a550b52 0x12ec6ca8879077a) (w 0x193c3288c750d5a 0xe247de8f9d1ba2 0x1fe6014892906e2 0x261c7ce8ad9196d)) (q (w 0x2f943fc8db90052 0x25044bf8029130e 0x2a0432347f981d6 0x1de4269821b15fe) (w 0x3dac1fe882d0d76 0x296a60ec029058e 0x2c441682df09a6 0x35e43568dbf0dd6)))) (q (q (q (w 0x1aec10d8a4b1902 0xb0c15f8e7b0532 0xe247de822f183a 0x296e014892906e2) (w 0x14fc2f58c691059 0x3aec39f8b3f1ed6 0x27647a34c1d858e 0x1a402f8ae501ba)) (q (w 0x1ad46a880b115c6 0xcec01a843b0616 0x32042f482150d0e 0x307410d8e551812) (w 0x35646dc8367058e 0x2f9435e8a5b045e 0x260c47987f90c7e 0x25044bf80291252))) (q (q (w 0x96460347f981d6 0x296e35e80ea84b3 0x1dcc1c0876519d1 0xe0613383fb1c42) (w 0x974603c77d1921 0x16fc71280430fbe 0x179c30e8bad0876 0x193c32983ff0bc6)) (q (w 0x194a021c5f90456 0x190a12ec5f709e2 0x38843118c1d8d4a 0x1de43468aff0702) (w 0x1a6263ac2d307f6 0x178c37c821b0cae 0xe8c10e801f01ea 0x1d9471182b1074e)))))))))) (q (q (q (q (w 0xfec595877313e6 0x10c4634c9184ce 0xb44706882d0c66 0x23144ab8c91058e) (w 0x32dc34d834f1252 0x10e4c280290bea 0x31cc607821f1b29 0x178446386331842)) (q (w 0x21e435d821b1812 0x32dc35e8043077a 0xa449489830bea 0x21e40a5846698e7) (w 0xf9c3078621098a 0x17f433286430c8e 0x1e44648873d0bd6 0x7c07a86f70de6))) (q (q (w 0x2bfc15883a70746 0x27cc3b288171c46 0xfec59587730ef2 0xd3c4628957076e) (w 0x99c16980290d36 0x238a1f3c929130a 0xfec3b989f30eca 0x24a44c2826705a6)) (q (w 0x25a2471c0291f7a 0x12542478087096a 0x187431c8a0717ce 0x1ad42cd853f0dd6) (w 0x32dc34385eb0bf6 0x1aec10d8c09118e 0x3ef447183bd10f2 0xf9c4c282671306)))) (w 0x25fc0148c73130e 0x3e79252 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,20771215915279992755492794126762762269),(16,1425454),(20,12483739734),(21,13423141001),(27,648580474520084527),(33,42041886283447101705095350181096185888),(37,309514329630138465305336471574),(42,827043686533867342118183862342),(51,8634058125577939419334),(53,8043694749126906568850),(65,343044507442768502263795587876567878074506),(66,477899565403894972799394144400),(115,75263934021963459538067503),(117,1135030264286101590),(126,626472923812424382558495023163),(130,119861331779735),(133,703177750965524787600633831443),(134,9335137999114659856584),(136,1094503917638238408),(147,711616573571579927),(163,1121528814205796553),(176,6899789433930282745942),(201,2170443156859309796560849382588430),(252,23757471843),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,16242262243),(271,76473745672688417816322255),(272,1139516821281767510),(273,1324087979945549830),(276,68915671629080378624761991),(282,819750800968704143),(289,10551929440923711381518),(295,1089973376486105234),(300,124257230577833),(302,132504641470609),(308,2170465435547780508135207559380998),(310,10994736881380184383498),(316,1058448728514674830),(318,837765199746654346),(319,1053937981860438154),(320,1053944578930204810),(321,1053944579064422543),(330,16616688732437931716369072554770653190),(343,136905372336237),(349,122406174417886809864421391),(352,94907429136242292008632335),(387,1080969475564880016),(388,7711671377345536802966),(391,14020088509750865256508),(392,9187505493131415617696),(393,11289920813158069854226),(400,56826413423925238221193367),(401,1135041812513849524),(410,8412728726289198088337),(422,139104396050625),(425,37781330205429361757511722),(427,111234457600773036735569960),(429,75264044999739703767072925),(430,111225787599529898594918417),(442,11806208974138932191257),(443,136343804387383),(444,9150449786876590481433),(448,90553363828316072307453067888850219163371600366288928),(459,9150454358654328406176),(462,9187505493131415257245),(470,8929075413172348158118),(473,842269348727054478),(481,1085491220019667089),(499,42041886266112918840938310872733179936),(502,1135012671898730652),(503,9187347846252058771629),(511,1085495067438088337),(527,869298094524833937),(528,14499591248083033849922),(529,9298244509316563935374),(538,1468216364308684806),(550,127558517137609),(552,309514329630138468605683433501),(557,65591900464948588764602508),(558,128104380047494),(563,12175256455500821782538),(564,262473514573395310948597170186),(565,12175328519691929477130),(567,1058459725644046478),(569,6369384772563908768292317687971871),(571,3732416480631746550397719739105311),(578,8892357585753643548848),(590,9298244509318241714317),(594,12322906976431257542726),(620,579421832554398342737652990090),(622,136905372745894),(623,1026937277300465809),(629,1085492868750647441),(630,13023757126250176700438),(642,282280555275775397087943393298),(650,1058460275534053515),(656,70730204205267426326708425),(677,15033376857),(688,111225787599529900205940815),(708,1026944424931451080),(712,626471413208890032881357258924),(714,1139536065151606984),(715,15200626080674470035473),(718,11806353092076122865689),(720,9298172442926029996188),(726,2535581007247682056356713288040480),(728,5132053812472832844474402318196908),(736,101167352135855),(738,26296350451642499535708185),(748,616566981956874076480680198176),(758,13577348635934796931113),(760,7627077364375599745621268613234728),(761,1621361843598065704),(769,1117024664151195814),(787,2271899778577775247328590166507564),(788,13429788191944845393964),(794,75264524628591469214933137),(795,1135039063399416012),(797,76171219020335037466517712),(798,1135039063399170220),(804,1058442130840871051),(805,936862535503831185),(813,47283362340895),(816,940939013525403965817992208413),(826,63140865400598094615720154376354201634),(828,648565628495716367),(830,13724918087124272185396),(837,134702658117778),(842,1982519),(844,1837534626315943990),(847,37783396411922745173442592),(848,614088988730383567708482822310),(852,16241336406),(878,264946673646399610962649014289),(879,9039918025895102906524),(882,13825368142),(883,16242032718),(884,1139547611097211064),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,14647012050793696149510),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,3023169),(895,11142878379882154680362),(896,3547451),(897,1121529914053107925),(899,1541626551262151097847801211600902),(900,3318029),(902,3318031),(903,3481873),(904,3547409),(905,10219946622982417875010),(909,3449113),(910,3547417),(913,3416349),(914,79171347464225),(915,3547421),(916,3023135),(920,3514655),(921,3547423),(922,14499591230488700059682),(923,14647165183078376472610),(924,14794739135668052885538),(925,1765477032278016054),(926,1819520227806462006),(927,1139547611231617208),(928,3186983),(931,3186987),(932,3219755),(934,1085495068646301872),(935,19647258430254539801444366),(937,62871780463815627174445190),(939,34155991687194967395319822),(940,282280554095039643588122443794),(943,36272091640008663909163026),(944,9335079445721628868768),(946,3383611),(947,2580783),(950,1711498158918041660),(952,80273610948675),(958,3547457),(959,3219811),(960,2028448957264014187361744988487686),(961,3219787),(962,37782916796570231252451357),(963,14942313105852063088706),(964,15052993570294320398402),(965,3318087),(966,34156139337730741036646417),(967,3285347),(969,1292559484488859662),(971,309519165923762285324668370958),(973,3481935),(974,564568667813843078033297686688),(976,279803768724178316658479456278),(977,3383639),(978,3449175),(981,12802603372845937917984),(982,27808651527870649867649046),(984,3514715),(986,80273610948709),(990,3023201),(991,5829869268257387700254),(993,1089951383434608754),(994,1080944184179867760),(995,702641815480746012),(1002,2974017),(1003,32644945066125572801159182),(1005,3481963),(1009,720663361621205127),(1011,1116972981198831736),(1014,94018982895755),(1015,1053922586415644778),(1019,297140974714950986839901093940),(1020,8265006138410687381536),(1021,3579064710499651502097),(1022,1013423729370775712),(1023,1139516820946329760),(1024,1292566082363998234),(1025,3449209),(1026,11585118278274758623261),(1027,869298643206905942),(1028,1026919683100868776),(1030,1878069771338743868),(1031,106113609998385),(1035,3383659),(1039,11806208973589243494429),(1059,80273610948632),(1060,34155733468816078933327889),(1077,34156139261156903793066016),(1078,1026942225639629000),(1094,1562766664964194318),(1095,1085492868750647503),(1111,1121502422705299616),(1112,783706608773414958),(1114,819754099772031030),(1116,837749804301860922),(1118,864771402066083904),(1119,2312358119223893354409706884513798),(1121,927821796849270862),(1123,98967590600790),(1125,981864992377716826),(1127,1008886590141939808),(1129,101167351906343),(1130,7822338331537795268742),(1131,66497856896837421320347796),(1133,24181431311140196295327758),(1135,87971600752655),(1139,1135006073687965820),(1141,623997044324487280414646984908),(1146,124258706972807),(1147,127557241856135),(1148,1139547609419415733),(1149,9335137988668561154249),(1150,2434178864865468816020628893401122),(1151,9298244509318241714379),(1153,1085495067505270953),(1154,136904365957321),(1235,12322780866295170981919),(1256,8264925050529462878257),(1257,13023964301730452537376),(1258,864786795631353905),(1259,2974049),(1260,125359158403281),(1261,113813011112078),(1262,3383583),(1263,2629919),(1264,1445673074652561430),(1265,123709354016928),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,914318695957905547),(1269,1103488023927365792),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,133606435258566),(1273,3383599),(1274,12986944725439260139551),(1275,2892063),(1276,1589788262728384526),(1277,10588867995857018429471),(1278,2892091),(1279,8855148803293056737310),(1280,9298280542513911234761),(1281,100615380738099),(1282,8412692695292820635790),(1284,136355146186839),(1285,309519165923712734181814820878),(1286,11806425149669892284448),(1287,8855419025868775497821),(1288,2482463),(1289,8855139778499468304443),(1290,981834202628743191),(1291,26587095496705564918744534790823149616),(1292,136355548889175),(1293,16644833376),(1294,16979533910),(1295,136352327458880),(1296,12987016787981636935697),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1299,14020088509750529499195),(1300,27808651491857247890653210),(1301,16644489303),(1302,2031798),(1303,11142315338119512449038),(1304,747772005199160331514836926478),(1305,1008911880251637793),(1306,1013406134097330321),(1307,11806479192865622130736),(1308,14020088512500382261301),(1309,1364608281359892494),(1310,51686190767310239200182298),(1311,2629947),(1312,1013416029701980302),(1313,9335174027361385939125),(1314,1445681871819423758),(1315,1292559484488826894),(1316,14508844000472858901004302),(1317,127558516924591),(1318,19647258394216945615552526),(1319,1085491219751624864),(1320,932341340871843994),(1321,80273610948694),(1322,3514721),(1323,2892097),(1324,1445708812874547232),(1325,1058469070620803158),(1326,1085473625417785504),(1327,3514703),(1328,24181431311148993462222862),(1329,1292586425543950368),(1330,240188175866838093827227697166),(1331,3121473),(1332,3383643),(1333,2892123),(1334,1103507267864068296),(1335,3416379),(1336,2580767),(1337,3121499),(1338,1134987379708313724),(1339,76169447916704787734986908),(1340,2028448957264014187371642338213922),(1341,8412728729038447321295),(1342,9335079445721628926112),(1343,869298093987979409),(1344,124257096294505),(1345,29319845722916825407553568),(1346,3481903),(1347,1026944424327389391),(1348,1414228693312036890),(1349,16913465468),(1350,106115020226720),(1351,12215107614),(1352,3547439),(1353,792729753295634571),(1354,869298093920985248),(1355,16912924796),(1356,100617260753046),(1357,2892119),(1358,3416445),(1359,932333094467485835),(1360,8412584596255769239727),(1361,932341891634380959),(1362,14315123807345938333762),(1363,16644522042),(1364,16644292638),(1365,2892079),(1366,1589797059895279630),(1367,7084265876919165763648),(1368,824241204979908742),(1369,842260551895662682),(1370,932341340804694166),(1371,136352328237120),(1372,136354475720800),(1373,16241918016),(1374,16242180192),(1375,1085473625686343855),(1376,2535581007247682056356711945732113),(1377,19647258394225192422604814),(1378,986388934446801043),(1379,3383631),(1380,3579082724901046706193),(1381,29319698112943135964528654),(1382,3416411),(1383,8929251051358054056050),(1384,1139547611231748312),(1385,2031845),(1386,9187564022332975931565),(1387,24181431293125797785845777),(1388,136904834941014),(1389,1085473625686253728),(1390,127556637876399),(1391,24181431293125797785813006),(1392,9298244509318241714380),(1393,100617059385486),(1394,936862534228893835),(1395,1134992872366907451),(1396,8929061886975671803965),(1397,842269348726947979),(1398,85766269542459),(1399,8892344067255361183910),(1400,19647110820264355939139598),(1401,869298093987979421),(1402,1080959577744744497),(1403,16711983288),(1404,132505715417264),(1405,8855446076609705607312),(1406,72543814295617704243101838),(1407,3481969),(1408,1135030266030686301),(1409,1080987070167130256),(1410,8855301943827295961232),(1411,114363101986951),(1412,94905289007684416478355482),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,32644945066126123295170586),(1416,8634058125027579117706),(1417,3023211),(1418,7084382987553988771984),(1419,37783211921949166198521888),(1420,9298010295746184970396),(1421,72844237712870563444695073),(1422,1135037413930442924),(1423,19647258443769736931311642),(1424,53332085841953),(1425,1085492869623087313),(1426,2028404384168011861222355525255174),(1427,132505110683697),(1428,10552217703737335218207),(1429,19647258394225192691040270),(1430,936862533691826311),(1431,1711502556964683836),(1432,1914056233065988134),(1433,1053944579265749130),(1434,20771479611373918284407259527203119136),(1435,1445688469694529562),(1436,623980117333645621126086623388),(1437,76171218835662161023672476),(1438,9150422825756194070571),(1439,1139547611231748280),(1440,309519165923766777377276010522),(1441,932333094467453063),(1442,1058466322848465038),(1443,103915594293390),(1444,13355929156954310008879),(1445,3416427),(1446,132506990543049),(1447,1013416029702013078),(1448,1085491220020134095),(1449,4612208486017445355549),(1450,104576695564619044209549341),(1451,1080943079768596527),(1452,14020088508102268911676),(1453,13577366650333239574576),(1454,8412728729038447386824),(1455,7084252354570109820987),(1456,1135040712935071945),(1457,936862535503962271),(1458,8855301946026721869968),(1459,1103507267595632840),(1460,1013430876397363357),(1461,1121521666642092236),(1462,100616455241779),(1463,74962034757126900354998410),(1464,7084387452663326171179),(1465,76171514204269013838266580),(1466,136904768684149),(1467,136903694032953),(1468,1121515066820534441),(1469,16980574294),(1470,720663361889624199),(1471,62871522186872349894213771),(1472,9298280542513307254996),(1473,720663361889640587),(1474,123709555318944),(1475,136354543018144),(1476,136905573728361),(1477,8301904115868982468750),(1478,106115221528736),(1479,123709823721632),(1480,594281645907247056202786668688),(1481,981870486445580315),(1482,1013397337668722827),(1483,119310837670022),(1484,12987016787981636993041),(1485,986376289995956366),(1486,1292586425544015904),(1487,29319845722898681519357974),(1488,10551929440923711389721),(1489,68915560944106289157628051),(1490,27808651491856696322809878),(1491,18136064199188913963876366),(1492,309504657042854804172140847118),(1493,1013430876196315281),(1494,14027399334),(1495,1292566082363932698),(1496,1292583126337929242),(1497,11806479192865420607517),(1498,2028466291749516060052333485178886),(1499,11806425149670160719904),(1500,13356005721448725102666),(1501,136905372598448),(1502,9335174022963675136160),(1503,1630414672786972714),(1504,8892375597952793968813),(1505,1292586425275514912),(1506,29319698112917294823981070),(1507,123617277192009961460531234),(1508,10551803340134145040406),(1509,702640708921843736),(1510,62871522110316105037914252),(1511,12765709902292852490266),(1512,62871780463815627778539664),(1513,114363102093451),(1514,29319845736440270149648410),(1515,4612172457219889520669),(1516,29319698112943136233275424),(1517,29319698112917294823981078),(1518,132506319249577),(1519,1139516820946149533),(1520,932332544376094859),(1521,309517654212968340240143417392),(1522,1117015865776619606),(1524,1589788262728417302),(1525,37782510927659966457446429),(1526,114363102478471),(1527,1932094823784398874),(1528,34156139369260889183813712),(1529,1085491219147604103),(1530,8265123242997524987979),(1531,240187873930747283524966146070),(1532,109413756493959),(1533,1121523865061089449),(1534,13577312604388260962352),(1535,1562802403186180128),(1536,869295345343209638),(1537,136904366031017),(1538,72846340947973834312122568),(1539,1950160347839561760),(1540,136904365760681),(1541,37783212016548400826384464),(1542,8744765612167649624208),(1543,127558517113032),(1544,16241770542),(1545,136905573720233),(1546,136905574195416),(1547,1121502422369616022),(1548,11584965138294637936671),(1549,1589832797848731696),(1550,13577348635934797013040),(1551,4612203982417885093917),(1552,136905372827856),(1553,10551893412126692425745),(1554,101167352135815),(1555,136905372745926),(1556,1121530462130938039),(1557,1121529914053034197),(1558,309519165813032273038830600224),(1559,8117288055794293702795),(1560,869289846577012881),(1561,66498742218955219549765772),(1562,101167352062102),(1563,123708816728209),(1564,8117414157133615824923),(1565,1441249191900184608),(1566,2312442300053332916468614301057042),(1567,11289934356942435016722),(1568,5111783787106310499644423416447148),(1569,139104932995265),(1570,24181431311140196295327761),(1571,981886983818403975),(1572,932332544577454225),(1573,10551947485558790660121),(1574,1094475876803010707),(1575,76171514199766513722564816),(1576,19647258430245742634549270),(1577,15034163405),(1578,792729752087707787),(1579,123709823385681),(1580,72542670448848202592682128),(1581,13577366650333239771216),(1582,1121528813534691528),(1583,1445717609772875824),(1584,34155991687204313848217632),(1585,1008859097451470879),(1586,12765709898993713274909),(1587,66498742345067554189582476),(1588,34155991763778151360233489),(1589,29319808829428677921341469),(1590,14020088509751939129436),(1591,1085473625686147217),(1592,133056612335814),(1593,626472924402841790107139563552),(1594,1349348909921403812259743812062564110624374816),(1595,1085495067505336465),(1596,1085473625417687185),(1597,297137347420929252496962289698),(1598,37783211944479808718872593),(1599,9187573055923261546705),(1600,15168250022),(1601,1950141653927059482),(1602,29319845686869884500394006),(1603,828762947421692051),(1604,8892357587952868163744),(1605,1135039612953690313),(1606,1094477526137757862),(1607,9187505493132019638479),(1608,175120781277272481971880330694680058130188524427952160),(1609,136901546647657),(1610,34156139261164601313984526),(1611,1121502422705299632),(1612,8929061901822569136274),(1613,1089973376687267975),(1614,1950160347839463456),(1616,1121523865061171369),(1617,127558517203150),(1618,240186967199489069562191888409),(1619,76171514204269013838307544),(1620,76171514204273961640632536),(1621,1103510016911671456),(1622,72846451646456524242059469),(1623,13097638680886774136866),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1121528813534781646),(1627,1139547610493149365),(1628,10883876259756947619846),(1629,76171514204266814009647305),(1630,13288415331),(1631,842273746773524627),(1632,1121529912375042229),(1633,136903694672041),(1634,9335174030111171870889),(1635,623994928519799479781247369386),(1636,11621863147636018077725),(1637,309514329630174497402702397472),(1638,119310837670039),(1639,1135041812513890484),(1640,824246703410593939),(1641,12986944725439260139545),(1642,616566981956874076480680189984),(1643,53199119357155448965939336),(1644,1135039612953764041),(1645,623997044472101772549271847129),(1646,76171514204269013099806900),(1647,869297544769175725),(1648,932333094467485841),(1649,936862535503929483),(1650,14020088512500852293692),(1651,123616834470152191827386402),(1652,52174511276858908223245567086349860904),(1653,1657421977235587176),(1654,911199133549191299056666550380),(1655,34155991763778153507848224),(1656,932333094467453073),(1657,12765561280206010277917),(1658,124256626532487),(1659,6715331001493094449206),(1660,871610736541905742518072639502),(1661,130567567578587403869487118),(1662,4612122915974116933661),(1663,9150404751430072582169),(1664,309514329630138468605683433504),(1665,819708462119526429),(1666,819690869933482013),(1667,14020088505352482938909),(1668,1022591671642417824964089733146),(1669,309517654212968340240143351840),(1670,309519165923712737481087778833),(1671,123615100291544634567647238),(1672,11806479223652350337056),(1673,114859759342597481028821024),(1674,117269494144196338226946082),(1675,37781330205425513064038426),(1676,122407096840658888262115334),(1677,1026944424931295389),(1678,8412728726288929980573),(1679,11806208973589042167833),(1680,122105197422654854925770786),(1681,792729752825897095),(1682,12214067223),(1683,1085463728873414798),(1684,309514329630138468605683425297),(1685,8633913992245169733770),(1686,75264524660127665212891353),(1687,1085463728604979342),(1688,1013397337870123150),(1689,1013412731167154318),(1690,29319845736440270149992480),(1691,1013430876330262673),(1692,869295895300276381),(1693,932341891634348177),(1694,7121294492848293650486),(1695,869295894964723857),(1696,7121294495598012334134),(1697,12215050379),(1698,94905289007702009469853725),(1699,7121240444704291709071),(1700,10551947455322220896270),(1701,515045625707151570402731442310),(1702,1360178899908419598),(1703,19647258443765338347929626),(1704,98416425255046),(1705,72846045570359781772984464),(1706,8633913992245169840270),(1707,16616688737389691836617105506075492358),(1708,101167352111254),(1709,788210208669253766),(1710,1364623676401860634),(1711,8634085085593119088683),(1712,133605696028768),(1713,67707557569739948162424879),(1714,264946977058585754074440089626),(1715,986376289995833483),(1716,309519165923789295375412863002),(1717,6862837375892594237487),(1718,15369437304),(1719,72543814313632103021019278),(1720,1445681871819456550),(1721,1085473625619234989),(1722,11142189231282564939793),(1723,8855139785649448001595),(1724,15167774855),(1725,824246153117778006),(1726,1072111691360620170398830813226),(1727,828762947891486858),(1728,133056612057254),(1729,1360184405452513322),(1730,68917073748281311054004381),(1731,114363102126215),(1732,68917073730262514229903520),(1733,616563056637849639414261727371),(1734,720663362090942603),(1735,927828394320977935),(1736,13577312602188029493265),(1737,279794095989311702883513843726),(1738,9335151509361906786461),(1739,7600896314770914394139),(1740,8855274911783164182555),(1741,12987070831177165439005),(1742,14631223386),(1743,7600923336362504347663),(1744,8929021365024385925136),(1745,1621361843598065703),(1746,8412584591307564245127),(1747,68915892971992665942253714),(1748,70729134154481968390389898),(1749,837768498281513018),(1750,788217906391597191),(1751,8412526042313250930856),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,101167352119471),(1757,8892118868581690892434),(1758,7084391984856363483200),(1759,124258639724678),(1760,133606434980006),(1761,1053944579802652841),(1762,824250002012627091),(1763,6862977020473640075402),(1764,1080977166776803345),(1765,117570471193471488694116358),(1766,8892375604000980631728),(1767,1860030631871332366),(1769,297137347420929255246278262818),(1770,12322906976431257542670),(1771,16644980822),(1773,9187505475537685807239),(1774,510083890325488161882828259462),(1775,8929278042715825545322),(1776,8855301948225745174700),(1777,56826413405907541311021203),(1778,75264672270106852683555023),(1779,2957607),(1780,6715263390865646919705),(1781,869297544769216672),(1782,15167963241),(1783,1876174),(1784,1121502421899878560),(1785,8633787863964255625246),(1786,36574175493945280184918033),(1787,15570788518),(1788,1026944424327389329),(1789,96768768532615),(1790,8892141388779454971934),(1791,8265100726655300206736),(1792,12987016787981905813536),(1793,70729023428980979902275750),(1794,8892141388778314014750),(1795,1139516821147680944),(1796,9298244509317973418185),(1797,133051510874142),(1798,136905372827824),(1799,711622071800832030),(1800,1094503915893080198),(1801,72846488427326089379168412),(1802,8043492043707663343646),(1803,12765628834750780792858),(1804,11585037196439035723823),(1805,132506788806686),(1806,53174231615148676806214198823141892128),(1807,131957033476281),(1808,155186539079191546771280519075977541050402),(1809,124825538748690652589318155),(1810,13355929156955920621615),(1811,8043492053604476100638),(1812,711654509541335070),(1813,136904365695145),(1814,1013423729169260689),(1815,9298280541963685331113),(1816,1121502422369714342),(1817,1121523865061171383),(1818,6789226065278232838282),(1819,136354474958935),(1820,869295345208991904),(1821,73146875099735434166681735),(1822,15680241426590918377489),(1823,1080981022584717456),(1824,41875732786451682386022610691887317136),(1825,16644833369),(1826,9298212923638247186507),(1827,113256207949902),(1828,1103483076057931942),(1829,1053965465221275735),(1830,1089994262777110615),(1831,68915413320611904489668742),(1832,1139516820946280621),(1833,96768768655499),(1834,8929061902373466046630),(1835,7121294485151041167390),(1836,8892199937224012447774),(1837,136903694753961),(1838,129203220398110),(1839,129203220455454),(1840,128104850071694),(1841,72846340947976033335107729),(1842,127558382714969),(1843,16711983328),(1844,8892199938323725557814),(1845,8855364996965891448886),(1846,7121262966551994310710),(1847,564568667813847565138505597096),(1848,7600878243190485016591),(1849,12987016787981637378080),(1850,752189109372567687),(1851,1932097572630626336),(1852,1139516820879220912),(1853,8744810635517526139046),(1854,133601266712606),(1855,869298094457921712),(1856,15704416362),(1857,75264635309063060177035447),(1858,37782916841612276182507549),(1859,623989485401600664824447459360),(1860,8265069139324829949967),(1861,16175112368),(1862,851281496925184150),(1863,101167351849095),(1864,824246703410618515),(1865,1094475325906272403),(1866,1094475325906346131),(1867,13356005721448725102634),(1868,7084252339176946802713),(1869,16242204843),(1870,86871553228939),(1871,7121168378859754864656),(1872,828762947488833683),(1873,788217906391654539),(1874,8043428987816261165072),(1875,869295895300268189),(1876,62871522186872350565343371),(1877,6789226074074862731402),(1878,6752296548333794738314),(1879,1121523863249158325),(1880,8265069165717538734161),(1881,7637740263321761865758),(1882,6789226069126523469958),(1883,711622069653323793),(1884,9187523484988258820246),(1886,564555066033151200969620537478),(1887,8412584591307564245134),(1888,711654509138894875),(1889,1116991675178483832),(1891,616566683452089367712612319376),(1892,15705333939),(1893,824246153319178382),(1894,309519165923789311318398599185),(1895,12765628834200420999194),(1896,8855446081008154771600),(1897,13355924648408021327914),(1898,9298023757610624966720),(1899,124806650757288),(1900,8412557571359201657000),(1901,68915413320611904489603206),(1902,8412526040113757872262),(1903,869297544769167533),(1904,8929151952371149840465),(1905,9150566931049000927325),(1906,11695686131284848214050),(1907,15680295474736128458800),(1908,6899906541816393212058),(1909,68915893003520062491336849),(1910,6936818042713054355603),(1911,170157800778040553344717729201773397532706),(1912,16242204859),(1913,136903225057464),(1914,9298262511619103187123),(1915,824254950485901447),(1916,6936818046012461760659),(1917,5829819707764255350814),(1918,8412557571909225906326),(1919,10604142622),(1920,623997044361371742119478616244),(1921,5111783787408689352836095596200105),(1922,133601266843678),(1923,86869069873182),(1924,9298280542513306992820),(1925,9298280542510689714345),(1926,106390084321065885076029457),(1927,63145348290970494991996903881989120026),(1928,1121521114201645228),(1929,824246153117777944),(1930,98967590600728),(1931,10551929462364255281166),(1932,1053941280395296874),(1933,8412526040113959207050),(1934,927840490828922958),(1935,828762948898177171),(1936,23878056036510077672480790),(1937,19647110815760756311769105),(1938,136905574195384),(1939,981870484633411611),(1940,9187564040474582171816),(1941,8633778846316015902747),(1942,70727990267133884027461647),(1943,68010120849889440291053595),(1944,8929151935873978343439),(1945,1008885483583037465),(1946,8633913996085943459883),(1947,9187505493681439891660),(1948,564555065922452710034360025104),(1949,1008905284121591904),(1950,79171347030045),(1951,225322920576877649162462814222),(1952,16644980918),(1953,16241336344),(1954,70729023428980979902038154),(1956,6862891406993494630427),(1957,102265185058839),(1958,16711983320),(1959,8855301942176215605295),(1960,109412398870107956040917039),(1961,100063209406518),(1962,869298093920878737),(1964,869298093786661009),(1965,94907429095759373452927002),(1966,10551749296938616569873),(1967,86441553675605619815735313),(1968,1013416029702013070),(1969,711616023278788623),(1970,6752228994339585474646),(1971,122408351372412926619615298),(1972,747805852612901954708832616486),(1974,123315045737123898500644930),(1975,6863017558368784269427),(1976,91284746309640615218200616),(1977,111234162421339913628229664),(1978,100066162032663),(1979,932347937874485393),(1980,117579178034163979120885800),(1981,50180385215554181418736295569766285346),(1982,114363102011527),(1983,123151074205729),(1984,579418810165967746033379491982),(1985,788217906391629969),(1987,1121502422235340957),(1988,932341891634380939),(1989,124258639724687),(1990,20771215915288153484462596383238602758),(1991,720663362090967179),(1992,14020088512499308765244),(1993,69293027771475730904177011535785713690),(1994,702608824829468699),(1995,76171514199766513990631595),(1996,85767678599199),(1997,8892393616746933305360),(1998,1085466478122491990),(1999,1013428677307007121),(2000,15771320406),(2001,869294795453178016),(2002,13577312602188029632529),(2003,47283362340881),(2004,79170609094689),(2005,6457076576759948255265),(2006,6494042131852153700438),(2007,47283362340893),(2008,85767678861345),(2009,794795288101094706618315530266),(2010,9187564041576979857568),(2011,106115288711349),(2013,1418650926796947470),(2014,1121498024323154006),(2015,114857140170669537115316284),(2016,18136064199188363872485390),(2017,47281214840849),(2018,12765583798204147130397),(2019,616566981956874075930924376096),(2020,66498926925102680015872140),(2021,792376528217830102324822147098),(2023,1121528814138425517),(2025,9039990091185789468845),(2027,36272091640008665855344691),(2029,72846193342493848220860592),(2031,109420847483397865002721327),(2032,15771517014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2525894,get4 s2525894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2525894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c307815508cd 0x1cf438587910cca 0x131426986f70de6 0x191c00f80f50c42) (w 0xac41d383a30c86 0x1d9440b8e2315fe 0x1dcc3bc85eb13e6 0xb4c1fd8b2b1922)) (q (w 0x113c2ad446784ce 0x1acc35c86850b37 0x27cc3b983fd06e2 0x178c2f0821d0562) (w 0x1886639898705a6 0x21c0578f3f1135 0x134c4b4882d096e 0x1fa432384bb098a))) (q (q (w 0x8742ee82b113e6 0x1ab435f8e5512fa 0x18842f585fb1b2a 0x261c169802912fe) (w 0x24a435d821518e6 0x190c7b98dd28c43 0x29543b987e907fa 0x395231cc75513e6)) (q (w 0x17ac32187f3193a 0x18e4158821d0bc6 0x1aec10d86210c3a 0x119c1de83b910f2) (w 0x99c1f38215050a 0x261c1698a5b130a 0x1fe45f2869b18e6 0x24a4462898112ae)))) (q (q (q (w 0x25044bf8029069e 0x2db41d440eb81d6 0x21c10e81a3027e 0x1c041338a2f0562) (w 0x2c8407541a39522 0xd9a075c94112fe 0x36e21f3c33b0682 0x119e1fc82c706e2)) (q (w 0x3f82310c3bf1966 0x3e0231cc98b0d1a 0x2b8a379c4e1017e 0x25044948f2f147a) (w 0xdba385c02901d6 0x35ec6df873d8cde 0x1bcc38580b30172 0x1b144be84731136))) (q (q (w 0x277411783bf01d6 0x250431087730eca 0x36e2379c9290052 0x8bc37982c70d42) (w 0x262c31c868d1312 0x1902350c98d0052 0x1a7444d81db18ae 0x15ec36b847310f2)) (q (w 0x2d6430f897d0ada 0x262435089870d8a 0x2bfc31c89850d1a 0x1de44ee8765153a) (w 0x3ac31087730eea 0x2504494898d077e 0x18e647980291316 0x35ec1688b951059))))) (q (q (q (q (w 0x76c04381a51656 0x2e4c0aa889b1e5e 0x3ac01486c512fa 0x4fc4a08929077e) (w 0xb1c1688f9a8d43 0x255c30e86250702 0xa41a788c51302 0x250449483bf01d6)) (q (w 0x202c33a8e248703 0x1d9416682c90fb6 0xefc1d38d170ed2 0x261c1c086a104ce) (w 0x1b0c4c2826718ea 0x23144c089570cae 0x24a41df8029069e 0x263431c898b1282))) (q (q (w 0x16ea1c0c98b0d52 0x294a31cc9e31fb6 0x76c7488c9b0c92 0x198423988791136) (w 0x29a454e86c912fa 0x1dcc3ba89dd0eca 0x1b0c4c4822f0c42 0x24a44c683bf01d6)) (q (w 0x288a239c0291282 0xf40674675813a 0x1b5c41686270126 0x12ec27982c712d2) (w 0x193c5a88a9d0e1e 0x15e43ba87791842 0xa14317856d0aee 0x3ef458b83f910aa)))) (q (q (q (w 0x1ac435c867306e2 0x1b242fa897d1a5a 0x260c4c089570c7e 0x24a44c683bf01d6) (w 0x181401483811282 0xe72313c47311e6 0x1c2e27186f383ca 0x3d7c04e882d12d2)) (q (w 0x1e464c18155032e 0x38fc72085af1865 0x69c5ca80b500b6 0x294c616815b0bd6) (w 0x76c1ce8e910976 0x21e43c8889b1936 0x260c364897d0cc2 0x1dd454e8a690eca))) (q (q (w 0x1dcc4ee86c31312 0xa41c082d31966 0x23cc313898701d6 0x24a44a0898d08e6) (w 0x3e7430f898688e7 0x11dc3af83890dae 0x279c1d282c701e6 0x1d946848a9d0aee)) (q (w 0x1dcc3ba8fb313ba 0xa434d83bf069e 0x2634310892902aa 0x26141c089411252) (w 0x11de32b802908e6 0x3cbc0ed80b31ec9 0xa4494813f1726 0x20b416f8b5a8c4f)))))) (q (q (q (q (q (w 0x2dac27384e9130e 0x76c1ce85b70976 0x2bfc2b6857b10f2 0xefc4c187791f66) (w 0x11dc44d86270c42 0x24a44c680eb0d9e 0x261401483811282 0x1db223bc97d08e6)) (q (w 0x13cc43c86510af6 0x202c4c3882d0f22 0xb1c16982d10e62 0xe9c68b876b0eca) (w 0x1b3a3b6c3bf02aa 0x226c0738d170d42 0x11dc47982670eda 0x3ac4a0892912fa))) (q (q (w 0x11cc4c28381131a 0x20b425d86f288ef 0x187c32182df0c82 0x2bfc52585eb15b2) (w 0x263407589830ef2 0x86c4c283811282 0x11cc01484770d8a 0x26340a088790c42)) (q (w 0xa447989411252 0x1d9416081968c83 0xb06014892913ba 0x190416087730c41) (w 0x2504494898d077e 0xb0a160c02911e6 0x2b6405f861f19d6 0x326c5258dbf0bd6)))) (q (q (q (w 0x26343bc8aff045e 0x86c01489850702 0xb0444d862108e6 0x24a44c688f30d8a) (w 0xb0623b80291282 0x2b6470682c71921 0x1b5c7a8861d130e 0x2a741d1865d0cca)) (q (w 0x1dcc3ba8765102e 0xefc1a788c512ae 0x24a413380290d36 0xefc4c48e1d130a) (w 0xe044a08929131a 0x11dc16086c508e6 0xe064c58a1d0583 0x3262239c6bd0581))) (q (q (w 0x21c08c8d2b001e 0x2b8a23bca2313ce 0xe9c6df825f017e 0x226c07e86271936) (w 0x1aec10d822f08ee 0x1d944ee80291282 0xe044be86bd1252 0xe9a23bc0eb0582)) (q (w 0x27740aa879115da 0x3cba310c2670eca 0x3f451783a7010e 0x27cc310889b01ce) (w 0x23cc133897d0eca 0x2614494894108ee 0x3ac16083810d7a 0xfea073c2c10d7e))))) (q (q (q (q (w 0x3952233c02908ce 0x190c1b8861d1486 0x1ab4375447787fa 0x11dc1638db91cf6) (w 0x8bc52585eb15b2 0xedc1de88790b32 0x1fa4075894108ce 0xb0435d821b1252)) (q (w 0xe04073877308e6 0x10c4c344678052 0x127a021c3fb05a6 0x10bc54388c70102) (w 0x260c37586850d0e 0x18744b489050b32 0x3894604846108ca 0xea433386650ad2))) (q (q (w 0x1cac5378acd1696 0x21e444d879102aa 0x10c1db83bd01fa 0x250401489890436) (w 0x99c160897d01d6 0x2614494846711e6 0xe04073877308e6 0xb0435f82c10d76)) (q (w 0x39e2328b488087 0x1bfa07ec2251ca9 0x2dac2db42c184ce 0xdb2233c4e90703) (w 0x11ce0cc821d0232 0x1572233c4670b71 0x262c346898916c2 0x6b42708a4f13c6)))) (q (q (q (w 0x308223bc04301d6 0x16e423b8b6b0932 0x3ac4c18a4f09c2 0x3ea223bc043035a) (w 0x127e32d889b0786 0x196c44d81ad1635 0x21541c1874e8c43 0x11945148f2f010e)) (q (w 0x2624361898504ce 0x24a41df80eb0d1a 0x250432d889b12fa 0x34b465446278086) (w 0x127c4c186c30bea 0x19064a0804301d6 0x19962c98b230739 0x99c2328a291726))) (q (q (w 0x189c4c58641130a 0x127c2b6862111e6 0x10c0d680eb1306 0x2504494898d077e) (w 0x11de4be847712d2 0x189e1338d5d145d 0x3ec2320c65b1135 0x1a8624f86678b1e)) (q (w 0xb4441684f30c71 0x260c24f862111e6 0x1a8423b82c7035a 0x11de4a080eb0086) (w 0x127c310c5991f61 0x10c075894108ee 0x56c0e2887888ef 0x6a40d38d7b10aa))))))) (q (q (q (q (q (q (w 0x196c44d81ad1f56 0x1a347f08984893f 0x262c42a8383142e 0x10c0d6898d1252) (w 0x25f423b89871282 0x260c2338fa88c73 0x1b143544467835a 0x10c233898b0c72)) (q (w 0x23cc169894101d6 0x10c4a08029093e 0x250224fc477130e 0x33944c446399f4e) (w 0x1dd44c28a9d0d86 0x21541c18a37142e 0xefc23b8987035a 0x15b402189411252))) (q (q (w 0x37e41ce46a192fa 0x20b443c85930d53 0x260c42a81cf038a 0x3eac7d646ad835a) (w 0x1a8416382d311e6 0x127c356898b0cce 0x3ac4a0865b1136 0x11dc4c38043035a)) (q (w 0x119c5bd4477931a 0x11dc4a0804301d6 0x3ac4a084770c42 0x2e747af40438086) (w 0x310432740eb8ae6 0x13c149870688cf 0x1b6c08d811f0912 0x2a745e4817d074e)))) (q (q (q (w 0x1ee439987270e02 0x13e0a083c50f82 0xe2c4038f59118d 0x11de0148043070e) (w 0x102420682f9100d 0x3d6223bc04308ee 0xe1c1c588c70442 0x88224fc0290086)) (q (w 0x127c204840d05f2 0x24c15a449f8086 0x1a3c34989ca8c43 0x199e4fc85aa8cb7) (w 0xffa350c68f1d85 0x132c3fb46ad8bf2 0x66450882b88de7 0x1c1e16180208dff))) (q (q (w 0x2f542d3853917d1 0x14c429a87ac8e9f 0x3c5c254474f8e9e 0x1f043db8733158e) (w 0x14d42998ade8edb 0xf32299c76d0b56 0x134c4e4476d9dca 0x1eb60478a4c8f23)) (q (w 0x1fe6153829f1c19 0x1eb2471c0bd0589 0x17d448d47ad85a2 0x20ac262883891e7) (w 0x50c5cf498b9b92 0x28462fe85e6940f 0x246a50bc52b1de9 0x1a5c4254a1d8d2e))))) (q (q (q (q (w 0x149422c855a947b 0x265a521c6b50d66 0x39c44484a5b9e4a 0xddc67f884a95bf) (w 0xddc1bc884e95db 0x49e692812686ef 0x3c9435c85271de9 0x4d41b643798bea)) (q (w 0x2c8604e81989637 0x3d0c4324b498246 0x2dee34689b696db 0x190a5cec0111e35) (w 0xbf44044b9f8dfa 0x15d45034be585ee 0x2b3e4d98ace940f 0x2f9e16880931655))) (q (q (w 0xd9a5f4c2d317f9 0x340088bfd83f6 0x24fc0498826985b 0x2fa43de8e009883) (w 0x131460d8e0098af 0x20fc2b9882e9837 0x31d671388ac98e7 0x324644183cb1391)) (q (w 0x327e4418143132d 0x15fe2c1857f0f11 0x1d3a2c1c7331a91 0x131c6944ce582aa) (w 0x20bc6398ce499d7 0x30366068e0c99ff 0x2212684c5eb18d1 0x52c43b4d298d26)))) (q (q (q (w 0x8ac72a4d5d92d6 0x37261b8836c9b2b 0x374615b83fd043a 0x24426e9c5f50d71) (w 0x1bd26ecc97d025a 0x190a122c6ed048a 0x50c3a74e1d95fe 0x2212711c999110a)) (q (w 0x582713c9990aea 0x2834648416182c6 0x4c79c4e7187f2 0x16144424ebb801a) (w 0x3b9614e8e0c9d8b 0x5ce004800b02e5 0x1b7278dc155120d 0x20246164f2f85a2))) (q (q (w 0x2ff60ff8bfc985b 0x339279cc57519c9 0x266c4e78f3f8ae6 0x2cf659e89c09e8f) (w 0x3f2a7abc68d12ed 0x1cac4ee8a6f0ee6 0x1ab617e86ac9ecb 0x375a7b5c3251a41)) (q (w 0x1a4c49b465b8cb6 0xf641eb8db09ee7 0x25cc30f89749f03 0x3e6e1eb88c69f0b) (w 0x29e2694cd2910f1 0x29e646c89ad12c2 0x3e7632782a71b6d 0x3e9e4e185731329)))))) (q (q (q (q (q (w 0x3ea61f582a50309 0x1aca7d5c6831e49 0x99c60c4fad8d06 0x3ec63188c209833) (w 0x2e727d9c2a70c9d 0x5040cb4fb9852e 0x160e2c187b29f7b 0x24cc4528f5f106d)) (q (w 0x24e413389c09f97 0x15d45318d489f9b 0x3bee77d88a694c7 0x2a4439982b7032e) (w 0x221c6a2899a9fa3 0x3f5649c89c1139e 0x221c45581411611 0x25ca7ecc939139e))) (q (q (w 0x26f27edc927145e 0x22b27eec93504ce 0x273a7f0c93b1446 0x282a7f1c9210d22) (w 0x25b44188eb10126 0x160e2c18b549fcb 0xc125aac0131859 0x224a616c211042a)) (q (w 0x229a7f3c927013a 0x3fa644988ad1416 0x20aa6b5cd6b1269 0x2f227f5c97505aa) (w 0x50440d4fed836a 0x3fbe6cc82d5104a 0x26527cacf951251 0xf447ac4fcb9f96)))) (q (q (q (w 0x33947a4874e9fe3 0x3fce72b84088e9f 0x1d7a075c1bf01d5 0x198436c80ef0a26) (w 0x2a740bd880518ca 0x1cac3918a6f159a 0xf1404781b11a92 0x7040dd884e8a27)) (q (w 0x383e0e08e0e9feb 0x20ec510808f13f1 0x28862a48693138a 0x3fde42a869310c5) (w 0x4c008800d1195 0x17f459f8e549ff3 0x48c4324ffb8456 0x6d44204ffd8d1e))) (q (q (w 0x38a67148fff8376 0x102420382ff03d9 0x2d242628bc2a003 0x25e434789689787) (w 0x3b0c34788c6a007 0x3fe64c98ff8a00b 0x2a443998473056d 0x401e347882c88e7)) (q (w 0x1a3c4cd5009907a 0x2e4c1d2500b92fa 0x10c42f3500d9252 0x3aee41a8ebaa01f) (w 0x3cf442081d11035 0x404650f89409e7b 0x2a9a809c38f143d 0x20927a3c68f1e8e))))) (q (q (q (q (w 0x390a80ac199011e 0x2d2443250178b46 0x1f04399868f1552 0x214c6cb8ba0a033) (w 0x2a2c2c28886a037 0x3d7c5d08818a03b 0x23c0cc501f82aa 0x407c7a59014a043)) (q (w 0x407e2fa8e32a02b 0x263280bc53f202e 0x4d2811c8670a92 0x4082612c369184a) (w 0x23c40c50218246 0x409e0cb90259742 0x3d764168f5d1135 0x25a27abcf5712f1))) (q (q (w 0x37c2814c8530246 0x1032815c2f903c6 0x3234780502d83c6 0xe2c108824b04ae) (w 0x3ade0df8eb6991b 0x3adc40e81bb1031 0x40c617a9004a05f 0x2972350c6a1100d)) (q (w 0x2b044e04a5d8716 0x3c92560c83d138e 0x1a3c43c5033867e 0x35144c25035910e) (w 0x2a9c545900b10f2 0x25ea81bcfd50d1e 0x71c43b4f859f0a 0x74441e503990a6)))) (q (q (q (w 0x40ee392868f10ca 0x131450cca19130d 0x40dc3b58a550b4a 0x40f62d18b010d86) (w 0x24ca81fc3e71ca9 0x1a3c4a0504196b2 0x18747798b4ca087 0x19cc29386d50ab6)) (q (w 0x41162fa8f250d72 0x45a823c6c31295 0x14b60c181890a5a 0x10245c683dd1e39) (w 0x1b144bb504983c6 0x27142fa8c76a097 0x1314362865b1076 0x12ec349904b098e))) (q (q (w 0xbd44c54c778b56 0x1b1432d504b85e6 0x363a827c38d209b 0x406c09181992092) (w 0x1b1445450499132 0x2d24829c69320a3 0x41563e087332092 0x41541c690192005)) (q (w 0x1a242ad4c7798ee 0x17d47808e3320af 0x1b2432d8c8b1e4a 0x35b440450598d8a) (w 0x10161798404a0b7 0x10241f083dd159d 0x22a40918a2103c6 0x34a282ec6930d8a)))))))) (q (q (q (q (q (q (q (w 0x168c82c905d0d8a 0x20ea82ec5850976 0x416682c86c509ca 0x1f2c4df81f91ea1) (w 0x23744e28d0f0d92 0x4164362893712c6 0x66404780991a1f 0x414434981231742)) (q (w 0x1edc39988170d26 0x168c82e85ab0f82 0x2aa263bd04f18ee 0x38a40dd8ff3071a) (w 0x31de63b8ff3835a 0x3c7401c82f319ad 0xdc41c381e30276 0x406c82480871b1e))) (q (q (w 0xe60918b490332 0x226480c838d20a9 0x1f0438e87330072 0x2e3201ccc770b4e) (w 0x1a4c6874b8d83c6 0x6640478099209e 0x1ccc2d181231742 0x169c3db88170f82)) (q (w 0x3fcc829803918ee 0x1a4c36289cc8073 0x38ca01cc03918ef 0x343e3348cd79946) (w 0xe344cc8a5b0bea 0x1ccc5a44ff38c7e 0x33942d389270f82 0x265a80dc1bb0ae6)))) (q (q (q (w 0x406c4b58ff31786 0x38ca5e1c6930376 0x17d45b086810ab6 0x18fc1c6899914b6) (w 0x1f04399901494b7 0x15cc3a785a718f2 0xe3434985a314b6 0xf747fc4a5b9e8e)) (q (w 0x1e346394ff387c2 0x22bc64b81e3058e 0x1b0c7d3861f1fe6 0x15cc5808999132e) (w 0x339449a4ff98b46 0x3fcc457501b932e 0x3fb467f887b03c6 0x1b0c8204cff99ca))) (q (q (w 0x78c45783b7126e 0x33fc49588250e9e 0x2a740cc808f2036 0x169c3e087b90e66) (w 0x48c5e18a5b1ff2 0x6ec01c8f470d26 0xd9c6c18c968e9f 0x30641d3830d076e)) (q (w 0x3e9c5378a8504ce 0x554361872b0e5e 0x26744e68ce513ce 0x3d1c1c6874f1276) (w 0x48c0dd80390d26 0x156c21b8bd08e9f 0xcfc3448367111e 0x17d463c8f011c66))))) (q (q (q (q (w 0x2ce263cc38d1e4a 0x196a59cc2f92056 0xbec36486c51c5e 0x360e16a8ecc99ff) (w 0x48c0dd86c51441 0xe2c10782111672 0x1d3c82686d119fe 0x265a67fc5490da2)) (q (w 0x15cc6398fa71b06 0x23c4174d838da2 0x1f043998199202a 0x28843618d830b4e) (w 0x2ce409185490376 0x33fc7a38bc314b6 0x1d3c108820f0716 0x296e2a481bb0da2))) (q (q (w 0x196a20fc3e5083d 0x107c6944b398d76 0x1aec4cc8a21140e 0x15240dd838d0dd2) (w 0x1afc59c86930246 0x3062374c5490e9e 0x270c395830d14de 0x8ac36189e706ce)) (q (w 0x24ec63b89cd133a 0xe2c34981230376 0x2f0e1088d948e9f 0x1ba41c5874f0d76) (w 0x1b1c32d46e994b6 0x41140f18a208e9f 0x1ee41e98a9d115e 0x26642b985a71c46)))) (q (q (q (w 0xe3436389cd0d9a 0x48c2a481bb0b46 0x1ba43a786e90d26 0x4002374c6e90d82) (w 0x17d4780834918f2 0x28861c68af71e4a 0x21e252dc6931389 0xbd400e840707c2)) (q (w 0x23144ab89811252 0x101a63bc8c7131a 0x282c74382c7100e 0x261c04e861f098a) (w 0x26344948969130a 0xb545054c798b46 0x11da67fc08f09a6 0xbe40f6447783c6))) (q (q (w 0x8441f88409080e 0x15cc3d04d95841e 0x101c150818a8f43 0x3a1e0f68e2387c2) (w 0x19c2766cfe11339 0x101a7a3c6b30bb6 0x36527f0c2f51f66 0x14126cac2f9205a)) (q (w 0x169c07c854f0aa6 0x2b343db8c190aca 0x1cac4ee847f14de 0x6ec4f38ba50096) (w 0x20b223fc1550ae6 0x261c5c68a551e1a 0x306463b88790ed6 0xc3418c8809003a)))))) (q (q (q (q (q (w 0x261423f811906d2 0x26044c189290d86 0x25f44c688c512ae 0x1e4263bc6570376) (w 0x16ac2d38c731b06 0x24ec0aa899c8f23 0x10241ee8e4e9b07 0x31da727cb8d03c6)) (q (w 0x261263bc6c50dd2 0x26344c0892908fe 0x1b14361811912fa 0x62a23fc6e90cae) (w 0x78c6184fed80fa 0x20b402788791863 0x390c2b980eb0b4e 0x23144ab8929118e))) (q (q (w 0x6ec2d1897d131a 0xe341c386c50dd2 0x21c4fc404f98ee 0x31de2fc8db693f3) (w 0x23c41781551049 0x30d27fcc199032a 0x1b1c027838b08fe 0x17742588968809f)) (q (w 0x169c4c38e65098a 0x2a743db8461208a 0x12ec39589dd174a 0x25f402589e70ae6) (w 0x11fe2d1898d1252 0xc140f683dd1cfd 0x11fa5d2c21518b2 0x38c437481bb0d92)))) (q (q (q (w 0x17d466b447f871a 0x169a61ac38d18f2 0x86c61a49f993f2 0x21e47ca8d68986b) (w 0x261c67f882d08ee 0x263449489851442 0x2d0263cc5a3055a 0x30d26b4c5850282)) (q (w 0x6ec23f8c3598f2 0x11fe08c804f0dd2 0x78c41680eb1f41 0x2604494801d10f2) (w 0x31e64c688c512ae 0x21e40f185f51749 0x255c4c08929003a 0x168c156898d118a))) (q (q (w 0xcfc45786b3071a 0xc34081824f0676 0x1ba40dd838d08fe 0x13c32d447f809e) (w 0x3f644e0447f88fe 0x3b1676289cc9f43 0xe3419d85f51e01 0xbd481988089fb3)) (q (w 0xda457b8fd9192e 0x14ac1914fd9871a 0x41c07f8e231486 0x2e940f6905b049e) (w 0xe341b4869b18b2 0x30a429f8c7881ff 0xc3419d833f115e 0x21e20f6c38d06d2))))) (q (q (q (q (w 0x255c4c08929003a 0x416c5c6898d118a 0xab47ec80ff03da 0xda4186869b0b46) (w 0x3ae478041ed871a 0x131c41d4c79871a 0x7b461a4e2392ee 0x6ec374865b03db)) (q (w 0x271223fc04f08fe 0x99c4e14c358d1a 0x1a344e64fd99276 0x40561c58bc2a003) (w 0x166a23fc04f08fe 0x3c946138e330a4e 0x86c32d838d0bea 0x11fc36585a3009e))) (q (q (w 0x27426286668b37 0x3b6477583ee8ccf 0x20b463489869dd7 0x17ac77583ef058e) (w 0x2bdc63c83691dfa 0x78c33c501b871a 0xf4c39988af0332 0x281c2d388790f82)) (q (w 0x1b344c6897d0ae6 0x11fc6eb901b0232 0x166c0dd86e9009e 0x30d661a89c68cf3) (w 0x101c108822b0759 0x3c0a1d6c38b05f6 0x196a6ebc38b0422 0x13c33c82111e16)))) (q (q (q (w 0x1edc2638dce809f 0x25f43d089868cf3 0x464366898d1c8e 0x31642978e868f43) (w 0x3bac1d88a171dea 0x1ad43d083691dfa 0x168c156838d15ee 0x6ec2d18e430a7e)) (q (w 0x166c374804f08fe 0x54c04c86f88f43 0x1e240ca8199029e 0x302c40a84cb0e66) (w 0x261c30f85730daa 0x255c4c0898512fa 0x1d4a4c0c98d118a 0x12ec11985dd1dd6))) (q (q (w 0x464605836d06d2 0x261c4c0861f0ae6 0x1b344c6898512fa 0x1ad436585eb0ce6) (w 0xab41c68af71c66 0x6ec2d187a11c86 0x154c2a7853f08fe 0x11fe2cd86e9009e)) (q (w 0x14fc2d18e5b1c85 0x3b6a027c04f08fe 0x196a23fc011001a 0x153e02786bb1886) (w 0x390a2cdc6bb009d 0x107c41647a1871a 0x281c16388790dba 0x2614110897d192e))))))) (q (q (q (q (q (q (w 0x1af435f81191252 0x180a20fc65b1786 0x107c1c6838b06c6 0x1ba40dd86bd0436) (w 0x107e2cd854f009e 0x99c3b482c71661 0x26144be8c19192e 0x1afc35e89290442)) (q (w 0x8741b4830d1786 0x196a110c65b06da 0x107c110854f871a 0x886027859b0dd2) (w 0xb1c17986dd1059 0x26144be88c7192e 0x1ad434386e11252 0x390c5e186bf0d7a))) (q (q (w 0x168c11087a10a7e 0x166c02786e90376 0x107e73b876a8443 0x13e02786c10441) (w 0xe342fa8d0f1e49 0x13c44d804f1c16 0x20741c58d948443 0x16ac63a84c70072)) (q (w 0x13c2d190190b4e 0x13c44c82211136 0x3bec81688688073 0x187c5ad8785058e) (w 0x17ac7804221914e 0x78c3238ba50b37 0x395c64b88af058e 0x1b2444e866110d2)))) (q (q (q (w 0x229436188a91786 0x168c156838d0442 0x229c26288ad1126 0x32ba370c04f1132) (w 0x28e42f681f90596 0x229430f8f5116b6 0x1b84455868d1cbe 0x29a440b8aff153a)) (q (w 0x1edc3dd87b90e02 0x229c26285ab0f82 0x22b4450888b0072 0xe602788991126) (w 0x17b6457902b1cad 0x168c2048d951cad 0x30c46d846e9809e 0x13c37483870716))) (q (q (w 0x6b47148eb7103a 0x229201cc04f0072 0x306c7f48c750d92 0x229c2628efb1b1e) (w 0x2a7437046e99132 0x1ee43808a6915fe 0x38043e087b70f76 0x22ac71985f5114e)) (q (w 0x226401c853f0aaa 0x78c2f646e1809e 0x161443486e90bdb 0x17d42f588ad0dc2) (w 0x14fc2aa88ab1c66 0x2072370c04f0072 0x38a475b86e98bda 0x155445586e10f0b))))) (q (q (q (q (w 0x288201cc04f0072 0x38cc293855b16c2 0x1b861c685f51e4a 0xe601c85a3055a) (w 0x88443484d30dd1 0x1eec3808aff1a8a 0x227463a85a70f82 0x22b436186c5114a)) (q (w 0x31a2110c8a7071a 0x3bec40e8ba50b36 0x229c1c685a3055a 0x1b2444e459b809e) (w 0x2a745ac8661114a 0x1edc3dc870114d2 0x16141e285a70f82 0x2f0c2cd85ed10d2))) (q (q (w 0x22b444982211152 0x13c01c88a7071a 0xe42a4889a8073 0x31da01cc04f0f0a) (w 0x2aa2110c20f05f6 0x22a201cc04f0072 0x17b635d859b9dfe 0xe9201cc04f0072)) (q (w 0x1b1c2cd46e99d82 0x189a01cc04f0072 0x220c41c83c5011e 0x272449a89bd1b32) (w 0x1e1633586b2809f 0x1e8611585fd1c62 0x38a2445c1bf1031 0x215a4c0cf1507ba)))) (q (q (q (w 0xbfc362881901d6 0x20640f18840940f 0x281c4308cff1ad2 0x1b0c42f8409080e) (w 0x169c4fe83a6940f 0x215a4fec57302aa 0xedc4fe8a218d8a 0x219c42f8267140e)) (q (w 0x27f63618039109a 0x168c40c8d951301 0x6b4204840d053e 0xe44fe81bf1303) (w 0x7b464187c0837f 0x5544c08ce50b4e 0x219c42b857301d6 0x3d720f6c039109a))) (q (q (w 0x2f0c0f649819f2a 0xe45b686c9037e 0x1b8466b41ed837e 0x1a3443246e18bea) (w 0xab443186e113fb 0x6fc01c85a30436 0x34e478a46e183da 0x20644208b8d03c6)) (q (w 0x218442f8cff1ad2 0x1b84503c84d10ce 0x6fc5e1803903da 0x29920f6d017037f) (w 0x222c08c808f09a6 0x168c15680ff1032 0x27ac78a40ff90c2 0x55407f8b8d03c6)))))) (q (q (q (q (q (w 0x1ad436488570ae6 0x27f45e18867109a 0x6fc29f86c310c6 0x1fda07fc03903da) (w 0x152c28b83370cba 0x1c8c54e817b0db2 0x321439584cb099e 0xc341b48119032a)) (q (w 0x16140a083c5003a 0x218407f8fff1082 0x2114428884d10ce 0x6fc01c85a310b6) (w 0xd2464b401d83da 0x33fc40c40ff985a 0x2134433886110be 0x168c6ca8a06837f))) (q (q (w 0xe40f6801d037e 0x7b630f8dde803b 0x7601c801d1085 0x159423180f90a09) (w 0x29bc5668c19179e 0x33942a685510e56 0x15cc07581551ebe 0x102c40c81ad1442)) (q (w 0x1b0c17a8c3110be 0xe34432884310b6 0x3c541f0884d10ce 0xe400e838b070e) (w 0x30c40df40eb8cae 0xe1c78a88430d86 0xe400e80eb0716 0x741c688651e86)))) (q (q (q (w 0x3e442d340eb8072 0x1dac3b28a551016 0x3e61e285851612 0x217c34686c310c5) (w 0x3ffc420814101f2 0x2134433886501d6 0xe400e838d1086 0xe47fb401d8d76)) (q (w 0xb54634401d803a 0x2f244f3887a81d7 0x1a4c01c885481f3 0xe400e86c710c6) (w 0x8ac12b85e2803b 0x6fe51d82b48073 0x169a202c3d10809 0x3b0c2aa868f0e4a))) (q (q (w 0x205436c86731e4a 0x15cc1338d7d0f82 0x36ac78a88e71e32 0xedc1f08ff3058e) (w 0x7647538409081a 0x1b0c11086c5003a 0x407c66d8f2488c7 0x390c20f45058d86)) (q (w 0x107e2d18b01206e 0x1b0c36284631e7a 0x309a231c5a30a0a 0x3bcc2278b4d0c22) (w 0x407c79285270ab6 0x2634330897c8a2f 0x152e494898910f2 0x118c2d185170cb5))))) (q (q (q (q (w 0x1536293855a8a2f 0x154680f8f2519b2 0x168c23185170cb6 0x40743468ec488c7) (w 0x155634789848a2f 0x1846600866f0071 0x118c62c822b081a 0x1b8600e81d9055a)) (q (w 0x31f2422c61f1be9 0xf1416a86471926 0x270c4de88371102 0x2d6c6bb488b9266) (w 0x261a4f5c2671afa 0x222a4fec8610a92 0x222e4de883709a6 0x281e40d84d31105))) (q (q (w 0x35141e28b59132d 0x209426989349443 0x220a51cca071442 0x27ac510881b05aa) (w 0xd7449a4a218e02 0x1c0451c8a21104a 0x8f419487589443 0xea41d382b10c46)) (q (w 0x134c32286470a06 0x27247e2814b05aa 0x3f644ce8889131a 0x28844dc893b107e) (w 0x29a457f8a9d1116 0x1eec3dc8a910e02 0xd3c3c887c10f6e 0x1e462d18b010cae)))) (q (q (q (w 0x28e625d84b71315 0x288451dce4b1309 0x1eec3dc8aff153a 0x177451c85a90f82) (w 0x19ac1b48367033e 0x14fc8118e650d6a 0x31643628b010f22 0x1b0c00e85a30f42)) (q (w 0x1b8479e82ad08c6 0x1e86362841e8f23 0x1b8479e87910d86 0x1e460ad8a9e8dc3) (w 0x288642685491251 0x2996420854910f1 0x220444182d513d5 0xb5442249eb9036))) (q (q (w 0x209449989351272 0x1fb413e4845909a 0x31641258e5484fb 0xab40ec8ea7081a) (w 0x1fb63708463003a 0x20ec3398b8901d5 0xf1434986d9138a 0x1f043808d290a96)) (q (w 0x1ee454e87b714d2 0x2a7e2d18b010b4e 0x152c54f86931399 0x1f0438087b9153a) (w 0x2c042d387b714d2 0x2a742a58f730b46 0x1edc3dc870114d2 0x168c58085a70f82))))))))) (q (q (q (q (q (q (q (q (w 0x40342a488568a97 0x67c1b4830d100a 0x1c0452a85a91472 0xf1436c88151026) (w 0x17745328a211e7a 0x1ad433980ff1caa 0x152c29f90231cca 0x2f0c62c8f3d003a)) (q (w 0x2c0415684630dc2 0x1b2432d87ed0b46 0x3fc359454b8dc2 0x3ac4414a399e02) (w 0x19744e24a9f9036 0x222c36c8e1916b2 0x1ee43808aff153a 0xf142d387c10f76))) (q (q (w 0x3ac4e4488b8b0a 0x3ac49a4b31907e 0x2a7c598888b104a 0x20642a4882c9117) (w 0x204c52a85a909a6 0x29942c283c50db2 0x19cc510902313fa 0x17ac445853f0d6a)) (q (w 0x152c79e82ad1472 0x204e37084630fda 0x1b6a445ca0713d5 0xf1436c8ac103da) (w 0x1ee457f8a9d1116 0x145c2d387c10f76 0x7b679e8845186a 0x390c0f69001139d)))) (q (q (q (w 0x1fb42a585a31026 0x2ff20f6c4630dc2 0x6940d4815b1d1e 0x270457f835c88c7) (w 0x1a3c3dd883d138e 0x20121aec5ab1516 0x38d423145179992 0x7747c78463989a)) (q (w 0x147c2fd855a8a97 0xc6466086b31e8e 0x1b8638090368a3f 0x1fb625d85a50f82) (w 0x2bc0d3817117a6 0x390c20f903d2072 0x1b14409c5a31602 0xf9c1a486c30a3e))) (q (q (w 0x103417982ff07e2 0x31340ee85a30812 0x147e00e81ed0a96 0x35fa2a5c0a11acd) (w 0x27a2422cbfd0466 0x4cc3f1488b8142 0x1f8c7c78bfc8fc7 0x740f681dd1d22)) (q (w 0x152c4458cc693d3 0x156c2148bfd0c7a 0x1ad435985fb0bb6 0xfc413e83e70692) (w 0x22bc20682f305fe 0x196c0ee8ea10fc6 0x27a428f85a3055a 0x35ea0f6c1ed003a))))) (q (q (q (q (w 0xe3455887e70d1e 0x740ec8e9103da 0xf8456980108a3f 0x56c0d3805b0a5a) (w 0x3a441c5838d070e 0x68c4c2463d83b2 0x169481d87c106ba 0x102c163904b05ea)) (q (w 0x1b0c006857307c2 0x2a2c5538ad32016 0x57c5a1838b070e 0x18f428f8133034a) (w 0x168c721801d03b2 0x35e20d1c1ed071a 0x3cf43d0435d8cde 0x1b0c0f6838d0346))) (q (q (w 0xbd47d9840a8347 0x18f661886a08a3f 0x2c0415387ed0ca1 0x168c721863d1632) (w 0x1b0c36282ff18de 0x7b41c5838d070e 0xa9e00e81a303ba 0x3e3c10081fb0c05)) (q (w 0x1f8c1c5838d1d22 0x40f481c463d83ba 0x107e2d18e43083e 0x37c0728457008d) (w 0xd8c100860281bf 0x2bc20f44578262 0x7743f184570352 0x740d1863d0d8a)))) (q (q (q (w 0xe341c582a70d86 0x3c409441f83da 0x18f436281dd083e 0xa9c361801d0346) (w 0xe3432d81ed071a 0xf8456d41a383da 0xa9e098820a83db 0x107e1c686cb0aa1)) (q (w 0x4c43e186931af5 0x20f4049897888af 0x18f6798883a8aa3 0x68c363841f0cb5) (w 0x96c22e441f8b46 0x117635d8b6084b7 0x3d3a350c0bf1d65 0x6843df47a1855a))) (q (q (w 0x49e1a781268343 0x382223bc4770085 0x75c7c747bf884e 0x1fb62158cac8fcf) (w 0x378a409c3891d71 0x854042483d8206 0x222e1088f0a810b 0x32ea4f4cc431bad)) (q (w 0xd0474649eb884e 0x2a7e2e58c7a940f 0x3c8a3d6c1bd0f59 0xe3c7fd4ac1837a) (w 0x2c667f78efa95b7 0x16c2153c133054d 0x80c1ab45b1842a 0xd5e10b86348407)))))) (q (q (q (q (q (w 0x119a31ac38d1e01 0x4040d044679d16 0x2d360f08b8a8343 0x27aa042c1d90109) (w 0xefc5f149eb88a6 0x2b6e1088ada96c3 0xd5a242ce8b0909 0x7345f5435785ee)) (q (w 0x6d60da8a6296db 0x37fa531c693118d 0x4cc22b4425884a 0x296e52d898688af) (w 0x2e26099813103f9 0x190c5c5c61f106d 0x1eec57f8a5b01d6 0x2e2a598c5a71662))) (q (q (w 0x191c3218b8b89a6 0x16a45c586d4971b 0x1fc43f58a55153a 0x27f46148673171a) (w 0x6b4598853f2046 0x107c36586c703ba 0x7640d186cd1602 0x42598c5a3003a)) (q (w 0xb1c66f8c97079e 0x302473384571662 0x28e42f586cb0436 0x168c0d186c70e9e) (w 0xab400e81dd083e 0x21c55685a688af 0x10a45818066955b 0x30a460d83231c8e)))) (q (q (q (w 0xb1c556853f13fa 0xc5410e85dd19be 0x6ac1b4836d1dfa 0x399c51c85eb08ae) (w 0x1b2c0ee81ad0e9e 0x2c04156841f0d8e 0x740ec81a30d9a 0xec41b444578b46)) (q (w 0x68c00e8457033a 0xec60d186c70a9e 0x196c51c8b910819 0x107e1d8841f055a) (w 0x323422bc0111089 0x22bc750840d079e 0x107c202865b15ee 0x1b1c1d881a3003a))) (q (q (w 0x68c363854f0346 0xa7614e8b9c8347 0x68a1d8c4d31d49 0x1e3441244058d82) (w 0x18cc328441f926a 0x1d3e1c68bc28a9f 0xaca22bcba308ad 0x249c04984a70c0e)) (q (w 0x1ae4342855b120a 0x17ac5488ac70d66 0x134c07587c10f6e 0x24d4412841f1732) (w 0x18f2159c5a31266 0xac415b82671d02 0x262c2d587c11522 0x12dc57d84b8883f))))) (q (q (q (q (w 0x1ae4342855a955b 0xec45074afb8d66 0x1d5452a85a70b56 0x17745568087056e) (w 0x107c48286bf15f6 0x2f7c2d182b31a52 0x874621821b03ba 0xf8c20382c71caa)) (q (w 0x2bdc202874f08ae 0x68c32d838d003a 0x20ec349882c8567 0x27cc3f4864709a6) (w 0x17ac51d82670562 0xacc51089fd1cca 0x115c1f18407058e 0x2bdc2d18e55043a))) (q (q (w 0x1d3c62181dd071a 0x740d184050cb6 0xf7c6168e7e8567 0xec435e82b28763) (w 0x310c00e82ad03ba 0x115a159c1a30cb6 0xf7c1f18e550496 0xe3457b88af081a)) (q (w 0x107c0d682b2883f 0x68c00e84050cb6 0x15440499006803b 0x19b42f242b3a006) (w 0x107e2aa89c0880b 0x760d186bb0039 0x38e20d1c29704fd 0xe1c3ff445785f2)))) (q (q (q (w 0x1d3e30f89a08aa3 0x1ffe00e81e11435 0x3e82507c01d1435 0x6643958a6f0d8e) (w 0x23c361868f1ffa 0x1b1c3629036955b 0x2bee361872b14de 0x2ab457d86c71301)) (q (w 0x79c0f48aa92012 0x1ffc0d6865b141e 0x48c5e447ff9672 0x2d643628b009303) (w 0x268c4e88d7d102a 0x77443e8505078a 0x1b0c4d0826703b2 0xe3415686c7125a))) (q (q (w 0x27443c94a0f9352 0x141409189a30332 0x1b0c4d0826710b2 0xe3415686c7125a) (w 0x14160d68831011e 0x21f4556c3c50b89 0x227c28281e310b2 0x268413389a9141e)) (q (w 0x1aec363892d0d86 0x744bf8693134a 0x15ec28945058ffe 0x283e696901e8a27) (w 0x5042894afb8bea 0x66439486429663 0x48c047861f05aa 0x273441d89bf138a))))))) (q (q (q (q (q (q (w 0x1fca394c69310c6 0x187c16a864308e6 0x20b44c28987011e 0x28e42f58729131a) (w 0x20f2239c38d055a 0x36dc77e8c250802 0x11cc6b985f506f2 0x2bdc0d682ad0d96)) (q (w 0x7842cd81e9071a 0x352a1bcc7ff0a0a 0x303c09a848f001e 0x16cc01a842f1842) (w 0x407c613852718f2 0x11cc3df8f250bea 0x2bdc0d682ad0436 0x166c3ff81e9071a))) (q (q (w 0x2662239c50503c2 0x273441d89371662 0x3e54289897c891f 0x1a4c4c6882d1252) (w 0xde423986c9091e 0x7a43ff869b069e 0x7842cd81e71a52 0xb5452443798a0a)) (q (w 0x20ec4e28123011e 0x6fa239c69310c6 0x3e5404782d504ce 0x20b44c289871252) (w 0x1b0472a821d08e6 0xde462186bd0762 0xe340d682ad0b36 0x7843ff81e903ce)))) (q (q (q (w 0x3efc32143798a0a 0x187c6be87f3102a 0xec613388a71df6 0x1c0c6e686831cb1) (w 0x22941d88e1b1e4a 0x21a444983c50d86 0x1b1c1c68af7115a 0xb541e286268763)) (q (w 0x11ce4948f95011e 0x4d47ed8e8f160d 0x2d6c18f84bb0992 0x2bfc5428e3106da) (w 0x664524872f043a 0x24cc49d8825011e 0x123e363838d1e96 0x50439882431081))) (q (q (w 0x99c51781bf0eaa 0x206c55688188487 0x144e1338243011e 0x8745378a891c61) (w 0x23c5e48a490e56 0x20dc0918141078a 0x144e289885f1102 0x20fc4e1808f0485)) (q (w 0x1b1c027848f0a26 0x3f7416a8836809f 0x29bc1d3824384ce 0x325c81383b70e56) (w 0x13c1638b191ad6 0x11cc4c3404f8d8e 0x263443c882d130a 0x3092027c6c7009e))))) (q (q (q (q (w 0x1a0c3358fe10026 0x13c59d8f250bea 0x1b1c1c68af7035a 0x7a40f383b10d86) (w 0x1ffc28281e106f2 0x2112027c3790d76 0xe1c6f543799d42 0x11ce4f1855c8763)) (q (w 0x4cc5a1448f8b76 0x144e5e18c588a0b 0x21c22aec14b1111 0x312335c92b0af6) (w 0x2be4239472980c6 0x164c7e485b688e7 0x28e60db881a8fff 0x221404781b11a91))) (q (q (w 0x2a26454883b1332 0x220a598cbcb1085 0x2b3a59dc8a7035e 0x2f225c5c3d1079e) (w 0x2f0c5674b8d835e 0x2cc40d78a389723 0xbfc23985ba9473 0x7455e447389e6)) (q (w 0x4c0fd8e309747 0x323482d800d0022 0xe3457b869b079e 0x95c31a4ba5853e) (w 0x4c7274bcb8422 0xfc61f88e55001a 0x3a0c6fc807b16fd 0x1ad42ab8af71af6)))) (q (q (q (w 0xda45d18693071a 0xcec1a486b30bf6 0xa7c5d28c5907e2 0x10345e588af15ee) (w 0x196c156838d009e 0x1ff406380e097bf 0x3a0c6fc8bab0936 0x96c57b8c25001e)) (q (w 0xe3435a85570d66 0x37e47548b94818f 0x31c7508bdf0f86 0x8cc2ee85fb0aae) (w 0xd241f386b30d6a 0x2e8c62c83f10676 0x2e9414f8af7055a 0xe342068bcb115e))) (q (q (w 0x3c92063c65b009e 0x2f7e1c683f18692 0x31c5ef85f50c69 0x31e027865b115e) (w 0x1ca65208729169d 0xf8c72a824b08fd 0x2bdc457840d07aa 0x31c2a8865b071a)) (q (w 0xe2c20440c7809e 0x14842474be3809e 0x1fca290cb870b76 0x2a1c5ad87ff0dc2) (w 0x2b4c36285210976 0x1b8636189851516 0xacc5f5c4c91415 0x26143708c01a006)))))) (q (q (q (q (q (w 0x40243618a8b154e 0x1fcc3808fd48dc3 0x12ec5438b5b0ffe 0x1b0c4e086c50a42) (w 0x1b8434789c11802 0x1b0c5458aa715a6 0xbcc1508a192012 0x2f8c00e8a1b200a)) (q (w 0x102c36382c7070e 0x1486063804f0812 0x102420583872061 0x14860278be30a42) (w 0x1552308c24b0c21 0x2a141588b3d04ce 0x87436290370ed2 0x155680283dd07ce))) (q (q (w 0xa7c1638aa70c22 0xab406385210d8e 0x2d02308c0c70d86 0x21e48058b930af6) (w 0x2a2c55389850d8a 0x2e4e0a58b408dc3 0x1b14443900b1dc6 0x2a9c370868f1382)) (q (w 0x40141f08a191516 0x1034363838b151a 0x31c290804f0c22 0x16ec22d8bcc8c23) (w 0x31c361861088b7 0x31c3638aa68c23 0xb1c14f85548dc3 0x1b1c3618521081a)))) (q (q (q (w 0x31c308804f14ba 0x36fa290c6e1055a 0x34008801303f6 0x129c232841e8aab) (w 0x1da480182b30f36 0x402c81b84bb09c2 0x11cc0f686c5091e 0xe1c50d90050f7e)) (q (w 0x1b1c361801d0a42 0x31c308804f14ba 0x7b62c685b8809f 0x13e06386bb009d) (w 0x180a063c31b03fd 0x40c09a42b3845e 0x229c4c08882883f 0x36e4010447390c2))) (q (q (w 0x2a841c384088a43 0xb9c15985d11dae 0x13c010458d85c2 0x1b8633783668c23) (w 0xb9c1598be3845e 0x13c32d80210806 0x261c23989348807 0x30062b985a688e7)) (q (w 0x40d2612ca1b1c86 0x1edc1e28c2503ce 0x279c0aa89dd1f82 0x2a2c553900b1552) (w 0x19bc1b78119054e 0x97c140838b0566 0xafc72980871b72 0x100c11786c50586))))) (q (q (q (q (w 0x1b1c01086c3035a 0x2a52201c65b009e 0x394c6d44a9587c2 0x100c2c6822f0816) (w 0x13c36380210d86 0x3a4c6dd44038cb6 0xd741b7458d9712 0xbbc11782c31bf6)) (q (w 0x286c0aa8c8486bb 0x15b4553900b1552 0x44c08c81010316 0x2bbc709888f06de) (w 0xd740fe80c3063e 0x102c0d680d70b1a 0xa0425d82990536 0xafc72982c30ca2))) (q (q (w 0xbbc1178e8b1cf6 0x13c36286c70042 0x13e32d84030d86 0x64a06bcb3b10c1) (w 0x308c41c41138286 0x7840f488a71b32 0x84407e4193835a 0xa0616a8bea81fb)) (q (w 0xf141aec1410749 0x22742bd8b928807 0x163644988a510d2 0x2bbe43181af1109) (w 0x26822c6c58d114d 0x36e259dc92d1fca 0x34e25c9c38b05ce 0xc1114beb870e)))) (q (q (q (w 0x7dc39a87590e86 0x17242e68e248007 0xa2c19482370006 0x28bc60c83a70572) (w 0x29bc5a58a8504ce 0x7de0aa872b0e5e 0x229211bc38b01f9 0x70c40e45c99462)) (q (w 0x28c651c8b3110d2 0x3cea51cce03057d 0x2cc64638ec30a8e 0x30967608f271139) (w 0x19d20c9c1e70325 0x3d6261ac09d03ee 0x8dc1594c6987c6 0x184435d86c10436))) (q (q (w 0x10ea11bc04f0d7a 0xb0c2a78031095e 0x8bc73c8daf0bd2 0x174c2fb861105de) (w 0x1aec1a683ad0436 0x13e02786bd046e 0x36e418d83151b4d 0x288a11bc22f06ce)) (q (w 0x394a1a6cf0d13ee 0x383c44a43ad844a 0x744413454f9fea 0x248c0e9884c8bef) (w 0x27de0eb8cd08c23 0x31be0b4816310d1 0x1f1e0b2815d0f8d 0x218a63acd7107f5)))))))) (q (q (q (q (q (q (w 0x1df45064c778706 0x16ac67787c10d4a 0x1bf450646a585a6 0xb4c35186a70c8e) (w 0x17de2fb884e8d47 0x11a2353c15b1081 0x14462b385650a22 0x2ff4104820d0731)) (q (w 0x250c767893e841b 0x4c455a43999296 0x2ad60368ce28dfb 0xeb263dc1ef030d) (w 0x344477743ad85d6 0x7540e9881898fb 0x228c0e089489907 0xfe450183a4991b))) (q (q (w 0x34aa501c77b0ed6 0x1b343648c99005a 0x324e00580090d8a 0x3862041c3ed0105) (w 0x11b45b543ed861a 0x8b405e8d2a88db 0x32be05f8d5a995b 0x2a4e75f8a930021)) (q (w 0x32ee2e985d50c99 0x15ae23a8bd30ad5 0x2912663c701074d 0x15aa522ca0d05a6) (w 0x292c060800f0a16 0x2d428a450b8436 0x15ae16986428a2b 0x179212cc2591785)))) (q (q (q (w 0xb7c63045e5843a 0x332616382be9787 0x3432093c1271ee9 0x24c1404cd78992) (w 0x7260e488188503 0x336e0e281cf1035 0x21820e4c1c91081 0x180a671c839039e)) (q (w 0x1bba104c1fb0412 0xf2c5ac460385be 0xdc43398b1699ff 0x2bda687c6b90d62) (w 0x344610c8213072a 0x38ba69cc61f1265 0x17d42f18d4b8496 0x5a43e24d5b9e52))) (q (q (w 0x346c2db4d6782ca 0x2d3409b8a409ad3 0x180e1e586029ae3 0x826b9c9af085d) (w 0x336c0e44d7795c6 0x21340e288708393 0xdde1bb89089b2b 0x24644378b411235)) (q (w 0x15744ce4b419242 0x11941338a608abb 0x254c30f8e8494c3 0x21cc4a1894b127e) (w 0x1a444db4d99929a 0x26de0aa85648d23 0x227a1a9c26706a5 0x36a681788591e66))))) (q (q (q (q (w 0x25b449f81d51055 0x203e4078b589b9f 0x29a425388df1c2d 0x220246fc465158e) (w 0x21ea6ebc85f038a 0x22526efc857038a 0x378e439884f035e 0x28a26fac1b91081)) (q (w 0x11946fdc14b078a 0x169653585a49bff 0x2bfc54e880f16b5 0x82407c7bb0f72) (w 0x99c6ff4a6b85ca 0xdd409089e09c07 0x24c33c85a88243 0x1a0c60a4375898e))) (q (q (w 0x21640e788308cf3 0x2cf46b249e19906 0xbec6f84b3d9382 0x1dcc4ee86749907) (w 0x28fc6584d658042 0x18045fd4a3f874a 0x382e0dc88189c13 0x18242b084311979)) (q (w 0x2b1c40b8aff094a 0x187c262880b1022 0x385a2b0c46516b2 0x2052304cb5914e6) (w 0x37cc4534a73998e 0x331e04e8020997b 0x37c26f9c1e70739 0x37d25bcc39316f2)))) (q (q (q (w 0x1d3c4d14df58366 0xe8c1a88ce88e9f 0x386e04980149c27 0x265a073c61f01cd) (w 0x2ee2714c96b098a 0x19d444f4e3588ca 0xef45f34e39931e 0x395e0348ae29c8f)) (q (w 0x39660a583bd1451 0x153c4a28c63113d 0x318e1be86f48a9f 0x251272dc2d307ed) (w 0xfda2fbc9e10bee 0x284c4a64e65858e 0x39de56e80209427 0x37d442181c510d1))) (q (q (w 0x299c5db4de39bc6 0x8c61188d229beb 0x211a308c6111259 0x89c50848478fce) (w 0x348e3a789a89423 0xc74788822b06cd 0x37d66fa8b589cf7 0xad213bc27703f9)) (q (w 0x10b42cf4e7f9b1e 0x6f4611459f8856 0x3a1e1db852c9d03 0x3a361698fe70569) (w 0x3a4e27781df0b75 0x244752c2df15e1 0x385670a88a49d4f 0x2c7a082c10506d1)))))) (q (q (q (q (q (w 0x35641b78371061a 0xb477b4eb3845e 0x3ae609188629d6f 0xe4c66e86011941) (w 0xe4e62182110c02 0x49e69281271121 0x19c2650c31920b5 0x15ec6fd4105820a)) (q (w 0x6544f38f4899bb 0x3afe7b1882c9bf7 0x2a7a761c0910331 0x3b1632386450522) (w 0x2c7a767c3cb0db1 0xfda58fc35906aa 0x1ac41b885eb18be 0xe5262fc2d30d6a))) (q (q (w 0x75c5cd4edb868a 0x16142b988851332 0x1b2c6a58df69737 0x8748074d4b8bea) (w 0x27cc56382b70952 0x18f40e783fd0ee6 0xbdc25d89011076 0x383461082c705ca)) (q (w 0x25dc607821b0c5e 0xd145678b5110c6 0x2804654894f06e2 0x407c35c8c151c12) (w 0x17d434a891d1366 0x79c2858a8896a3 0x1d54180873103c2 0x16e404382b701aa)))) (q (q (q (w 0x2fcc48084b5043a 0x178c5ee82c70546 0x313c47f8a4b196a 0x139c10d8dcd1842) (w 0x2d445b58d2d0aae 0x17d434a891d1366 0x2a262738fb08a17 0x2b3c59186331841)) (q (w 0x2dac60a8e090d0a 0x17d42858cb71512 0x142e34a891d1366 0x2a2651189df1961) (w 0x2d464ee87731965 0x1ac41b885eb18c1 0xdc45e14bf38d6a 0x1ad42f581b1129e))) (q (q (w 0x14ac65388851852 0x16dc53e883b0b26 0x12ec64784e3150e 0x271434a891d1366) (w 0xb1c29041b18a16 0x29345db8eeb86e2 0x100a777c3cb1766 0x2e2c36c89370ebe)) (q (w 0x253c457888b076e 0x319427e85031dde 0x29bc5668a9d0ee6 0x312c043872b13ba) (w 0x2bbc25a89990246 0x22144368b5d10c6 0xe744e6856d0ab2 0x6c45de85b90b76))))) (q (q (w 0x1a6c34a891d1366 0x14820d8c50b138a 0x2402281c2c705aa 0x36e45c5903f1a9a) (w 0x1a5448e838d192e 0x351c10e8b1a8a43 0x140c4808305056e 0x3a3c04389c51076)) (q (w 0x38c258dc695123a 0x2dc6ac822f1aa2 0x1cbc54285211636 0x48c0438e8f0332) (w 0x140c454898910c6 0x24744e2838d1076 0xb1b8d2a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,106115153797167),(16,1425454),(20,12483739734),(21,13423141001),(27,648580474520084527),(28,124257096310953),(33,12886425686),(37,309514329630138465305336471574),(39,16644579511),(42,827043686533867342118183862342),(51,8634058125577939419334),(53,8043694749126906568850),(65,2810220604971159580451556195410905767842283658),(66,7121258451406152687760),(99,842273747645841542),(107,1080950782457413665),(111,53198934889708114599313542),(115,896306371543924372040243961903),(117,34155991763778151293124625),(124,86446239585456102966550550),(126,8929061902373466005673),(127,616568195125877223662843969680),(130,604188189753717388217981264050),(133,703177750965524787600633831443),(134,9335137999114659856584),(136,1094503917638238408),(137,2170443156859309796560849583915022),(144,19647258425742143007178777),(147,12215107607),(163,1121528814205796553),(176,842259452384034902),(185,981886983952621703),(201,708174246322318525155548987471),(208,85222285762590),(209,1053939631262097546),(216,616567287878173228225578852383),(218,3579078221848289452046),(223,14508844018487257410519054),(228,85771571175457),(246,1139534415481405600),(251,5821333838919109726230351664373774),(252,23757471843),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(257,13578425000094364835885),(259,14905419600110310195234),(260,9150666048725119484038),(261,95117554827398),(262,9150449852303505703046),(269,16242262243),(271,76473745672688417816322255),(272,1135039612953567401),(273,1324087979945549830),(276,68915671629080378624761991),(280,96768768483463),(282,819750800968704143),(283,8412584595156324769967),(289,594281947880267333963476230187),(290,16616688727486171559200521059907477510),(295,1089973376486105234),(300,1089995367121346729),(301,15637487750),(302,132504641470609),(308,2170465435547780508135207559380998),(310,10994736881380184383498),(315,842269349062525062),(316,1058448728514674830),(318,6862972516324592582815),(319,1053937981860438154),(320,37783101309046414865981457),(321,1053944579064422543),(330,16616688732437931716369072554770653190),(334,1067478468093370536),(339,824253850236149898),(343,136905372336237),(345,9150666048727602815144),(349,122406174417886809864421391),(352,91282459688027047539900463),(387,1080969475564880016),(388,7711671377345536802966),(391,14020088509750865256508),(392,9187505493131415617696),(393,11289920813158069854226),(400,56826413423925238221193367),(401,1135041812513849524),(410,8412728726289198088337),(422,2535581004225145997741678519263246),(425,37782879758955350617096239),(427,1121528812594897041),(429,75264044999739703767072925),(430,11584825526706189361181),(442,29319845682389375690997777),(443,1116998272918487097),(444,828762947488833674),(448,9187505493132220924064),(457,1121529364297031849),(459,9150454358654328406176),(460,856725237389638869256136818714),(462,9187505493131415257245),(470,1085468127255666827),(472,869297544702107808),(473,842269348727054478),(481,1085491220019667089),(499,103916131229862),(502,11585361481450796834863),(503,9187347846252058771629),(504,1121528811051483317),(511,1085495067438088337),(513,11585118260681968443421),(514,9039999098383769165990),(527,98416895123590),(528,14499591248083033849922),(529,9298244509316563935374),(530,1008923428546789520),(538,1468216364308684806),(550,127558517137609),(552,309514329630138468605683433501),(555,869295344739156113),(557,68009751991583458383241356),(558,133606837706953),(561,73449032767654550889013386),(563,76171514199765411257778348),(564,262473514573395310948597170186),(565,12175328519691929477130),(566,75264044999738604926918859),(567,1058459725644046478),(569,86447051377357769155674144),(571,102265118662742),(575,1026919682631073959),(578,1085489020795486384),(583,1117016416606290080),(590,9298244509318241714317),(591,1139512971044724822),(594,12322906976431257542726),(620,579421832554398342737652990090),(622,136905372745894),(623,1026937277300465809),(629,1085492868750647441),(630,13023757126250176700438),(641,828762944333815825),(642,932345738918355079),(645,1121529364297293938),(648,470970237928200221631537325737655631298570),(649,4908937393640095039091412451983504),(650,1058460275534192779),(651,37782326473739374294351901),(655,1085495066498539680),(656,6125904267589501910032387653632014),(662,56826155070416369027793036),(665,29319661219454985995280398),(677,986376289995858059),(678,134705208565960),(679,123158188507169),(680,1139516820879220896),(682,8412733224389119934632),(686,9298140883638609731611),(688,309519165923789313520307920956),(693,13577312604388730609711),(703,123314123386407213708361757),(705,309517351944682983435171766286),(708,1026944424931451080),(710,4868357726708106529163214493966366),(712,626471413208890032881357258924),(714,1139536065151606984),(715,15200626080674470035473),(717,16241639454),(718,11806353092076122865689),(719,1135033015212941530),(720,9298172442926029996188),(722,1562802403186245712),(726,2535581007247682056356713288040480),(728,626471412655375103085254189233),(736,101167352135855),(738,26296350451642499535708185),(740,747786512751789650465547075598),(748,616566981956874076480680198176),(754,127558517047335),(758,16979836958),(760,7627077364375599745621268613234728),(761,1621361843598065704),(763,123158188392481),(769,309519165923766788923356061713),(772,309519165923766794971609792538),(776,1008911882129981473),(784,11142189231282564972561),(787,32340979549718945017839630),(788,13429788191944845393964),(794,76171514204269011489185972),(795,1135039063399416012),(796,105558887899153),(797,76171219020335037466517712),(798,8929151952371149299727),(800,86867190489121),(804,1058442130840871051),(805,936862535503831185),(813,2031858),(816,940939013525403965817992208413),(818,75264524628598619060306077),(819,279803768576604364068803043350),(821,8043618171438351753274),(826,86441553765684210439553055),(828,1121529914053034165),(830,13724918087124272185396),(837,134702658117778),(840,16644874295),(842,1982519),(844,1837534626315943990),(847,37783396411922745173442592),(848,932341339932188702),(849,36574175408367542557073440),(850,299615645240530850851462701088),(851,716157562231423000),(852,75264044999734752810606737),(854,132505044066449),(878,264946673646399610962649014289),(879,9039918025895102906524),(880,1094499516370313382),(882,13825368142),(883,16242032718),(884,94906506713487256108621874),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(889,19940793260981850029514220887196844084),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,7637776301465502171283),(895,14206428078128464511811598),(896,3547451),(897,1121529914053107925),(899,96768164479022),(900,3318029),(901,9187505493131348123793),(902,3318031),(903,3481873),(904,3547409),(905,10219946622982417875010),(909,3449113),(910,3547417),(913,3416349),(914,79171347464225),(915,3547421),(916,557135284479358203315394576518),(920,3514655),(921,3547423),(922,14499591230488700059682),(923,14647165183078376472610),(924,14794739135668052885538),(925,1765477032278016054),(926,1094499516303065238),(927,1139547611231617208),(928,3186983),(931,3186987),(932,3219755),(934,1085495068646301872),(935,8855491120847081283680),(937,62871780463815627174445190),(939,34155991687194967395319822),(940,282280554095039643588122443794),(943,36272091640008663909163026),(944,9335079445721628868768),(946,3383611),(947,2580783),(950,2515266397298923014271456770277404),(952,80273610948675),(958,3547457),(959,3219811),(960,2028448957264014187361744988487686),(961,3219787),(962,1121529913448792243),(963,14942313105852063088706),(964,15052993570294320398402),(965,3318087),(966,34156139337730741036646417),(967,3285347),(968,932333094467510411),(969,1292559484488859662),(971,309519165923762285324668370958),(973,3481935),(974,564568667813843078033297686688),(976,1080969473349263407),(977,3383639),(978,3449175),(981,12802603372845937917984),(982,2398346971400487747601),(984,3514715),(986,80273610948709),(990,3023201),(991,1135039612953829577),(993,1089951383434608754),(994,1080944184179867760),(995,6899798441129537486876),(1002,2974017),(1003,32644945066125572801159182),(1005,3481963),(1009,824246703410520199),(1011,87421711687819),(1014,8892389116998885998797),(1015,1053922586415644778),(1019,297140974714950986839901093940),(1020,136905372442797),(1021,3579064710499651502097),(1022,1013423729370775712),(1023,8301994203254759858316),(1024,1292566082363998234),(1025,3449209),(1026,11585118278274758623261),(1027,869298643206905942),(1028,1026919683100868776),(1030,1878069771338743868),(1031,874044004309795995606527475792),(1033,1121523862846480534),(1035,3383659),(1039,11806208973589243494429),(1054,6936818040514165268627),(1058,828762947421618314),(1059,5866771760855215292440),(1060,34155733468816078933327889),(1077,34156139261156903793066016),(1078,1026942225639629000),(1093,1135044011536949417),(1094,1562766664964194318),(1095,1085492868750647503),(1111,1121502422705299616),(1112,783706608773414958),(1114,819754099772031030),(1116,837749804301860922),(1118,864771402066083904),(1119,2312358119223893354409706884513798),(1121,927821796849270862),(1123,98967590600790),(1125,981864992377716826),(1127,1008886590141939808),(1129,101167351906343),(1130,7822338331537795268742),(1131,66497856896837421320347796),(1133,24181431311140196295327758),(1135,1022586835349055243417073352783),(1137,932341341542989959),(1139,1135006073687965820),(1141,623997044324487280414646984908),(1145,1121524412534620214),(1146,124258706972807),(1147,127557241856135),(1148,1139547609419415733),(1149,9335137988668561154249),(1150,2434178864865468816020628893401122),(1151,9298244509318241714379),(1153,1085495067505270953),(1154,136904365957321),(1216,86441406101644783734988825),(1221,1080977169931051089),(1235,12322780866295170981919),(1243,12765561280206010277919),(1256,8264925050529462878257),(1257,13023964301730452537376),(1258,864786795631353905),(1259,2974049),(1260,125359158403281),(1261,113813011112078),(1262,3383583),(1263,2629919),(1264,123154966519841),(1265,123709354016928),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,9187568552321285021865),(1269,1135044011537080521),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,133606435258566),(1273,3383599),(1274,12986944725439260139551),(1275,6752224489640446550161),(1276,43222677133952839026204694),(1277,10588867995857018429471),(1278,131948912320601),(1279,8855148803293056737310),(1280,9298280542513911234761),(1281,1059731987518848873676346228762),(1282,8412692695292820635790),(1283,103916131229846),(1284,136355146186839),(1285,309519165923712734181814820878),(1286,11806425149669892284448),(1287,616566986015765833424005767351),(1288,136902486646953),(1289,8855301932278463569979),(1290,981834202628743191),(1291,9298262516566905512115),(1292,16644964464),(1293,16644833376),(1294,131953610063959),(1295,136352327458880),(1296,102261091672122),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1299,14020088509750529499195),(1300,27808651491857247890653210),(1301,16644489303),(1302,2031798),(1303,11142315338119512449038),(1304,86871888756769),(1305,1008911880251637793),(1306,1013406134097330321),(1307,11806479192865622130736),(1308,8633913992795529773222),(1309,128657893703769),(1310,12214525976),(1311,309504657079788838461712367642),(1312,1013416029701980302),(1313,1121530462668038328),(1314,34154552733070276633559054),(1315,1292559484488826894),(1316,14508844000472858901004302),(1317,127558516924591),(1318,19647258394216945615552526),(1319,1085491219751624864),(1320,932341340871843994),(1321,80273610948694),(1322,3514721),(1323,2892097),(1324,1445708812874547232),(1325,16242311280),(1326,1085473625350676640),(1327,3514703),(1328,264946674421302480245042307086),(1329,98967590600819),(1330,85768417255452),(1331,3121473),(1332,3383643),(1333,132503030833198),(1334,1103507267864068296),(1335,3416379),(1336,2580767),(1337,1715904447336759322),(1338,1134987379708313724),(1339,76169447916704787734986908),(1340,594245071879327059109264850984),(1341,8412728729038447321295),(1342,9335079445721628926112),(1343,869298093987979409),(1344,124257096294505),(1345,29319845722916825407553568),(1346,3481903),(1347,1026944424327389391),(1348,309512515282083774287235506190),(1349,16913465468),(1350,106115020226720),(1351,12215107614),(1352,3547439),(1353,68915892971990466314748043),(1354,869290946961080477),(1355,16912924796),(1356,100617260753046),(1357,2892119),(1358,3416445),(1359,36271648728982117673140258),(1360,8412584596255769239727),(1361,932341891634380959),(1362,14315123807345938333762),(1363,16644522042),(1364,16644292638),(1365,2892079),(1366,37782141862161457011204121),(1367,7084265876919165763648),(1368,824241204979908742),(1369,842260551895662682),(1370,114363102224523),(1371,136352328237120),(1372,136354475720800),(1373,16241918016),(1374,16242180192),(1375,1085473625686343855),(1376,2398328957001978265617),(1377,19647258394225192422604814),(1378,986388934446801043),(1379,3383631),(1380,3579082724901046706193),(1381,29319698112943135964528654),(1382,3416411),(1383,1089970077414260850),(1384,1139547611231748312),(1385,2031845),(1386,9187564022332975931565),(1387,24181431293125797785845777),(1388,136904834941014),(1389,1139547607406141609),(1390,127556637876399),(1391,7600878300365559554063),(1392,9298244509318241714380),(1393,100617059385486),(1394,936862534228893835),(1395,1134992872366907451),(1396,8929061886975671803965),(1397,842269348726947979),(1398,136351656190009),(1399,1089956879381307423),(1400,19647110820264355939139598),(1401,869298093987979421),(1402,1080959577744744497),(1403,16711983288),(1404,132505715417264),(1405,75264524660125465988047031),(1406,72543814295617704243101838),(1407,3481969),(1408,1135030266030686301),(1409,1080987070167130256),(1410,8855301943827295961232),(1411,114363101986951),(1412,94905289007684416478355482),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,32644945066126123295170586),(1416,8634058125027579117706),(1417,3023211),(1418,7084382987553988771984),(1419,37783211921949166198521888),(1420,594267439737468380210417491995),(1421,338961451468418073704211112409302813261856),(1422,1135037413930442924),(1423,19647258443769185967489047),(1424,10551893420373096783894),(1425,1085492869623087313),(1426,2028404384168011861222355525255174),(1427,132505110683697),(1428,10552217703737335218207),(1429,19647258394225192691040270),(1430,936862533691826311),(1431,1711502556964683836),(1432,9150593965844059193433),(1433,1053944579265749130),(1434,20771479611373918284407259527203119136),(1435,1445688469694529562),(1436,2072824),(1437,38884462646547523806025379523173154863),(1438,337598991677406690229001257338119525982234),(1439,1139547611231748280),(1440,41875550224940676663520618621694238746),(1441,932333094467453063),(1442,1058466322848465038),(1443,103915594293390),(1444,86441406191725022686732313),(1445,3416427),(1446,1013416029701955726),(1447,1013416029702013078),(1448,10588994084000791658528),(1449,4612208486017445355549),(1450,8412544060560386654376),(1451,1080943079768596527),(1452,14020088508102268911676),(1453,13577366650333239574576),(1455,7084252354570109820987),(1456,37782916774043986778587184),(1457,936862535503962271),(1458,8855301946026721869968),(1459,1103507267595632840),(1460,1013430876397363357),(1461,1121521666642092236),(1462,4612122915974116999197),(1463,74962034757126900354998410),(1464,7084387452663326171179),(1465,76171514204269013838266580),(1466,136904768684149),(1467,136903694032953),(1468,1121515067424448672),(1469,16644874355),(1470,720663361889624199),(1471,62871522186872349894213771),(1472,9298280542513307254996),(1473,720663361889640587),(1474,123709555318944),(1475,136354543018144),(1476,824252750724522122),(1478,10551803339584254976022),(1479,123709823721632),(1480,73146875104243433854042226),(1481,106115154436265),(1482,1013397337668722827),(1483,119310837670022),(1484,12987016787981636993041),(1485,599211039165649095810855215197),(1486,1026919682631098536),(1487,1445717610041507888),(1488,10551929440923711389721),(1489,1089994268079480879),(1490,76171513983568989845381297),(1491,18136064199188913963876366),(1492,309504657042854804172140847118),(1493,1013430876196315281),(1494,14027399334),(1495,1292566082363932698),(1496,1292583126337929242),(1497,11806479192865420607517),(1498,2028466291749516060052333485178886),(1499,11806425149670160719904),(1500,13356005721448725102666),(1501,136905372598448),(1502,9335174022963675136160),(1503,1630414672786972714),(1504,8892375597952793968813),(1505,34155991687204313848086545),(1506,29319698112917294823981070),(1507,123617277192009961460531234),(1508,10551803340134145040406),(1509,76171514204247570341306537),(1510,62871522110316105037914252),(1511,12765709902292852490266),(1512,62871780463815627778539664),(1513,114363102093451),(1514,29319845736440270149648410),(1515,4612172457219889520669),(1516,29319698112943136233275424),(1517,29319698112917294823981078),(1518,132506319249577),(1519,9187564022333110149301),(1520,932332544376094859),(1521,1094499516370313391),(1522,8892357563211104788625),(1523,23878683284360327426474001),(1524,111225344855148633803726895),(1525,869295345544462493),(1526,114363102478471),(1527,1932094823784398874),(1528,34156139369260889183813712),(1529,616567892008618259864667684896),(1530,8265123242997524987979),(1531,240187873930747283524966146070),(1532,109413756493959),(1533,1121523865061089449),(1534,828762946549137542),(1535,1562802403186180128),(1536,12987070831177367224352),(1537,136904366031017),(1538,72846340947973834312122568),(1539,1950160347839561760),(1540,136904365760681),(1541,37783212016548400826384464),(1542,616566985609833868914660343952),(1543,127558517113032),(1544,16241770542),(1545,136905573720233),(1546,136905574195416),(1547,1121502422369616022),(1548,94904624852840169098043423),(1549,34155991763780352463994912),(1550,13577348635934797013040),(1551,4612203982417885093917),(1552,136905372827856),(1553,10551893412126692425745),(1554,981871590654828571),(1555,136905372745926),(1556,1121530462130938039),(1557,1121529914053034197),(1558,1080963428250927248),(1559,8117288055794293702795),(1560,106114483200145),(1561,66498742218955219549765772),(1562,2312459641490674747247342876098591),(1563,123708816728209),(1564,8117414157133615824923),(1565,1441249191900184608),(1566,2312442300053332916468614301057042),(1567,11289934356942435016722),(1568,7600923328665922953231),(1569,139104932995265),(1570,24181431311140196295327761),(1571,981886983818403975),(1572,932332544577454225),(1573,10551947485558790660121),(1574,1094475876803010707),(1575,76171514199766513722564816),(1576,19647258430245742634549270),(1577,15034163405),(1578,792729752087707787),(1579,279807093454708262015361998880),(1580,72542670448848202592682128),(1581,13577366650333239771216),(1582,1121528813534691528),(1583,616567892008618259864667783215),(1584,34155991687204313848217632),(1585,960678044181140015910979174434),(1586,12765709898993713274909),(1587,66498742345067554189582476),(1588,1139516820207960209),(1589,29319808829428677921341469),(1590,14020088509751939129436),(1591,842258351797813276),(1592,133056612335814),(1593,9298140877039728304144),(1594,19647258394225192691089440),(1595,1089937637928083513),(1596,76171514204269011489185942),(1597,4543804502870635771214118203326608),(1598,29231426707906249435325580566021436396928479019040),(1599,9187573055923261546705),(1600,15168250022),(1601,1121528811319795872),(1602,29319845686869884500394006),(1603,828762947421692051),(1604,8892357587952868163744),(1605,1135039612953690313),(1606,1031429878388105249),(1607,9187505493132019638479),(1608,9298239962829606625341),(1609,986388935453491335),(1610,34156139261164601313984526),(1611,1121502422705299632),(1612,8929061901822569136274),(1613,1089973376687267975),(1614,1950160347839463456),(1615,8855419025868774957083),(1616,73449032767664997121982584),(1617,127558517203150),(1618,240186967199489069562191888409),(1619,76171514204269013838307544),(1620,76171514204273961640632536),(1621,1103510016911671456),(1622,70729798237272470224715911),(1623,7637740263871517638790),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1121528813534781646),(1627,1139547610493149365),(1628,10883876259756947619846),(1629,16175112400),(1630,8855491084563197567006),(1631,842273746773524627),(1632,1121529912375042229),(1633,136903694672041),(1634,9335174030111171870889),(1635,95662813470735),(1636,96218677297201),(1637,309514329630174497402702397472),(1638,119310837670039),(1639,1135041812513890484),(1640,824246703410593939),(1641,12986944725439260139545),(1642,616566981956874076480680189984),(1643,309519165923708233881460408337),(1644,1135039612953764041),(1645,702640711069343769),(1646,4612095886679368613917),(1647,869297544769175725),(1648,932333094467485841),(1649,1080943082922844193),(1650,29319845736439718850330655),(1651,123616834470152191827386402),(1652,52174511276858908223245567086349860904),(1653,309514329630133965006056054801),(1654,911199133549191299056666550380),(1655,34155991763778153507848224),(1656,932333094467453073),(1657,12765561280206010277917),(1658,124256626532487),(1659,6715331001493094449206),(1660,871610736541905742518072639502),(1661,130567567578587403869487118),(1662,4612122915974116933661),(1663,114852565058373786924490781),(1664,309514329630138468605683433504),(1665,819708462119526429),(1666,819690869933482013),(1667,14020088505352482938909),(1668,70424098393610353373347857),(1669,309517654212968340240143351840),(1670,309519165923712737481087778833),(1671,616564265231213465769741877280),(1672,136904567161014),(1673,114859759342597481028821024),(1674,117269494144196338226946082),(1675,37781330205425513064038426),(1676,122407096840658888262115334),(1677,1026944424931295389),(1678,8412728726288929980573),(1679,11806208973589042167833),(1680,122105197422654854925770786),(1681,9298240005718076661856),(1682,12214067223),(1683,1085463728873414798),(1684,16241623068),(1685,8633913992245169733770),(1686,75264524660127665212891353),(1687,1085463728604979342),(1688,1013397337870123150),(1689,1013412731167154318),(1690,29319845736440270149992480),(1691,1013430876330262673),(1692,8633913964753821999162),(1693,932341891634348177),(1694,7121294492848293650486),(1695,869295894964723857),(1696,7121294495598012334134),(1697,12215050379),(1698,94905289007702009469853725),(1700,10551947455322220896270),(1701,1135044011469791401),(1703,19647258443765338347929626),(1704,98416425255046),(1705,72846045570359781772984464),(1706,8633913992245169840270),(1707,16616688737389691836617105506075492358),(1708,101167352111254),(1709,76171514199766513588027566),(1710,8043708243427744768027),(1711,8634085085593119088683),(1712,133605696028768),(1713,67707557569739948162424879),(1714,97022716900882642953830431),(1715,8855279415932480438384),(1716,8412728726288392781981),(1717,8855274904080005603375),(1718,15369437304),(1719,72543814313632103021019278),(1720,8301904127963610333318),(1721,1080980472493310064),(1722,11142189231282564939793),(1723,100616723611694),(1724,15167774855),(1725,824246153117778006),(1726,1072111691360620170398830813226),(1727,828762947891486858),(1728,133056612057254),(1729,9298140900131283918875),(1730,68917073748281311054004381),(1731,114363102126215),(1732,68917073730262514229903520),(1733,616563056637849639414261727371),(1734,720663362090942603),(1735,927828394320977935),(1736,13577312602188029493265),(1737,279794095989311702883513843726),(1738,837755296960430113),(1739,7600896314770914394139),(1740,5111761502069282085085689812615227),(1741,12987070831177165439005),(1742,14631223386),(1743,7600923336362504347663),(1744,8929021365024385925136),(1745,1621361843598065703),(1746,8412584591307564245127),(1747,68915892971992665942253714),(1748,123155906691105),(1749,837768498281513018),(1750,788217906391597191),(1751,8412526042313250930856),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,101167352119471),(1757,8892118868581690892434),(1758,7084391984856363483200),(1759,124258639724678),(1760,133606434980006),(1761,1053944579802652841),(1762,824250002012627091),(1763,6862977020473640075402),(1764,100616455241785),(1765,117570471193471488694116358),(1766,8892375604000980631728),(1767,8265069192107898028065),(1768,6491118844266153468700924303376398),(1769,136905372663992),(1770,12322906976431257542670),(1771,1053928081825734689),(1772,981884780364947479),(1773,9187505475537685807239),(1774,510083890325488161882828259462),(1775,981870486714064929),(1776,8855301948225745174700),(1777,105563720744993),(1778,75264672270106852683555023),(1779,2957607),(1780,6715263390865646919705),(1781,869297544769216672),(1782,15167963241),(1783,1876174),(1784,1121502421899878560),(1785,9187505493131415527581),(1786,309519165923766780676683456544),(1787,15570788518),(1788,1026944424327389329),(1789,86445058993852977741291542),(1790,8892141388779454971934),(1791,309517351981630540618521722909),(1792,12987016787981905813536),(1793,309517351981630540618521763869),(1794,8892141388778314014750),(1795,1139516821147680944),(1796,1121528812863414441),(1797,648554082684100624),(1798,136905372827824),(1799,86867928686625),(1800,1094503915893080198),(1801,6368958896100940945220405467365416),(1802,8634058098081557733406),(1803,12765628834750780792858),(1804,11585037196439035723823),(1805,44131105699797614385815567),(1806,1914091971288039472),(1807,131957033476281),(1808,155186539079191546771280519075977541050402),(1809,8929151952371149709393),(1810,13355929156955920621615),(1811,8929206002163747922013),(1812,8855419053355559501905),(1813,136904365695145),(1814,1013423729169260689),(1815,9298280541963685331113),(1816,1121502422369714342),(1817,1121523865061171383),(1818,109412398870107956041179215),(1819,136354474958935),(1820,5801323809674264364125649811922976),(1821,73146875099735434166681735),(1822,15680241426590918377489),(1823,1080981022584717456),(1824,41875732786451682386022610691887317136),(1825,16644833369),(1826,9298212923638247186507),(1827,195614173428586314130256011281),(1828,1103483076057931942),(1829,1053965465221275735),(1830,1089994262777110615),(1831,4624867290104531573915252033724550),(1832,1139516820946280621),(1833,96768768655499),(1834,8929061902373466046630),(1835,824254949479268491),(1836,27808651491859996669722653),(1837,11806425149670160793647),(1838,129203220398110),(1839,129203220455454),(1840,128104850071694),(1841,72846340947976033335107729),(1842,1441249191900184632),(1843,16711983328),(1844,8892199938323725557814),(1845,8855364996965891448886),(1846,7121262966551994310710),(1847,564568667813847565138505597096),(1848,792357796324418850233786949664),(1849,12987016787981637378080),(1850,752189109372567687),(1851,127556637876270),(1852,1139516820879220912),(1853,75264598411050421000175785),(1854,133601266712606),(1855,91281500151110780208930858),(1856,10551893430268634284049),(1857,75264635309063060177035447),(1858,37782916841612276182507549),(1859,54407565547911713609842749),(1860,8265069139324829949967),(1861,16175112368),(1862,6125797787819870336855373083172906),(1863,101167351849095),(1864,824246703410618515),(1865,1013428676904345745),(1866,1094475325906346131),(1867,13356005721448725102634),(1868,7084252339176946802713),(1869,16242204843),(1870,86871553228939),(1871,7121168378859754864656),(1872,828762947488833683),(1873,788217906391654539),(1874,279794095989244148338743451662),(1875,279798327561762279809043578897),(1876,62871522186872350565343371),(1877,6789226074074862731402),(1878,6752296548333794738314),(1879,1121523863249158325),(1880,8265069165717538734161),(1881,453138950417373309717425946650),(1882,6789226069126523469958),(1883,824254950485975175),(1884,1089933787825168407),(1885,810742502202146832),(1886,564555066033151200969620537478),(1887,711647911733485583),(1888,711654509138894875),(1889,10551893412126692392977),(1890,61146921975057198405520127935715278882),(1891,616566683452089367712612319376),(1892,15705333939),(1893,824246153319178382),(1894,708177872841491411418101317646),(1895,14020088509750529499165),(1896,8855446081008154771600),(1897,13355924648408021327914),(1898,9298023757610624966720),(1899,124806650757288),(1900,8412557571359201657000),(1901,1103487474238668968),(1902,8412526040113757872262),(1903,869297544769167533),(1904,8929151952371149840465),(1905,9150566931049000927325),(1906,1121528810178977963),(1907,15680295474736128458800),(1908,6899906541816393212058),(1909,100609139548206),(1910,6936818042713054355603),(1912,16242204859),(1913,136903225057464),(1916,6936818046012461760659),(1917,8855148803289835233310),(1918,8412557571909225906326),(1919,10604142622),(1922,133601266843678),(1923,86869069873182),(1924,9298280542513306992820),(1926,106390084321065885076029457),(1927,63145348290970494991996903881989120026),(1928,1121521114201645228),(1929,824246153117777944),(1931,10551929462364255281166),(1933,6863008500583537827867),(1934,927840490828922958),(1935,828762948898177171),(1936,23878056036510077672480790),(1938,136905574195384),(1939,981870484633411611),(1941,8633778846316015902747),(1942,70727990267133884027461647),(1943,264946673867810079443064709137),(1946,8633913996085943459883),(1947,9187505493681439891660),(1948,29319808824921777947009053),(1949,1008905284121591904),(1950,85771571437601),(1951,37782510941182860168790047),(1952,16644980918),(1954,70729023428980979902038154),(1957,102265185058839),(1958,16711983320),(1960,109412398870107956040917039),(1961,100063209406518),(1962,869298093920878737),(1963,136355683876942),(1965,94907429095759373452927002),(1968,1013416029702013070),(1970,86742825904327642453377050),(1971,122408351372412926619615298),(1972,747805852612901954708832616486),(1973,122108185952827929656680482),(1974,123315045737123898500644930),(1975,6863017558368784269427),(1976,91284746309640615218200616),(1979,932347937874485393),(1980,117579178034163979120885800),(1981,50180385215554181418736295569766285346),(1982,114363102011527),(1983,123151074205729),(1984,6973711525362110013470),(1985,788217906391629969),(1986,9298240005716868702286),(1987,1121502422235340957),(1988,932341891634380939),(1989,124258639724687),(1990,20771215915288153484462596383238602758),(1993,69293027771475730904177011535785713690),(1995,76171514199766513990631595),(1996,85767678599199),(1997,6973711527561804357718),(1998,9298244509318241558704),(1999,1013428677307007121),(2001,869294795453178016),(2002,13577312602188029632529),(2003,9298212975316300472413),(2004,41875144472763757057525538908229812372),(2005,1121529914052772021),(2006,1121529913448792245),(2007,47283362340893),(2010,9187564041576979857568),(2011,106115288711349),(2012,1026919682966642856),(2013,1418650926796947470),(2014,10551803340134145040398),(2016,18136064199188363872485390),(2017,47281214840849),(2018,12765583798204147130397),(2019,616566981956874075930924376096),(2021,5801348568476083368658189708288032),(2022,9150639005135377129515),(2023,1121528814138425517),(2024,8782877617357913024862267493269518),(2025,9039990091185789468845),(2027,36272091640008665855344691),(2028,9298212957725321977899),(2030,8855491099955487432747),(2031,109420847483397865002721327),(2033,138555109589116),(2035,7600896314764337471503),(2037,8855364976073895190575),(2038,66497856833785376934101131),(2040,869297544030847121),(2044,708167595791243854139286085654),(2046,136345280569367),(2049,16644685902),(2052,16644177936),(2053,16644784218),(2055,15570616391),(2056,16644571200),(2057,7084382990852187414592),(2058,1089977225179488425),(2063,1121528812863496375),(2064,86441406047601588206510097),(2065,138546787393625),(2066,708145227010688799494803505167),(2068,113254932406295),(2069,1121502421430018193),(2073,1121528810715914419),(2074,16644276252),(2079,8929075414271926919334),(2081,12885893184),(2083,133603548545088),(2086,2031835),(2091,9187582053775929049269),(2093,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2525894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8c49b825f1559 0x1a5448e89b3046e 0x187c4df4aad9312 0x17ac72a86cb0c86) (w 0xe344e28c2d0c6a 0x148434a891d139a 0x8743978aff150a 0x24040478a490332)) (q (w 0x27344458b1b155a 0x22a44c488630246 0x27141c6883b0a06 0x16c2445c695123a) (w 0x34ac72a8ae50d0e 0x1b74010822f0586 0x24dc80a89bf1636 0x1afc36086bd1332))) (q (q (w 0x7a441d85031116 0x271434a891d071a 0x26240d881ad0a16 0x1b3449b45b19152) (w 0x312c4c086dd9332 0x6b43b989dd10c6 0x221445489890362 0x2ab636089cc9117)) (q (w 0x2c6e44283cb15d2 0xfec5db8eeb07f1 0x253c58d888b16bb 0x1a5448e88850b62) (w 0x6c40d6850b138a 0x3b1a2d8c8a91312 0xb0c445c2971d36 0x84043822f15c6)))) (q (q (q (w 0x39523d6c7ad149a 0x1f0c1b88f1f1df2 0x2b8c04380b715e2 0x1a5448e822f11c6) (w 0x387c25785b49717 0x17a46dc82c31a36 0x3a6c44589051496 0xedc4d9822f1716)) (q (w 0x20ec4e282df0f5a 0x1a5448e850b129e 0x32c26680749717 0x88c000803b019e) (w 0x1bd410387410e12 0x1c3c54282b5050e 0x2924197837f0e5e 0x24040478ac10332))) (q (q (w 0x48c16f87ad1716 0x7944a788631076 0x6b42d8817503ce 0x23744d889890362) (w 0x142c4e28695123a 0x13f4235403b9152 0x190c2a186070a7a 0x130c25f85f30f12)) (q (w 0x421984a90956 0x1e543e987410446 0xad414386fb0dea 0x1e9457f8a850f36) (w 0x1cb43978239065e 0x2d247908a4d15e2 0x32e169809d0246 0x23744b189b110c6))))) (q (q (q (q (w 0x142c4e2869b0d2a 0x2624454803b12ee 0x11ae0dc88628363 0x3b0a0d8c8a90362) (w 0x392435a45438232 0x9cc10d45b18712 0xb8c11882bf1b7e 0x2ccc30b85e884e7)) (q (w 0x4d40048eb7006a 0x35646dc8367062a 0x8411783891e3e 0x1c3e34a891d0362) (w 0x2b3c1c782e91b71 0x1a5448e822f04e6 0x356401a843a84e7 0x330c1c78a110ab2))) (q (q (w 0x3adc7788dbe8f2b 0x35646dc8e55052e 0x3ae475347ad845e 0x1e5456787ad06e2) (w 0x262438782731076 0x142c4e28695123a 0x8401d89771152 0x6c6454846b0362)) (q (w 0x6642f58e3d0e5d 0xcfc04881b70d66 0x38c408c82c71b42 0x8bc6ac8db91caa) (w 0x253c1c689b3046e 0x165a235c695123a 0x148435989f30bd6 0x3242818c2d01fe)))) (q (q (q (w 0x1a5448e838d138a 0x2bbc79045218422 0xb1c10e8a070232 0x22bc2068beb07ce) (w 0xe34290883b03d2 0x218c2358901013a 0x6c434a891d129e 0xec4bb850b138a)) (q (w 0xa7c56745219152 0x7a422b88af081a 0xf545d24597871a 0x10061c684010a26) (w 0x874399854306d9 0x2746c887570fe6 0x150e35f89988a27 0x221435e89bf0226))) (q (q (w 0x18d404e88af03ce 0x144c2f589890246 0x20ec7708503036e 0x11ac48085210b2e) (w 0x271401d8977071a 0x6c44a788630a16 0x44e4548695123a 0x87408983d5207d)) (q (w 0x18d44c481231e42 0x140c0db85130bd6 0x14842cb883b1dc2 0xe34431846b1202) (w 0x1a5448e81b1129e 0x25dc454850b138a 0x18f4480403b8076 0x86c5638a4b0952)))))) (q (q (q (q (q (w 0x39041fe86bd0ee6 0x26cc06484c905be 0x253c4bb850b138a 0x247435c83711c66) (w 0x1f8c21d41138d2a 0x44a0d8c1df1d26 0x10c40d8883b039e 0x218c719894f0076)) (q (w 0xada089c695123a 0x1af44f9821b0bca 0x2c2c0498e410ee6 0x329a0d8c0c9039e) (w 0x77c74985b70b2a 0x240416981b11076 0xdc4431811315ba 0x26cc71986b9129e))) (q (q (w 0x1a5448e850b138a 0x317a089c9770076 0x2734442894f0796 0x12ec2ca8d1b1852) (w 0x16ec2db8cab1202 0x27144d981df146a 0xec34a891d0a16 0x73c43141b18bf6)) (q (w 0x11ae16f837118c2 0x874480863d0ead 0xb7c235836d1ab2 0x3b8441d8695123a) (w 0x7846558c2888d7 0x17ac0d8846b129e 0xec28589c50226 0x1ca2089c695123a)))) (q (q (q (w 0xdb46ac894f0466 0x27142f58e1f08d6 0x1a5448e803b0a16 0x18c1bc41b18226) (w 0x7841c68b4f1482 0x1af410d8ca288d7 0x6c440986b3199e 0x14860898695123a)) (q (w 0x8bc480863d056d 0x179634a891d043a 0x25dc31e900f0951 0x37dc64d463d8bca) (w 0x18f40108add172e 0x1dcc4f98ac70bca 0x73c290837107fa 0x20ec77081b105be))) (q (q (w 0x44c431850b138a 0x247401d846b129e 0x87456141b18d2a 0x7143e183cb1b8a) (w 0x21c05082d3139a 0x6a44808bbd110a 0x28d43f184e9186e 0x11ac4a781b103be)) (q (w 0x26cc0898b6b10c6 0x142c4e28695123a 0x13f43af41138076 0x15ec7678cf30216) (w 0x99c4df86bd139a 0x1c8c54e83a5074e 0x1dcc3ba876514d2 0x2ba45718901176e))))) (q (q (q (q (w 0x1a44cc81c5126e 0x152c442813f02d2 0x77c3f38b950142 0x262428589c50d36) (w 0x218c09981310f86 0x42e01d8695123a 0x2bfc7d285eb0c79 0x1dcc3bc89f3158e)) (q (w 0x20ec16f8ee112ee 0x16c774852c8363 0x31bc69981db00ca 0x32cc1e58937110a) (w 0x4cc09887c3031e 0x1aac6074065876e 0x16545c284950dd6 0x2ef471f8ef3085e))) (q (q (w 0x76c3608ae888d7 0x273435e821b08d6 0x2edc1b883b700ca 0xb7c4d981b107fa) (w 0x20ec0e7850b138a 0x247408988630216 0x2b8a032c03b0d2a 0x1e540598e53160a)) (q (w 0x42c0328021045e 0x4c43e1850b07e6 0x1a5448e81130266 0x13a45bf40658076) (w 0xf7c0d8c5a11d06 0x165c2a5805d0692 0x2a8420087e7172a 0x7841c688af081a)))) (q (q (q (w 0x4c43e18065129e 0x142c4d981130266 0x19601d8695123a 0x10047b084e317a5) (w 0x10341bc8aa1016a 0x26cc0f0838d115e 0x2bc08581a88227 0x194089894f03be)) (q (w 0x1a5448e850b0076 0x1b7c62f89008217 0x2c6c25d8c8f15c6 0x36345e9816b00d2) (w 0x69c09981310f86 0x253c4e289b30352 0x142c01d80650226 0x2b0a0b5c695123a))) (q (q (w 0x218c10e8cdb1636 0x24043e18dc51d22 0x21c05f80b50176 0x42c41d82df02d6) (w 0xec0328113129e 0x142c4e28695123a 0xf7e364899882d7 0x38841d289bf0296)) (q (w 0x32fc1b8830d126e 0x2b0c10e836d06de 0x67c05d89010f86 0x258c04380bf016a) (w 0x1d9434a891d11ba 0x10060d683fb0ee6 0x15ec58b875b187d 0x1af404689cd000e))))))) (q (q (q (q (q (q (w 0x8744df8265056e 0xdbc71083a5074e 0x41c1b889371332 0x4fc643816502ce) (w 0x258c07481310356 0x1dcc3b289f311ba 0x2c6c20081ad07f6 0xb7c0b581db110a)) (q (w 0x253c4e2810b1076 0x1a5448e850b0226 0x3602046c03b00ca 0x8cc21c82658d96) (w 0x24da274cc9b08d7 0x8409f81651d66 0x6b4098808d0356 0x76c4428b1b0802))) (q (q (w 0x42c41d82df02d6 0x142c089894f138a 0xec0328695123a 0x394c4458ae2811b) (w 0xdfc7094521845e 0x26fc71082670c46 0x191c32184bb0a2a 0x1a5446e89631362)) (q (w 0x323c2bd8d0e8b2f 0x1af428a8999139a 0x22140d689b30d92 0x253c0b581db1636) (w 0x2343e1850b0226 0x247401d806509d2 0x87463a463d8d2a 0x86c4df85e304ce)))) (q (q (q (w 0x218c2cb85eb0c7a 0x1de457f87730eca 0x148448081ad07f6 0x1004274808d0f86) (w 0x5ac0ed88851636 0x253c4e2883b05be 0xec03281130216 0x23634a891d0a16)) (q (w 0x27344df857b19fd 0x1b3436086cb1332 0x1dd454e808d126e 0x76c4428b1b07f6) (w 0x20ec16f816b035a 0x194089894f0216 0x247428589c50076 0x16ea01dc65b0d2a))) (q (q (w 0xb4c4a74065890a 0x269434a891d003a 0x39344c4408d8076 0x2c1c23a87c28217) (w 0x16c472a4113896a 0x100601d8e4c82d7 0x2eea23ac09d0951 0x10044c4448589ca)) (q (w 0x8bc11b816a89d3 0x6b468486b282d7 0x2a8472a88af067e 0x8dc1b382c71b42) (w 0x844d9822f1b72 0xe3401d89a5003a 0x14fc34a891d129e 0x844d9816a846f))))) (q (q (q (q (w 0xe3401d89a5003a 0x8dc34a891d129e 0xe346dc416b8cb6 0x2714177865b046f) (w 0x253c00e802102d6 0xec4d28695123a 0x1a546dc891c82d7 0x1a546ac891c8a17)) (q (w 0xc2c06e81a68a43 0x38ac6df8b630bea 0xa5c034806d1496 0x2cc32482c50436) (w 0x4c409987c3045e 0x24740b583f30a42 0x4d4290c50b0d2a 0x2fda2cbc00f0012))) (q (q (w 0x12cc49b89990976 0x86c30c8ed9168a 0x3adc50885e9052e 0xd9c6a88e8f0872) (w 0x165c4c48401045e 0x142c34a891d1366 0x5ac29088a90382 0x142e08c803b134a)) (q (w 0xd475b8e9b0bd1 0x247411783671aa2 0x388c4fd45978d2a 0x2b8c04380a30332) (w 0x8bc6df821b04f6 0x1a5448e89890802 0x26940b588a90382 0x142c2cb80090076)))) (q (q (q (w 0x24746ac85210232 0x2c4139450b8d2a 0x1a5448e850b0712 0x9cc424883a84e7) (w 0xdc44c48e4d1b8e 0x74c1c78389159e 0x5ac01d89a510c6 0x142c34a891d06be)) (q (w 0xb943198e0c8a43 0x165c29089c48b2f 0x142c1c78389159e 0x2712290c695123a) (w 0xb1c16f82bf1dca 0x21c1398af11076 0x4641538dc71152 0xe24567837106de))) (q (q (w 0x142c43181d3071e 0xec4d28695123a 0x1484153c22f02d6 0x14863608695123a) (w 0x7bc0da852d1109 0x21c051805b1c46 0x5ac1f9803b134a 0x1a5448e850b0712)) (q (w 0x2b8a0dac8a9001e 0x2b8c48e4597816e 0x2cc0da463d8d2a 0x266431e80b700c6) (w 0x2b3c29082710d7e 0x2474285838f0712 0x3ef445441b58d2a 0x277457180870166)))))) (q (q (q (q (q (w 0xfa42ce88850ee6 0x1b0449b81b5076e 0x2b3c1b8852104e2 0x218c0e9838f0712) (w 0x269434a891d0a16 0x2b8a0dac16b0076 0xe3c1c48acf04e2 0xfa634a891d0a16)) (q (w 0x2ecc1fc8e871109 0xec4d2886303a6 0x154c7c6452182d6 0x16ac2d4811b023e) (w 0x1dec4ee8a551d86 0x388c45485210ee6 0x2cc41d81ef12ee 0x28c05b806300b6))) (q (q (w 0x26c4007804907d2 0xdc41f988dd12c6 0x142c43181d30712 0xec4d28695123a) (w 0x28e0da89cd02d6 0x154c7b6811b0df1 0x16a40cb819900b2 0x388c45484a70b56)) (q (w 0x2f405c80a912ee 0x23744b189b1002e 0x5ac01d89a503a6 0x1dcc56389dd010e) (w 0x2622054c77b14aa 0x74c45481990246 0x5ac01d89a510c6 0xfa63b989dd010e)))) (q (q (q (w 0x1bf4711810b0b55 0x247443181d307d2 0x5ac01d89a50d2a 0x42e3e1877b14aa) (w 0x59c7118b010b51 0xfa408580bf02b2 0x295405487c304e6 0x269443181d30ef6)) (q (w 0x6d44e6816b0076 0xc6c77640a98146 0x1f0c01782be8217 0x24dc1db826f0216) (w 0x32c41fc82c7110a 0xdc405483fd1766 0x74c1c78389159e 0x1a5448e850b10c6))) (q (q (w 0x27340b5803b134a 0xbe31e80a3036a 0x1d941d1830d054d 0x24dc1df8cb10ee6) (w 0x28c017825f04de 0x2b3c1b881b5139a 0x218c0e9838f0712 0x269434a891d0a16)) (q (w 0x3f2017c16b0076 0xbc32d40a384a6 0x2a63c98198805f 0x392479241b5811e) (w 0x3c09a42738712 0x218a1f4c009054f 0xec4d2850b83a6 0xa447bd452182d6))))) (q (q (q (q (w 0xff41fd832f06fe 0x389a2a9c77d1522 0x2844bb81130fce 0x169c41d84bb098a) (w 0xec4d28b990b56 0x27c38687448b3b 0x1e345f4801f1ee2 0x2a442a982b1056a)) (q (w 0x27e3be83fd06fe 0x22145748cfd1559 0x154e0b5803b134a 0x107401e807501a1) (w 0xf607584d3153e 0x60c03ac34b1485 0x75c03b852d0312 0x5d40ad803d1076))) (q (q (w 0xa1c10387090aa6 0xcbc1bf83b7013e 0x2bfc1fe83fb06e2 0x1f043dd877d0e22) (w 0x23744d8808d0b3a 0xbc480816b134a 0x124431865b0a42 0x1a3c09881330f86)) (q (w 0x22a401d89891c9a 0x1d201ec695123a 0x14b40c481830712 0xf6c56d8ace80eb) (w 0x2e6c0c289cd068e 0xedc3fc8a830ada 0x56c0eb807700ea 0x1a5448e816b134a)))) (q (q (q (w 0x196c01d89891c9a 0x15d42a140758142 0x154c67e8a83139a 0x14840b589a5110a) (w 0x27e01d89891c9a 0x1454180821b0071 0x388c3298c210546 0x269434a891d0976)) (q (w 0xbc0b583f30076 0x8ac18041858bea 0x113c0a385e70546 0x149c2ad8af908a6) (w 0xff41b88f251ba6 0x6142d587c10efa 0xfcc4d2809f00ea 0x1f0c290802f02d6))) (q (q (w 0x262472681310266 0xf44e285f50076 0x1a5448e88a90cb6 0x18ac317846680eb) (w 0x303c2f3821b06c6 0x20ec27884e50876 0xb1c1688e0d0ca6 0xf44e285f500ea)) (q (w 0x247445481330cb6 0xbc480816b0d2a 0x25dc27685aa807b 0x269432983ff0976) (w 0x46401789010076 0x25da03ac03d0a42 0x292479080870966 0x17842f38613043a)))))))) (q (q (q (q (q (q (q (w 0x30842ad844f1916 0x3c946e9868909d6 0xbf45678389196e 0x17d403a82c705ee) (w 0xec34a891d1366 0x148408c802f1202 0xf44c484010cb6 0xaec07b853c80eb)) (q (w 0xa4476282070882 0xcbc6778645048e 0x10d427f853c813f 0x2643c587870576) (w 0x6161bf8862828f 0x51c3e88203040e 0x27c26784cb028f 0xfec0ca8199065e))) (q (q (w 0x1ccc3d18aff07fa 0x1f043db87bb0efa 0x5ac46e89631362 0x1004333808d0d1e) (w 0x240408c8521007a 0x62601d89a5005e 0x3de28780f70f01 0xd1e4bb8431096d)) (q (w 0x3a40a781131331 0xf6e11c82b08697 0x80c1e68207073e 0xaec3b787cf1eda) (w 0xd2c00386f10df2 0xff41fd832f02ee 0x1e9c3be8a9115fe 0x3dc1a3853d0f52)))) (q (q (q (w 0x6640438099012a 0x23744b189b1032a 0x25dc046868f02d6 0xbc48081190cce) (w 0x16ac26584cf0b4e 0x148401e84010312 0x51a07bc03b134a 0x1a3c46e89631362)) (q (w 0x132c26781190cce 0xf420081890b56 0x1cb43d2803b134a 0xff4197872f15fe) (w 0x3dc4ee877307f6 0x14840178901011a 0x99c1e6414782d6 0x190c7b3857f0c52))) (q (q (w 0x81c37d876f0fc2 0xa1c39c8737153e 0x51c52480a90472 0x1dcc1fe83fb065e) (w 0x3dc39789dd15fe 0x16ac2d384cf0996 0x23744b189b10312 0x4640b5803b134a)) (q (w 0xf4200868f0a42 0x3de0178901011a 0xff41fd809f0331 0x1df439987a315fe) (w 0x2f6c3e087b70f76 0x23407b84bb0b56 0x1a3c2008075138a 0x23744b189b11312))))) (q (q (q (q (w 0x24040b5803b134a 0xf42908119005e 0x388c21b855a80eb 0x3c942d585e70a4e) (w 0x196c20085f51ba6 0xdc401d89a51312 0x6644ee87b7043a 0xb44560808f1492)) (q (w 0xf403a883b0a42 0xbc480811902d6 0x26942748b98813f 0x6644ee87b70076) (w 0x240403a883b011e 0xf42908119005e 0xf404f89c4807b 0xa3c00d8244807b))) (q (q (w 0x33c0cb80f1009a 0xcbc0478199019a 0x8c11c8d568037 0xadc15a80f100ae) (w 0x1ccc5488199032e 0x4a44c4404d865e 0x258c4d886f50dda 0x234c158409f91ba)) (q (w 0x1a5448e8287019b 0x33e01e802f1202 0x5ac3be818507f9 0x2f6c1a586ec81ef) (w 0x33c07b809f0dea 0x27404a897709ca 0x20ec02680870132 0xfec1b8832f0036)))) (q (q (q (w 0x23744b189b107fa 0x1df4017890102d6 0x1f0438887331522 0x6e01d89a50b56) (w 0x20ec16384850cb5 0x5ac017890105a2 0x4f42218040828f 0x4bc1bd83f90666)) (q (w 0x1c3828d150e2e 0x3c5c01280590dda 0x11d4253819701e2 0x51c4bb809d1642) (w 0x2b1c00d82d1059a 0x1edc3be87330e3a 0x258c4d885ab0f82 0xec4d2869511ba))) (q (q (w 0x6e017890102d6 0xee41e38aad126d 0x88c15c402582d6 0x2a4404e86f700ae) (w 0x1d043998b2101e2 0x10408f88628083 0xfe40128d211a2a 0x1a5446e89631362)) (q (w 0x1ccc590816b059a 0x964bb802f1202 0x432020cf6d0d3d 0x1044e6865104ba) (w 0x26944b189b11366 0xae2020c16b0076 0x47c37b805711a6 0x1d8c2868041070a)))))) (q (q (q (q (q (w 0x348437d87350f0e 0x247446e89631362 0xb34163803d0d2a 0x3c401789010592) (w 0x1060b583f506e2 0x94020837b10c5 0x5ac54887331642 0x240404e8e230976)) (q (w 0x25dc25e84c1005e 0x9601d89a50036 0x3daa020c2c71775 0x17e42868acf0f0e) (w 0x194c3198631085e 0x273402cc65104ba 0x169c02089cb18fa 0x26c44d980250f82))) (q (q (w 0x24040b588dd12c6 0x130471184bb005e 0x269400d8977097a 0x162012c2c70076) (w 0x23744b189b11366 0xb1c017890102d6 0xdf433d85f08083 0x3db47b386fb0fa2)) (q (w 0x26c44e58041139a 0xec4d288dd12c6 0x240416482cd0c7e 0x169c5dd816b005e) (w 0x1dec4018a550083 0x388c25d80250eee 0x6c4bb84bd0982 0x96163803b134a)))) (q (q (q (w 0x277440187b70081 0xb1c01281970e5a 0x240404e8e230976 0x25dc25e84c1005e) (w 0x9601d89a50036 0x1f2c2bf8fdf0ed9 0x1b4401d89a50df6 0xfec02687df065e)) (q (w 0xbc480816b07fa 0x1064d8896311ba 0x24da02cc18502d5 0x16402083bb1dfa) (w 0x26cc1fe83fb06e2 0xf40b58695123a 0x1060178901013a 0x1e242bf856f02ad))) (q (q (w 0x15c00386f90e3e 0xad451780f10046 0x27cc5908197056e 0x26fc020877313ba) (w 0x258c4d8862b0c66 0x27401d89a511ba 0x1e30e802f1202 0x3c401180570df1)) (q (w 0x2c840cb82b7056a 0x8e04e89dd13e6 0xfec020c185178d 0x3db4011877307fa) (w 0x258c4d88007139a 0xbc480816b11ba 0x6c4bb84bd0982 0x1e012803b134a))))) (q (q (q (q (w 0xfec46e89b10081 0x1a2a020c16b07fa 0x19441b48be5062e 0x3db202bc6eb0d82) (w 0xedc02b89cd0082 0x26cc1fe83fb06e2 0x1a5448e89631362 0xf40b5803b134a)) (q (w 0x150c4e640418ada 0x8c3c48f6d0ade 0x26c400380410ee6 0x388c25d88dd12c6) (w 0x12f4260802f1202 0xec4d2801b12ee 0x1341fe4007804a 0x169c54187c10efa))) (q (q (w 0x25dc04e8025000e 0x269446e89631362 0xbc480816b0076 0x8e3668998800f) (w 0x6546e58d190db9 0x3dc04f86f5040e 0x1340678099012a 0x2a0c1fe8371065e)) (q (w 0x1df45488733028e 0x258c4d885a70f82 0x5ac01d89a511ba 0x96003802f1202) (w 0x18ac318821b1e6d 0x3bf449b8cb3139a 0x374c5dd85270546 0x24744d98c211e4a)))) (q (q (q (w 0xff41b8803d0d2a 0x31dc4e5404182d6 0x1c00d84bb0082 0x1060b583fd1152) (w 0x32dc10d8c09159d 0x30842fa862b0c66 0xe241c78ace80af 0xefc36b86731e4a)) (q (w 0x15cc4cc86cd126e 0x15c30e82a3139a 0x2a7432d8c211776 0x1a5448e80410eea) (w 0x12ec0b5803b134a 0x51c45480250036 0x1e27488a9000e 0x2c2a00dc6851829))) (q (q (w 0x16ac41d87c10efa 0x6c25d84eb06e2 0x26cc32d80571ba6 0xec4d28695123a) (w 0x13a4017890102d6 0x30841518bba804b 0x24dc0eb88d68083 0x1df45858cb11076)) (q (w 0x10425d85ab0f82 0x2b3c5b687f9110a 0x204c5b983710a5e 0x374c7048c151952) (w 0xec4d289b30bea 0xf4017890102d6 0x13a434a891d000e 0x9632d8025139a))))))) (q (q (q (q (q (q (w 0x1660ae81d70349 0x161434f85d91395 0x5ac01d89a50796 0xff42f28dc8813f) (w 0x16ac3e0877d1522 0xf401d89a51c46 0xb442748695123a 0x5ac01789011076)) (q (w 0x1040ae830881e3 0x309c04f8acf110a 0x1b0410d89cd1a96 0x1c2fa88130d96) (w 0x196c01e8695123a 0x27c7788cb4813f 0x3f3a04fc65b004a 0x179c1158acf05ee))) (q (q (w 0x247465a8b970436 0x3de32d85f50d2a 0x1ab41ff82f7159d 0x3de32d85f501ee) (w 0x149c3e08c9d1e49 0x43625d888f0b56 0x1046678b151e49 0xb440868bbb00ae)) (q (w 0x326c07b883b01e2 0x196c2fa8813013e 0x26cc00384e9004a 0xec4d28695123a) (w 0xbc480816b07e6 0x32cc3144007807a 0x1f8420e802584ce 0x1cdc54f8f7b126e)))) (q (q (q (w 0xcbc12382911dfa 0x2a441fe83fb06e2 0x3ac3c687c10efa 0x23744d889b31732) (w 0xec4d28695123a 0x2714046803d02d6 0x13a40178901000e 0x1c406840578d36)) (q (w 0x3b1412f844b0556 0xcbc12383b71ef6 0x1c4457f83fd07f6 0x1eec30e877d1522) (w 0x2e64075878d0f82 0x15c274828509a6 0x1a5446e89b10d36 0x2714046803b134a))) (q (q (w 0xfcc183883b1202 0x15e017800702d6 0x272a038c6a30d49 0x20ec269807100ae) (w 0x1c4e2803b134a 0x15e0b5802f1202 0xe6c7b4861f1559 0x234c0178901011a)) (q (w 0x1d1c3f28025126e 0x3b1437a86fb083a 0xcbc12382911ef6 0xff41fd864506e2) (w 0x1eec3be8a9115fe 0x26c467785ab0f82 0x269434a891d11ba 0x23401e816b0076))))) (q (q (q (q (w 0xbc4808007138a 0x13f43038d3480e3 0x1d1c3c48f690ade 0x61415886f50df6) (w 0x269446e89631362 0x2714046816b0076 0xe6c0178901000e 0xf41b8836d043a)) (q (w 0x2a7a04fc695123a 0x27c32180d1848e 0x21c08989891332 0xda410e831b056e) (w 0xdc419780cf06da 0x2404046803d11ba 0x132c26784bb005e 0x269403884c512ee))) (q (q (w 0x247400389c50076 0x15cc556409f8d2a 0x269477c81131332 0x33e34a891d0076) (w 0x474092851b0f01 0x2624431813b027a 0x8f415b82b100a6 0x23744b189b10492)) (q (w 0x1c426584cf011a 0x29542d387770e36 0x1c4e28a0d0ef6 0x26940b5802f1202) (w 0xf1c55640f18076 0x133c46e80f1153e 0x5ac00389c500e2 0x2ab207bc03b134a)))) (q (q (q (w 0x3de43e641138da6 0x3c407b85f3050e 0x29542d381130c86 0x1a5404f8a0d0ef6) (w 0xbc480808d02d6 0xec4d28071099e 0x33a04fc007138a 0xadc158808704be)) (q (w 0x169c1b8836d043a 0x1fc43be8a5507fa 0xf40b5809f0fe6 0x12ec0178901011a) (w 0x269403884c512ee 0xedc00389c50076 0x2a7a04fc695123a 0x190c77e8247050a))) (q (q (w 0xff40898371065e 0x29543b987e90b4e 0x26cc04f875513e6 0x5ac34a891d11ba) (w 0xbc480808d007a 0xec4d28071099e 0x22a204fc007138a 0x93c60c81071892)) (q (w 0x24dc10a86bd137e 0x1a1c5c840cf861a 0x1afc1b48999019e 0x344321861d0dd6) (w 0x29bc3b983fd06e2 0x247446e875113e6 0x23401e816b0d2a 0xbc4808007138a)))))) (q (q (q (q (q (w 0x33202bc9cb00ae 0x247435e89bf04ce 0x2404046803d0d2a 0x43a01ec937005e) (w 0x262408e851b0e26 0xac411d813b027a 0x1c6c4df82671ef6 0x283443187770d7a)) (q (w 0x26c402b803d06e2 0x23434a88dd12c6 0x132c267802f1202 0x269403884c512ee) (w 0xedc00389c50076 0xee41dd83bd15d2 0x27c49b83bf139a 0x3dea01ec56d02d6))) (q (q (w 0x1af44df405787b6 0xff402b8267019b 0xf43f9877d1522 0x23434a88dd1362) (w 0x1c4e2802f1202 0xefc4e683b90776 0xf60b5809f126e 0x1f84431837f0e6d)) (q (w 0x34402b8643004a 0x1df45488aff07fa 0xf42d387c10f76 0x27c49b83bb0772) (w 0x5ac34a88dd1362 0x133c0178901011a 0xec4d280710996 0xf7a012c007138a)))) (q (q (q (w 0x269406689cd1996 0x2714046816b0076 0x240413389bf000e 0x7c45f403d805e) (w 0x31d4595805101ea 0x258c01e83a70746 0x1d94046869511ba 0x27140b58bb70ee6)) (q (w 0x1c60178901000e 0x14407a801f1971 0xe8c63a8b2b1ee2 0x1c4102803d074e) (w 0x23434a88dd12c6 0x2edc3b9876513e6 0x240400389c502d6 0x15cc011403d805e))) (q (q (w 0xf449b86c1139a 0xec4d280251506 0x1c4e2808d02d6 0x196a003c02f1202) (w 0x1e27480070d36 0x1df41fe804d07f5 0x4e407681948047 0x2a446e840258236)) (q (w 0x142c003402f8efa 0x1e01d89a502d6 0x13a01dc0db0319 0x3c62a403d9c66) (w 0x16dc7498d1a809b 0x1c61e58bb680a3 0x158a046c0230fe5 0x2dc0ff409f8ae6))))) (q (q (q (q (w 0x42a067c8e3019b 0x8bc2f440ed87b2 0x3d61d981aa81e3 0x305207bc4e10081) (w 0x82083c5f51a5a 0x3475e410f856e 0x2d8c0f541138022 0x4964478c20823b)) (q (w 0x16e209ecaed06ed 0x2d220a3c1df1bf2 0xe2442241578372 0x16640f285b682d7) (w 0x77c749876082ef 0x16640ed85b6830b 0x7fe591864c8313 0x81661085d71645))) (q (q (w 0x2b446018cc50435 0x2ec4511423b8c02 0x6c102424582aa 0xb044b94205982a) (w 0x1b0435e89270436 0x23c4585877313e6 0x20ac6e782c705ca 0x18cc1ab82051c1a)) (q (w 0x17d400d893f1e3a 0x305433f86870476 0x2352102cdd306e2 0x440068631120a) (w 0x1046108ed70026 0x175c3438205111e 0x6e60a801b0476 0x3e607c8dfb1255)))) (q (q (q (w 0x2512102c5d7043d 0x48210fcf3d13c2 0x113460741218372 0x91e16f86448477) (w 0x2faa124c5390329 0x86c6df424f83ce 0xdb466686b884bb 0xa3e0e18854850f)) (q (w 0x11dc43c81c710a9 0x1742a581b08523 0x29dc5298349172a 0x1f8c457838d1d42) (w 0x226c148897f009e 0xa423b849f1f32 0x231a0d8c1ad1306 0x6c47f884570762))) (q (q (w 0x3edc2044291835a 0x6b40d883cf0547 0xa4451642c18522 0xb0446382f91be2) (w 0x6c60d681b11fe2 0xa460d88faf1281 0x1446bd8b6b1459 0x260c5ca8059186e)) (q (w 0x21e40d88043035a 0x6c44a086410522 0x1640ae864080b3 0x21e40d889410086) (w 0x6c44a08f7f0522 0x164392897e80b3 0x5745be8d328363 0xb06457804e8523))))))))) (q (q (q (q (q (q (q (w 0x6dc44d82910052 0x6b40e789410362 0x20b442a81c310f2 0xe2c747430980b2) (w 0x35ec0d48309100e 0x21e444d82910052 0x73c0e181b71282 0x20b40d6800910aa)) (q (w 0x30ca148c1b100b2 0xe7435c85af1c7e 0x18c02d80b5009e 0x21e47488a531b1a) (w 0x20b44c188550386 0x297414881b100b2 0x6b41c5840d04ae 0x16c7e1889a80b7))) (q (q (w 0x21e202dc059105a 0x16c40381b1851e 0x6b41608059105a 0x57419081a480b7) (w 0x70c0db88791136 0x260c1c888551f72 0x16c0148059105a 0x6b4205840904a6)) (q (w 0x6b402d83968583 0x21409b42c18582 0x6dc0b0889b034a 0xb04147885510f2) (w 0xa4402c882d035a 0x6c2042c05b0052 0x16c014808507a6 0x20b431c8059105a)))) (q (q (q (w 0x1194564405980b2 0x2161ec8f9a80b7 0x24620b0c5f90ca5 0x3aba0d8c9850d2e) (w 0x111c54f428f8682 0xf2c2bd8df48523 0xc261c88fac8583 0xa448786c70d29)) (q (w 0x1ac476d86b88053 0x3c946678dd2862f 0xd1e3c7875a8643 0xd2e1ec83d71b5d) (w 0x35aa1bbc6930051 0xdf615b82b90486 0x1e221c5c6970051 0x16aa1cfc5410a8a))) (q (q (w 0x343448443b18a92 0xa2c1998b248767 0x9409c82410032 0x660cc813b07fa) (w 0xfe416b82db18c5 0x113c436402587f6 0x101a120c4b5096e 0x2b347c9428b985a)) (q (w 0xf14511872b14de 0x1b0c36389bd126a 0x34c01380448667 0x117c2f384b7049a) (w 0x17ec21b85bb0d72 0x6cc40f40278ab2 0x8bc60b804e808b 0x6ce6bc8ae281a7))))) (q (q (q (q (w 0x261a00cc01907f1 0x15ec440424d8d26 0x163445643cd9386 0x265c0aa893487a7) (w 0xf7e16982b087b7 0xe344578ba50819 0x1006538840287eb 0x107620181411f75)) (q (w 0x2e3a092c62d0249 0x12fc3c3443583b6 0xee06e803a8883 0x308a221c08f1491) (w 0x412225c2df13ca 0xb94404444d8d8a 0x7841d58408889f 0x1e8473f43ab9ec2))) (q (q (w 0x117e349800688a7 0xc3e1fd8a67061d 0x250223ac2d316b5 0xd413244778d26) (w 0x99618e8365018e 0x302a242cba30041 0x22b4434857b197a 0xe0224fc89d114e)) (q (w 0xe0668d8c3703ca 0x229c4568cbd0c85 0x38c14d827e8983 0xc74360832089d3) (w 0x2bf2190c361062a 0x2baa276c4b70b66 0x348c2b544ff816a 0x268a285c9451346)))) (q (q (q (w 0x15ec301450f93fa 0x263443c882d12fa 0x117c56c89851282 0x1ad450b85b50976) (w 0x362a28dc31d06c2 0xeac5ca851b191e 0x5a405a83611a66 0x86c2f185d30d82)) (q (w 0xd861328365063a 0x263443c83cb1be9 0x117c56c89851282 0xc1c3f38b011822) (w 0x18dc15584850757 0x69c0d6806108e2 0x18613a8169016a 0x1f403c83ef03e1))) (q (q (w 0xeac071407d8542 0x96c0d381ad03e2 0x182071c1690012 0x1f403786c107b2) (w 0x9d405a8169034e 0x38c1e880608557 0x1f403784ad0556 0x1b04404827506c2)) (q (w 0x17a42f18c090ba6 0xc5405a81a709fe 0x9940b4832106ca 0x972030c31d0436) (w 0xd9413280610012 0xa1c2f34061863a 0x1b34365806080fb 0x38e162802080c3)))))) (q (q (q (q (q (w 0xc6c0308e9d04c9 0x976646899e80c3 0x9964c58eb11345 0x34a44be8ebf1a91) (w 0x37a143c45f0b36 0xa1a03cc00900f2 0xe3c77e40df8e62 0xaae03083151012)) (q (w 0x8da18dc12312fd 0x119446d431d85c2 0x15cc02d43219342 0xe346b68b5480b7) (w 0x29c437443618d36 0x21f444f898f1302 0xeae496885912fe 0x20c44e88da90885))) (q (q (w 0x380c43e43d1831e 0x263c4d089a912da 0x2922221cb01125a 0x228c35444859b1e) (w 0x1b1c22f44ad83ca 0xb4c5b088b90a37 0x294c458861f117a 0x1f8c3e287ef14ea)) (q (w 0x14860f28e910fce 0x42c1c0821704fd 0x16ec2ac8c3711aa 0x25c4217427f83ca) (w 0x2d82296c4ef09c6 0x2524498861f05a6 0x1dc13f452f9356 0x2f3421c89bb0a5e)))) (q (q (q (w 0x85c4b88de100ce 0x16ec2ac8d730702 0x79461b838f0a5a 0xdc42b680210b26) (w 0x6e40918d9284ff 0xe7442e89831292 0x164c2dd85591ae6 0x3d34217452f813a)) (q (w 0x30dc29784ef0b5e 0xc0a297c59303ca 0x15641c08bcd042e 0x14b413f85bb0302) (w 0x148425680210a5e 0x79461b838f06e2 0xcd20c0c5930ada 0x1744607427f9e9a))) (q (q (w 0x2e3c70f84e316d6 0x30dc0c085b70b72 0x924632418183ca 0x92653489dd0286) (w 0x1b6c12486c31979 0x117c3b98775153a 0x155c0ff43038af6 0x30542fa889f0c3a)) (q (w 0x19cc18185d90db6 0x22544518ecf0796 0x1dd41248a9d1156 0x7fe2bd868f0ee6) (w 0x3c946e98fd31b6d 0x1b0c5ae88a70bea 0xfec163845f151e 0x23645ae88b28607))))) (q (q (q (q (w 0x19f479287f50e72 0xa4c28e85cf0ce6 0x5ec7678d130db6 0x924390880b02fa) (w 0x1a4c34b83030286 0xdc42bd86d10d1e 0x2ecc1e583fb047e 0xb2428e88fc8607)) (q (w 0x840bd8ecf1a26 0x9246dc87211016 0x247c4da88e10286 0x1a4c34b83031156) (w 0xb1c1b8857b0d1e 0x2ecc1e583fb047e 0x48c01f813a8607 0x30541b8853f109e))) (q (q (w 0x252c30f894d1e4a 0x1fdc3fa87390d86 0x147419b86730cfa 0x1b6c36c82930912) (w 0x25442bd817d02f6 0x50c4a3893d1176 0x4ee3638922807f 0x1c84405803f078a)) (q (w 0xc0c44a82490e32 0x1a3c349845f03fe 0x24fc02d8944807f 0x13ac4478b23104e) (w 0x339449141ff9292 0x1c0c4a285730d8e 0x187c4a68c2103fe 0x14e42b441ff8c3a)))) (q (q (q (w 0x411a124c7b1032a 0x1a3c4a8845f03fe 0x1b0c22f41ff912a 0x1f7439982488527) (w 0x65a124c60d0fbe 0x209a0fbc15503ee 0x21c04789db0702 0x24fc124846103ee)) (q (w 0x1a3c4a88c3504ce 0x1a5c34981551292 0x1384661830a8607 0x24fc7168ae5191e) (w 0x9c4036824908ca 0x2b8c69582c304be 0x1a3c4a8894b1292 0x92634b8909045e))) (q (q (w 0xf040fc83470625 0x1a5c1d383a91d2e 0x9c68d43358d26 0xa845ad818b0976) (w 0x97c15f82c7053e 0x4c07b894d066a 0x3ec080838f0712 0x3a418f8a9906ce)) (q (w 0x117c05e80b7117a 0x8bc4a4868f12a2 0x12aa009c6971212 0x24fc1cc84650a6e) (w 0x2d2c57f879b0026 0x1cac3978a6f159a 0x23b41248087032e 0x55479f89450606))))))) (q (q (q (q (q (q (w 0x4ec4a5855f0736 0x21cc44a81ff0526 0x3c92009c03f08be 0x8541ab8681072a) (w 0x31fc020413b841e 0x132425441ff842e 0x2434543839c8493 0x190c22380d08607)) (q (w 0x9b430f8475066b 0x1d0c3a582230002 0xf1c11c87350e6e 0x28345db80a91492) (w 0x1dcc3978aff05a6 0x652000c19913ba 0x81c1348d190252 0xfec1e383c91ef6))) (q (q (w 0x9a63be8a910e66 0x11d432182610521 0x9a43ef87f30c16 0xb4c30f868f0d2e) (w 0x176c7d68ed684c3 0x3c443708f110456 0x1a5c1b3890684d3 0xd1e33686b48523)) (q (w 0xa4622f866f0521 0x66400c80530c15 0x1df4399871d102e 0x28842d387c10f6e) (w 0x24bc49288b70ae6 0x12ec5e14053909a 0xe041cacd1d104a 0x24d430f8053125a)))) (q (q (q (w 0x17ac2fd85f50d5e 0xdba1ccc3711262 0x19bc54c43c18cda 0xe044128ac10042) (w 0xf0435885591262 0xdc430f8053125a 0x241c1488f4b0732 0x117c2e189330d2e)) (q (w 0x224c34789390b7e 0x4c28d803f10e2 0x1ccc38e80188783 0x32143e081530efa) (w 0x24b42b98a210b52 0x22dc02081ff0976 0x66426892f124a 0x66401080871b8d))) (q (q (w 0x12263be8733141a 0x11d45ad8cc90041 0x21c7528824895b 0x12ec21b84b50702) (w 0x97c23084ad0bce 0x38d43058bb9124e 0x24b424487df0fe6 0x187c1e0805307d2)) (q (w 0x3d2c1cc8019126a 0x224c009829106e2 0x170c49985bf1262 0x21c4347893904d2) (w 0x146c34b8907007e 0x604496429188be 0x24d4412861f00a6 0xdc47a580191582))))) (q (q (q (q (w 0x24cc2df88930026 0x1a3c49c82690b86 0x157c368803f10e2 0xa44117802108be) (w 0x6628d8697120e 0x14c1bd837f04c1 0x24bc49288b7109a 0x2094385892d0c3e)) (q (w 0x1a5c000808f0132 0x24bc3478939116e 0x224c7a580211262 0x117c2e189330b7e) (w 0x38d401187de80a7 0x22dc44989271fce 0x14c169892f124a 0x117c2e189330b7e))) (q (q (w 0x363c01140538042 0x13ac44782c70f82 0x1a0429f8bc113ea 0x3c946e984bb125a) (w 0x14c49a804103fe 0x8bc2ed80210032 0x117c13482850522 0x21c434b89070026)) (q (w 0x24e445b8893007e 0x24c449789250d1e 0x1046d540198a36 0x17d465a823b1982) (w 0xe247d5405397ba 0x2884168810c8303 0x223c49688251856 0x36ac02081ff09ca)))) (q (q (q (w 0x292c01080530302 0x14e49885f517ba 0x16b4086c6c31265 0x14f40c88bd484c3) (w 0x98426584cf176a 0x8c3d18099012a 0x15cc2d387c10f6e 0x10c44978925116e)) (q (w 0x292c01082d30bc2 0x1a3c49c8053126a 0x64622f8697120e 0x3d2c412808f0001) (w 0x14fc0c8892d0e16 0x24c449788b71126 0x1a3c49c8053126a 0x241c525802108be))) (q (q (w 0x379468e42618d2e 0x28840c842698d62 0x224c1308269125a 0x24e4482845f1262) (w 0x3a445c41918d1e 0x2c1c25a86f908e2 0x40438099012a 0x1a3c34b8535073e)) (q (w 0x11f44978925116e 0x190c2378d388003 0x20940118aff010e 0x169c07587c10f76) (w 0x249445b82d30002 0x2cb475a4001925e 0x841178d5915ca 0x3ae34b89070002)))))) (q (q (q (q (q (w 0x3d2c51089f91b8d 0xe241178ae51b56 0x10bc00080eb0042 0x14c49a89311126) (w 0x24e4604890508be 0x15cc34b89070d1e 0x1e1a000c5eb125a 0x132c26780010a1a)) (q (w 0x15cc5108bf10976 0x24d44978925125a 0x241c347893900a6 0x62f5845f0d2e) (w 0x1f24000870b0729 0x24cc30f839903f2 0xdc43578f4b0d86 0x24d449888930d26))) (q (q (w 0x24e4482845f00a6 0x241c52585eb0d1e 0x165c6a840018d2e 0x36e46ac8367052e) (w 0x17a421c82850002 0x634b8907045e 0xc64341844d1981 0x117c0008dab0712)) (q (w 0x241c34789391812 0x41466040018d2e 0x3ae1c483190d06 0x224c49380cb1099) (w 0x32e4978925116e 0x64460482851b55 0x24d452580210196 0x1a3c49c80eb00a6)))) (q (q (q (w 0x117c2af8697120e 0x3f9c04686428197 0x249445b889305a6 0x1514379408d925e) (w 0x30042d486d50a82 0x2094385892d0ae6 0x2a745ae808f078e 0x1fac3be802314aa)) (q (w 0x1a4c32187f30fe2 0x24e445b8697120e 0x24c449789250d1e 0x4320c8c93505a6) (w 0x4010410d8c3e 0x24d4449810d0322 0x24e406585eb00a6 0x117c34b89070d1e))) (q (q (w 0x246bc8dc68003 0x2320c8c22f1b7e 0x40c88021021a 0x32c2f585fd1b56) (w 0x64029893501d6 0x146c48388711272 0x157c347845f0d2e 0x1032000c013007e)) (q (w 0x2c8c2ad401985da 0x374c5dd852715f2 0x6a2029ce8b1e4a 0x23605f8a510202) (w 0x32e45783d507e9 0x2fc756827b15c5 0x64618e804e821b 0x2b8c75b819f0269))))) (q (q (q (q (w 0x22bc66685e91d36 0x369c65083e70b62 0xe3457b869b05ce 0x36e40278e310206) (w 0x13c1c68191045e 0x89451c419181a6 0x15ec19942619b5e 0x265c64f88831392)) (q (w 0x13a134c6c5114e 0x784768427b846e 0xd40fe8135156a 0x3320fec2c509da) (w 0x1acc22c81fd005a 0x40c45785b1067e 0x8bc718903f1caa 0x336176804f071a))) (q (q (w 0x334650822f1c61 0x64413d82e705c2 0x13c1c6869b01a6 0x1bc0ce8134819b) (w 0x2bdc105842f08e2 0x34e019804f071a 0x64625c848b096d 0x20dc4178d451035)) (q (w 0x23c5378825107e 0xf4c7fc8a490e56 0x177401e855b03ce 0x10bc06981310322) (w 0x2bdc3408669120a 0x87408c804f071a 0x1b1435d86c3035a 0x1acc2ed810481a7)))) (q (q (w 0xe3436280d31852 0x34e1b28021009e 0x30a435985dd09d9 0x226a082c04f071a) (w 0x67622f8ebf1492 0x13b421b855b03c2 0x6b408c80210a4e 0x9ee22f8ebe83fb)) (q (w 0x13e40f0819d0041 0x17ec2ee84b70322 0x34c08281fd007a 0xa8417988af035a) (w 0x92c7dc8edd053e 0x13c1c68af7058e 0xa16019821d0232 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,1982578),(6,1026919682631073927),(8,1026919682631073931),(9,58034269075629479643578400),(10,657604719695413264),(12,869295894897623185),(13,9335174030109896605774),(14,106115153797167),(16,1425454),(17,71946493676246668789299004826024402958),(18,7870367244415686452791706793541649),(19,1121520016233717961),(20,1491030),(21,13423141001),(23,1072111387911702669827462397966),(27,648580474520084527),(28,124257096310953),(29,66498631664601462463430801),(30,127557845917879),(31,58034269075629479643316253),(32,136905372598445),(33,12886425686),(34,11806208973589243486237),(37,309514329630138465305336471574),(38,96768768565387),(39,16644579511),(40,68917073725732523370324113),(41,136905372401840),(42,827043686533867342118183862342),(43,50180385222982426264936842372453842978),(44,704545),(45,37782879903088132489469969),(48,1121499123834839191),(50,8892344074954157195424),(51,8634058125577939419334),(53,8043694749126906568850),(56,96718677764131256539545629),(58,133051041587314),(60,53199119393185895252344971),(62,9187523497082953851046),(65,2810220604971159580451556195410905767842283658),(66,851283145185796182),(70,932341340871843987),(79,12765709902292852555850),(81,8929061901823307538601),(84,14508844018487257410486286),(99,842273747645841542),(101,1121502422638190752),(102,1080970025924747439),(103,62568515887658852229988495),(104,36271648728984866989113378),(105,12204157124224359626797936621364198320137347432737129951756336),(107,1080950782457413665),(111,1062225701762435031578578378784),(113,93469629595694),(115,896306371543924372040243961903),(117,9187573047676252905653),(118,6899906537418346700947),(120,124258102993071),(122,6899870504772298784910),(123,1121528813467590829),(124,86446239720617418101612566),(126,8929061902373466005673),(127,616568195125877223662843969680),(130,4949502217078896998495144406810766),(131,9187577559523358703841),(133,6936818045461833425043),(134,8670902060383414247575),(135,1360182748199043086),(136,1094503917638238408),(137,8412526041763293757582),(142,515045625707232644543013945488),(144,2398346975798534291481),(146,75264524660125465115746509),(147,12215107607),(157,75264598474103564495331473),(158,136352328237113),(163,8412728728488221335697),(171,86441406191734919298015257),(176,132505111232681),(181,9187302806955639324810),(185,981886983952621703),(187,1139534415279661201),(192,1121529914052763829),(194,9335079445721628532881),(196,1139534415279677597),(200,113813212414094),(201,708174246322318525155548987471),(206,599210736896877322755115319318),(208,85222285762590),(209,1053939631262097546),(216,15704965226),(217,1017914132845117575),(218,14508844018487257410486289),(223,14508844018487257410519054),(228,85771571175457),(246,1139534415481405600),(251,2312459641489936854962547059843086),(252,23757471843),(253,91819019944070),(254,22381942538505604892817325996044832585245031530534),(255,1121529914053107885),(256,124804368777350),(257,13578425000094364835885),(258,9335174032310597722319),(259,14905419600110310195234),(260,9150666048725119484038),(261,95117554827398),(262,9150449852303505703046),(269,16242262243),(271,1008911880117420065),(272,1135039612953567401),(273,1324087979945549830),(276,68915671629080378624761991),(280,96768768483463),(282,819750800968704143),(283,1121502422369697967),(285,127558517137614),(288,8412710712440176369806),(289,594281947880267333963476230187),(290,27506087995559712257204238),(291,13577312604387119996945),(292,12322933991431280402446),(294,16107069552),(295,1013416031312847005),(300,1089995367121346729),(301,15637487750),(302,1031447472856350753),(304,579424854020289055635369484460),(306,1080987069696835665),(308,623995230898522057162654744590),(310,10994736881380184383498),(313,1121528810648805542),(315,842269349062525062),(316,1058448728514674830),(317,1089957980906315791),(318,6862972516324592582815),(319,9187491977384999256209),(320,37783101309046414865981457),(321,1053944579064422543),(322,326705469933457482137435434894887155327118),(323,708174850526816272957428850720),(325,72542670466868099532832912),(327,136904768463029),(329,1925207),(330,16616688732437931716369072554770653190),(334,1067478468093370536),(337,869298094390812832),(339,86871553171590),(341,9187505472239016763564),(343,136905372336237),(345,9150666048727602815144),(349,122406174417886809864421391),(352,309519165923762277076183547933),(385,5050884559977079661521467146354742),(387,1080969475564880016),(388,1121529913448865973),(391,309520072249192106574746091552),(392,9187505493131415617696),(393,11289920813158069854226),(395,9187523502581048852648),(397,1008859095169703959),(400,38884462374172000813635420050201722894),(401,1135041812513849524),(410,61146921975065661218280809268200701986),(419,9187573048225874510003),(421,68915745429563624255717533),(422,2535581004225145997741678519263246),(425,37782879758955350617096239),(427,1121528812594897041),(429,75264044999739703767072925),(430,11584825526706189361181),(432,9187347844052834156712),(442,29319845682389375690997777),(443,1491059),(444,828762947488833674),(446,747788327911460538984306098190),(448,9187505493130878361745),(453,1490999),(457,1121529364297031849),(459,9150454358654328406176),(462,9187505493131415257245),(463,123314123386405015691821122),(469,4543799549295983086585911603249184),(470,1085468127255666827),(472,12986944724889504055321),(473,31905163606905011477421262028679675921),(481,1085491220019667089),(486,9298212941231439978587),(488,4543690597877144389958563132596246),(489,5111761502069281994995005567393822),(493,8855419042361449373723),(495,11142342363015744405542),(499,103916131229862),(500,10604437643),(502,11585361481450796834863),(503,9187347846252058771629),(504,1121528811051483317),(511,1085495067438088337),(512,10588994080701652656157),(513,11585118260681968443421),(514,9039999098383769165990),(526,37781108803954885181751310),(527,98416895123590),(528,14499591248083033849922),(529,9298244509316563935374),(530,1008923428546789520),(538,1013430875927601309),(544,1002765587665289297588608630850),(545,5111746643766496111482519551737903),(549,279798327561780294207553093649),(550,73753441132045027646038194),(551,72846193157825370428661928),(552,309514329630138468605683433501),(553,747788326878469900157426458666),(555,869295344739156113),(557,68009751991583458383241356),(558,133606837706953),(559,1982551),(561,73449032767654550889013386),(563,76171514199765411257778348),(564,262473514573395310948597170186),(565,1089984921827991687),(566,75264044999738604926918859),(569,86447051377357769155674144),(570,111225787599529898595065903),(571,12885844032),(575,1026919682631073959),(578,4178567610927758892747803649630230),(583,1117016416606290080),(590,9298244509318241714317),(591,41875550224951557069972388294693617694),(594,12322906976431257542726),(608,911200040096166688525549699102),(620,579421832554398342737652990090),(622,136905372745894),(623,1026937277300465809),(628,4746598883509989897574609851596936),(629,1085492868750647441),(639,7637794315864481456267),(641,828762944333815825),(642,932345738918355079),(645,7464550728467797809687260811755567),(647,131956428636249),(648,470970237928200221631537325737655631298570),(649,250478230436384089981877696714356117725201),(650,1058460275534192779),(651,37782326473739374294351901),(653,1531991),(655,1085495066498539680),(665,29319661219454985995280398),(677,986376289995858059),(678,134705208565960),(679,123158188507169),(680,1139516820879220896),(682,8412733224389119934632),(686,9298140883638609731611),(688,309519165923789313520307920956),(693,13577312604388730609711),(705,309517351944682983435171766286),(708,1026944424931451080),(712,626471413208890032881357258924),(714,1139536065151606984),(717,16241639454),(719,1135033015212941530),(720,9298172442926029996188),(722,1562802403186245712),(728,1121515066753458342),(736,101167352135855),(738,26296350451642499535708185),(740,747786512751789650465547075598),(748,616566981956874076480680198176),(758,16979836958),(763,123158188392481),(772,309519165923766794971609792538),(776,1008911882129981473),(784,11142189231282564972561),(787,32340979549718945017839630),(794,76171514204269011489185972),(797,76171219020335037466517712),(804,1058442130840871051),(805,936862535503831185),(813,2031858),(816,940939013525403965817992208413),(818,75264524628598619060306077),(821,8043618171438351753274),(826,86441553765684210439553055),(828,1121529914053034165),(837,134702658117778),(840,16644874295),(844,1837534626315943990),(847,37783396411922745173442592),(848,932341339932188702),(851,716157562231423000),(882,13825368142),(883,16242032718),(886,14351864145614343323654),(887,37783101309053563100954672),(888,14499438098204019736582),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(895,14206428078128464511811598),(896,3547451),(897,1121529914053107925),(899,96768164479022),(900,3318029),(901,9187505493131348123793),(909,3449113),(913,3416349),(915,3547421),(920,3514655),(921,3547423),(922,14499591230488700059682),(925,1765477032278016054),(926,1094499516303065238),(927,1139547611231617208),(932,3219755),(934,1085495068646301872),(935,8855491120847081283680),(937,62871780463815627174445190),(939,34155991687194967395319822),(940,282280554095039643588122443794),(943,36272091640008663909163026),(946,3383611),(947,2580783),(952,80273610948675),(958,3547457),(959,3219811),(961,3219787),(962,1121529913448792243),(964,15052993570294320398402),(966,34156139337730741036646417),(968,932333094467510411),(970,9187491971885495083177),(971,309519165923762285324668370958),(973,3481935),(974,564568667813843078033297686688),(976,1080969473349263407),(978,3449175),(981,12802603372845937917984),(984,3514715),(986,80273610948709),(990,3023201),(991,1135039612953829577),(994,1080944184179867760),(995,6899798441129537486876),(1002,2974017),(1003,32644945066125572801159182),(1005,3481963),(1009,824246703410520199),(1011,87421711687819),(1014,8892389116998885998797),(1015,1053922586415644778),(1019,297140974714950986839901093940),(1020,136905372442797),(1021,3579064710499651502097),(1022,1013423729370775712),(1023,8301994203254759858316),(1024,1292566082363998234),(1026,11585118278274758623261),(1030,1878069771338743868),(1031,874044004309795995606527475792),(1033,1121523862846480534),(1035,3383659),(1039,11806208973589243494429),(1054,6936818040514165268627),(1058,828762947421618314),(1059,5866771760855215292440),(1077,34156139261156903793066016),(1078,1026942225639629000),(1094,1562766664964194318),(1095,1085492868750647503),(1111,1121502422705299616),(1114,819754099772031030),(1116,837749804301860922),(1118,864771402066083904),(1121,927821796849270862),(1123,98967590600790),(1125,981864992377716826),(1127,1008886590141939808),(1130,7822338331537795268742),(1135,1022586835349055243417073352783),(1137,932341341542989959),(1139,1135006073687965820),(1141,623997044324487280414646984908),(1145,1121524412534620214),(1146,124258706972807),(1147,127557241856135),(1148,1139547609419415733),(1149,9335137988668561154249),(1151,9298244509318241714379),(1153,1085495067505270953),(1154,136904365957321),(1216,86441406101644783734988825),(1235,12322780866295170981919),(1243,12765561280206010277919),(1256,8264925050529462878257),(1257,13023964301730452537376),(1258,864786795631353905),(1259,2974049),(1260,125359158403281),(1262,3383583),(1263,2629919),(1264,123154966519841),(1265,123709354016928),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,9187568552321285021865),(1269,1135044011537080521),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,133606435258566),(1273,3383599),(1274,12986944725439260139551),(1275,6752224489640446550161),(1279,8855148803293056737310),(1280,9298280542513911234761),(1281,1059731987518848873676346228762),(1282,8412692695292820635790),(1284,136355146186839),(1285,309519165923712734181814820878),(1286,11806425149669892284448),(1287,616566986015765833424005767351),(1288,136902486646953),(1289,8855301932278463569979),(1290,981834202628743191),(1292,16644964464),(1293,16644833376),(1294,131953610063959),(1295,136352327458880),(1296,102261091672122),(1297,10551947470165694996494),(1298,86441775180659589822799886),(1299,14020088509750529499195),(1300,27808651491857247890653210),(1301,16644489303),(1302,2031798),(1303,11142315338119512449038),(1304,86871888756769),(1305,1008911880251637793),(1306,1013406134097330321),(1307,11806479192865622130736),(1308,8633913992795529773222),(1309,128657893703769),(1310,12214525976),(1311,309504657079788838461712367642),(1312,1013416029701980302),(1313,1121530462668038328),(1314,34154552733070276633559054),(1315,1292559484488826894),(1316,14508844000472858901004302),(1317,127558516924591),(1318,19647258394216945615552526),(1319,1085491219751624864),(1320,932341340871843994),(1321,80273610948694),(1322,3514721),(1323,2892097),(1324,1445708812874547232),(1325,16242311280),(1326,1085473625350676640),(1327,3514703),(1328,264946674421302480245042307086),(1329,98967590600819),(1330,85768417255452),(1332,3383643),(1333,132503030833198),(1334,1103507267864068296),(1335,3416379),(1337,1715904447336759322),(1338,1134987379708313724),(1339,76169447916704787734986908),(1340,594245071879327059109264850984),(1341,8412728729038447321295),(1342,9335079445721628926112),(1343,869298093987979409),(1344,124257096294505),(1345,29319845722916825407553568),(1346,3481903),(1347,1026944424327389391),(1348,309512515282083774287235506190),(1349,16913465468),(1350,106115020226720),(1351,12215107614),(1352,3547439),(1353,68915892971990466314748043),(1354,869290946961080477),(1355,16912924796),(1356,100617260753046),(1357,2892119),(1358,3416445),(1361,932341891634380959),(1362,14315123807345938333762),(1363,16644522042),(1364,16644292638),(1365,2892079),(1367,7084265876919165763648),(1368,824241204979908742),(1369,842260551895662682),(1370,114363102224523),(1371,136352328237120),(1372,136354475720800),(1373,16241918016),(1374,16242180192),(1375,1085473625686343855),(1377,19647258394225192422604814),(1378,986388934446801043),(1379,3383631),(1381,29319698112943135964528654),(1382,3416411),(1384,1139547611231748312),(1385,2031845),(1386,9187564022332975931565),(1387,24181431293125797785845777),(1388,136904834941014),(1390,127556637876399),(1391,7600878300365559554063),(1392,9298244509318241714380),(1393,100617059385486),(1395,1134992872366907451),(1400,19647110820264355939139598),(1401,869298093987979421),(1402,1080959577744744497),(1403,16711983288),(1405,75264524660125465988047031),(1407,3481969),(1408,1135030266030686301),(1409,1080987070167130256),(1411,114363101986951),(1412,94905289007684416478355482),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,32644945066126123295170586),(1416,8634058125027579117706),(1417,3023211),(1418,7084382987553988771984),(1420,594267439737468380210417491995),(1422,1135037413930442924),(1423,19647258443769185967489047),(1425,1085492869623087313),(1427,132505110683697),(1428,10552217703737335218207),(1429,19647258394225192691040270),(1431,1711502556964683836),(1432,9150593965844059193433),(1434,20771479611373918284407259527203119136),(1435,1445688469694529562),(1436,2072824),(1437,38884462646547523806025379523173154863),(1438,337598991677406690229001257338119525982234),(1439,1139547611231748280),(1440,41875550224940676663520618621694238746),(1441,932333094467453063),(1442,1058466322848465038),(1443,103915594293390),(1445,3416427),(1446,1013416029701955726),(1447,1013416029702013078),(1448,10588994084000791658528),(1449,4612208486017445355549),(1451,1080943079768596527),(1452,14020088508102268911676),(1453,13577366650333239574576),(1454,11806740428032691372064),(1455,7084252354570109820987),(1458,8855301946026721869968),(1459,1103507267595632840),(1460,1013430876397363357),(1461,1121521666642092236),(1463,74962034757126900354998410),(1464,7084387452663326171179),(1466,136904768684149),(1467,136903694032953),(1468,1121515067424448672),(1469,16644874355),(1472,9298280542513307254996),(1473,720663361889640587),(1475,136354543018144),(1476,824252750724522122),(1478,10551803339584254976022),(1479,123709823721632),(1481,106115154436265),(1482,1013397337668722827),(1484,12987016787981636993041),(1486,1026919682631098536),(1487,1445717610041507888),(1488,10551929440923711389721),(1491,18136064199188913963876366),(1492,309504657042854804172140847118),(1493,1013430876196315281),(1494,14027399334),(1495,1292566082363932698),(1497,11806479192865420607517),(1499,11806425149670160719904),(1500,13356005721448725102666),(1501,136905372598448),(1502,9335174022963675136160),(1503,1630414672786972714),(1506,29319698112917294823981070),(1507,123617277192009961460531234),(1508,10551803340134145040406),(1509,76171514204247570341306537),(1511,12765709902292852490266),(1512,62871780463815627778539664),(1513,114363102093451),(1515,4612172457219889520669),(1516,29319698112943136233275424),(1517,29319698112917294823981078),(1518,132506319249577),(1519,9187564022333110149301),(1520,932332544376094859),(1521,1094499516370313391),(1523,23878683284360327426474001),(1525,869295345544462493),(1526,114363102478471),(1527,1932094823784398874),(1529,616567892008618259864667684896),(1530,8265123242997524987979),(1532,109413756493959),(1533,1121523865061089449),(1534,828762946549137542),(1535,1562802403186180128),(1536,12987070831177367224352),(1538,72846340947973834312122568),(1539,1950160347839561760),(1540,136904365760681),(1542,616566985609833868914660343952),(1545,136905573720233),(1546,136905574195416),(1549,34155991763780352463994912),(1550,13577348635934797013040),(1551,4612203982417885093917),(1552,136905372827856),(1554,981871590654828571),(1556,1121530462130938039),(1557,1121529914053034197),(1558,1080963428250927248),(1559,8117288055794293702795),(1560,106114483200145),(1561,66498742218955219549765772),(1562,2312459641490674747247342876098591),(1563,123708816728209),(1564,8117414157133615824923),(1565,1441249191900184608),(1566,2312442300053332916468614301057042),(1568,7600923328665922953231),(1569,139104932995265),(1570,24181431311140196295327761),(1571,981886983818403975),(1572,932332544577454225),(1574,1094475876803010707),(1575,76171514199766513722564816),(1576,19647258430245742634549270),(1577,15034163405),(1579,279807093454708262015361998880),(1580,72542670448848202592682128),(1581,13577366650333239771216),(1582,1121528813534691528),(1584,34155991687204313848217632),(1586,12765709898993713274909),(1587,66498742345067554189582476),(1588,1139516820207960209),(1589,29319808829428677921341469),(1590,14020088509751939129436),(1592,133056612335814),(1593,9298140877039728304144),(1594,19647258394225192691089440),(1596,76171514204269011489185942),(1597,4543804502870635771214118203326608),(1600,15168250022),(1601,1121528811319795872),(1602,29319845686869884500394006),(1604,8892357587952868163744),(1607,9187505493132019638479),(1608,9298239962829606625341),(1609,986388935453491335),(1610,34156139261164601313984526),(1611,1121502422705299632),(1612,8929061901822569136274),(1613,1089973376687267975),(1615,8855419025868774957083),(1616,73449032767664997121982584),(1617,127558517203150),(1618,240186967199489069562191888409),(1619,76171514204269013838307544),(1622,70729798237272470224715911),(1623,7637740263871517638790),(1624,11806479192865622130720),(1625,11806479192865622065184),(1626,1121528813534781646),(1627,1139547610493149365),(1629,16175112400),(1630,8855491084563197567006),(1631,842273746773524627),(1632,1121529912375042229),(1635,95662813470735),(1637,309514329630174497402702397472),(1638,119310837670039),(1639,1135041812513890484),(1640,824246703410593939),(1641,12986944725439260139545),(1642,616566981956874076480680189984),(1643,309519165923708233881460408337),(1644,1135039612953764041),(1646,4612095886679368613917),(1647,869297544769175725),(1648,932333094467485841),(1649,1080943082922844193),(1650,29319845736439718850330655),(1651,123616834470152191827386402),(1652,52174511276858908223245567086349860904),(1653,309514329630133965006056054801),(1654,911199133549191299056666550380),(1655,34155991763778153507848224),(1656,932333094467453073),(1657,12765561280206010277917),(1658,124256626532487),(1659,6715331001493094449206),(1660,871610736541905742518072639502),(1661,130567567578587403869487118),(1664,309514329630138468605683433504),(1665,819708462119526429),(1666,819690869933482013),(1667,14020088505352482938909),(1669,309517654212968340240143351840),(1670,309519165923712737481087778833),(1672,136904567161014),(1673,114859759342597481028821024),(1675,37781330205425513064038426),(1676,122407096840658888262115334),(1677,1026944424931295389),(1678,8412728726288929980573),(1679,11806208973589042167833),(1681,9298240005718076661856),(1682,12214067223),(1683,1085463728873414798),(1684,16241623068),(1685,8633913992245169733770),(1686,75264524660127665212891353),(1687,1085463728604979342),(1688,1013397337870123150),(1691,1013430876330262673),(1693,932341891634348177),(1694,7121294492848293650486),(1695,869295894964723857),(1696,7121294495598012334134),(1697,12215050379),(1698,94905289007702009469853725),(1703,19647258443765338347929626),(1704,98416425255046),(1705,72846045570359781772984464),(1706,8633913992245169840270),(1708,101167352111254),(1709,76171514199766513588027566),(1710,8043708243427744768027),(1711,8634085085593119088683),(1712,133605696028768),(1713,67707557569739948162424879),(1714,97022716900882642953830431),(1715,8855279415932480438384),(1716,8412728726288392781981),(1717,8855274904080005603375),(1718,15369437304),(1719,72543814313632103021019278),(1720,8301904127963610333318),(1722,11142189231282564939793),(1723,100616723611694),(1726,1072111691360620170398830813226),(1727,828762947891486858),(1728,133056612057254),(1729,9298140900131283918875),(1730,68917073748281311054004381),(1731,114363102126215),(1732,68917073730262514229903520),(1734,720663362090942603),(1735,927828394320977935),(1736,13577312602188029493265),(1738,837755296960430113),(1739,7600896314770914394139),(1740,5111761502069282085085689812615227),(1741,12987070831177165439005),(1742,14631223386),(1743,7600923336362504347663),(1745,1621361843598065703),(1746,8412584591307564245127),(1747,68915892971992665942253714),(1750,788217906391597191),(1751,8412526042313250930856),(1752,810742502202261534),(1753,864790096045736000),(1754,601696894284332867983982583872),(1755,9298244509318241452204),(1756,101167352119471),(1757,8892118868581690892434),(1758,7084391984856363483200),(1759,124258639724678),(1760,133606434980006),(1761,1053944579802652841),(1763,6862977020473640075402),(1765,117570471193471488694116358),(1766,8892375604000980631728),(1769,136905372663992),(1770,12322906976431257542670),(1771,1053928081825734689),(1772,981884780364947479),(1773,9187505475537685807239),(1774,510083890325488161882828259462),(1775,981870486714064929),(1777,105563720744993),(1779,2957607),(1780,6715263390865646919705),(1781,869297544769216672),(1782,15167963241),(1783,1876174),(1784,1121502421899878560),(1785,9187505493131415527581),(1786,309519165923766780676683456544),(1788,1026944424327389329),(1790,8892141388779454971934),(1791,309517351981630540618521722909),(1792,12987016787981905813536),(1794,8892141388778314014750),(1795,1139516821147680944),(1796,1121528812863414441),(1797,648554082684100624),(1798,136905372827824),(1799,86867928686625),(1800,1094503915893080198),(1802,8634058098081557733406),(1803,12765628834750780792858),(1804,11585037196439035723823),(1805,44131105699797614385815567),(1806,1914091971288039472),(1807,131957033476281),(1808,155186539079191546771280519075977541050402),(1810,13355929156955920621615),(1812,8855419053355559501905),(1814,1013423729169260689),(1815,9298280541963685331113),(1816,1121502422369714342),(1817,1121523865061171383),(1818,109412398870107956041179215),(1819,136354474958935),(1820,5801323809674264364125649811922976),(1821,73146875099735434166681735),(1823,1080981022584717456),(1825,16644833369),(1826,9298212923638247186507),(1827,195614173428586314130256011281),(1829,1053965465221275735),(1831,4624867290104531573915252033724550),(1832,1139516820946280621),(1833,96768768655499),(1834,8929061902373466046630),(1835,824254949479268491),(1836,27808651491859996669722653),(1837,11806425149670160793647),(1838,129203220398110),(1839,129203220455454),(1840,128104850071694),(1841,72846340947976033335107729),(1842,1441249191900184632),(1843,16711983328),(1844,8892199938323725557814),(1845,8855364996965891448886),(1846,7121262966551994310710),(1847,564568667813847565138505597096),(1848,792357796324418850233786949664),(1849,12987016787981637378080),(1850,752189109372567687),(1851,127556637876270),(1852,1139516820879220912),(1853,75264598411050421000175785),(1854,133601266712606),(1856,10551893430268634284049),(1858,37782916841612276182507549),(1860,8265069139324829949967),(1861,16175112368),(1862,6125797787819870336855373083172906),(1863,101167351849095),(1864,824246703410618515),(1865,1013428676904345745),(1866,1094475325906346131),(1867,13356005721448725102634),(1868,7084252339176946802713),(1871,7121168378859754864656),(1872,828762947488833683),(1873,788217906391654539),(1876,62871522186872350565343371),(1877,6789226074074862731402),(1878,6752296548333794738314),(1880,8265069165717538734161),(1881,453138950417373309717425946650),(1883,824254950485975175),(1885,810742502202146832),(1887,711647911733485583),(1888,711654509138894875),(1889,10551893412126692392977),(1892,15705333939),(1893,824246153319178382),(1894,708177872841491411418101317646),(1897,13355924648408021327914),(1898,9298023757610624966720),(1899,124806650757288),(1902,8412526040113757872262),(1903,869297544769167533),(1905,9150566931049000927325),(1907,15680295474736128458800),(1913,136903225057464),(1917,8855148803289835233310),(1919,10604142622),(1922,133601266843678),(1923,86869069873182),(1924,9298280542513306992820),(1926,106390084321065885076029457),(1927,63145348290970494991996903881989120026),(1928,1121521114201645228),(1929,824246153117777944),(1933,6863008500583537827867),(1934,927840490828922958),(1935,828762948898177171),(1936,23878056036510077672480790),(1938,136905574195384),(1939,981870484633411611),(1941,8633778846316015902747),(1942,70727990267133884027461647),(1943,264946673867810079443064709137),(1946,8633913996085943459883),(1948,29319808824921777947009053),(1949,1008905284121591904),(1951,37782510941182860168790047),(1952,16644980918),(1954,70729023428980979902038154),(1957,102265185058839),(1958,16711983320),(1960,109412398870107956040917039),(1961,100063209406518),(1962,869298093920878737),(1963,136355683876942),(1965,94907429095759373452927002),(1968,1013416029702013070),(1970,86742825904327642453377050),(1975,6863017558368784269427),(1979,932347937874485393),(1982,114363102011527),(1984,6973711525362110013470),(1985,788217906391629969),(1986,9298240005716868702286),(1987,1121502422235340957),(1988,932341891634380939),(1989,124258639724687),(1995,76171514199766513990631595),(1998,9298244509318241558704),(1999,1013428677307007121),(2001,869294795453178016),(2003,9298212975316300472413),(2004,41875144472763757057525538908229812372),(2010,9187564041576979857568),(2012,1026919682966642856),(2014,10551803340134145040398),(2016,18136064199188363872485390),(2018,12765583798204147130397),(2019,616566981956874075930924376096),(2021,5801348568476083368658189708288032),(2022,9150639005135377129515),(2023,1121528814138425517),(2024,8782877617357913024862267493269518),(2027,36272091640008665855344691),(2028,9298212957725321977899),(2030,8855491099955487432747),(2033,138555109589116),(2037,8855364976073895190575),(2038,66497856833785376934101131),(2046,136345280569367),(2049,16644685902),(2052,16644177936),(2053,16644784218),(2056,16644571200),(2057,7084382990852187414592),(2058,1089977225179488425),(2063,1121528812863496375),(2064,86441406047601588206510097),(2065,138546787393625),(2066,708145227010688799494803505167),(2068,113254932406295),(2069,1121502421430018193),(2073,1121528810715914419),(2074,16644276252),(2079,8929075414271926919334),(2081,12885893184),(2086,2031835),(2091,9187582053775929049269),(2093,6789212565475876470904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2525894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103469f81e113a1 0x7a401b819c8523 0x117c56c897f03c2 0x17740c8842f0d02) (w 0x2bdc01e8c290bf6 0x6b410e8021003a 0xde027838d081a 0x206440d82430b89)) (q (w 0xf4c16a8d6b105a 0xc8c36186c501a6 0x840f48557020a 0xa941f18299076e) (w 0x3b7401b840707c2 0x46457b80330456 0x13c1c68285081a 0x2c246b0845e807b))) (q (q (w 0x2e343958a6f12fe 0x21644d4887d0282 0x7401e889f125a 0x3b7420383e107c6) (w 0xe34142811915ee 0x84019822b009e 0x41406981fc807b 0x7401e8d3f0522)) (q (w 0xa64206821d0042 0x3b7401b8407054a 0xe3457b80330456 0xf608c8285009e) (w 0x20e4191808f04d1 0x7a42ab88a7020a 0xdc01e89a303c2 0x8ac76e83e307c2)))) (q (q (q (w 0x464010801d15ee 0x10340d684070066 0xde027838d050a 0xe3407f810518b1) (w 0x2af201ec211009e 0x30a435985db089a 0x1a0c55e40d3871a 0x41602781e901a6)) (q (w 0x177425b8c8f01a5 0x22bc1a4828f1852 0x74027838d15ee 0xdc01e801d020a) (w 0x30201bc3650042 0x8ac62c819f054e 0x22ba01ec033071a 0x2af2069cc9701aa))) (q (q (w 0x2af2082c01d03d2 0x364258886d0b72 0x17742268105151a 0xa3c61484590bb6) (w 0x741c68af70692 0xf406983650042 0x3b720cec04f006e 0x7f622b840d053e)) (q (w 0x5043618d5f1f81 0x3a7c082892d10fa 0x6740fe81e903c6 0x32405780d3076e) (w 0xcc01b8087007a 0x74027838d15ee 0x354201bc1190042 0x38c201ec02d014a))))) (q (q (q (q (w 0x328481f40d3883e 0x77417c82f3115e 0x38c41c6869b1a7e 0x40fc14f8ca0820b) (w 0x1a6c22b88af081a 0x35820cece31071a 0x24b41db903f1c32 0x325c06e8b06850b)) (q (w 0x2f243958a6f050a 0x78c74f892d10fa 0x34c0ce81ad03d2 0xe34064803d020a) (w 0x38c41868119003a 0x2cbc676403d809e 0xf146be87f3102a 0x76443e89a91a46))) (q (q (w 0x268413381b5113e 0xe3449688311346 0x325c16381ad003a 0xa962008bc881a7) (w 0x155c74780351409 0xa9e3458c29026a 0x1b0c35d80d303c2 0x2bdc64b8c2d1caa)) (q (w 0x38c40818119071a 0x8401b803d009e 0xe3457b82a681a7 0xa9e0f08103009e) (w 0x1b144d48b0116b1 0x202c44f81d90d76 0xa141338765036a 0x20c44d189d11342)))) (q (q (q (w 0x40fc36182a7125a 0xe340d680d3076e 0x38c41868119003a 0x8401b803d009e) (w 0x40fc12b878481a7 0x34c457840d18b2 0xe3401b8e31007a 0x3afa01bc021009e)) (q (w 0x23c40d88191302 0x1dac54287310572 0x35ac12183a30ed2 0x3cb41be403d9df6) (w 0x3cac45240d38562 0x1d445378e19074a 0x3d2c524428581a6 0xa9e4128893011e))) (q (q (w 0x79c0f0803d050a 0x416a01ec1ad03d2 0x103412582f9853e 0x87434d83b7007a) (w 0x408443c403d861a 0xc76434881b1082 0x219c45689811319 0x1cc418e8285078a)) (q (w 0x78415380d30eaa 0xb1c0d681e903ce 0xf2199cc97115e 0x87401083330676) (w 0xe341b4830d06da 0xa1201ec037009e 0xcce4c3882d05aa 0x2a1439890250571)))))) (q (q (q (q (q (w 0x2c641d087690ed6 0xccc1428efb0486 0xf9445742439462 0x1afc143428583ce) (w 0x1aec06987550e62 0x90c1db8c97058e 0xc3410e80211462 0xe3401b836d06d2)) (q (w 0x34e027803d050a 0x115c634855120b5 0x92c62c424383d2 0x35ac1534287881a) (w 0x6b40f080d3054f 0x1a6c01e8243050e 0xdb410e83690042 0xf601b804f071a))) (q (q (w 0x1d4c25d827b0ead 0x87401085eb0bba 0x37c3b540d394b6 0x2c6420383b7074a) (w 0x79c15380d3058e 0x8740108287035a 0x31e411986c9061a 0xf435e83690d86)) (q (w 0x13c1c6803706da 0x138c4f1879c81a7 0x78406940df83d2 0x17ec2ee80df050e) (w 0xf435e86c318f2 0xe3401b836d15ee 0x307c5f7403d809e 0x26940a588050ed6)))) (q (q (q (w 0x1b0c4d48b01131e 0x34e43e86bd0d92 0x52c4c786bf1351 0x29bc1d183a9078a) (w 0x268413382b10ea2 0x34e00e887d01a6 0x87414389d103b2 0xdc1b4830d06da)) (q (w 0x268c496804f071a 0x37e010801d007a 0xdc06f81dd19e1 0x115c19d82f881bf) (w 0xe3434d88af081a 0x92c179905a85f3 0x26a418d82a485e7 0xda4186905b07c6))) (q (q (w 0x8ac496889f10fa 0xdb434d82f3080e 0x21640f181ad01be 0xe3401b836905f2) (w 0x8400e803d009e 0x325c16380d285e7 0xbe40f182f30676 0xda4186836d043a)) (q (w 0x24b4027838d006e 0x34e010801d007a 0x23c524831b10b1 0xa1c41889d1035a) (w 0x268c06f889f01a6 0xdc1b6821d007a 0x8400e804f071a 0xf63618e54806f))))) (q (q (q (q (w 0x2a144b982b7043a 0x3ef40df872f04ce 0x21dc44c8d971b1e 0xe340d681e703c2) (w 0x744b68927009e 0x33401080371fd6 0x1acc666840481a7 0x40fc12b8b7906da)) (q (w 0x34c4578c59050e 0x13c0668037071a 0x363c4008fbc81a7 0xedc43b88991b2e) (w 0x101c0d681e703c2 0x37e493838d081a 0xc3406f8c2d01a5 0xdc00e896d009e))) (q (q (w 0x2262069c0cd0042 0x6b406fc1e1090a 0x38c408c821d050e 0xe347f580d306d2) (w 0x7401b896d009e 0x1b9a069c0cd0042 0xa3c61485db089a 0xbe414f8f1d0692)) (q (w 0x22bc206819d08ae 0xdc4b680d303d2 0xe340668021003a 0x7f44574037809e) (w 0x3361c68af70aa2 0x6b44b68feb01bd 0x37e0f0813481a7 0xdb418681190549)))) (q (q (q (w 0x1022143c38d1c62 0x3c92179c38707ce 0x38c41b681030d16 0x40e01b804f071a) (w 0x156a17cc38d2065 0x4d40cf85150846 0x2bdc44780df17fa 0x185447f419f871a)) (q (w 0x3c09880c1096a 0x1a244478c21033e 0x17d4019901f1e4a 0x2bdc17f82f906d2) (w 0xfc464b40c1871a 0x3b72060c38d0182 0xce1b480330ff2 0x325c01987f920b5))) (q (q (w 0xce1c68af70d36 0x2bdc01982f508fd 0x2f7c4574033871a 0xc72019c0330182) (w 0x1d5439880c19f7a 0xcc027419f856e 0x3d2a019c0370206 0x38ba060c1990182)) (q (w 0xbec02783930d86 0x1652019c0370066 0x29f40f685b911f6 0x13a081c4e11976) (w 0xdc01981ed9886 0x7b60f680368067 0x10345ef82f51e39 0xbe61c68a5d115e))))))) (q (q (q (q (q (q (w 0x29bc5848afb12e5 0x365c6c78fbd0e56 0x79c0f088771132 0x13c17c81ad03d2) (w 0x8401b81ed12f6 0x7b6019892712e2 0xcc0f6801d12d9 0xbbc11b40338042)) (q (w 0xce01b804f0066 0xf745f581e30515 0x1b1c55e4037870e 0x7b60198021003a) (w 0x8de76f82ab0b81 0x13c1c68af703da 0x2bdc11b41ed8066 0x8de019804f071a))) (q (q (w 0x2184145c123130d 0xb1c13d87571492 0x3b7425d8cdf093e 0x17ac12882330b6a) (w 0xc8c31a8ccf0a56 0x2bdc010867301fe 0x79c0f481ad071a 0x94610e80cb03c2)) (q (w 0x2f4406990291131 0x30a435985dd0b66 0x842d1821d04a2 0x32c0f081e9071a) (w 0x8dc36586cd0d82 0x34e01981ed009e 0x38c40f6c06106d9 0x13c0698237871a)))) (q (q (q (w 0x34e01986c70066 0x1532128c6c70065 0x407c7928cd901be 0xf3c3658abf107a) (w 0xda412889e91dba 0x8dc56a82ab0452 0xe3457b80cb1886 0xce02780d30066)) (q (w 0x28cc0e88f131685 0x34e0d68009104e 0x6aa06fc1ed06cd 0x180432941ed8176) (w 0x9462ea829c8453 0x1f1a13dc4290fd9 0x310c00d429d82d2 0x9e26d80268557))) (q (q (w 0x3c4a17cc15913ed 0x15ec6ff431b8d4e 0x1e61078078863b 0x18ea0cec0cb0339) (w 0x3d34653420f9976 0xcce06b84728647 0x395a1b2c22d1925 0x75c028438780c6)) (q (w 0xe4e18c844c80a3 0xa42181c9170605 0x173c2884291858e 0x67e518819e872b) (w 0x30221ccc4e30c95 0x3340ce43a19cf6 0xe4e3418392819b 0x65a1e0c5730ac1))))) (q (q (q (q (w 0xf1e04782d113ca 0x2c721e9c5f508cd 0x4ee7068bbb0276 0xb1c1eacaa30041) (w 0xf960f385b687c3 0x6621f8c7d71125 0x2d1c20543f58232 0x2cfc80a440185c2)) (q (w 0x1016027838d0bfa 0x10141b0c361009d 0x102e0498838880f 0x64c0cb86cd193d) (w 0x7a441c8091035a 0x64e0f088a70066 0xe3410a86bb1ca9 0x360210ac04f046e))) (q (q (w 0x128447c8319199a 0xe341b68e310066 0x39bc754441f809e 0x117c44d81a706f2) (w 0x1a6c6b68087013a 0x842ab84590066 0x176c1c9822f18b2 0xd24614828f05e6)) (q (w 0xe34206829f06c2 0x186a211c04f115e 0x25f413e837908f2 0x187c330859b130a) (w 0x21544c68929171a 0x190c03a845f0c3a 0x2b3454e87310fd2 0x1d443aa89f314de)))) (q (q (q (w 0x34a462c8423056e 0x30a401085db0726 0x8bc19d83690232 0x87414785eb0692) (w 0xa7c1b0824f05e6 0xe3420682c7115e 0xe4c52d804f0196 0xd241478c290bb6)) (q (w 0x103414f836105e6 0x1d602788af071a 0x38c4359866d1811 0x1d41258bcb04ae) (w 0x1d6027838d081a 0x2444c3826908bd 0x7840d68033114e 0x226a127c07503ce))) (q (q (w 0x39f2134c1e10526 0x2294377859b0af6 0x22b41e2850304d2 0x784027838d10d2) (w 0x93c264807503ce 0xa1c4c642698066 0xb84650845f1a52 0x8bc2e087951b72)) (q (w 0xe3434d80330942 0x87403e427d809e 0xb54289819f0bd6 0x9a4048827d0042) (w 0x6b4027838d0942 0x1d40f381e903c2 0x1f6019824f0992 0x1b0c3978ee71265)))))) (q (q (q (q (q (w 0x1acc07f86350182 0x6b401085130bd6 0x24ec26481e703d2 0x13c1c6824f0a06) (w 0x1d40f088930122 0x117c49440c18066 0x2e4c6dc82e11942 0x1a6c03e80c10b82)) (q (w 0x34aa03ec04f071a 0x30675b85e90c2e 0x1c2bd8c1f136d 0xdf436486c3105e) (w 0x3ef43d9872f150a 0x8bc0108d8f1fa2 0x3a7c0a08287043a 0x1f440d8825107e))) (q (q (w 0x13c2d180330942 0x79c0f481e1035a 0x93e365807d80ea 0x20dc2c186cd105d) (w 0x363c127883f0066 0x128440d8e9f1042 0x7840d685a30066 0x8bc03a81e703d2)) (q (w 0x13c1c6807d01be 0x3fc3638cce849f 0x37c11786b31c66 0x64a134c04f071a) (w 0x27cc39887e91b22 0x8740f382b70eaa 0x363c13485eb049e 0x1f406f822f0042)))) (q (q (q (w 0x7840f4804f071a 0x1d601984a100ea 0xfbc64b83cf06c1 0xb1c03a4193809e) (w 0x1f406f822b0326 0x1b0403ac04f071a 0x93e35d845e80fb 0xa9c6c7819f0bd9)) (q (w 0x12840d681e103d2 0x1d4163804f050a 0x67e019807d0042 0x8cc0cf80cd18b1) (w 0x1014027838d043a 0xc12066c07500fa 0x33471882150486 0x1014027838d0d36))) (q (q (w 0x107a066c07500fa 0x394411783610d7a 0x1f420280cd033f 0x1f603a804f071a) (w 0x39e470383e3080d 0xe3403a807d192e 0x27446ba4075809e 0xe340cf407d9062)) (q (w 0x2af2066c405009e 0x334010801d0d76 0x672066c6c100ea 0x2684140883103c6) (w 0x21f401b8e550d86 0x46444f809d083a 0xdb46bf830d125a 0xe340198e31046e))))) (q (q (q (q (w 0x744d489a3009e 0xde06680750042 0x8400e831f1579 0xf740fe419f80ea) (w 0x6b40d788af10fa 0x13c1c6869b1ada 0x24b41338d6083d3 0x2af437f82c70326)) (q (w 0x2741e881e91e42 0x4640988859113e 0x8cc467819f06d2 0x268c01b821d0456) (w 0xe340198021003a 0x30201bc075009e 0x8dc6a88e8f006a 0xe3411785c11ab2))) (q (q (w 0x28843c640c1809e 0xde0608036833f 0x263c5fa81551889 0xa9443e40c18942) (w 0xc3408c81e31d3e 0x38c41b6819d020a 0x24b4064804f071a 0x13c11b819d035a)) (q (w 0x30b401e8b3a8193 0xe3401984a1058e 0x3244d1804f046e 0x334010801d1352) (w 0x1b0c81f403d80ea 0xf44e88b3b192e 0x744d189a90192 0xe3401984a10042)))) (q (q (q (w 0x13c11b80cd00ea 0x86c3248134807b 0x32842d88ccd0bd2 0x36e45c982e11b4e) (w 0x1284718836d007a 0xe3434d8d6d0066 0xdc0078009009e 0x3fc4f88cce807b)) (q (w 0x12a43598e330862 0x1d543ab8a5f0bd6 0x3ac459d807d0126 0xe3425089d11062) (w 0x268c019821d009e 0x8bc010801d1352 0x1f603a80cd007a 0x13c1c686c31e11))) (q (q (w 0x3c8444f40c9819a 0x22bc08c81ad03ba 0x1acc06483491026 0x874027838d0066) (w 0xf41178021003a 0x291c7de40c980ea 0x6b40ee889f013a 0xe341c98abc81ff)) (q (w 0xf41178021003a 0xd24614804f00ea 0x176c07f88af14ee 0x24b410e80330192) (w 0x8ac03e8e4f10fa 0x35b401b800f0012 0x74027838d0d36 0x33401e822f0042)))))))) (q (q (q (q (q (q (q (w 0xfa41b440c980ea 0x1cac5378403061a 0x227c0d6809d1f7a 0x3241638291081a) (w 0x24b44d489a30066 0x8ac03e8e4f10fa 0x35b401b800f0012 0x74027838d0d36)) (q (w 0x33401e822f0042 0x197c3af40c980ea 0x2d6436b81450b0e 0x2a745848e191ea2) (w 0x3fe1e28a6f1696 0xae4148809d113d 0x99c07f87510562 0x21f4064874f1342))) (q (q (w 0xd3c496807d1c9e 0x13c1c6869b1ada 0x87401b800f0012 0x26a44d180330456) (w 0xf41178021003a 0x263a03ec0cd00ea 0xcc04e85830d9a 0x268406581ad1352)) (q (w 0x8bc010801d0d96 0x13c01e8075019a 0x24c64a40c980fa 0x1b344188eb117ea) (w 0x268c01984a103ba 0x26844d4874f0196 0x8bc010801d0d96 0x64c1638075019a)))) (q (q (q (w 0x1f4027803d0456 0x1fa47588b5a8197 0xadc43e89f31c9e 0x32c44f809d0192) (w 0x1b2c0c989a1058e 0x744d189a900fa 0x874115822f0042 0xdc004800f007a)) (q (w 0xcc2508075019a 0x13c1c6869b1ada 0xdc6218cd8806f 0x1acc293855b009e) (w 0xdc365901f0bea 0xf4a01ec04f071a 0x310c1c680758ff2 0x1f60278c97006e))) (q (q (w 0x2c04679850112fd 0x263c71c81d910fa 0xcc36186c9134a 0x13c01b8c43035a) (w 0x31c2064c03d125a 0x17d480f8181199a 0xe3401984a106d2 0xbd417d8361009e)) (q (w 0x32481980cb806e 0x1d443aa8acd0e62 0xe344188093056e 0xbfc163821d0066) (w 0xbec1b08bdf115e 0x13c03e803705ea 0xbec650401d803a 0x13c1c6869b05ea))))) (q (q (q (q (w 0xe347188053006e 0xce00e804f006e 0xe3401982731ca9 0x740278037007a) (w 0xdc1778db8803b 0x74010804f071a 0x17d450780ca803b 0x13c1c6869b1ada)) (q (w 0xd848198037003a 0x13c1c682f505f6 0x1d464b401d806e 0xe3401b8c43003a) (w 0x304418401d809e 0xde2a48bd88067 0x1524811857310ad 0x159201ec5ab0b52))) (q (q (w 0x3ea40c3404f911a 0x267461a893a80eb 0x1f64bd88ad1386 0x30642683831271) (w 0x224c4568d011129 0xcc49640c9913a 0xce44f896d1342 0x32e005800f0185)) (q (w 0x25b2066ce451339 0x3fe44f898f0642 0x2072082c3bf0241 0x61e44a88a705be) (w 0x3a2444f40c98192 0x6762b9897a8327 0x78e453809d12e9 0x2b9c43883cb1275)))) (q (q (q (w 0x6760ce896a83d3 0x113a0feced51285 0x33c162421585d6 0x75e0eb87e2819f) (w 0x22f211bc3bf1a15 0x12847488aaf1b1a 0xe646c48f9e8487 0x2ad2134c5a109c6)) (q (w 0x29b42da427d89c2 0x9ec0838d2d004e 0x90a083c5f509c2 0x21cc51981ad01a6) (w 0x34e4a288270396 0x72e29289d91809 0x10e021801d0051 0x24fa121c2d30041))) (q (q (w 0x24d213dc94d098a 0xbac1144285898a 0x344c14686f48453 0xfec1fc823f0db6) (w 0xe742778380850f 0x2bfc60e83f6851b 0xa4640a88110efa 0x2d9a149ca730db5)) (q (w 0x5de2cc8177171e 0xa9e32686e3041d 0x22544348de31765 0x1f2422084a4856f) (w 0x158c0fc853709fa 0x163c44e84651c6a 0x2b1c5348817056e 0x31b440a880b0efa)))))) (q (q (q (q (q (w 0x1ac445683710ce6 0x10f42fd8ad10d72 0x15b432b88a1112e 0x224a15bc01d1e0a) (w 0x119430f8bd70d8e 0x346c44e88ad10d2 0xb8645185890b2a 0x3c141708559056d)) (q (w 0x21a46f1803e856f 0x165468d889d115a 0xadc44c80270b12 0x226c5478aa9003a) (w 0x36c215bc8a71146 0x17d40ff81cb17f6 0x166c45182b70302 0x21c215bca8f1552))) (q (q (w 0x26ca0a1c1431d82 0x50c49542e18d76 0x117c02141439e4e 0xbd6349804285e7) (w 0xbee43b83bd127d 0x28b2182c26712e5 0x39b44114321803a 0xd260de844a8677)) (q (w 0x91a1b0cf1b1221 0xb4c32242478992 0xdf60e2886486f3 0xa24077832b1879) (w 0x5f40bd83f907f6 0x28020bec7270efa 0x1a5c41642898cae 0x2062195c01d1046)))) (q (q (q (w 0x20cc1a7817d038a 0x3994706417d904e 0x40240be882306a2 0x202c40286d90cba) (w 0x29a441c877d0e02 0x385c304861d0f66 0x119418e814b17ae 0xcac41383cb0af6)) (q (w 0x383424a8bba82fb 0x49621481248657 0xd4618f81011531 0x1161de8b370089) (w 0x1842039c48700e5 0x213a1c0c3fd146e 0xe364208859039a 0x2da21c9c1c510f9))) (q (q (w 0x1a344a843cf9a36 0x20e40de88a687a3 0x1aec0fe43d3929a 0x1cf42f441fd8d8a) (w 0x11ea1f1c4390466 0xb425c81910d8a 0x10e41198dc107c6 0xf8e00e88bd1576)) (q (w 0x740d685050a9d 0x100e0aa856887df 0x10164a687a116b5 0x13a2203c13303d9) (w 0x1b1c235441d8346 0x21940dc88aa883f 0x10f628d89828847 0x107c6e38e670019))))) (q (q (q (q (w 0x110605e822d0012 0x2c040f48a830755 0x110412b88f68897 0x110605e822d0586) (w 0x113606e80db0305 0x1134259861911e9 0xb0c471801d0616 0x2fe41f38211017a)) (q (w 0x8b41c48367067a 0x34bc5218c7a889b 0xf9c6e3801d089a 0x5cc1b3833d067e) (w 0x8b46958bf9168a 0x11041c48eab017a 0xcf620f80090016 0x152451082a51085))) (q (q (w 0x112c1d5902314ca 0x10c1f1833d03d2 0x3aac1f782c3058e 0xc341b681190016) (w 0xe245fc8b4506ce 0x8b420f8d2b0882 0x34ac35e80bd0012 0x24116841f017a)) (q (w 0x124c2468bec854b 0x347c14a8ba0867b 0x26b446c8935114e 0x23da14ac86112c2) (w 0xa5614a833f8bea 0x28341fe82cd0592 0x2400583e3002e 0xa94010841f0086)))) (q (q (q (w 0xb2416982948757 0x12ec5834017802e 0x17ac49a8cef052b 0x21c00b88f7067e) (w 0x3d2c449837f0332 0xf8c426892d1442 0x107c02180090016 0x5e1d582a50042)) (q (w 0x107c127c24f0085 0x2bd431380208757 0x6447be8087017a 0x2a220c8c43909aa) (w 0x1ad404383d306e2 0x2dac34084b909c6 0x644217847b00ce 0x265c4de84390012))) (q (q (w 0x3cfa0c8c3bf031e 0x27240c889a30a9e 0x740c783db0756 0x17ec004800b07c6) (w 0x117c11984391b82 0x24d447b85d30086 0x64619f8997083e 0x64445380bb1621)) (q (w 0x10e46e0833f0012 0x107c021845f0466 0x268c65288608177 0x1b341794191914e) (w 0x2ac25c42f38d8a 0x10a423d806709f2 0x17ec21c80090ab6 0xeae19f82f311ee))))))) (q (q (q (q (q (q (w 0x277440b8bb91f95 0x2cac05d87731fb2 0x1aec0c583b707f6 0x8418c811715ea) (w 0x23d42df8d5906d6 0xbcc20f817307c6 0x7ac0d6833d0aae 0x387c422801d0ffa)) (q (w 0x3df40058009067e 0x12442308b07010e 0xeac5b58c8f17da 0x174c21c82331b82) (w 0x323c583802d11ee 0x370447b85d30756 0x26a20b9c4390466 0x295400b8cb3007a))) (q (q (w 0x1fcc3f8877d0e66 0x23dc2f582d30c8e 0x10c004800b07c6 0x153c1528021083e) (w 0x64200bc2f3003a 0x5c453850f07b6 0x24422873f0a9e 0x107c021801d0016)) (q (w 0x5e19f82f302e6 0x17ac00b837118c1 0xf8c16983ef11ee 0xa9401080090016) (w 0x8cc1a38366802f 0x5a0c8c17311ea 0x99c7a54295852a 0xad42e481991f96)))) (q (q (q (w 0x27cc14a80870156 0xdc4506877313ba 0x5c25d8d870322 0x2c1f1841f05a6) (w 0x10e41198dc10012 0xbcc1f782a50042 0x19a00bc2f30176 0x2ea033c5b5067a)) (q (w 0x164c2db81ad18c2 0xa0c1838af50106 0x1ad425c8371017a 0x135434086bb08f6) (w 0x19c25d84e3150e 0x5cc00b8cc1001a 0x10e4119801d1b82 0x23dc2e985eb0bfa))) (q (q (w 0x107c004800b07c6 0x10c22f833f05e6 0x277c4f34017883e 0x2c71d40679962) (w 0x2ae1f888a48107 0x33ba05dc0091959 0x2ad4037417385a6 0x2945e9847100f6)) (q (w 0x296349887880f7 0x2d920c8c1d30635 0x295c73942118422 0x47c1c24283941a) (w 0x1d6437b87630d1a 0x3cc19382070e6a 0x247c15786d6823f 0x1bb437a80250662))))) (q (q (q (q (w 0x242c4598915077e 0x9616b82db058e 0x202c01281290085 0xe9404587650ee6) (w 0xe6c135811f1752 0x242c4598915077e 0x212a094c2d705b6 0x22404580250236)) (q (w 0x1cc43b9880b032e 0x4a41d3876b0eca 0x1a4c0974025877e 0xdfc3ae87150626) (w 0xc9c08f86f70de2 0x65c1d2808b01e6 0x9ac13189dd0eca 0x941fd8d170ee6))) (q (q (w 0x242c4598915077e 0xb9417588b4804b 0xcb436b861d0c9e 0x28ac18985f5064a) (w 0x1d7a08fc0430d26 0x146416f86430d3a 0x187c5ac86d70cba 0x1bdc3ae811f1236)) (q (w 0xe94044808b01e6 0x1d9454e8aff032e 0x1dcc3ba877913ba 0xefc1e380210736) (w 0x246a044c90b1166 0x32cc1fc82df004a 0x14a012c3bf0112 0xb7c48d8a2d06e2)))) (q (q (q (w 0x1dcc65983f9058e 0xefc012819513ba 0x3d9458f8194804b 0xe2a012c3bf004a) (w 0x2cf449c4053869e 0x11fc76b84dc8113 0x3ce1df8f648117 0x279c1ac8355147d)) (q (w 0x1ae208fc3bf01e6 0x20fa094c6011206 0x32c41fe89c905be 0xa561df83c0825f) (w 0x1dc43f78b351179 0xa9653a87c50f6a 0x5f6417817d1035 0x1e605081dd00f1))) (q (q (w 0xc401a80f51935 0xd611780f11b7e 0x3d610080b91a55 0x3e0a0eec1db1d21) (w 0x7409b42af83be 0x219209bcb4d1482 0x108c4a842b5839e 0x1ffc03f859085af)) (q (w 0x16e461b8df902ee 0x2eac5b5407f8b32 0x1942dc41778b6e 0xb0c6978d5280cb) (w 0x90612085ba85b7 0xc1e02085f50475 0x3e5a189c3391531 0x8bc65f431b8bea)))))) (q (q (q (q (q (w 0x17d425785e0864b 0x1d3411d432d9776 0x10ea19cc5f51776 0x8c456e822f1a76) (w 0x743618aba867b 0xd1e00e8aba867f 0x254a1acc01d16dd 0x1b144a143858d76)) (q (w 0x1aec4a980130717 0xd1c42781b71282 0x7447680bf112a 0xb41f480c28027) (w 0xeae00e8db48187 0x8521e9c01d2021 0x8562e08db90632 0xb940ff8bad1819))) (q (q (w 0x6041c7808b0082 0x8bc4a4821507a6 0x209c009834711da 0x2c4c62d43d3803a) (w 0x2b742f583851d2e 0x22f467a80310b7e 0x8bc15f8e5304be 0xd1c19f894b11da)) (q (w 0xe2a018c01d129a 0x36443f48ac71baa 0x209c4a684c90bd6 0x1fa45ad83848717) (w 0x2b742188249158e 0xcfc4a582c70716 0x253426488ed068e 0x209c009893f07a6)))) (q (q (q (w 0xeac0658031003a 0x1324476822f068e 0x4c49f83d3129a 0x2f8a009c01d104e) (w 0xc2c018c03904a6 0xb0c5718297068e 0x74476822f0026 0xe1600e90428197)) (q (w 0xbac6d981812021 0xb0c57182970196 0x23b41a3822f0026 0x6041854013803a) (w 0x2544018801d1b66 0x2b8c14b8347070a 0x8bc00980870586 0x4042009c01d11da))) (q (q (w 0x36cc18c85c10712 0x7447682e305d2 0xd62018c013068e 0x60c6f140cb8d8e) (w 0x1f7c3998199035a 0x25344a9861f0c16 0xa6414d8e0d0d76 0x32c1c48f1104a2)) (q (w 0x21c12f8db91296 0xcfc1a883ab112a 0x16fc54c80fb0232 0xd1c45e831f1b7e) (w 0xb0c05882bf1ca6 0x4c0188231045e 0x2504809801d11da 0x7447680311b72))))) (q (q (q (q (w 0xca416780028027 0x2a141d48a2f0572 0x3f04395872f14de 0x1bc2018c2670336) (w 0xc43a18151029a 0x1bfc16782cb0446 0xfaa018c2670152 0x52c43940cb8ff2)) (q (w 0x5363d08a2e81f7 0x1ecc328877d1875 0x2f5c0a585670c3a 0x38720a8c3bf0af6) (w 0x60e36b87790d3a 0x4720cdcd2b0041 0xc342e0411d85de 0xfec14881828463))) (q (q (w 0x94617883fe8307 0x211a148ca3d10a9 0x6b414887e31d22 0x21641f9838d1c1e) (w 0x1b246c0429193c2 0x208c048890c852f 0x350c01680c48533 0xa6e00e8b4f1ec2)) (q (w 0x116a165c6c7000d 0xc2410d42cf9bf2 0xb8e00e85f51ab6 0x1a174c4e10969) (w 0x1b1400343298d76 0x2d340b88f60867f 0xd463618006868f 0xd6600e851b0051)))) (q (q (q (w 0xe1602086790115 0x248a1c5c291109d 0x741bb438d9b32 0xa8414f8c668757) (w 0xf8e705881c87a7 0xf8c0e781bd1085 0xfbe68689c087c7 0xfc60aa83bf0749)) (q (w 0x230a1f9c3bf074d 0x102c4ba44239c36 0x1106029891a8817 0x1a225c3911bd5) (w 0x1a0c00343198632 0x113e3388006889b 0x86a22bc5c3000d 0x19b4003421b8cae))) (q (q (w 0x116e337800688b3 0x1a22fc669000d 0x141c00344678cfe 0x11be32b86ce88d7) (w 0x1a238c681000d 0x195c5c0431f863e 0x11e6615800688e7 0x1a23dc703000d)) (q (w 0x195c4f5447d989a 0x117622e8006890b 0xc8a243c6571931 0x44400343238cae) (w 0x122632b865a8223 0x1a245c6571ead 0x195c07e446388c6 0x96632b825881fb))))))))) (q (q (q (q (q (q (q (q (w 0x1a246c6571e81 0x195c05143a18742 0x124656880068147 0x1a184c309000d) (w 0x4ec00341818302 0x124e32b8f088277 0x1a0ffc1ff000d 0x7f400340eb81d6)) (q (w 0x20e32b808283fb 0x1a01ac6570069 0x85400344959d2a 0x127e7088006842b) (w 0x1a14bc657052d 0x27540874007870a 0xe165098934821f 0x265c4ca826707bd))) (q (q (w 0x56410f44a59256 0x6b40d481a5015e 0x12a629f86b6843f 0x52c2bd83c51e1d) (w 0x12c640586d6895b 0x21ca08ac1150315 0x12ce4a5893f063a 0x135608c8a991bb1)) (q (w 0x8bc4a184a50041 0x1912252c21d003a 0x1b0417a4335866a 0x74c14844e98652) (w 0x13b66d98f3b0523 0x242227ccde91095 0x125c61945019a0a 0x34f453f4503885e)))) (q (q (q (w 0x74c44889092056 0x3e1c51645078376 0x14461bb83288a1b 0x6be44881af1095) (w 0x28b2289cd031225 0x212c0e3891302ee 0x13e443781ad122e 0x144c437417790de)) (q (w 0x52c1a88b40838f 0xbb41ac88e9120e 0xddc488856d05fe 0x71c28881770b16) (w 0x37c416742ff90de 0x10a424d8b8705fe 0x71c0bb81ad122e 0xa4349849e859f))) (q (q (w 0x2b405382351232 0x24440a583470c12 0x243448d890700f2 0x13cc6a088b50b12) (w 0xc446f884ef09c6 0x15b42888921122e 0x2a3416781c702ee 0x21bc53f83b7035a)) (q (w 0x241a34079945a 0x13bc06c8d710b12 0x39b419083110896 0x6b448b82cf00f2) (w 0x21bc27c81c702ee 0x21bc280886f035e 0x36614f83ea80f3 0x245c0bbc28d1459))))) (q (q (q (q (w 0x34f20d7c079035a 0x242403c8af31f46 0x6dc44881ad039e 0x3d4a0e3c84b1046) (w 0xb9c48388e90502 0x140c18188b502ba 0xe742ab8d1b07a6 0x39a448d8a2d0ab2)) (q (w 0x73c4488909038e 0xddc0d78823036e 0x144449081ad122e 0x35a20d7c84b00f2) (w 0x17ec19141c7890a 0xd440e385bd1a36 0x144403c81af122e 0x11545ba41c7835a))) (q (q (w 0x15b468d8a9d18da 0x12ec5ad85b70fd6 0x6dc19d8908846b 0x246214fc84b0372) (w 0xb1c49081c7046a 0x1e40d685110b76 0x246a0e3c1af122e 0x245c2db81c70cca)) (q (w 0x71e0d78079035a 0x34f40bf82e70535 0x73c26d8909072e 0x16dc2dd88231a36) (w 0xa7c44881c700a2 0x212c03c81ad122e 0x37c469e417f835e 0x208c0e7890915e6)))) (q (q (q (w 0x1e40d6891700a2 0x2de445a40519096 0x6dc48488231862 0x28b402888910372) (w 0x1e40d681af02fe 0x141c51640519096 0x24240e888231cda 0x212c028891303a6)) (q (w 0x1434448405180f2 0x244c0e981bb1212 0x5fe028884b00f2 0x6be03c850d00a1) (w 0x24240e781771045 0x1e40d68917035e 0xa8a0bfc17f1096 0x6e448483dd035a))) (q (q (w 0x144425817f1122 0x7940bb405180f2 0x376c2064079922e 0x23a47c38a951b4a) (w 0x246468682811212 0x33dc0ae890706a2 0x24846198051122e 0x125c181891b0652)) (q (w 0x2dac2ab89d909ce 0xe7425d80791046 0x5de48b81db145a 0x246463688df1015) (w 0x24842b684bb06a2 0xc0c19f89110312 0x19cc332891b0b26 0x16dc68d84550d62)))))) (q (q (q (q (q (w 0x5dc48b81db073a 0x16da0bbc377145a 0xcfc488417f9b0a 0x24820d7c1550313) (w 0x6bc01281bb8652 0x245c6478df31212 0xddc0bb889100a2 0xeca0e3c0791046)) (q (w 0x34741f289210976 0xd4448c81c70652 0x14448b80271a36 0x1e44118377120e) (w 0x323c0bf41c79236 0x3d4a0bfc1e71be6 0x13241bb80511a1a 0x1e441183770376))) (q (q (w 0x23a4018891883a3 0x24542fe8a110222 0xc6028890b1166 0xe4445a808118cd) (w 0x10cc0188d3d0812 0x1cbc3cd82490862 0x155c01481271d86 0x245c2db855916d6)) (q (w 0x79c411837700a2 0x1e414c81d11212 0xc648681771122 0xa4027853715ad) (w 0x15b42c7891102aa 0x243414c84c90062 0x2244028891b038e 0x1e4411890702ee)))) (q (q (q (w 0xcac3b98c3a8063 0x3b0c49089dd077e 0x245c5b581270652 0x224403c882300a2) (w 0x13e0bb8377121a 0x374c6e68253062d 0x2424027847b0bea 0xc41bb8907122e)) (q (w 0x37341848e68809f 0x245c027847b0bea 0xc5a027c03106ee 0x20668e81290bfe) (w 0x248401281251231 0x2045b58329035e 0x13c0bf84e11212 0x245c03c88230062))) (q (q (w 0xddc0bb889100a2 0xb2c0148a2b120e 0xdc4585403186ee 0x25441be8886809f) (w 0x2061388f8880f3 0x266a07dc0fb1285 0x162088c8870296 0x74c1c941778d26)) (q (w 0x6bc74c8944835f 0xb4c5cf41af8716 0x398408941c7976e 0x74625d803c8227) (w 0x22f211ac2790435 0x92600a88cf03aa 0x374c60a83450115 0x155214dc2eb05ca))))) (q (q (q (q (w 0x37bc1c783891e22 0x2e241928276853f 0x8bc20f8ae309fe 0x86a13bc377017e) (w 0x2e413b8dbf0d96 0xa8c11783768547 0x317465a82888547 0x8bc11a80348513)) (q (w 0x8413b82a306ee 0x7a45af8952806b 0x9de3f388d4846b 0x84c10c821714c5) (w 0x29a454e84ac8547 0x19542798eba859f 0x84c10c82c705a2 0x26bc2ea85d3042e))) (q (q (w 0x38844d542e585a6 0x239c1a88931077e 0x231c34982e10596 0xb945698af706e2) (w 0x174c2e88a4b0042 0xd3c6d9895d11a2 0xb8610c82170426 0xb9648b8d110d21)) (q (w 0x1a5c46342e185c2 0xb9e1098219042e 0x2dea17fca4b0041 0xc0e16582e11cce) (w 0x16ac29f8f4d1661 0x754659877b14aa 0x12ec16382f1106a 0x17542e9864d1d16)))) (q (q (q (w 0x239c170899f1b66 0x24c410c82170426 0x334c42e43098606 0xdc41fb877b14aa) (w 0x2dec2398af70a7e 0xb844cf85d3085a 0x84c4738db3077e 0x21fa18bc219042e)) (q (w 0x11941338a291872 0x167c4d5857308a2 0xc5c19f83511326 0x36cc1df82e1133e) (w 0x86410b821311ce 0x139406e80db12e2 0x3a2c25d82c70602 0xfac2ea85d30c9a))) (q (q (w 0x85c10983031262 0x36e18480210432 0x36c181c2a30651 0xa8e151835081b7) (w 0x174c2e88a4b05c9 0x3a443f1827685cb 0x97448b887f1d76 0xd4c0d681cd03aa)) (q (w 0xb9401082d3166a 0xc0c47382a31356 0x10b421584271262 0x84c6d9895d0b8e) (w 0xb844cf82170432 0x36e21e80db135e 0x36c00e82e7122d 0x8d40f4892281b7))))))) (q (q (q (q (q (q (w 0x16ac54d853c839b 0x1ef478641d58862 0x24820f4c4d316b6 0x244c48889070096) (w 0x10ba109c89100a2 0x36c2ca421781b6 0x8d606d879c8433 0x2c8a12ec0db150d)) (q (w 0x36c5b5427781b6 0xb8606d8c4e8547 0x32008c0db0021 0x36c475400d81b6) (w 0xb9e06d8c8885cb 0x34b2181c0db1779 0x36c68e430981b6 0xc8e06d8c8e862f))) (q (q (w 0x29ea19dc0db1bf1 0x36c447434581b6 0xd4e06d8dcc868f 0xd6a1acc0db1b5d) (w 0x36c1ce435b81b6 0xe4e06d8b9c86fb 0x2a4a1cbc0db08d9 0x36c731439d81b6)) (q (w 0xf4e06d85888767 0x13aa1eec0db1a35 0x36c0c243e581b6 0x51e06d8146830b) (w 0x3ee21a5c0db0695 0x36c26f43f781b6 0x109e06d870a881b 0x11fa130c0db04c1)))) (q (q (q (w 0x36c0e5442b81b6 0x9a606d82688397 0xa32083c0db020d 0x36c092428d81b6) (w 0x90606d8240824b 0xf3a045c0db0115 0x36c03f43cf81b6 0x10b606d8fb480ff)) (q (w 0x852188c0db0621 0x36c003421581b6 0x10be06d8664800f 0x5fa218c0db0a05) (w 0x36c089417f81b6 0x36e06d829a8227 0xa6e44a818707f5 0x100a219c69712ad))) (q (q (w 0x27a201c4130822 0x256a04fc4130822 0x6f40e08829051a 0x6b449e88971bc6) (w 0x112e1948966887b 0x4fc0a58d3110e9 0x1156347895688a3 0x17dc04f857317fd)) (q (w 0x7fc1ab84bb12b6 0x38244b3808b000e 0x17d40c084790922 0x2564219890b003a) (w 0x11544b24357867e 0xb0a1abc35708db 0x15cc34f42eb85d6 0x19cc40b84b088e7))))) (q (q (q (q (w 0x3c9447783bf1c4a 0xe841c78229124a 0x3084020861d0116 0x7449e84150302) (w 0x257c4b384331216 0x16921d0c46d06a2 0x9da236c09f0ae6 0x11b44ad847f88f6)) (q (w 0xe8425d845512ca 0x14fc19f895912ce 0xda1abc32906ae 0x103c4ad84c50522) (w 0x242c00e893d0822 0x21441ab89610866 0x225c21e8244806f 0x1dc46958495010e))) (q (q (w 0x256400e84130822 0x5c1658925067e 0x42148c4331216 0xa4405b8ae304e2) (w 0x8bc19f8c0901d6 0x12a2075c4331216 0xc6422c853d0226 0x35642e087a50232)) (q (w 0x9c43078f110fb2 0x103c05b8ae304be 0x242c20984150822 0x6f441441138866) (w 0x21c0588897048a 0x44c3b88d2b092a 0x8bc1a8895f01d6 0x7449e84130822)))) (q (q (q (w 0xb2c492833f12b2 0x255c219890b002e 0x190c30f844a81d7 0x2a443f482b1000a) (w 0x99c30787df102e 0x105c20c84150822 0xb4c16589250836 0x10cc485801d127a)) (q (w 0x257a089c35712c2 0x3ac477811306a2 0x25544ab868f12ca 0x257c5dc844a81d7) (w 0xd5c4b084150822 0x259c12f83f28227 0x7449e832915c6 0x23bc3d9870102aa))) (q (q (w 0x100c3d7879b134e 0xb2c492833f12b2 0x242c208840f01d6 0xdc4ab41bd8866) (w 0x11444ac403781d6 0x225c1658925067e 0x44a01bc037037a 0x15a43d787db06a2)) (q (w 0x25642098411006e 0x146c84037867e 0x1a3c087882915ea 0x1dc44ab8ea3172a) (w 0x76c0d28e910266 0x24f420d84170832 0x1fa43cf8a91003a 0x52c43a813f158e)))))) (q (q (q (q (q (w 0x100c44b84130ad2 0x21c2558799159a 0xd5c4b080eb006e 0xcfc4ac8411081e) (w 0x10cc48582cb124a 0x256c04f844a821f 0x12ac3cc8acd021e 0x25640758037010e)) (q (w 0xde208840f067e 0xde01b869312ad 0x65a04fc3bd06b9 0xbaa04bc09702a6) (w 0x1f9c45e40eb844e 0x10a087c2f903ae 0x54e4a881138d1e 0x12cc0dec32912a5))) (q (q (w 0x89e250860504ce 0x6aa0cbc9ed032d 0x2ebc07c4245814e 0x65207cc39b184a) (w 0x6dc44a4291975e 0x6de1f1884f104e 0x322158c4710ab5 0x55414840c993fe)) (q (w 0x2c17c8ddc85d7 0x2e0988159001e 0x272218cc1c5103d 0x205c76943578652) (w 0xe6e3cf8cf886bb 0x821d0cf1f1edd 0x1a5c4c343f39532 0x103e00e84408807)))) (q (q (q (w 0x33a2208c24d067d 0x1c041fd83f9047e 0x714430423f8efa 0x37544de44139106) (w 0x8bc24a441592ea 0x15cc52c8cb0882f 0x268c2878cca8833 0xbe40ed81ad15ea)) (q (w 0x253420889971d22 0x12b44de441b803a 0x1ec43b28a9d06a2 0xc6450187730eea) (w 0x106c441814b038a 0x105c4e48371077e 0x2534349832908fa 0x10444cb8861003a))) (q (q (w 0x7164c38a1d130e 0x7144c381311439 0xc667ee8be6838b 0x261c0e2851b1269) (w 0x16e41918a18838b 0xe0c0918c508837 0x27244e38987077e 0x6e420d859906b6)) (q (w 0xf6c49a801d129a 0x229c201891b0596 0x9720dcc411038a 0x9762dd85b70b26) (w 0xa3450c41b98372 0xd4425d84148707 0x1e6c4cb8a1906fa 0x20e40488e810e5e))))) (q (q (q (q (w 0x25d416583db0706 0x71445384110372 0x100c48d801d129a 0xa2c628409190c2) (w 0xd5c0e288a7077e 0x1044165893507b6 0x21840d681c5114e 0xdc404881e7129a)) (q (w 0x24d41ed81048373 0x246c19489c90596 0xa2e1df8356820b 0xf1c1c1c5c10041) (w 0x104449a83db0516 0x25340d681c5114e 0x2440f2883903ce 0x414165831f0372))) (q (q (w 0x2440f38861129a 0x2460e288a70822 0x242082c3710705 0xca46484091849a) (w 0x253464f891b0242 0xdec3ac809e8243 0x31441318a6f06fe 0xccc09185c50e56)) (q (w 0xb2c49a8385130e 0xd444de8121069e 0x218406b840f129a 0x327c44189ad01d2) (w 0x10440e288a70122 0x70479f4091849a 0x35e01b86f6813f 0x2a92090c0370df1)))) (q (q (q (w 0xdc3c441b9806e 0x79e01b84208383 0x1fda145c0370dd9 0xdc68c4333806e) (w 0x103e01b8e208807 0xaea208c0371669 0xdc6e542bb806e 0x8e01b8022882b)) (q (w 0x1f1201bc037073d 0x214021439f816e 0x50e0c78142810b 0xb8a087c01d021d) (w 0x10bc21642e39886 0x83600e820c8837 0x24d449d8df51265 0xf1c44f44219246))) (q (q (w 0xc2a1e3c9451062 0x1882051c01d0146 0x8bc139442f85a2 0x16dc1a285ba84e7) (w 0x5a40ad81cc868b 0x1a40598ae28867 0x55c426443d952e 0x2aa220c9271126)) (q (w 0x20a055ce15197a 0xb61a8802d0d96 0x8b4016827905e9 0x2dc44a5402d86a2) (w 0x8b654683588107 0x32ba13cc28b0de9 0x112406843599cea 0xfec1fe8e73065e)))))))) (q (q (q (q (q (q (w 0x3562068c7730f6e 0xbf40b043138626 0x112e409849282c3 0x21ca00cc0190041) (w 0x70e0e488270386 0xb0c162825307ed 0xb0e113894a84a7 0x3840728255008d)) (q (w 0x20940e7892281cb 0xb16058802084ab 0x3fa228c2f10041 0x10e426c40ff8326) (w 0x6c2004c0091efa 0x95c2f34193803a 0x9bc01041b18496 0x9be1dd83fa84af))) (q (q (w 0x221cc9d31801 0x374a22ac18f1e7e 0x103a236cf2520ae 0x8a4010448586e2) (w 0x35e06b87448923 0xaca24dc9ef131d 0x345c4d4425984b2 0x17d412842b38936)) (q (w 0x26547d38ce484a3 0x7d40f982b88953 0x360068dbe8573 0x244c4838f3910dd) (w 0x12ae02186971b3a 0x2b2a258c2531ab1 0x8fa259c5350a76 0xc4c25844d98592)))) (q (q (q (w 0x11cc55c4313845e 0x2adc48f8fe3077e 0x12c608c8eb288e7 0x19c1f883710461) (w 0x12c44f3872b14de 0x10a033c155077e 0x19c010412d825a 0xbae7fe82ea8463)) (q (w 0x6764bd819d0d3d 0xab400980671515 0x2a2c1df82ea87e3 0x845048a1f04ce) (w 0xd44553804307e2 0x402c51684891672 0x86c30c8ae285d7 0xfc671682590162))) (q (q (w 0x21c4ee8b290625 0x5541fe81970ee6 0x136e2a380428963 0x34626280d10c8d) (w 0x34467380370d31 0x1dcc5ae83bb0772 0x1cbc4ee857115fe 0xd3c4f38c8517b6)) (q (w 0x8226fc4c502aa 0x46418944e78626 0xca44bd44eb810e 0x13e6244835089df) (w 0xc4e18983e91a55 0x5ca27fc0571419 0x190a280c4cf0bde 0xe7a281c5cb0b9a))))) (q (q (q (q (w 0x1a3c16b40bd817a 0xc4a16bc18f00b2 0xb5c1754313845e 0xbae058831285af) (w 0xc4e25e85810b51 0x82068c7e901a1 0x9bc068439f84b2 0xe1c10040d18ee6)) (q (w 0x82016c259005a 0x1b469540f181e2 0x35c111406d95c6 0x8bc1d08bfc81af) (w 0x9be82682d684b3 0x2362095c12b0331 0x1620f9c1f307be 0x34dc0db42d78d1e))) (q (q (w 0x15d472c4387835a 0x1fe0f2807e8743 0x1b5a05dc0bb0041 0x1fea25ec5cf0b9a) (w 0x26a44bd883f1b06 0x374c06d8b148a0f 0x8ec1838cb51776 0x2a0c22140db8bea)) (q (w 0x1a183cb01039a 0x73440640078252 0xe040c687751602 0xa3c35983710686) (w 0xc1c0104129889a 0x32c0458c670452 0xb8402081ef0252 0x18745dd82c7093a)))) (q (q (q (w 0xd4457084291842 0x1c29f85f50652 0x63c003853f0a0e 0x8ea094c26f0652) (w 0x4a42fa8c1508be 0x24ca0c6c26f05ea 0x2094495892700b6 0xcac3be82c71966)) (q (w 0x141c4fa82170f82 0xcc0c6853f19b2 0xca409484bb084a 0x9bc17a8351031e) (w 0x65c0298ade8067 0x1274183818b027e 0xca41b88343054e 0x604226828f0d66))) (q (q (w 0xbc4045853f0042 0x2eec0b08007058e 0xd442fa818f0082 0x16e019826f05ea) (w 0x22c255828f0075 0x17d417b82fd053e 0x7342ec84428077 0x115450a41299602)) (q (w 0x62c09f80ff17b6 0xaa4010807d0252 0x36dc7ce834f067a 0xca401d813b1c1a) (w 0x14a4359853f0086 0x13c423884790a4a 0xcc02d84bb07ca 0x63c2fa82f506a2)))))) (q (q (q (q (w 0xae4011403384de 0x35945ae40239522 0x26a44d183bf00ce 0xee496896d131e) (w 0x2f1202dc2dd07f9 0x10a07fcbdb09d6 0xa14493413b9e7e 0x63634b804282c3)) (q (w 0x8461a83511379 0xd3c4ba89c900ce 0x10441a889728453 0x25bc4bd80670042) (w 0x38a40b08229098a 0x306c54080208477 0x24cc6738e8d08ae 0x38d468983c904da))) (q (q (w 0x205c54e8b5d012e 0x7e43be8a910e66 0x1d243e087b70f72 0x1cec34c85a90efe) (w 0x249c49a85730002 0x63c49788b71276 0x7e61a7826f0d36 0x19e03382431a01)) (q (w 0x14d425980ff198d 0x26e447284df0086 0x8a40aa806712f6 0x19e137869b03f2) (w 0x10fc2248c5b00a9 0x65202ac78303ce 0x14d404d81b9082a 0x15439d839b0a8a)))) (q (q (q (w 0x27d42d483130afa 0x27745638aff14aa 0x1dcc3bc877b0efa 0x26744cb83bf16ba) (w 0x24ac464899112d6 0xd3c01d823b00ce 0xcc17a83290d36 0x1eac5e7403b84de)) (q (w 0x28944f384a306aa 0x55426289c901e6 0x3cc09689e680ab 0x58402a897b02aa) (w 0x16a02ace6b1c52 0x80c143405b86e6 0x100c14587d1040e 0x4aa033c14f1a26))) (q (w 0x4b4642409b8136 0x25c02d809b00ce 0x1df43998aff153a 0x16a43e087bb0f72) (w 0x249c49a89070ae6 0x16e49788b71276 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,1121528812863619186),(4,8634058125024022347911),(5,7600882812768327278739),(6,8338856161807546253478),(8,98967590600843),(9,12281446446),(10,657604719695413264),(11,136903090692231),(12,869295893890867246),(13,9335174030109896605774),(14,1581239),(16,1425454),(17,1072086299564922611997035716622),(18,3691708065215589379378009461702673),(19,136904298848457),(20,1491030),(21,13423141001),(22,5030631863955726163080703345049715),(23,1072111387911702669827462397966),(24,123707273224246),(25,4888615377511710514883488123191327),(26,102815008448558),(27,15052993577442018517068),(28,124257096310953),(29,4543799555341866698411887638609951),(30,106394770266938567907999776),(31,58034269075629479643316253),(32,136905372598445),(33,1523798),(34,19647221536763092773609498),(37,309514329630138465305336471574),(38,96768768565387),(39,11806749408842458857489),(40,12214255649),(41,55),(42,343044507118254899761284111413575325843487),(43,50180385222982426264936842372453842978),(44,704545),(45,23021327157809123221935996383181167225146538459167),(48,1121499123834839191),(50,1085491219214500000),(53,8043694749126906568850),(54,70729650663319880548532366),(56,96718677764131256539545629),(57,9887873682463994781706),(58,5111711971772808855189187672096916),(60,1116998271174115361),(61,936862535705043083),(62,343043510197258061073494111458073199894560),(63,76473413581746696365514897),(64,932341891634405515),(65,8633941019883402027051),(66,103915124400214),(68,41210814413745933865844880046157168666),(69,1121528810447405224),(70,932341340871843987),(72,131956496031856),(79,37782510941182860571664415),(81,594267440659900176538755268723),(82,10469924892),(84,14508844018487257410486286),(85,326709956585003488761982289980815722135566),(93,8634008573885799260206),(94,8855369496720516964464),(96,1116994966531817529),(97,927828394791534735),(99,842273747645841542),(100,41875550185329618828039415127968317470),(101,76171514199743421360849076),(102,9298212975317508284491),(103,7637758287067730985106),(104,68457675951879373899496864219983527968),(105,67707483715257492971192353),(107,16321974479982468995825670),(108,9298023808194401697969),(109,9187564040476192931984),(111,1121499123901980838),(113,93469629595694),(114,62871522038245865408266374),(115,896306371543924372040243961903),(117,132502896582798),(118,6899906537418346700947),(120,124258102992942),(122,579424551788798115483334361226),(123,1121528813467590829),(124,4421956529798799172582221770121238),(125,8043645193032022056987),(126,6863017558368448749683),(129,1139543211977072800),(130,100617259786286),(131,1121528814138826959),(133,6936818045461833425043),(134,8670902060383414247575),(135,824246153520488512),(136,9150566931048664883227),(137,1523833),(138,66498779238556251163148428),(142,4888575760105759737261836163317904),(143,309512515282083773737479692314),(144,1841990940500246534),(146,1121528814138679501),(147,12215107607),(148,188591534561771718236160821019022611237883465508970528),(151,792357796324364807038459904032),(155,1013416029701914758),(157,56219662734997879605428255),(158,136352328237113),(161,981886983817388059),(163,1013430876665798801),(166,747788326361744865268194467854),(168,4888575735318684794046332956573725),(169,136352328269888),(171,86441406191734919298015257),(181,9187302806955639324810),(185,279805884528870633537433624608),(187,942113),(190,539789010548616072404778049552),(191,1121520016166494365),(192,1121528810648805490),(193,309521583996838996413585424416),(194,1139534415279677585),(195,8855301933380122583070),(196,100063209275446),(198,1523767),(200,453134114898949621847144275996),(201,15705055338),(203,19647110820264355939172366),(205,8633913987295756763182),(206,5111707024241493631745852722085920),(207,460547850753499176510836441105),(208,85222285762590),(209,1053939631262097546),(215,123158188490785),(216,13289005225),(217,1017914132845117575),(218,14508844018487257410486289),(219,105563720646689),(221,100063880560694),(222,105561438699584),(223,14508844018487257410519054),(224,1837523629186318408),(225,864776900026048537),(226,131952066846832),(227,34156139369243294849949728),(228,85771571175457),(229,1085495068377948360),(230,1135012671697158205),(232,106394770267000141230301216),(234,492729455333725819393146093590),(235,824246153520488583),(238,1013410532143898771),(241,8855364983772758269967),(244,309519165923789312967666040849),(246,932332544376094855),(249,11142914320168420458531),(251,2312459641489936854962547059843086),(253,91819019944070),(254,864753807128240192),(255,1121528813467312242),(256,124804368777350),(258,9335174032310597722319),(259,14905419600110310195234),(260,9150666048725119484038),(261,95117554827398),(262,1116993322700849286),(263,9298244509318241820880),(264,1080969475833340048),(265,5111721883151140974732571075592214),(266,1085468677548400754),(267,14228750536),(268,139103322218696),(269,15705333875),(271,67707483715244299234992161),(272,1135039612953567401),(273,1324087979945549830),(275,3894608915651711632163347192307759),(278,7121235942205115662496),(280,453123836667912325604386799647),(282,68009899709672679297040544),(283,37782916774043986778521632),(287,71946777714161043026866710741162213408),(288,8302030243050049241230),(290,716157013214765191),(291,13577312604387052888081),(292,67706930105748257946779681),(294,16107069552),(295,2072762),(296,1121528812259369105),(297,833264898855452814),(298,7084387473003888517145),(299,102815948431406),(300,56221839838154330077184115),(301,15637487750),(302,1013428677307007133),(304,70729023460508926341406892),(306,1080987069696835665),(308,623989789920897730672067838097),(311,136352328269855),(313,1121528810648805551),(315,132506252378321),(316,247603725516224686323537100806),(317,8855365002463449587776),(318,1085491219147350155),(319,9187491977384999256209),(320,37783101309046414865981457),(321,279803768576604373966018437152),(324,9298280541963148705907),(326,1121520013012082833),(327,136904768463029),(328,18136064199188913963876374),(329,37782916774041237999403034),(330,309519165923789312969746686011),(331,120409812156531),(332,7600878292668978028559),(333,792354167776081625900378226718),(334,842260551895662620),(335,1121509569329553580),(337,136904298930380),(338,343044507442738779007729504566237886537760),(341,1139547611097399374),(343,1013406134097363089),(344,9187582053775929049202),(345,343041848662213785122819237991125008777247),(346,1116958682647896081),(347,1013431425616298014),(349,14942074387581001416719),(352,309519165923762277076183547933),(353,4746559263381889697719562751402031),(354,113809185431598),(357,1532018),(359,1032566825940000646801157218333),(363,991265),(365,72846045561347634715918478),(368,9298280541963685699792),(369,9187564044873366937774),(370,76171514199766512648708300),(371,1085491220020101280),(372,1085491219147604110),(373,70729798237272470224879761),(377,219),(378,1523827),(380,824246153520504977),(381,7600923335263932358715),(383,127558516924462),(385,1139547610023592096),(386,8634004010904221769771),(388,9187564045425740357849),(391,309520072249192106574746091552),(392,1121520016233693344),(395,1013428677374443677),(396,39881586417942278129982417954968698897),(397,9298280541963685331115),(398,37782879876059936313393181),(399,100617327632498),(400,2031809),(401,1121520016837714127),(402,842273747377504403),(404,2072690),(405,136905372573872),(406,9187564040476259909775),(409,36272091640008665385730100),(410,7464223873909382364845528995692578),(412,1121528813534847152),(413,123709286916241),(415,1794162),(418,1013430327178813600),(419,132505379938511),(420,34155069282443883503108113),(421,6973711529761297465501),(422,2535581004225145997741678519263246),(424,1925234),(425,1085495068646342832),(427,131949717766256),(428,512560072930688757814973808778),(429,9187491980133442781341),(430,15237492543926395592746),(432,8043618185727237677083),(434,120408805597319),(442,29319845682389375690997777),(443,1491059),(444,13577312604387119996975),(446,1121520016233332893),(449,101167352135726),(450,8855301948774091194429),(451,8302025738899659407393),(453,123158187483160),(454,5111761502069282085085691826634816),(457,98967590625448),(458,57491484122092335728539755907505143818),(459,9187491979034602627275),(460,1013423729169129617),(462,7121253956603356496011),(463,74962256271178172065538094),(464,29319808766378283138105373),(469,1581171),(470,1085468127255666827),(472,12986944724889504055321),(473,8892375602350840471697),(480,37783101309056312618377276),(481,1085491220019667089),(483,4543735167950942730439379034308634),(486,9298212941231439978587),(487,1013424278790725789),(488,136352327688256),(489,123709890977992),(490,932341891298746414),(493,8855419042361449373723),(494,123709890822301),(495,11142342363015744405542),(496,932338592024764462),(497,86871082803233),(499,103916131229862),(500,10604437643),(502,11585361481450796834863),(503,41210814262700928316155214492149743633),(504,5030631860934186390810424480243827),(505,100617260548142),(506,1288112508703596558),(507,98967926169768),(511,1085495067438088337),(512,869290946961080462),(514,7464521003396424265348751452274735),(515,932345738851205255),(517,8855364976076176875535),(518,116562259992721),(519,18943669318712983088976300106284654626),(520,2535581007247792759326507889188896),(521,1080949679992610849),(523,824254949747744882),(524,309514329630138468605683499040),(525,1121528813467205789),(526,579418808948415062281202778248),(527,113812004331655),(528,41875550224943700084874300167228350496),(529,62265066808017147323080719),(531,1121520016166199441),(533,98967590600871),(534,1121528813467697312),(535,11142189240628413808657),(536,544757698065646727009542578330),(537,9298023791699646570557),(538,1013430875927601309),(540,309514329630174497402702463008),(542,9297947230505981272188),(544,708163969013848082638992523311),(545,5111746643766496111482519551737903),(549,76171514159206626265055347),(551,1099002567986659442),(552,132503030603822),(553,747788326878469900157426458666),(554,58033051464419825246535711),(556,134705409581170),(557,15235178610),(558,132505044328562),(559,16443531378),(561,55617339931267281823285362),(563,139104933027954),(564,262473514573395310948597170186),(565,117112149532786),(566,9187564039376278585525),(567,1135035763589070963),(568,136905641074802),(569,5111781306086636763299759461416992),(570,111225787599529898595065903),(571,12885844032),(572,1121528812863660146),(573,1121528813467639922),(574,828762947421626482),(575,1121528813467607154),(578,30740709862159811516844015721327747106),(579,6863013045421294633075),(580,2031731),(581,136353267212366),(582,16644489331),(583,1117016416606290080),(584,1121528812326428718),(585,9298280537012527595635),(586,824250001945419890),(589,8265123232001669980187),(591,1058459173270896754),(594,747788327911604677271253999706),(596,5111746641948974820441273131073567),(598,940939013525403961419945697309),(600,3712114263987466309384125207019551),(606,208915598712892),(608,911200040096166688525549699102),(618,8043582153084343934999),(620,589388003034407264476092094394349966934048),(621,102262702350425),(622,136905372745894),(627,100615381434414),(628,253),(630,8265006135117924859937),(631,113258020094030),(636,2031851),(639,29233400312967283004869902961049603184009178005536),(640,279803768576577352367650185248),(641,202317723639856),(642,932345738918355079),(645,7464550728467797809687260811755567),(651,37782326473739374294351901),(655,1085495066498539680),(665,29319661219454985995280398),(677,986376289995858059),(679,123158188507169),(686,9298140883638609731611),(693,13577312604388730609711),(705,309517351944682983435171766286),(720,9298172442926029996188),(728,1121515066753458342),(738,26296350451642499535708185),(748,616566981956874076480680198176),(758,16979836958),(763,123158188392481),(772,309519165923766794971609792538),(804,1058442130840871051),(821,8043618171438351753274),(826,86441553765684210439553055),(847,37783396411922745173442592),(848,932341339932188702),(882,13825368142),(895,14206428078128464511811598),(896,3547451),(899,96768164479022),(900,3318029),(909,3449113),(913,3416349),(921,3547423),(934,1085495068646301872),(940,282280554095039643588122443794),(946,3383611),(947,2580783),(958,3547457),(966,34156139337730741036646417),(968,932333094467510411),(970,9187491971885495083177),(971,309519165923762285324668370958),(976,1080969473349263407),(991,1135039612953829577),(994,1080944184179867760),(1002,2974017),(1009,824246703410520199),(1011,87421711687819),(1015,1053922586415644778),(1020,136905372442797),(1026,11585118278274758623261),(1031,874044004309795995606527475792),(1035,3383659),(1058,828762947421618314),(1077,34156139261156903793066016),(1114,819754099772031030),(1116,837749804301860922),(1118,864771402066083904),(1123,98967590600790),(1125,981864992377716826),(1127,1008886590141939808),(1139,1135006073687965820),(1145,1121524412534620214),(1149,9335137988668561154249),(1151,9298244509318241714379),(1154,136904365957321),(1259,2974049),(1262,3383583),(1265,123709354016928),(1267,10551947470165694996502),(1273,3383599),(1284,136355146186839),(1285,309519165923712734181814820878),(1286,11806425149669892284448),(1290,981834202628743191),(1292,16644964464),(1293,16644833376),(1295,136352327458880),(1296,102261091672122),(1297,10551947470165694996494),(1299,14020088509750529499195),(1302,2031798),(1303,11142315338119512449038),(1305,1008911880251637793),(1306,1013406134097330321),(1308,8633913992795529773222),(1309,128657893703769),(1314,34154552733070276633559054),(1316,14508844000472858901004302),(1318,19647258394216945615552526),(1319,1085491219751624864),(1320,932341340871843994),(1321,80273610948694),(1322,3514721),(1328,264946674421302480245042307086),(1332,3383643),(1333,132503030833198),(1335,3416379),(1338,1134987379708313724),(1340,594245071879327059109264850984),(1346,3481903),(1349,16913465468),(1352,3547439),(1355,16912924796),(1358,3416445),(1363,16644522042),(1364,16644292638),(1365,2892079),(1367,7084265876919165763648),(1368,824241204979908742),(1369,842260551895662682),(1370,114363102224523),(1377,19647258394225192422604814),(1378,986388934446801043),(1379,3383631),(1382,3416411),(1392,9298244509318241714380),(1400,19647110820264355939139598),(1407,3481969),(1408,1135030266030686301),(1409,1080987070167130256),(1413,11806208971939372072977),(1414,19647110820272602746191886),(1415,32644945066126123295170586),(1418,7084382987553988771984),(1427,132505110683697),(1429,19647258394225192691040270),(1440,41875550224940676663520618621694238746),(1448,10588994084000791658528),(1449,4612208486017445355549),(1451,1080943079768596527),(1452,14020088508102268911676),(1454,11806740428032691372064),(1467,136903694032953),(1473,720663361889640587),(1479,123709823721632),(1482,1013397337668722827),(1484,12987016787981636993041),(1491,18136064199188913963876366),(1499,11806425149670160719904),(1500,13356005721448725102666),(1501,136905372598448),(1503,1630414672786972714),(1507,123617277192009961460531234),(1508,10551803340134145040406),(1513,114363102093451),(1518,132506319249577),(1520,932332544376094859),(1523,23878683284360327426474001),(1529,616567892008618259864667684896),(1534,828762946549137542),(1536,12987070831177367224352),(1539,1950160347839561760),(1540,136904365760681),(1545,136905573720233),(1546,136905574195416),(1551,4612203982417885093917),(1552,136905372827856),(1554,981871590654828571),(1559,8117288055794293702795),(1561,66498742218955219549765772),(1562,2312459641490674747247342876098591),(1568,7600923328665922953231),(1571,981886983818403975),(1572,932332544577454225),(1576,19647258430245742634549270),(1577,15034163405),(1579,279807093454708262015361998880),(1586,12765709898993713274909),(1587,66498742345067554189582476),(1589,29319808829428677921341469),(1590,14020088509751939129436),(1593,9298140877039728304144),(1594,19647258394225192691089440),(1600,15168250022),(1601,1121528811319795872),(1617,127558517203150),(1618,240186967199489069562191888409),(1625,11806479192865622065184),(1627,1139547610493149365),(1630,8855491084563197567006),(1637,309514329630174497402702397472),(1638,119310837670039),(1640,824246703410593939),(1642,616566981956874076480680189984),(1643,309519165923708233881460408337),(1644,1135039612953764041),(1646,4612095886679368613917),(1648,932333094467485841),(1649,1080943082922844193),(1650,29319845736439718850330655),(1653,309514329630133965006056054801),(1656,932333094467453073),(1657,12765561280206010277917),(1659,6715331001493094449206),(1661,130567567578587403869487118),(1664,309514329630138468605683433504),(1667,14020088505352482938909),(1670,309519165923712737481087778833),(1675,37781330205425513064038426),(1679,11806208973589042167833),(1681,9298240005718076661856),(1682,12214067223),(1683,1085463728873414798),(1698,94905289007702009469853725),(1703,19647258443765338347929626),(1706,8633913992245169840270),(1710,8043708243427744768027),(1713,67707557569739948162424879),(1715,8855279415932480438384),(1719,72543814313632103021019278),(1723,100616723611694),(1729,9298140900131283918875),(1734,720663362090942603),(1735,927828394320977935),(1738,837755296960430113),(1741,12987070831177165439005),(1742,14631223386),(1743,7600923336362504347663),(1745,1621361843598065703),(1750,788217906391597191),(1757,8892118868581690892434),(1758,7084391984856363483200),(1759,124258639724678),(1761,1053944579802652841),(1769,136905372663992),(1771,1053928081825734689),(1775,981870486714064929),(1777,105563720744993),(1779,2957607),(1782,15167963241),(1786,309519165923766780676683456544),(1790,8892141388779454971934),(1792,12987016787981905813536),(1794,8892141388778314014750),(1804,11585037196439035723823),(1814,1013423729169260689),(1819,136354474958935),(1823,1080981022584717456),(1825,16644833369),(1827,195614173428586314130256011281),(1829,1053965465221275735),(1833,96768768655499),(1837,11806425149670160793647),(1838,129203220398110),(1839,129203220455454),(1845,8855364996965891448886),(1848,792357796324418850233786949664),(1849,12987016787981637378080),(1851,127556637876270),(1858,37782916841612276182507549),(1863,101167351849095),(1864,824246703410618515),(1865,1013428676904345745),(1872,828762947488833683),(1873,788217906391654539),(1878,6752296548333794738314),(1887,711647911733485583),(1892,15705333939),(1893,824246153319178382),(1894,708177872841491411418101317646),(1899,124806650757288),(1905,9150566931049000927325),(1913,136903225057464),(1919,10604142622),(1923,86869069873182),(1928,1121521114201645228),(1938,136905574195384),(1943,264946673867810079443064709137),(1946,8633913996085943459883),(1951,37782510941182860168790047),(1954,70729023428980979902038154),(1961,100063209406518),(1962,869298093920878737),(1965,94907429095759373452927002),(1968,1013416029702013070),(1975,6863017558368784269427),(1979,932347937874485393),(1984,6973711525362110013470),(1986,9298240005716868702286),(1989,124258639724687),(2003,9298212975316300472413),(2018,12765583798204147130397),(2019,616566981956874075930924376096),(2021,5801348568476083368658189708288032),(2022,9150639005135377129515),(2023,1121528814138425517),(2027,36272091640008665855344691),(2028,9298212957725321977899),(2030,8855491099955487432747),(2038,66497856833785376934101131),(2049,16644685902),(2052,16644177936),(2053,16644784218),(2065,138546787393625),(2074,16644276252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2525894 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a033c13b1241 0x19c54b841906aa 0xca402a869b00b6 0x9bc01982f51b3a) (w 0x47c48940338076 0x24b44c7849b1352 0xbd4194803b0066 0x4fc03a81428067)) (q (w 0x12e17a833e8077 0xe3c07e40338066 0x15ec32e851680ab 0x349c48d405b96a6) (w 0x97c30480870532 0xc741e2857b0b06 0x30d401083291242 0x241c018891910de))) (q (q (w 0x634488890d06c2 0xcfc00e82f506a2 0x14fc003406785ea 0x84c60084bb1cd6) (w 0xca448889131242 0x279c4ee87b7031e 0x28b400e89071222 0x746924075803a)) (q (w 0x19c0c68075012f 0x6ea033c04b05ea 0x244402189071e7e 0x12b40dd4075803a) (w 0x5fc1a8886f1232 0x2b3454e80751226 0x24444f3872b14de 0x241c17a80670096)))) (q (q (q (w 0x63404b8321003a 0xf4c19185b880cf 0x2e3c27b4075868a 0x1a5c02c40978b72) (w 0x19e00e806700a2 0x2c417684011e89 0x370c1a0839c8137 0x64058809b1eaa)) (q (w 0xd646aa40198042 0x23652880bf011a 0xbbc20080eb0459 0x52c5a0409b817e) (w 0xb1c0f440b190de 0x23400c804d1046 0x19c44882ad14a2 0xb540f44019803a))) (q (q (w 0x33840048cf6809b 0x2c40268823015e 0x24842b980190042 0xbd419483511ea6) (w 0x224448989071236 0x2600e891100ce 0xb8c2fa851f1169 0xca41a88221145a)) (q (w 0x12c004809b05ea 0x19c00e80531122 0xe4414784088013 0x320c2fa851f0116) (w 0x24ac02688248033 0x3ae17a83508137 0x24442b9880f1c01 0x39ac1948921067e))))) (q (q (q (q (w 0x7448689131236 0x6419040f38326 0x14c07582f501e6 0x161468340098012) (w 0x2fc16d40f38c3e 0x156403a40fd8042 0x20144ca4075868a 0x4da07fc9c31102)) (q (w 0xc4208fcf61188e 0x822092c4e1024a 0x894010412b8402 0x2e605c8020825b) (w 0x82062c2ad0189 0xab41804137857e 0x50e11780208277 0x82059c0b30041))) (q (q (w 0xaf401040ad815a 0x2de05b8020829f 0x8205fc0bf0041 0xab458a416184e2) (w 0x63e324802082ff 0x820c9cdfd0041 0x370c01041959b76 0x6ee71680208373)) (q (w 0x820f3ce530041 0x3ab401041e98d42 0x80e51a802083f3 0x82104c3650041) (w 0xecc0104213875a 0x8963ca80208443 0x82114c34b0041 0x6cc010422d94a2)))) (q (q (q (w 0x68e15681a28367 0x82117c2610041 0x33c010410d821a 0x2261568088819f) (w 0x8207ac0f50041 0xab420e423b9d46 0x98615780208487 0x82136c3250041)) (q (w 0x4740104215842a 0x9c626a8020823b 0x82040c0810041 0x28e401042859aaa) (w 0x2e156800a850f 0x82145c4170041 0x10f401040a38146 0x9ce1398020851f))) (q (q (w 0x82128c2510041 0x36b4010425384a6 0x2f605e80208533 0x8202ac0550041) (w 0x964010406d80da 0x236046802084b3 0x82016c02d0041 0xbac01042a787e2)) (q (w 0x8625880208553 0x2462006ced70019 0xab60c6801d01d6 0xb3a014c5490051) (w 0x1f043db87b90e02 0x12c48880291b36 0x244c483824f1242 0x2442581d910de)))))) (q (q (q (q (q (w 0x634033889100a2 0x47a004c2ad003a 0x78405f808d1b1a 0x15ec30440298012) (w 0x2c20c6c14b023f 0x16a0ecc9110af6 0x1af44888921183e 0x21bc48386c906a2)) (q (w 0x2400e80530062 0x1d40ec802880b7 0xca4490803110de 0xc8400c89070756) (w 0x224400481e100b6 0xa600e805300ce 0x243419f8e851221 0xca4490861f0052))) (q (q (w 0x246c02d89190756 0x21bc0f083210032 0x14c48380311122 0x2600e80670012) (w 0x16e200cc25f07c1 0x79414640298482 0x6b41ad838680b7 0x974191837c80cf)) (q (w 0x77c134407583b6 0x786004854e83b3 0x722033c0671bc5 0xa346f141e584d2) (w 0x4960d681248483 0x32600480c9113d 0x213212ec00900cd 0xefc14d425584aa)))) (q (q (q (w 0x2b42fb4269915a 0x7ce0fa81f28537 0x7d630f83c90669 0x253441384d30809) (w 0xabe0ed837c855b 0x24c2648607094d 0x4ba123c42f048e 0x91c41f42b98ee6)) (q (w 0x73c43342bd9386 0x10dc10b42bf907e 0xb3e0ed841a842f 0x196279845100c9) (w 0x73e41b81cf10bd 0x80610081fb09b9 0x241378e5f1155 0x28b408684e685ab))) (q (q (w 0x123216ac2d5017e 0xb5616a821b073e 0x2416dc26f1551 0xcfc239891085bb) (w 0x2416a89070652 0x16ac49642e380a6 0x1dec3b28a550746 0xc341db83fb0ee6)) (q (w 0x94c08b83830316 0x7c46b782111606 0xb1c72184bb01ba 0x97c02f8ab5045a) (w 0x66c142806d0e0e 0x50c009828b1aee 0xd4416e80bf05c6 0x8ba16ac00905aa))))) (q (q (q (q (w 0xd3400a40818102 0x2f44658a75119e 0x5605b82c5010e 0x2f627383e90335) (w 0x11540c4422f8286 0x2412789210086 0xb8e02982f51226 0xb641ea825f047d)) (q (w 0x2d6411b8815058e 0x24441df861f0ae6 0x2244194833f1242 0x244c1a8891905c6) (w 0x242448389151236 0xb6617a80530012 0x209430f82df033d 0x67e499893b125a))) (q (q (w 0x2449d80011255 0x50c1a880bc8003 0xae205ec2f505b2 0xdc408c819913ba) (w 0x5418f838307e6 0x2f404382c50192 0x10c00980170002 0xb5417a8329067e)) (q (w 0x3640c5401585b2 0x8446b781f1022e 0x2ad402f80dd1606 0x1c1c0cd806d045a) (w 0x2fc145828501c6 0x50c1948351002a 0x5600482f505b2 0xa6c05ec10d0351)))) (q (q (q (w 0x28ca064c1ad0a9e 0x14c02880c90552 0xa1411640d98012 0x32406c829b01bb) (w 0x540d680510286 0x2f200ac0530012 0xddc1a840bd817e 0xe5c1e985b48193)) (q (w 0x208c48881bb09c6 0xca44908025007e 0x504013804305ea 0xc4437889104de) (w 0x241c0048909002a 0x9602980c91232 0x15ec1498019046d 0x2484488861f0296))) (q (q (w 0x9417a8329067e 0x21bc1de80c91232 0x2424483891b0062 0x6600a80530012) (w 0x960cc8a231429 0x1c1a086c21b073d 0x60c1638187058a 0xca44568cbd077e)) (q (w 0x22ac44988a7021a 0x4c0a1800904de 0x16ea086c0eb0032 0x964357831703d6) (w 0xbfc16280b7095e 0x2410d822f01e2 0x9c00c80eb0176 0x820c1c015021a))))))) (q (q (q (q (q (q (w 0x29d416f831f020a 0x4c4e4899d107e 0xb7c1388a4c8043 0x265c465882f063e) (w 0x4c0108231077e 0x14fc19b81388043 0x1b5c18b83331086 0x21a42bb83710232)) (q (w 0x1c6c25d84cd09a2 0x8dc1c183f3153a 0x1ddc686803f077e 0x22b430f831f0eea) (w 0x9a440e8187113a 0x8445288a703d2 0x8bc04382c5016e 0x60c19f83290002))) (q (q (w 0x43434d80270086 0x2ec00980150012 0xe0a010c01901d6 0xe40dc80b788b6) (w 0x5840dd80a30616 0x38c0cd870700da 0x50c0758021017e 0x6600a80090032)) (q (w 0x19c1a882a707c5 0x6b400a8009017a 0x14c00c80510026 0x2403382da8043) (w 0x37200ac019002a 0x8400a80a3817e 0x640d680510286 0x3f1c0c4401580a6)))) (q (q (q (w 0x93c010c9210033 0xbd44838909002a 0x24029889104de 0x23fc08e82e68177) (w 0x11ec3a6832905c2 0x2ec48984e10062 0x224413788f304a2 0x14c00a863f0012)) (q (w 0x10e205dc2f50192 0x242448984db027a 0x247c49089070012 0x11840a840bd80a6) (w 0x138401882e910de 0x244c7e380bc8193 0xca448889210192 0xbd405d80bf067e))) (q (q (w 0x14c0048909120e 0x29ac04040bb802a 0x20600a82130022 0x22c10d8a6b1f9d) (w 0x1224139805509ba 0x2ec02ac143002a 0x29542d38a1a817b 0xff408a877b0ada)) (q (w 0xd1c1f38e4301fa 0x9f402f822d058e 0x1b425a82530336 0x2fc07182850e0e) (w 0x50c009835105ba 0x5405e821506e2 0x12bc020405f8176 0x13747888e7704a6))))) (q (q (q (q (w 0x85402f85f504e6 0x5405d8143017a 0xa6270802880bf 0x14205dc2b70b71) (w 0x156029805f00aa 0x36427087bf0175 0x9bc1a88329035a 0x5402f80550012)) (q (w 0x6b41a881430146 0x154029805f00a2 0x23403380d88147 0x28c1a881810102) (w 0x17c0d6805100aa 0x560298009002a 0x4cc12281d7188d 0x17e004808280ab))) (q (q (w 0x19e04380af0299 0x17dc46787e710f9 0x233c098821e8103 0x15a041c1ad0a0a) (w 0x13643e0408d9a3e 0xefc7218c011996 0xca419f8a8b2016 0x1a3c4da89511f9a)) (q (w 0x12240218a1b154e 0x54029800909f2 0x205c5df84b48147 0x21ac3b980870976) (w 0xefc30f8cb31656 0x122416983291516 0x345a05dc9c1138e 0x3b8c0888293164e)))) (q (q (q (w 0x117454583cf077e 0x13842448329067e 0x254427c8fcd0176 0x2405181131272) (w 0x6ba051c2dd002a 0x4aa05dc0d3021e 0x2f62828e910f22 0x6bc74887910419)) (q (w 0xd4205fc1ad0a0a 0x34e05180c982ee 0x2f403c82d70145 0x1440d682dd0012) (w 0x125203cc0530146 0xf4c10685dd08de 0x278c05a82350396 0x40c01487bf0b72))) (q (q (w 0x34c03c84e1149e 0x6b40288505017e 0x14c00482dd0146 0x104412789208053) (w 0x242407580799232 0x240288915120e 0x28e00a80531236 0x5046a780eb1e69)) (q (w 0x244c018886f077a 0x242448d82d30146 0x14c4488051120e 0x82051c009002a) (w 0x2448483770652 0xa40298051120e 0x244c08380288043 0x9e205ec0530042)))))) (q (q (q (q (q (w 0x26404a811b06f6 0xa4402282c9059a 0x2f479a8d4f174e 0x21bc1de81411096) (w 0x28c01089130062 0x22cc48a80511122 0x14c0048909120e 0x2423b4021802a)) (q (w 0x265c04f8042808b 0x209c2138872813f 0x29a41ca40a3811e 0x1dcc18784cf0996) (w 0xefc680804902aa 0x1fbc7d389951966 0x6f205ec9a11386 0xcfc4a1804308aa))) (q (q (w 0x1160048945008a 0x10a05fc32f03e9 0xbd419f824f0002 0x34e15288ce8003) (w 0x5546c189910821 0x12ec09181d481b3 0x2f4c81188670972 0x1424291818b00d6)) (q (w 0x1ae03b804309f6 0x103425b807b042d 0x183c4eb803c80f7 0x12e425b84610976) (w 0x177c1f4836e807b 0x8422785bf007a 0xa403d84710086 0x2a143b984fe807b)))) (q (q (q (w 0xc341d487690eca 0x20fc2b6806b007a 0x7341dc83bb19ca 0x10c043808f076e) (w 0x353c47289b9133a 0xacc06c8d17037e 0x2405e80d304ce 0xa400b84a100a6)) (q (w 0x93c19f801505a6 0x3ac02282f50002 0x12a44d0403d8042 0xdc28081c080d7) (w 0x48410385710ade 0xaec1dc83bb19ca 0x26e44ce8099012a 0x345c0df8d4f11ca))) (q (q (w 0x1ac13382b301b2 0xcfc01e80e90086 0x3ac1698001049e 0xde17a8045002a) (w 0x272449a82f3013d 0xbd401b89a30652 0x17b44564037808a 0x229c44f88a50822)) (q (w 0xdc44988a1112a 0xde00a80eb0012 0x547e584271101 0xf601b80eb0052) (w 0x250c0fb803f0145 0x14c004894b12a6 0x10c0758329002a 0xdc17a833f0052))))) (q (q (q (q (w 0x109c41f40458002 0x270c6a78f2f039a 0x246c1899d1fb2 0xf203dc029002a) (w 0x3ac0048995007e 0xf617a833f0086 0xc9c22385190665 0x71c30686d70902)) (q (w 0x37d470c8475081e 0x7cc01e82670c3e 0x1d9440b8a9d15fe 0x1dd43bc89dd13e6) (w 0x1ec1df8cb30ee6 0x3ac194869b00a6 0xdc17a833f0052 0x5402282d30002))) (q (q (w 0x2d5c2138882807b 0x265c4e48d17007e 0x11401e8fdd07b6 0xca4021833f0002) (w 0x3ac014800905ea 0x368a000c037002a 0x111c00f82231bce 0x21ac5958c75047a)) (q (w 0x22b465e83bf038e 0xb4c13382f50652 0x224c44a88a7114a 0x1a6c02980090002) (w 0x600a80eb0052 0x11d419884470665 0x25142858e5b0dae 0x2c3c2b985770902)))) (q (q (q (w 0x1da457f861f0526 0xe9c3b2880b0ee6 0x784000403784ce 0x6000802904ba) (w 0x1baa01ec0870969 0x18cc02087f9040a 0x137460480458856 0x23ec0e586bd0436)) (q (w 0x128400d8cb70d7e 0x1154495401b8bea 0x1ee004892d1276 0x139404ac8ff0969) (w 0x3cbc0438c730133 0x26a44ce81f719ca 0x54029800912a6 0x250a04fc07b00d6))) (q (q (w 0x3292051c9451e7e 0x14fc42b81ef0076 0x11e429484bb09ca 0x15b40c082e515c2) (w 0x27c051898f19aa 0xcfc004832900f6 0x10c17a83510042 0xee00080290bea)) (q (w 0xb1c47f803d1655 0xf62fa832b09ae 0x13947e38155078d 0xefc01e8ae10076) (w 0x1ac133809f0146 0xd4419f832900f6 0x2417a85f50086 0xee0148001002a)))))))) (q (q (q (q (q (q (q (w 0xca444e8fc71159 0x225444f8eff067e 0xa4004803b1126 0x35409d403b8002) (w 0x86c01c82e9085a 0x2eec00d88ff041e 0x242fa80f7020e 0x138401480150042)) (q (w 0x304a00dc0010076 0xe60458bdd08be 0x8400d80f70302 0x6000803b0052) (w 0xa4000825d03c2 0xab408788728003 0x25344a5895301e6 0x400a80091246))) (q (q (w 0x244c03c891a8037 0x244848907122a 0x8600a80eb00a6 0xee00480d31171) (w 0x43c0e680fb006d 0x254c4a1804d104e 0x248c4a6894b128a 0x1a4c179869b0012)) (q (w 0x8412780010086 0xde014801501d6 0x1f9c035c1cd0841 0x24cc495809b0ae6) (w 0x400a80091276 0x234097407985e6 0x1f04311877d1522 0x1f9c41f8b990f1a)))) (q (q (q (w 0x408c4338c6b1112 0x26e44ce8fd91386 0xb4c179805311ca 0x1ee0008079002a) (w 0x14c42a084690ac5 0x340466584cf0996 0x12f420889951f4e 0x1dcc3ba8a69153a)) (q (w 0x1e403d83bf1966 0x12400a84a105a6 0x366a024c04305e6 0x1ecc3e08fc50a62) (w 0xb243f3823f1106 0xefc4d6869316ae 0x120c3128a7880f3 0x11142a082390662))) (q (q (w 0x31d42078237061e 0xefc03c8d011996 0x27247ee89bd0ae6 0x12446c8935132e) (w 0xbcc000801500a6 0x12024c0430d26 0x15e42bb8079888e 0x31d411b886b038e)) (q (w 0x26a41698267077e 0x268c69189a1131e 0xbcc01b8049125a 0x1a6c029824f0076) (w 0x8400b801501d6 0x202c00d40378052 0x7341d3401b8fd2 0x19c765813f02b2))))) (q (q (q (q (w 0x17c00d89f30eca 0x5400489231296 0x2bc0cf401b8002 0x71412781671d96) (w 0x40758021006e 0xbe42b9806a8077 0x24cc01d809b1256 0x71400a80091276)) (q (w 0xdc127801b0002 0x300201dc0eb0042 0x12941338fd91476 0x1dec4f98a5507be) (w 0xdc410e8a0d0ee6 0x12c349847d092a 0x71400a801b0076 0x8401b8043049e))) (q (q (w 0x11f200dc00101d6 0xb4c34983bf090a 0x23344a289a11352 0x93c021801b125a) (w 0x3ac0108037038a 0x400a80530012 0x24841bb80188037 0x24244838913049e)) (q (w 0xa400d80530012 0x32dc0e580448033 0x86c2fa84dd1812 0xaac19486bf11f6) (w 0xa400c801b0942 0xbcc237402181d6 0x3fb201bc02101d6 0x446a2887302b6)))) (q (q (q (w 0x1f0460985250e02 0x74423884790a52 0xcfc4a18953068e 0x252c45e8aaf012a) (w 0x5c00a84a11246 0x8400480cb0bea 0x3ac01b80010302 0xa400d80430032)) (q (w 0x374c1588f248077 0x1f043be8b0b06e2 0x31244128a210b4e 0x15cc2ec81cd0866) (w 0x2449d892b1172 0xcfc0108017002a 0x400c803708ba 0x11601d80290036))) (q (q (w 0x1f04792877d009d 0xd1c0e8883f08e2 0x301c792404989ca 0x12423887c1077e) (w 0x2d404a834703a2 0x5401d80450402 0xcfc01080eb002e 0x17d400c8001006e)) (q (w 0xee014801b0086 0x254c4a18d4510e5 0x7341fc89231296 0x4243be870102b2) (w 0x11ac23c85290f82 0x10ac020834703a2 0x125418f8371071e 0x10c01d813108fa)))))) (q (q (q (q (q (w 0x8401b833f0302 0x400d80150012 0x6607580290032 0x861638d631775) (w 0xb941b884711e49 0x26a41df803d081e 0x10c01086930652 0x23344a289a104ce)) (q (w 0x6c0758019125a 0xa400a80530012 0x8e400f80d68033 0x31d420781450292) (w 0x3cd448c8d4f1656 0x21bc1a882d3077a 0x241c459891b0062 0x5402980091212))) (q (q (w 0xa4a00dc2f50032 0x21cc0e680fb0af6 0x17c4a180750c3e 0x248c4a689531296) (w 0x401480150012 0x1d4335806a803f 0xca400a80091276 0x417a833f06a2)) (q (w 0x31d2010c0290032 0x71c2bc857700f2 0x187c5ac847504ce 0xb4c444887b1102) (w 0x3f642ae8d4e806f 0xd4419f801f002a 0xbd419481cd0042 0x3f5a01dc0090032)))) (q (q (q (w 0xf3467986d909fa 0xd9a01ec99501fe 0x12b41b8830d094a 0xec01e840f1c32) (w 0x2a7457f81f3006e 0x1de44f9876514d2 0xb4c5ae87730eea 0x10c34d801500a6)) (q (w 0x841a8833f003e 0x6c1948075039a 0xa400c82f50002 0xe645ab401b8012) (w 0x52c66e8d1708c2 0x27244cb88831fba 0x7c00a80750036 0x41948351067e))) (q (q (w 0x8400c802905ea 0x92c22f84dc8037 0xf0c0bf813b1e4a 0x2eec17a80070396) (w 0x6c27085f501ee 0x540048019004e 0x312200ac0010052 0x9240418cf10322)) (q (w 0x2ec0ba8e910f22 0x660d68505035e 0x6e0d6807503c9 0x7a010c1770029) (w 0x3240108329067e 0x5402980510032 0x6a00fc0090002 0x84194801f067e))))) (q (q (q (q (w 0x402980510032 0x6e00a80290012 0x138408182e10859 0x14400c801b024a) (w 0xa40008015035a 0x2242000c0530012 0x14c00489090066 0x14cc02140158002)) (q (w 0x24fc4a2827b1b3e 0x2401980128033 0x227200ac0150002 0x22b41df83c1067e) (w 0x225444982f5049e 0x226407588a50012 0x54453889f0002 0x240198018802b))) (q (q (w 0x22b200cc0150002 0x227c45284110652 0x224c4508895114e 0x3ac17a80150032) (w 0x4c48440158012 0x249a00cc0530012 0x353a00dc001060a 0x249c6ae801b05f6)) (q (w 0x2ac200fc0010012 0x8627380b90166 0xca448882951241 0x24341a88919067e) (w 0xbd40008053120e 0xd743db40278032 0x1a3c8058e731382 0x116c7c54029a006)))) (q (q (q (w 0xee0a184e707e6 0x16fc6bb825f0051 0x8346df8e370166 0xa2c19f803b0266) (w 0x5400083510286 0xa617a80270086 0x35dc0b08f11016d 0x4cc6df80f50166)) (q (w 0xa2c1a880458042 0x401380290286 0x2982013c2f5002a 0x89c08787a11882) (w 0x25cc20884ee8053 0x126000892712de 0x248a027c00902a5 0x2424000893f0052))) (q (q (w 0x252a014c0530012 0x9c17a802906a2 0x54004800104f6 0x17c19f894280bf) (w 0x400a02fc2f50012 0xd4450440678002 0xcbc1dd805704ce 0x1df45488bb703e6)) (q (w 0x5cc06087c10b96 0x131471b82831ce6 0x10c17a805300ce 0x15e013805f05a6) (w 0xca449084111ea5 0xbd40298907122a 0x122033c02700be 0x9c02f82f506a2))))))) (q (q (q (q (q (q (w 0x29541d8884c8093 0xd4449984750fe2 0x1ae19484c51276 0x2b1c54881f301a1) (w 0xf7a03cc2d30f3e 0x2a4410e8cb31fb2 0xdc43e0836d0efa 0x104203dc2831ce6)) (q (w 0x15248118e4b10b6 0xaf43f381cc8107 0x2a4457f8bb71966 0x39cc3e087bb0efa) (w 0x4cc09882a50106 0xd4419482d30012 0x1a6c00a806b00f2 0x17c02b80670092))) (q (q (w 0x15e17a80270086 0x1ac1a883290105 0x9c021805f0092 0xd4402b807b05ea) (w 0x19c024832900d6 0x9c021805f05a6 0x12650c802785ea 0x58414f8ec90705)) (q (w 0x1f146df80b31aee 0x3ac0a180210266 0x540e280010092 0x12602980271236) (w 0x1e84205802f19f5 0x25d4004894d04ca 0x10c00080531236 0x1f1202bc0270092)))) (q (q (q (w 0xe8444181d70fce 0xd444de8fdd08ca 0xbd402b804b132e 0x71449a8009129a) (w 0x9c48d800112ea 0x15e024801500a6 0x20e41d88aab085d 0xe8202fc97504ca)) (q (w 0x220c025899708ca 0x26f47ee805f0fce 0x4cc3e2886106a2 0x25d4024804300ae) (w 0x246c4a68935038a 0x40298009004e 0x182a013c2f5002a 0x26a46918cb30faa))) (q (q (w 0x35dc163825f0652 0x2cc0f389a10b7e 0x4cc467849f1b7e 0x24b414581430042) (w 0x540008009128a 0xbd402980271226 0x12619489a8802b 0xb4c65987d501cd)) (q (w 0xd444d0804900af 0x24b417a833f131e 0x268c00a800112da 0x560048027128a) (w 0x8743b283ed06cd 0x103c63a877306e2 0x9e13382d3176e 0x79c38380b90f89))))) (q (q (q (q (w 0x10a42184049838a 0x57c04b84350b72 0xa6202fc1db0b1e 0x8ec10680678266) (w 0x5f2035c1db03ba 0x1f8c106407999ae 0x1ee0ef8ac50a96 0x4c4142802d093d)) (q (w 0x80c13080ad0266 0xb60a180150002 0x2402d84e90399 0xd441614083802a) (w 0x236087807b1286 0x25641282471265 0x2464488818d1241 0xd4419f8329077a))) (q (q (w 0xc4486848d10de 0x14c0048909120e 0x13241f740978002 0x2a9c8048a8b0d1e) (w 0xd4419480432006 0x25c009802d0912 0x286416e80150002 0xef403f9034805b)) (q (w 0x15c0138a8b076e 0x402c34788e11382 0x14c03d80432006 0x12245538a2d0002) (w 0x5401682dd009e 0x17c81a405789f2 0x2984013899b077a 0x132404988e11382)))) (q (q (q (w 0x10c80190090d1e 0x122455384f900ae 0x14c516804f05a6 0xb7401680150002) (w 0x1cc0bd402d9432 0x1c243ac80ef02f2 0x1c8c5378207074a 0x9ac395837f06f6)) (q (w 0x17145e48c5104c6 0x22cc0218d251096 0x2448483bd122a 0x241c018886f0282) (w 0xbd41a8891900a6 0x21bc1de81410692 0x241c018890d1122 0x402980091212))) (q (q (w 0xfc4344057802a 0x21c0cc8ecd113a 0x10c01d822f0232 0x20c5ae877313ba) (w 0x4c000800900b6 0xca4016833f06a2 0xfe00a805705ea 0xfc01d80c3045d)) (q (w 0x402b82f506a2 0x229433a89948077 0x353c3b9826713ba 0x191a01fc2d3176e) (w 0x1dcc3f48a0d16ee 0x2419481cc80af 0x20ac09181b480e7 0x6e000801b10a6)))))) (q (q (q (q (q (w 0x1e7c3f98a85048d 0x209449980230e5e 0x46c7892f0882 0x7dc4a5401b8036) (w 0x248c44a8d9f1286 0x8e00080530012 0x27742208c25007d 0x7c0398bb70ee6)) (q (w 0xb4c021800100b6 0xb41a8804b0046 0xfe01d82f5002a 0xb4c00d8b510049) (w 0x226200dc0011b1e 0xca403e801b0156 0x8c169804300a6 0x363c17a83510096))) (q (q (w 0x6e000803b007e 0x29347b7808704a5 0x79c1df85b1058e 0x1f144e48119199a) (w 0x82435f8297090e 0x244a68001067e 0x50c4538091126a 0x54029801b1236)) (q (w 0x13a44e44025805a 0x246c01289970462 0x24d4004894d00a6 0x3862012c01b114e) (w 0xb3402d8003070a 0x1bfc2298d1f0592 0x29bc54287730152 0x1cbc4ee8fdd137a)))) (q (q (q (w 0x48c0ab83510e56 0x5402188610d26 0x25344d68053005a 0x229c4ba89350012) (w 0x400d802503c6 0x3a4c1e985b68007 0x47c437401b83be 0x35dc48689111ea6)) (q (w 0x5c4034828f039a 0xcfc194813f0202 0x241018261015a 0x51a012c00100a6) (w 0x6c2ab855907a6 0x12ec1698bf28037 0x9fc2dd838d08e2 0x77c00080090652))) (q (q (w 0x6c1a8805b004a 0x5417a802d0006 0xfe05889108077 0xfc013803d1385) (w 0x2a7457f81f3006e 0x1de44f9876514d2 0xe345db87730eea 0x1cc2b682190842)) (q (w 0x155c2ac8043028e 0x9400d83510076 0x4029800900b6 0xc00a802d0d36) (w 0xa044a9402585ea 0x248c49f88271296 0x249a01dc0010012 0x248201fc001012a))))) (q (q (q (q (w 0xc44868f5300f2 0x14c0048909120e 0xa2c02240738002 0x419480730286) (w 0x3cd4723404586a2 0xc4486882310de 0x14c0048909120e 0x289c15e40738002)) (q (w 0x2bfc01f83791f0a 0x28343ba8779153a 0x2b1c35883710ce6 0x15c2fd8ef313e6) (w 0x16dc25d856d07ba 0x1e8400081db06fa 0xd44194803b0012 0xc17a804b008a))) (q (q (w 0x15e0128015005a 0x9c01b803d0085 0x2bfc0f9803f057a 0x1d945638a69153a) (w 0x1dcc3ba877913e6 0x15c0e6801f176e 0x1a6c02983290076 0x11403980090f42)) (q (w 0xbd40258351005a 0x7e0018015004a 0x250c4a584c90051 0x4004893f104e) (w 0x25ec1df80268053 0x14c49388c112e6 0x3d6c01f403b8002 0x2b1c57f81330466)))) (q (q (q (w 0x1de410589f30eca 0x28341db83eb0ee6 0x118c0b5837118ce 0x125c218813f02b6) (w 0x2c0ed83dd079e 0x15e03980010012 0xaf4013803d006d 0x2a7457f81f3007e)) (q (w 0x27cc3b28ac714d2 0x2edc3b987750ef2 0xca401d8057039a 0x156415180430052) (w 0x114039801f0aae 0xbd4012804b06a2 0x1a6c00a80530012 0xd5a00fc003005a))) (q (q (w 0x26f46bb8267063a 0x2845ca835100d2 0x265c02187c50d26 0x16c00d87e31106) (w 0x24449a802d03be 0x246c0008975002a 0x960018053003e 0xa84036828500dd)) (q (w 0x34059818f07ee 0x4cc10887c5044a 0x240a180210092 0x54048802d0002) (w 0xc029801f1236 0xe1418c400d804a 0x253400a805f0d92 0xc00089750012))))))))) (q (q (q (q (q (q (q (w 0x3400f80251072 0x12ec15783848043 0x26f47ee8a6117ce 0x844cb82f506a2) (w 0x20e400687a10816 0x253449a8975004a 0x240168003003e 0x153c001c0150002)) (q (w 0x242fb400d8012 0x1f9c10640158006 0x240d7401f85f2 0xb740d687e3003e) (w 0x86029800300a2 0x2b40fc818f0509 0x9610182610286 0xa013c0c90005))) (q (q (w 0x23449f402d82ee 0x9400080091246 0x4447718088806f 0x73434790031516) (w 0xdc6ca8ddf0652 0x1ec0128027005a 0x243f1801f0042 0xb7402c81ad0002)) (q (w 0x86029800300a2 0x1ac0e44015802a 0x17c01440278026 0x2442781c306a2) (w 0x4022014c0030002 0xa401bc68f056a 0x8400a8027005a 0xc028805905ba)))) (q (q (q (w 0x3200aca1900a6 0x540d680090482 0x240db400d8006 0x202006c00d0006) (w 0x5d417c810f03a6 0x6b43f1838b035e 0x14c02880090bee 0xee209894c8043)) (q (w 0x96c2ab833b01c1 0x39201fc6b30d6a 0x11c4233833b0b42 0x2845c1805d007e) (w 0xa3400d8ea117fa 0x155c19d403f8fc6 0x375a022c1850606 0x1dcc4f981f3081e))) (q (q (w 0xdc46ca82d31cb6 0x5dc1a8803f071a 0xec0128045039a 0x4004801b051a) (w 0x840298051035a 0x6e0018015001a 0x2ff40998e8f0351 0xf7424b8c3302b6)) (q (w 0x38fc0ee8ef309ee 0x338c4a6402586fa 0xfe00482548077 0x19c11d820b053d) (w 0xca450588e6808b 0xafa024c20b0846 0x30bc04385991416 0xea202bc1ad1b1a))))) (q (q (q (q (w 0x21c1868a2f0ece 0x6940d4836f027e 0x15c02481330466 0x1e8401481cf04ce) (w 0x45c0168351008a 0x38fc012838f0712 0x40ee837d0976 0x8401f80090076)) (q (w 0x14c0288015001a 0x36001801b035a 0x560e481c3109d 0xc004801b001a) (w 0x400480328007 0x8a00dc019001b 0x6c006833f06a2 0x604018400d85ea))) (q (q (w 0x88424881eb0116 0x7fc2fa80530012 0xa8c6108499085a 0xc23d8277000e) (w 0xefc07c401b85ba 0x49c19f8f351242 0x2448489070062 0x33341b5402380a6)) (q (w 0x3c9412581b108b2 0x8c0c0829f0116 0xc2465183290036 0x7fc13b8353000e) (w 0x400682f508f6 0x1e00182dd0bea 0xc6c09b400d9dfe 0x39740a181930652)))) (q (q (q (w 0x3f1c44e401b8302 0x2eec279889f067e 0xefc5f3881d1c0a 0x6c1338329115a) (w 0x22640068f070302 0x1c4488893112a 0xc00080530012 0x106c2a7400785ba)) (q (w 0xb7400381ad1bc6 0x7a003c0030012 0x1062006c00700aa 0x402c5539009098e) (w 0xdc450d90031516 0xca400082150026 0x12c006800305ea 0x33ac553401b945a))) (q (q (w 0x2a2c80590091436 0x67200fc0012006 0x249c4bc897b077e 0x7c02740238002) (w 0xbd4194800d0036 0x40d200dc04b145a 0x402c5538e4318d6 0x6541438a1b058e)) (q (w 0xa2c009814306a2 0x7e003800305ea 0x9649c869f1275 0x26740668fd90741) (w 0x44404440299112 0x94014869f1336 0x13c07584430046 0x6c0e68b01003e)))))) (q (q (q (q (q (w 0x2451683290096 0x270200dc2f50002 0xb44049868f14c2 0x10c801900b154e) (w 0x341e790090976 0x1efc19f800100d6 0x1c51683510652 0x13c00d800305ea)) (q (w 0x1a3c256803c8037 0x40d43b28a69153a 0x10c545900b154e 0xdc41fc87730eea) (w 0xcfc1a88053042a 0xca400d81cd009e 0x24516800305ea 0x52c2bd8088803f))) (q (q (w 0x402c55390350d1e 0x7c02190031516 0xd4419f801b039a 0xbd400080090652) (w 0x2400685f68037 0x6c02980510096 0x7e00d8009035e 0xdc02c8009143d)) (q (w 0x1440258059001a 0x9a006c0530036 0x1c00f81ad00ca 0xc029801b00a2) (w 0x24fc16189428047 0x9600080091246 0x93c2d084f3091d 0x12c00d81ad001a)))) (q (q (q (w 0x940e48003003e 0x12c1a8800d0046 0x2482006c2f50036 0x3400183291f8e) (w 0x241c004890905ea 0x12c488891300a2 0x544490401b80a6 0x241c00489090652)) (q (w 0x1c167886f00a2 0x2444075891908ca 0x14c000890d0096 0xbd4006801b08fe) (w 0x7f41ba401b8006 0x94232810f104e 0x252c00c804b1286 0x4004893f128a))) (q (q (w 0x8417a801b06a2 0x65414f4019800e 0x7e10a828b0286 0xc02a87e70401) (w 0x8e003801b001a 0x3417a8001003d 0x7e00180070036 0xa7c62984f50081)) (q (w 0x117c60a8f2519b2 0x2c127802301b6 0xd440008009003e 0xbd400d800d000e) (w 0x25ea005c04b0006 0x110c094893b0052 0x12c005824f003e 0x400480210032))))) (q (q (q (q (w 0xbd4006800706a2 0x7fc01c40018006 0x3400d80010302 0xc54000c00305ea) (w 0x1e1eb80008007 0x2004c6cb0001 0x5a4000400b82da 0x660b18000801b)) (q (w 0x200dc15d0001 0xed4000401f82ca 0x8e16580008043 0x2012c2570001) (w 0x9d40004027875e 0xb61ec80008053 0x2018cab30001 0x3e0400040339b7a))) (q (q (w 0xe614e8000806f 0x201dcd670001 0x3b4000403d8216 0x1061148000807f) (w 0x2021c0df0001 0x107c000404580c2 0x12e13680008093 0x2027cf770001)) (q (w 0x31c0004035806a 0xe3c09680428003 0xe4c1c4804280a3 0x960288025029e) (w 0x106020802d0615 0x1e01680070855 0x8a029c4890045 0x33c21d405586ee)))) (q (q (q (w 0x6cc02bc04b06de 0x2410d8c8101e2 0xe2412980250046 0x15402981430086) (w 0x16c2768a4c80b3 0xedc0168041006e 0x16408c80450042 0xb1c0438013003a)) (q (w 0x94c0128051026e 0x14c0a180430712 0x46402b402d80aa 0x1de457f84c115e2) (w 0x17ac0168de307fa 0x6cc07882ff1902 0x13a401180090436 0x21c1b88013003a))) (q (q (w 0x94c0128137058e 0x50c02980430712 0x65c77f402d80aa 0x16c1f14037810e) (w 0x7401180370a9e 0x4dc16383710026 0x94c016813f004a 0x50c02980430712)) (q (w 0xbcc0b7403780aa 0x378c0cb81a10096 0xb409f8063006e 0x21c1b88013003a) (w 0x94c0128137058e 0x50c02980430712 0x29ac045401380aa 0x94c01281370026))))))) (q (q (q (q (q (q (w 0x50c02880430712 0x8c01a805300aa 0xe3c11580428027 0xb600e83d0804b) (w 0x291200ec01d08ed 0xd61698ac3017e 0xba01bc01d06ed 0x1b5a017c73307ea)) (q (w 0x143e98677178e 0x130c25f8da3047a 0x187c23a80350ad6 0x26144c688c5000b) (w 0xbc3f988150a06 0x27401b82d30d26 0x24274869b069e 0xde372801306ee))) (q (q (w 0x273a016c377005a 0x23844da84e9000a 0x1a343f988151382 0xb4c1a7809d005e) (w 0x4c1bb802d0916 0x3bfc12680370012 0x86c2748288800b 0x1224002802d8012)) (q (w 0x8746f6856a800b 0x261446280350c3e 0xb4c01787f3131a 0x74349869b0026) (w 0x1a4c4c384e90436 0x2943318c64805f 0x90c230803f1772 0x2bfc23a84bb096a)))) (q (q (q (w 0x1dcc3bc8a69102e 0xe2450688c7008e 0x86c482802506e2 0x25f44c284e9131a) (w 0x5c3498a5305e6 0x37d42bd80a4806b 0xde34983b7010a 0x12ec4f987e906f1)) (q (w 0x8412f824307be 0xda410e802b0202 0x452980350086 0x23c4168905002e) (w 0xbcc4be80370c3e 0x261c274898d130a 0x9401780870d26 0xae009821b003a))) (q (q (w 0x2f4c2f1835f0041 0x11d42b584bb0bd6 0x443bc802915fe 0x941b88389141a) (w 0xc01040118c3e 0x12ec2f58bd30926 0x187c27484750ad6 0x31b432c8bb88007)) (q (w 0x25fc037857308c2 0x29402d801900ee 0x1df440b8a9d00e2 0xc3f987e90fd6) (w 0x25f4274898d0026 0xda2001c69305e6 0x440018027026a 0x25f401b802b001e))))) (q (q (q (q (w 0x261c4c6898505e6 0xbc043808f105a 0x7434980170026 0x13a401280090436) (w 0x20b2001c377000a 0x4616382d107fe 0x29241b881190895 0x26475f4019961a)) (q (w 0x8740088019010e 0x13a400185f509ba 0x86c00e86930026 0x12241bb80050012) (w 0x25f2001c1771dfe 0x315c2b9800585e6 0x261c00489850c3e 0x11dc4bf898d12d2))) (q (q (w 0x4627480130d26 0x20b41e5804f0149 0x244c2804d1bea 0x25f44bf89870ae6) (w 0xbcc3498477131a 0x44001801309d2 0x663498a528023 0xb4008c1770021)) (q (w 0x11b4249401d8912 0x137448285f506c6 0x86c00884e90912 0x861bb801d0012) (w 0x7c40d180070079 0x7ec2448bdd065a 0x69400080af06de 0x86c0108be10356)))) (q (q (q (w 0x4400180130012 0xddc203801d06ee 0x62000c003003a 0x7c00e83770092) (w 0x60018001001a 0x2003c0a7034d 0x3140d540018756 0x760ef8ce08023)) (q (w 0x12008c1df0021 0x20b404984c90f2e 0x25a44c38985131a 0x86c14487a10d26) (w 0x13a42448013000b 0x40048019172a 0x4c400840218006 0xddc010800f19a2))) (q (q (w 0x3e00080030026 0x25f44c382c11319 0x11dc34980a5130a 0x3dc5ee813a8023) (w 0x7410d80110672 0x1d4179801309d2 0xddc24480010006 0x1a007c009001e)) (q (w 0x24002400783be 0x4cc0f6800709d2 0x400783770912 0xeac0bb80130006) (w 0xddc3f18018800b 0x7c006800103be 0x2112003c003000a 0xc002801f001a)))))) (q (q (q (w 0x2b1c57f8246801f 0x2614416898713e6 0x1a4c3b9877912d2 0x11dc00783711ce2) (w 0x4c00180050036 0x7c0068200801f 0x541bb84e9001e 0x1c00180050036)) (q (w 0x8cc26e40118012 0xddc274800f0022 0x1400d8007002a 0x1224004821b0006) (w 0xb0401d40078756 0xe401987ef14ea 0x241bb80170062 0x5400f800d0026))) (q (w 0x2c00384e903b2 0xc002801b0002 0xddc00b82008003 0x1c00f800d0002) (w 0x12241d58003000a 0x46 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h76 h95 h97 h107 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2525894 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3857,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z866 65) 82),Z1646,Z2691⟩,⟨⟨Z293,Z3956,Z293,Z293⟩,Z1074,(R u34 Z1910 34),Z2994⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1229,Z2076,Z3339⟩,⟨⟨Z717,(R Z4116 u107 107),Z717,Z717⟩,Z1412,Z2343,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3900,(R u1 Z101 1),(R u1 Z101 1)⟩,Z934,(R u34 (R Z1729 u2 2) 34),Z2756⟩,⟨⟨Z328,Z3973,Z328,Z328⟩,(R u82 Z1114 82),Z1958,(R u59 Z3075 59)⟩,⟨⟨Z518,Z4049,Z518,Z518⟩,Z1285,(R u98 Z2148 98),Z3451⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,(R Z1468 u31 31),Z2380,Z3697⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3918 u76 76),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z982 18),(R u34 Z1802 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z347,Z3993,Z347,Z347⟩,(R (R Z1179 u95 95) u119 119),Z2016,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z621,(R Z4068 u107 107),Z621,Z621⟩,(R u82 Z1325 82),Z2224,Z3498⟩,⟨⟨Z787,Z4160,Z787,Z787⟩,Z1507,(R Z2512 u51 51),Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3936 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1027,Z1852,Z2922⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1210,Z2045,(R u125 Z3210 125)⟩,⟨⟨Z650,Z4095,Z650,Z650⟩,Z1370,Z2281,Z3574⟩,⟨Z813,Z1540,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R (R Z1655 u95 95) u128 128),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z302,Z3960,Z302,Z302⟩,(R u18 Z1082 18),(R u34 Z1924 34),Z3007⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1233,(R (R Z2112 u97 97) u107 107),Z3378⟩,⟨⟨Z721,(R Z4121 u107 107),Z721,Z721⟩,Z1424,Z2356,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,Z951,(R u98 Z1739 98),Z2778⟩,⟨⟨Z332,Z3978,Z332,Z332⟩,(R u82 Z1121 82),(R (R Z1983 u47 47) u55 55),(R Z3097 u64 64)⟩,⟨⟨Z525,(R Z4054 u107 107),Z525,Z525⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3460⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4140,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3724⟩⟩,⟨⟨⟨Z194,(R Z3922 u76 76),Z194,Z194⟩,(R u18 Z986 18),(R u34 Z1813 34),Z2901⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,Z1184,Z2021,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z626,Z4072,Z626,Z626⟩,(R u82 Z1332 82),Z2230,Z3519⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,Z1515,(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1039,Z1875,(R u125 Z2943 125)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,Z1214,Z2052,Z3221⟩,⟨⟨Z658,(R Z4103 u107 107),Z658,Z658⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3594⟩,⟨Z823,Z1546,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),(R u125 Z2731 125)⟩,⟨⟨Z309,Z3964,Z309,Z309⟩,(R u18 Z1094 18),(R u98 Z1938 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,Z1247,(R u34 Z2125 34),Z3399⟩,⟨⟨Z735,Z4125,Z735,Z735⟩,Z1433,Z2367,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z962 115),Z1746,Z2793⟩,⟨⟨Z336,Z3982,Z336,Z336⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,(R u18 Z1303 18),(R u59 Z2173 59),Z3465⟩,⟨⟨Z779,Z4147,Z779,Z779⟩,(R u125 Z1492 125),Z2476,Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3926 u76 76),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z379,Z4002,Z379,Z379⟩,Z1190,Z2030,Z3177⟩,⟨⟨Z632,Z4077,Z632,Z632⟩,(R u59 Z1345 59),Z2240,Z3538⟩,⟨Z795,Z1528,(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨Z247,Z3945,Z247,Z247⟩,Z1052,Z1882,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4022,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,Z2056,Z3319⟩,⟨⟨Z669,Z4107,Z669,Z669⟩,Z1394,Z2331,Z3613⟩,⟨(R Z829 u76 76),Z1551,(R Z2670 u51 51),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3895 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R u34 Z1715 34),Z2745⟩,⟨⟨Z317,Z3969,Z317,Z317⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1265,(R u34 Z2134 34),Z3432⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4130,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R Z1446 u76 76),Z2371,Z3682⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u18 Z972 18),(R u115 Z1791 115),Z2802⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z588,Z4063,Z588,Z588⟩,(R u82 Z1316 82),(R u59 Z2186 59),Z3491⟩,⟨⟨Z783,Z4151,Z783,Z783⟩,Z1501,(R (R Z2485 u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3931 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),(R u98 Z1839 98),(R u59 Z2914 59)⟩,⟨⟨Z389,Z4009,Z389,Z389⟩,Z1197,Z2041,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,(R u59 Z1357 59),Z2266,Z3553⟩,⟨Z806,Z1534,(R u115 Z2623 115),Z3805⟩⟩,⟨⟨⟨Z276,(R Z3950 u107 107),Z276,Z276⟩,Z1064,Z1898,Z2972⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1225,Z2063,Z3327⟩,⟨⟨Z692,Z4112,Z692,Z692⟩,Z1404,Z2337,Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1629 u31 31) u64 64),(R u115 Z2680 115),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z890 18),Z1649,Z2699⟩,⟨⟨(R Z295 u66 66),Z3957,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1075,(R u34 Z1917 34),Z2995⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1230,Z2077,Z3341⟩,⟨⟨Z718,(R Z4117 u107 107),Z718,Z718⟩,Z1413,Z2344,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z941 u51 51),(R u98 Z1735 98),Z2757⟩,⟨⟨Z329,Z3974,Z329,Z329⟩,(R u82 Z1115 82),Z1962,(R u59 Z3079 59)⟩,⟨⟨Z519,Z4050,Z519,Z519⟩,Z1286,(R u98 Z2152 98),Z3452⟩,⟨⟨(R Z771 u95 95),Z4137,(R Z771 u95 95),(R Z771 u95 95)⟩,(R (R Z1469 u31 31) u61 61),Z2435,Z3716⟩⟩,⟨⟨⟨Z173,(R Z3919 u76 76),Z173,Z173⟩,(R u18 Z983 18),(R u34 Z1803 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z348,Z3994,Z348,Z348⟩,(R (R Z1180 u95 95) u119 119),Z2017,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,(R u82 Z1328 82),Z2227,Z3500⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1509,(R u115 Z2525 115),Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3937 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1032,Z1860,(R u59 Z2926 59)⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1211,Z2046,(R u125 Z3211 125)⟩,⟨⟨Z652,Z4097,Z652,Z652⟩,Z1375,(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨Z817,Z1541,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R (R Z1656 u95 95) u128 128),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z305,Z3961,Z305,Z305⟩,(R u18 Z1087 18),(R u98 Z1932 98),Z3016⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,Z1234,(R (R Z2114 u97 97) u107 107),Z3385⟩,⟨⟨Z722,(R Z4122 u107 107),Z722,Z722⟩,Z1425,Z2357,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z952 115),(R u98 Z1740 98),Z2781⟩,⟨⟨Z333,Z3979,Z333,Z333⟩,Z1126,(R (R Z1984 u47 47) u55 55),Z3111⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,(R u18 Z1296 18),(R u98 Z2160 98),Z3462⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4144,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1479,(R (R Z2460 u47 47) u64 64),Z3733⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3923 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z997 82),(R u34 Z1815 34),Z2904⟩,⟨⟨Z374,Z3998,Z374,Z374⟩,Z1186,Z2025,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,(R u82 Z1334 82),Z2233,Z3521⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,Z1516,(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1043,Z1877,(R u125 Z2945 125)⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2053,(R Z3229 u128 128)⟩,⟨⟨Z659,Z4104,Z659,Z659⟩,(R Z1391 u123 123),(R Z2324 u111 111),Z3595⟩,⟨(R Z824 u76 76),Z1548,Z2647,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),Z2732⟩,⟨⟨Z310,Z3965,Z310,Z310⟩,(R u18 Z1095 18),(R u98 Z1942 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z492,Z4041,Z492,Z492⟩,Z1259,(R u34 Z2126 34),Z3417⟩,⟨⟨(R Z746 u47 47),Z4126,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1438,Z2368,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z963 115),Z1764,Z2794⟩,⟨⟨Z340,Z3983,Z340,Z340⟩,(R Z1152 u55 55),(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z555,Z4060,Z555,Z555⟩,(R u18 Z1305 18),(R u59 Z2178 59),Z3467⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,(R u125 Z1493 125),Z2479,Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3928 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z384,Z4003,Z384,Z384⟩,Z1191,Z2031,Z3197⟩,⟨⟨Z633,Z4078,Z633,Z633⟩,(R u59 Z1350 59),Z2241,Z3540⟩,⟨Z796,Z1529,(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3946,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1053,Z1892,Z2965⟩,⟨⟨(R u1 Z420 1),(R Z4023 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1222,Z2057,Z3321⟩,⟨⟨Z670,Z4109,Z670,Z670⟩,Z1399,Z2332,Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),Z1606,(R Z2671 u51 51),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3896,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1716 34),(R Z2749 u119 119)⟩,⟨⟨Z318,(R Z3970 u107 107),Z318,Z318⟩,(R u82 Z1108 82),(R u98 Z1949 98),Z3071⟩,⟨⟨Z513,Z4046,Z513,Z513⟩,Z1273,(R u34 Z2135 34),Z3434⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4131,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1447,Z2374,Z3684⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,(R u18 Z973 18),(R (R Z1794 u97 97) u107 107),Z2804⟩,⟨⟨Z344,Z3987,Z344,Z344⟩,Z1161,Z2011,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,(R u82 Z1319 82),(R u59 Z2190 59),Z3493⟩,⟨⟨Z784,Z4152,Z784,Z784⟩,Z1502,(R (R Z2486 u111 111) u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3932 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),(R u98 Z1840 98),(R u59 Z2915 59)⟩,⟨⟨Z395,Z4010,Z395,Z395⟩,Z1199,Z2042,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z646,Z4085,Z646,Z646⟩,(R u59 Z1361 59),(R (R Z2271 u76 76) u107 107),Z3559⟩,⟨Z807,Z1536,(R u115 Z2624 115),Z3806⟩⟩,⟨⟨⟨Z277,Z3951,Z277,Z277⟩,Z1065,(R Z1903 u97 97),Z2978⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,Z2064,Z3328⟩,⟨⟨Z694,Z4113,Z694,Z694⟩,Z1406,Z2339,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1630 u31 31) u64 64),(R u115 Z2681 115),Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z891 18),(R Z1653 u95 95),Z2700⟩,⟨⟨(R Z296 u66 66),Z3958,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,(R u34 Z1918 34),Z3003⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,Z2088,Z3351⟩,⟨⟨Z719,(R Z4119 u107 107),Z719,Z719⟩,Z1418,Z2345,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,Z948,(R u98 Z1736 98),Z2762⟩,⟨⟨Z330,Z3976,Z330,Z330⟩,(R u82 Z1119 82),(R (R Z1979 u47 47) u55 55),(R u59 Z3080 59)⟩,⟨⟨Z521,Z4051,Z521,Z521⟩,Z1288,(R u98 Z2154 98),Z3456⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4138,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z3920 u76 76),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u18 Z984 18),(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z349,(R Z3995 u107 107),Z349,Z349⟩,(R (R Z1181 u95 95) u119 119),Z2019,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z624,Z4070,Z624,Z624⟩,(R u82 Z1329 82),Z2228,Z3505⟩,⟨⟨Z789,Z4162,Z789,Z789⟩,Z1510,(R Z2539 u97 97),Z3767⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3938 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1037,Z1866,(R u59 Z2927 59)⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1212,Z2047,(R u125 Z3212 125)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨Z818,Z1542,(R (R u115 Z2644 115) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R (R Z1657 u95 95) u128 128),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z306,Z3962,Z306,Z306⟩,(R u18 Z1089 18),(R u98 Z1936 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1235,Z2117,Z3388⟩,⟨⟨Z723,(R Z4123 u107 107),Z723,Z723⟩,Z1427,Z2358,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3907 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z960,(R u98 Z1742 98),Z2782⟩,⟨⟨Z334,Z3980,Z334,Z334⟩,Z1129,Z1985,Z3112⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3463⟩,⟨⟨Z777,Z4145,Z777,Z777⟩,(R u125 Z1480 125),(R Z2461 u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3924 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z998 82),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z377,Z3999,Z377,Z377⟩,Z1187,Z2027,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z630,Z4075,Z630,Z630⟩,Z1337,Z2235,Z3527⟩,⟨⟨Z793,Z4166,Z793,Z793⟩,Z1525,(R u34 (R u18 Z2560 18) 34),Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,Z1880,Z2947⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1216,Z2054,Z3317⟩,⟨⟨Z660,Z4105,Z660,Z660⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3596⟩,⟨(R Z825 u76 76),Z1549,Z2665,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3879,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),(R u125 Z2734 125)⟩,⟨⟨Z314,Z3966,Z314,Z314⟩,Z1100,(R u98 Z1943 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,Z1262,(R u34 Z2131 34),Z3424⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4128,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1441 u76 76),Z2369,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z964,(R Z1769 u51 51),Z2795⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4061,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R u18 Z1306 18),(R u59 Z2180 59),Z3488⟩,⟨⟨Z781,Z4149,Z781,Z781⟩,(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3929 u76 76) u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R u98 Z1837 98),(R Z2911 u128 128)⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,Z1192,Z2039,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z634,Z4079,Z634,Z634⟩,(R u59 Z1351 59),Z2242,Z3542⟩,⟨Z797,Z1530,(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3947,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1057,Z1893,Z2966⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,Z2059,Z3323⟩,⟨⟨Z671,Z4110,Z671,Z671⟩,Z1400,Z2333,Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),Z1617,(R u115 Z2678 115),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R u34 Z1719 34),Z2753⟩,⟨⟨Z320,Z3971,Z320,Z320⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R u59 Z3073 59)⟩,⟨⟨Z516,Z4047,Z516,Z516⟩,Z1274,(R u34 Z2137 34),Z3439⟩,⟨⟨Z751,Z4132,Z751,Z751⟩,Z1453,Z2375,Z3686⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,(R u18 Z974 18),Z1799,Z2805⟩,⟨⟨Z345,Z3988,Z345,Z345⟩,Z1167,Z2013,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z591,Z4065,Z591,Z591⟩,(R u82 Z1322 82),(R Z2192 u47 47),Z3495⟩,⟨⟨Z785,Z4158,Z785,Z785⟩,Z1503,(R Z2487 u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3933 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,(R u98 Z1841 98),(R u59 Z2916 59)⟩,⟨⟨Z399,Z4011,Z399,Z399⟩,Z1200,Z2043,(R u125 Z3208 125)⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,(R Z1362 u31 31),(R (R Z2273 u76 76) u107 107),Z3560⟩,⟨Z811,Z1538,(R u115 Z2630 115),Z3808⟩⟩,⟨⟨⟨Z281,Z3952,Z281,Z281⟩,Z1070,Z1905,Z2989⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2065,Z3335⟩,⟨⟨Z695,(R Z4114 u107 107),Z695,Z695⟩,Z1407,Z2341,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1631 u31 31) u64 64),(R u115 Z2682 115),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3866,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1654 u95 95) u128 128),Z2710⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R u18 Z1081 18),(R u34 Z1923 34),Z3004⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1232,Z2100,Z3375⟩,⟨⟨Z720,(R Z4120 u107 107),Z720,Z720⟩,Z1421,Z2348,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z950 115),(R u98 Z1737 98),Z2776⟩,⟨⟨Z331,Z3977,Z331,Z331⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),(R u59 Z3081 59)⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3458⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4139,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3721⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3921 u76 76),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z985 18),(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z352,(R Z3996 u107 107),Z352,Z352⟩,Z1182,Z2020,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z625,Z4071,Z625,Z625⟩,(R u82 Z1331 82),Z2229,Z3517⟩,⟨⟨Z790,Z4163,Z790,Z790⟩,Z1513,Z2541,Z3771⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3939 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1038,Z1874,(R u59 Z2928 59)⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,Z1213,Z2051,(R u125 Z3213 125)⟩,⟨⟨Z657,Z4101,Z657,Z657⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨Z819,Z1545,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z308,Z3963,Z308,Z308⟩,(R u18 Z1093 18),(R u98 Z1937 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z484 u2 2),(R Z4039 u107 107),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1236,(R u34 Z2122 34),Z3395⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1429,Z2359,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u115 Z961 115),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783⟩,⟨⟨Z335,Z3981,Z335,Z335⟩,Z1135,Z1991,Z3117⟩,⟨⟨Z536,Z4057,Z536,Z536⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3464⟩,⟨⟨Z778,Z4146,Z778,Z778⟩,(R u125 Z1491 125),Z2472,Z3738⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3925 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z999 82),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z378,Z4000,Z378,Z378⟩,Z1189,Z2028,(R u125 Z3175 125)⟩,⟨⟨Z631,Z4076,Z631,Z631⟩,Z1341,Z2236,Z3536⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1527,(R u34 (R u18 Z2561 18) 34),Z3794⟩⟩,⟨⟨⟨Z244,Z3944,Z244,Z244⟩,Z1051,Z1881,(R u125 Z2956 125)⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1217,Z2055,Z3318⟩,⟨⟨Z666,Z4106,Z666,Z666⟩,(R (R Z1393 u95 95) u123 123),Z2330,Z3602⟩,⟨(R Z828 u76 76),Z1550,Z2666,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u82 Z912 82),(R u34 Z1714 34),(R u125 Z2744 125)⟩,⟨⟨Z315,Z3967,Z315,Z315⟩,(R u82 Z1103 82),(R u98 Z1944 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4043,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1264,(R u34 Z2132 34),Z3427⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4129,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R Z1444 u76 76),Z2370,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u115 Z1778 115),Z2800⟩,⟨⟨Z342,Z3985,Z342,Z342⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R Z3121 u123 123)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4062,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,(R u18 Z1308 18),(R u59 Z2184 59),Z3489⟩,⟨⟨Z782,Z4150,Z782,Z782⟩,Z1500,(R (R Z2484 u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3930 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u98 Z1838 98),Z2912⟩,⟨⟨Z388,Z4008,Z388,Z388⟩,Z1196,Z2040,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z643,(R Z4081 u107 107),Z643,Z643⟩,(R u59 Z1356 59),Z2261,Z3543⟩,⟨Z805,Z1532,(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩,⟨⟨⟨Z275,Z3949,Z275,Z275⟩,Z1063,Z1894,Z2971⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,Z2060,Z3325⟩,⟨⟨Z681,Z4111,Z681,Z681⟩,Z1401,Z2335,Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1628 u31 31) u64 64),(R u115 Z2679 115),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3899,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,(R u34 Z1720 34),Z2755⟩,⟨⟨Z322,Z3972,Z322,Z322⟩,(R u82 Z1113 82),Z1955,(R u59 Z3074 59)⟩,⟨⟨Z517,Z4048,Z517,Z517⟩,Z1277,(R u98 Z2145 98),Z3446⟩,⟨⟨Z755,Z4134,Z755,Z755⟩,Z1455,Z2376,Z3688⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,(R u18 Z981 18),(R u34 Z1801 34),Z2859⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,(R (R Z1177 u95 95) u119 119),Z2014,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,(R u82 Z1323 82),Z2223,Z3496⟩,⟨⟨Z786,Z4159,Z786,Z786⟩,Z1504,Z2488,Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3935 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,Z1850,Z2921⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,Z1202,Z2044,(R u125 Z3209 125)⟩,⟨⟨Z648,Z4093,Z648,Z648⟩,Z1369,Z2276,Z3561⟩,⟨Z812,Z1539,(R u115 Z2636 115),Z3809⟩⟩,⟨⟨⟨Z287,Z3954,Z287,Z287⟩,Z1072,(R u34 Z1906 34),Z2992⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,Z2068,Z3337⟩,⟨⟨Z707,(R Z4115 u107 107),Z707,Z707⟩,Z1411,Z2342,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),Z1643,Z2690,Z3856⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
