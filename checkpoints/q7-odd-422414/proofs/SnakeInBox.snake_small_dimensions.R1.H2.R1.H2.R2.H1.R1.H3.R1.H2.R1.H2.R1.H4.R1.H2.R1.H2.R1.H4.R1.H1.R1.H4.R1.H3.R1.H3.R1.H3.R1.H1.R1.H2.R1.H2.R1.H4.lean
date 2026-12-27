import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2512264 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 15906349229) (lf 14564368595) (lf 3342667)) (node (lf 1269909) (lf 828762948696850582) (lf 121510733455517) (lf 3391869)) (node (lf 102815008792731) (lf 35738222010401) (lf 1062978719843958954) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3457297) (lf 786496))) (node (node (lf 1006739467) (lf 96768768688294) (lf 118761685926086) (lf 3440987)) (node (lf 99516339658901) (lf 66524816023593) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 1876173) (lf 647215) (lf 786467)) (node (lf 127005875364007) (lf 5436465227) (lf 3522847) (lf 119860592590926))) (node (node (lf 112161730035853) (lf 11879702673) (lf 66526963769417) (lf 3178857)) (node (lf 14429659287) (lf 1414163272302936090) (lf 6913024039) (lf 113259898847256)) (node (lf 87421510402190) (lf 5973286983) (lf 8389599349) (lf 128654538260526)) (node (lf 15637815465) (lf 53331750412365) (lf 3195187) (lf 14630518874))) (node (node (lf 95668115996815) (lf 4094107701) (lf 120960977551514) (lf 3482023)) (node (lf 119309428007049) (lf 33539064438813) (lf 15638257833) (lf 113260167282716)) (node (lf 35736342700049) (lf 15638012041) (lf 3187075) (lf 12482773050)) (node (lf 1417261) (lf 6107603027) (lf 3375425) (lf 15705350250)))) (node (node (node (lf 2617368583) (lf 3288719403) (lf 14564368533) (lf 3244369)) (node (lf 1466519) (lf 101167352037526) (lf 121510666272924) (lf 3506557)) (node (lf 120409073885339) (lf 1441187618644951072) (lf 68726792478765) (lf 15369224222)) (node (lf 1482925) (lf 7315529805) (lf 3375385) (lf 15704342592))) (node (node (lf 5033287691) (lf 96218677297294) (lf 118761685827734) (lf 3318163)) (node (lf 17044108140551) (lf 94300641436780481642561560) (lf 860261) (lf 9664503824)) (node (lf 8117414155484147122316) (lf 43435608825863) (lf 1941681) (lf 1015843)) (node (lf 1384489) (lf 5302214671) (lf 3260709) (lf 126457662455886))) (node (node (lf 25840603766799) (lf 32439284441139) (lf 119311441666201) (lf 3342697)) (node (lf 12282224791) (lf 102816351084699) (lf 128108608413863) (lf 15369175064)) (node (lf 53328528793629) (lf 5436416009) (lf 68727597867093) (lf 12214337590)) (node (lf 8560118009301034123400) (lf 53331750363153) (lf 3424567) (lf 128657491050586))) (node (node (lf 113261375897743) (lf 12685058227) (lf 53332555817037) (lf 3506547)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 7315742795) (lf 15369207836)) (node (lf 88521357631641) (lf 58829979639883) (lf 3293443) (lf 119859250413626)) (node (lf 3288702989) (lf 14430150867) (lf 3506497) (lf 1876092)))) (node (node (node (lf 79187223900077411688054791) (lf 3154468903) (lf 1540279456911474758) (lf 3342675)) (node (lf 1728691) (lf 66524279136309) (lf 53332287299617) (lf 85771570872336)) (node (lf 14698373275) (lf 811075) (lf 15906726061) (lf 10604216350)) (node (lf 1368103) (lf 7315496973) (lf 3375389) (lf 14362001475))) (node (node (lf 15944059559947) (lf 35737416622097) (lf 66526426882133) (lf 3490145)) (node (lf 47832447000599) (lf 101717040857240) (lf 1908965) (lf 9664692240)) (node (lf 1288047087694594070) (lf 127008023060679) (lf 129757943038128) (lf 11677491246)) (node (lf 7046832169) (lf 114912858300559) (lf 3309863) (lf 119861129461846))) (node (node (lf 43432789794827) (lf 11289668611578937106466) (lf 1558296054712647754) (lf 3309933)) (node (lf 1253401) (lf 103366643761306) (lf 1044962122311188646) (lf 10201563160)) (node (lf 35736342749201) (lf 14564270279) (lf 1693419988130136120) (lf 119858981978166)) (node (lf 90068884532266470469812234) (lf 14027448521) (lf 3359035) (lf 1876064))) (node (node (lf 79724190736521) (lf 1499191) (lf 68725718605901) (lf 3408249)) (node (lf 50029859676187) (lf 68723570745373) (lf 7181459499) (lf 10469998620)) (node (lf 88521290514576) (lf 120410416455883) (lf 3449251) (lf 126456320278586)) (node (lf 90673421238059478307651596) (lf 1744981) (lf 3195205) (lf 15704457322)))) (node (node (node (lf 110511187435657) (lf 97318524510375) (lf 1540278906820018198) (lf 3490135)) (node (lf 10537345173) (lf 66524279136297) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 876623) (lf 524323)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 3359007) (lf 15704342595))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 66526426882121) (lf 3228003)) (node (lf 47832446984199) (lf 33539064422427) (lf 57731273482279) (lf 100065759117336)) (node (lf 88521357615255) (lf 126458200129735) (lf 203417436569682) (lf 11677728814)) (node (lf 12416524455) (lf 114363102478478) (lf 3457325) (lf 126458199326806))) (node (node (lf 96217938927759) (lf 12550856883) (lf 121510733439179) (lf 3244399)) (node (lf 84628054252200188107210760) (lf 35738222026797) (lf 66527500755017) (lf 100066027552796)) (node (lf 53328528777241) (lf 15638077641) (lf 1711436585663037500) (lf 126456051843126)) (node (lf 129205167055019) (lf 14027399313) (lf 3506491) (lf 1015904))) (node (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 68725987057741) (lf 3539321)) (node (lf 50031738740763) (lf 103916332548268) (lf 130307900137643) (lf 102265185058846)) (node (lf 417827) (lf 119860593524939) (lf 3522823) (lf 548928)) (node (lf 15906218155) (lf 7852466261) (lf 3342661) (lf 15906218155))))) (node (node (node (node (lf 1006706695) (lf 8707709976289488486540) (lf 14832804051) (lf 3359055)) (node (lf 1466517) (lf 101167352135846) (lf 121510733389981) (lf 3416479)) (node (lf 120407194837147) (lf 1441187618913452080) (lf 129758144315562) (lf 119857371365406)) (node (lf 1417385) (lf 5436448843) (lf 3178773) (lf 827456))) (node (node (lf 2885787659) (lf 792729753094504590) (lf 972895731106496662) (lf 3490139)) (node (lf 117108525703317) (lf 66524816023577) (lf 15436906723) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 1648375744579616814) (lf 15435874339)) (node (lf 100067236446375) (lf 5436465223) (lf 3178789) (lf 13825212494))) (node (node (lf 1171471) (lf 11879686289) (lf 66526963769369) (lf 3211625)) (node (lf 100615985504407) (lf 1414162721943142426) (lf 13208337187768711561254) (lf 117657945423896)) (node (lf 1318945) (lf 7047028807) (lf 8121131093) (lf 11677925422)) (node (lf 12416524425) (lf 53331750412361) (lf 3277107) (lf 14630559834))) (node (node (lf 113260302041231) (lf 3825639445) (lf 120410617757850) (lf 3359091)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 1049465172316979368) (lf 117658213859356)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 3195139) (lf 12482797626)) (node (lf 3288703019) (lf 6107619411) (lf 3408193) (lf 983141)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 14832803989) (lf 3162451)) (node (lf 1728663) (lf 100617260679318) (lf 121510263619740) (lf 3539325)) (node (lf 12550660251) (lf 581699) (lf 68726792233005) (lf 126454441230366)) (node (lf 1876141) (lf 5436448781) (lf 3490073) (lf 983104))) (node (node (lf 2885902347) (lf 1450033) (lf 118211594469526) (lf 3375457)) (node (lf 30238650343447) (lf 101717107974297) (lf 893029) (lf 15369109520)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 1908945) (lf 100067235512366)) (node (lf 3288670247) (lf 5302181903) (lf 3309861) (lf 128656685744206))) (node (node (lf 43432789811215) (lf 3691421747) (lf 119311374647496) (lf 3359083)) (node (lf 14429708439) (lf 846779546229620890) (lf 127008828350631) (lf 126454038577176)) (node (lf 18144022437905) (lf 7047159881) (lf 66528305946681) (lf 12214362166)) (node (lf 1400875) (lf 12396576851988690042896) (lf 3506487) (lf 14630715482))) (node (node (lf 1187857) (lf 12685090997) (lf 68725987057755) (lf 3539315)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 7315742763) (lf 126454307012636)) (node (lf 88521357631633) (lf 50033081278475) (lf 3326211) (lf 12483035194)) (node (lf 7315267629) (lf 14698586323) (lf 3522881) (lf 128658296356966)))) (node (node (node (lf 9740205152083120300038) (lf 3154468879) (lf 12617969311018801217558) (lf 3359063)) (node (lf 945853788618670228) (lf 35737953558569) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 981886983952629915) (lf 630857) (lf 130307900154029) (lf 11677319203)) (node (lf 30239724216359) (lf 14027432139) (lf 3391773) (lf 14630469699))) (node (node (lf 24740957921293) (lf 35737416605713) (lf 53332287348809) (lf 3514795)) (node (lf 30238650327047) (lf 101717040758936) (lf 1941733) (lf 85772107743256)) (node (lf 1288047087694594062) (lf 127008023109831) (lf 7852548147) (lf 113261375242286)) (node (lf 3825541129) (lf 114912858267791) (lf 3244331) (lf 14362083414))) (node (node (lf 25840603750407) (lf 102816619602099) (lf 1558296054712647706) (lf 3342701)) (node (lf 48929945346057) (lf 102816283967642) (lf 127558852591782) (lf 86871887822876)) (node (lf 53328528793617) (lf 15638012103) (lf 1693419987324829752) (lf 12214599734)) (node (lf 102816082665643) (lf 114912858284177) (lf 3391803) (lf 15435874400))) (node (node (lf 114908697059465) (lf 31339772796951) (lf 68725718605853) (lf 3424633)) (node (lf 50031738724379) (lf 95509714830349899516968988) (lf 13355929156955920744490) (lf 10603487262)) (node (lf 88521156264080) (lf 129206509478091) (lf 3514795) (lf 128655343566906)) (node (lf 11879686315) (lf 6241820755) (lf 3227973) (lf 15704490090)))) (node (node (node (lf 110512261243017) (lf 97318524510351) (lf 119311441748167) (lf 3539287)) (node (lf 12147957909) (lf 66524279136281) (lf 12986944727638820388896) (lf 102264245534736)) (node (lf 103914654638229) (lf 1745097) (lf 876591) (lf 13825064995)) (node (lf 100617059377319) (lf 15906611405) (lf 3408159) (lf 983107))) (node (node (lf 112710479126669) (lf 11879702701) (lf 66526426882073) (lf 3309923)) (node (lf 10256777044238889312262) (lf 32439015923739) (lf 7047274567) (lf 102264782405656)) (node (lf 87971601793174) (lf 126458200178887) (lf 203417436569650) (lf 11677769774)) (node (lf 11342766217) (lf 114363102445710) (lf 3359023) (lf 128657222615126))) (node (node (lf 113810124972175) (lf 1482805) (lf 120960977617098) (lf 3285391)) (node (lf 84628054252200188107194376) (lf 35738222026781) (lf 66527500754985) (lf 102265050841116)) (node (lf 35736342732817) (lf 14027399305) (lf 1711436585662906428) (lf 128655075131446)) (node (lf 102266259734699) (lf 941365585509941392) (lf 3522875) (lf 15435874405))) (node (node (lf 7674638256168252850312) (lf 1396146674501730326) (lf 53332555702301) (lf 3187075)) (node (lf 10404224882845128286218) (lf 103916332482716) (lf 129207851638955) (lf 10603724830)) (node (lf 811043) (lf 128656686547147) (lf 3211529) (lf 13825065024)) (node (lf 12685025453) (lf 5973385237) (lf 3162439) (lf 12685025453))))) (node (node (node (node (lf 2617319431) (lf 1433647) (lf 14832836821) (lf 3457359)) (node (lf 1728661) (lf 101167352135830) (lf 121510666338508) (lf 3441021)) (node (lf 12550643867) (lf 1441187618913452064) (lf 129207784521898) (lf 10603986974)) (node (lf 1482921) (lf 7315497035) (lf 3277077) (lf 1876032))) (node (node (lf 1812062219) (lf 96768768688270) (lf 118761685926038) (lf 3539291)) (node (lf 954862087519273109) (lf 94298575369917379513745432) (lf 15705342179) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1941737) (lf 15704342563)) (node (lf 126455515512999) (lf 5436465167) (lf 3195173) (lf 13825253454))) (node (node (lf 17043571204107) (lf 11879653521) (lf 66526426767385) (lf 3228009)) (node (lf 118208171548823) (lf 103916399648939) (lf 128108608643271) (lf 119856968712216)) (node (lf 18144022470681) (lf 5973352521) (lf 8121131061) (lf 11677958190)) (node (lf 15637881001) (lf 53331750412305) (lf 3359031) (lf 15369715802))) (node (node (lf 113261375783055) (lf 7852204085) (lf 1810525) (lf 3391859)) (node (lf 7969714099905612644488) (lf 68723570860061) (lf 1925227) (lf 119857237147676)) (node (lf 53330676293657) (lf 1663051) (lf 3227907) (lf 113262180548666)) (node (lf 3020251149) (lf 12470404365078758056002) (lf 3440961) (lf 1876088)))) (node (node (node (lf 2617434119) (lf 3288719399) (lf 1761367) (lf 3277139)) (node (lf 1466523) (lf 1515577) (lf 53332555800657) (lf 3383707)) (node (lf 14698143899) (lf 614467) (lf 13429720636300764741676) (lf 128653464518686)) (node (lf 1876149) (lf 7315628109) (lf 3522841) (lf 1015872))) (node (node (lf 5033385995) (lf 35737416622125) (lf 1777753) (lf 3408225)) (node (lf 47830836387863) (lf 101717107875993) (lf 958565) (lf 126453501706256)) (node (lf 1302559) (lf 118211393167559) (lf 1908913) (lf 102266258800686)) (node (lf 3825541159) (lf 12322785372643846045710) (lf 3326245) (lf 13825409102))) (node (node (lf 43433863553039) (lf 3959857203) (lf 119311240331416) (lf 3178861)) (node (lf 14429905047) (lf 103366643826858) (lf 127558852821190) (lf 128653061865496)) (node (lf 35736342749209) (lf 7047028745) (lf 1693419988130267224) (lf 113261912113206)) (node (lf 58827831894059) (lf 14027448525) (lf 3522871) (lf 14630748250))) (node (node (lf 82209907429036952849072140) (lf 12685058197) (lf 53332555816989) (lf 3252619)) (node (lf 1269787) (lf 68723839311901) (lf 59930565173323) (lf 128653330300956)) (node (lf 88521357598865) (lf 58829979607051) (lf 3350935) (lf 12483076154)) (node (lf 7315365933) (lf 14698602707) (lf 3547567) (lf 15436021862)))) (node (node (node (lf 9740205152083657228297) (lf 3154436111) (lf 1540279456911474710) (lf 3408215)) (node (lf 1243039680132481045) (lf 35737953558553) (lf 1585320401323098144) (lf 9663963152)) (node (lf 1286173) (lf 696397) (lf 1067481769849749676) (lf 12214255651)) (node (lf 56628540153895) (lf 14832738507) (lf 3490077) (lf 786499))) (node (node (lf 42333143965709) (lf 35737416572945) (lf 66526963769431) (lf 3539297)) (node (lf 47830836371463) (lf 101716906541208) (lf 1892455) (lf 86871619387416)) (node (lf 1288047087694561294) (lf 117661570236615) (lf 7852417075) (lf 117659421818926)) (node (lf 7046897705) (lf 113813078204559) (lf 3309867) (lf 14362124374))) (node (node (lf 43432789794823) (lf 12282405043) (lf 1558296054712582170) (lf 3162479)) (node (lf 48932092846101) (lf 1548349) (lf 127008761233574) (lf 10469269532)) (node (lf 53330676293663) (lf 13490512009) (lf 68727329235005) (lf 12214640694)) (node (lf 129204361732267) (lf 14027448465) (lf 3440955) (lf 15704342624))) (node (node (lf 7674566190327676371080) (lf 30239992635415) (lf 68725987057749) (lf 3449251)) (node (lf 32437673615371) (lf 103916399665309) (lf 130307900334283) (lf 95668115193886)) (node (lf 319523) (lf 129207314784459) (lf 3547567) (lf 12483231802)) (node (lf 12684992683) (lf 7852433491) (lf 3260741) (lf 1015928)))) (node (node (node (lf 109962438246537) (lf 97318524477583) (lf 119311441649815) (lf 3359067)) (node (lf 14295441557) (lf 66524816023605) (lf 1859683) (lf 9664200720)) (node (lf 121508719763613) (lf 1876169) (lf 843855) (lf 14362001443)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 3440927) (lf 1015875))) (node (node (lf 94568470151309) (lf 97318524493969) (lf 66526963769429) (lf 3342691)) (node (lf 10671562903) (lf 1414163272303001642) (lf 7047274535) (lf 10201071640)) (node (lf 87971601793166) (lf 1646665) (lf 203417436438578) (lf 15369355310)) (node (lf 15637749927) (lf 113813011087502) (lf 3522863) (lf 14362280022))) (node (node (lf 113811198713999) (lf 4094074931) (lf 990912328639266970) (lf 3309935)) (node (lf 119307817394325) (lf 68723839311931) (lf 13282128667113555558440) (lf 10469507100)) (node (lf 53328528777233) (lf 15638143177) (lf 1711436585126035516) (lf 12214796342)) (node (lf 128654538801323) (lf 1728595) (lf 3309885) (lf 15436914790))) (node (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 68725987057693) (lf 3219847)) (node (lf 10404369013426366930954) (lf 103915929829532) (lf 129758144512202) (lf 10603749406)) (node (lf 368675) (lf 128657491853515) (lf 3293449) (lf 14362001472)) (node (lf 15906250925) (lf 6241820693) (lf 3342663) (lf 15906250925))))) (node (node (node (node (lf 1543626759) (lf 26941189349415) (lf 16443449557) (lf 3539279)) (node (lf 1269911) (lf 828762948696850582) (lf 121510666338460) (lf 3473789)) (node (lf 14698127515) (lf 1441187618913386528) (lf 1941613) (lf 10604027934)) (node (lf 1876137) (lf 6241787981) (lf 3211543) (lf 15435874368))) (node (node (lf 2885804043) (lf 96768768655502) (lf 972895731106496662) (lf 3244381)) (node (lf 1237015) (lf 94300641405253634983526424) (lf 827491) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 1941713) (lf 983075)) (node (lf 126456052383911) (lf 5302214727) (lf 3227941) (lf 15369617486))) (node (node (lf 17043571204103) (lf 1466419) (lf 119311441764505) (lf 3309929)) (node (lf 118209782161559) (lf 103916399583387) (lf 128108608643239) (lf 10201333784)) (node (lf 35736342749213) (lf 7047094345) (lf 8389566517) (lf 102266795671606)) (node (lf 15637749897) (lf 53331750395921) (lf 3408183) (lf 126458467762266))) (node (node (lf 927837191354318991) (lf 12416622771) (lf 53332555817045) (lf 3424627)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 7315742819) (lf 10469769244)) (node (lf 53330676293649) (lf 50033081294923) (lf 3260675) (lf 117660227125306)) (node (lf 7315234859) (lf 120410953392339) (lf 3473729) (lf 1015909)))) (node (node (node (lf 4764917767) (lf 3288719375) (lf 48934106587159) (lf 3293523)) (node (lf 1728667) (lf 35737953558581) (lf 53332555735073) (lf 83572547584016)) (node (lf 120409073901723) (lf 680003) (lf 15906726093) (lf 10604183582)) (node (lf 125356406571176) (lf 6241755149) (lf 3244315) (lf 13825065027))) (node (node (lf 5033517067) (lf 35737416622121) (lf 53332287348821) (lf 3440993)) (node (lf 30238247673863) (lf 101717040857256) (lf 1876195) (lf 9664659472)) (node (lf 17044242358287) (lf 127007486189767) (lf 1712305) (lf 11677466670)) (node (lf 3825606697) (lf 114912858300615) (lf 3162407) (lf 13825441870))) (node (node (lf 25840603750411) (lf 3959873587) (lf 1794139) (lf 3244397)) (node (lf 118209782210711) (lf 103366643826842) (lf 127558852821158) (lf 10201530392)) (node (lf 53328528793625) (lf 14027399367) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 90068884478223274941366282) (lf 114912858316945) (lf 3211577) (lf 827488))) (node (node (lf 82209907429036952849072136) (lf 9002857885867424759956) (lf 68725718605909) (lf 3375481)) (node (lf 32437673631771) (lf 68723570810909) (lf 7181459531) (lf 10469965852)) (node (lf 88521223381137) (lf 99740291179273090748661770) (lf 3416479) (lf 15369453626)) (node (lf 7315234829) (lf 119861130461395) (lf 3178821) (lf 15436054630)))) (node (node (node (lf 92919001391241) (lf 11142049619144025096206) (lf 1540279456911376406) (lf 3424599)) (node (lf 1243039680132513813) (lf 66524816023607) (lf 1585320401323032608) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 876647) (lf 12482723875)) (node (lf 30239724199943) (lf 15906480331) (lf 3522845) (lf 15435874371))) (node (node (lf 9887797121271134789642) (lf 11215841098488869093392) (lf 53332287348761) (lf 3162467)) (node (lf 47832447049751) (lf 1531963) (lf 7047274595) (lf 95667712540696)) (node (lf 1288046537603203086) (lf 126457663258823) (lf 6644457523) (lf 119858445107246)) (node (lf 11879653543) (lf 114363102478534) (lf 3326251) (lf 15369683030))) (node (node (lf 43433863667727) (lf 12550840499) (lf 1558295504352788506) (lf 3211631)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 1908841) (lf 95667980976156)) (node (lf 35736342732825) (lf 14564335817) (lf 1711436585663037532) (lf 15369420854)) (node (lf 129205167038635) (lf 14027432081) (lf 3473723) (lf 983136))) (node (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 53332555767837) (lf 3506553)) (node (lf 50029859659787) (lf 103916399599773) (lf 130307900334251) (lf 100066161770526)) (node (lf 352291) (lf 129207314800843) (lf 3383707) (lf 12483264570)) (node (lf 11611234445) (lf 6241853525) (lf 3293509) (lf 11611234445)))) (node (node (node (lf 109962438312073) (lf 96218744414351) (lf 118211661586583) (lf 3391835)) (node (lf 12147990677) (lf 35737953443865) (lf 7181492323) (lf 9664225296)) (node (lf 121508719730829) (lf 1745101) (lf 843823) (lf 14630469667)) (node (lf 127005875314855) (lf 1695823) (lf 3490079) (lf 117661569302606))) (node (node (lf 112161729937549) (lf 11879702697) (lf 66526426865689) (lf 3359079)) (node (lf 12282175639) (lf 1414163272303001626) (lf 6913024071) (lf 10201096216)) (node (lf 87971601760398) (lf 5436416071) (lf 203416228479026) (lf 126455514972206)) (node (lf 12416589993) (lf 1712209) (lf 3211569) (lf 14362312790))) (node (node (lf 113811198828687) (lf 7852171315) (lf 120960977617050) (lf 3342703)) (node (lf 119309428072601) (lf 68723570860085) (lf 15638257865) (lf 10469531676)) (node (lf 53330676293661) (lf 14564270217) (lf 3162371) (lf 12214829110)) (node (lf 128655344107691) (lf 5839167571) (lf 3350935) (lf 15704342629))) (node (node (lf 1237141) (lf 101717107957927) (lf 105180088500219139439820828) (lf 3375485)) (node (lf 10671595675) (lf 35738222010417) (lf 129758144512170) (lf 113260301500446)) (node (lf 368681) (lf 128657491869899) (lf 3178765) (lf 14630469696)) (node (lf 12684992653) (lf 7852433429) (lf 3162443) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee23fbc3570645 0x18fa3fcc3bd069e 0x1a342cc463f8d1a 0x4c43fdc5e10b33) (w 0x1ffe22186ca8ffb 0xc1a400c68d0bc1 0x3e409848038ff6 0x201e1e783b8900b)) (q (w 0x15d42f5480980ba 0x1f4a405c3090bd7 0x17a23ffc7ed0ffe 0x20362cf83090ae6) (w 0x1794407c6750ce5 0x204e07c876a9023 0x16ea40ac4490645 0x19d431745bb8d1a))) (q (q (w 0x126440cc673102f 0x126240ec5511037 0x1664315481f82aa 0x208e346866e9043) (w 0x18ac412c68d0ba1 0x15444088308904f 0x208e41185c49053 0xa12415c37708b5)) (q (w 0xe4c3fb482d851a 0xc8a418c3bb105f 0x16821e7c3cf07a6 0x20ce09985a18aea) (w 0x72c27f483581f2 0x20e60ec8228906f 0x4f241dc0ff0279 0xa1241ec13f010e)))) (q (q (q (w 0x43422f483f814e 0x210e07c81329083 0x20c41de484582aa 0x134c0e282829063) (w 0x5443534847833e 0x33c0a0484982aa 0x213614b82769097 0x138e1a984c909c5)) (q (w 0xc8a427c2dd0605 0xd3c19b8851879a 0x53c055813490a7 0x215e41285e090ab) (w 0x55416e8305057a 0x1b841bb86ec90b3 0x1004417485b8dca 0x189c33685f2905f))) (q (q (w 0x133a23fc47f062e 0x1fec09a46278342 0x1a0c316485d860e 0x218624b885f8d02) (w 0x1bd439a80c50275 0x31402f879e90c7 0x4f2432c13b027a 0x17c3a6486780be)) (q (w 0x15dc33f48698e56 0x18c6319863090d7 0x21be24b886d8bd2 0x1722302c6610c09) (w 0x21c613d85c98ae2 0x21ce34086830bc5 0x1a3430e4875860e 0x176243cc62b10ef))))) (q (q (q (q (w 0x1a0c2e9487b8ae6 0x188a43ec59b0ba7 0x41c3b4487b90f6 0x21dc33f487f820a) (w 0x220e43783069103 0x6042c2865b0b51 0x15b42fc4095812a 0xeda2d4c5ad062e)) (q (w 0x111c40a48858666 0x221e34685c4902b 0x1542444c82304f5 0x221c2f0488b9022) (w 0x172a447c27b111b 0x19d430b48918ae6 0x105c44ac59d1127 0x184e3468612912f))) (q (q (w 0x17242ce48998cde 0x167c448827c9137 0x16f62ba85bc913b 0x1df43a782970f79) (w 0x22860d0828a913f 0x1d72451c24f04f9 0x22963a9874f086a 0x1a02453c6130c55)) (q (w 0x15cc2cf48a98d06 0x15dc2e882be8ae7 0xa5c3eb459f8bc2 0x16922e8c7530f02) (w 0x22ae0c085cf0cfa 0x63a456c05f0449 0x17bc18b48af8f6e 0x22ce3f4818e9163)))) (q (q (q (w 0x16b245ac51f09b9 0x17e42b6c1810ada 0x4ea2d6c31704c6 0x22e608588b7817a) (w 0x109245dc86d060d 0x76428148bd87da 0x230602f8140917f 0x4ea461c24f057d)) (q (w 0x1a3430148c5821a 0x231e341861e8c07 0xcb41dd48c98c2a 0x23361f184529197) (w 0x233e0ce84e109a5 0x4d2468c0610775 0x68426948d3912e 0x235e0d0822891ab))) (q (q (w 0x2366385851d0dfd 0x236e37f85190e19 0x237616e82db0de1 0x237e36b82ed0e89) (w 0x238637682ed0fe5 0x1cbc471c5210ef5 0x239e406813491cb 0xa9e3f188ab054d)) (q (w 0x23a63cf851d0f71 0x23ae37380f10f81 0xdcc0ea85130a01 0x111c1f484248a03) (w 0x23b612c82848a27 0x10d43a148ef817e 0x146c3ea48f18e6a 0x1f0247ac73911e7)))))) (q (q (q (q (q (w 0x23de37387d908e6 0x23e60fa82010a05 0x19cc47dc5410aa1 0x1a3432548fd8ae2) (w 0xacc0c282b08c97 0xace33788fa8563 0x199a47fc2310611 0x19d62ea86678cea)) (q (w 0x198a480c39306f9 0x240e2f0868d8d1a 0x314482c1690275 0x118c1ca837a920f) (w 0x242e02f890988be 0x1a04486c5410ab5 0x21cc182456f8ade 0x243e17686818ab6))) (q (q (w 0x244633286830b8d 0x21ac331491384ee 0x126e40c849a8cc7 0x1a12435c0ff0275) (w 0x15c6339855b0ae2 0x1452339c3bf0775 0x9ac16745158966 0x22a4338491584ce)) (q (w 0x167e2cf8304922f 0x168c48cc67b0abd 0x153a48dc1810002 0x150c2a8491d89ae) (w 0x24862218550923f 0x1992491c5410e1d 0x208c2a846658d06 0x14ec488827c924b)))) (q (q (q (w 0x1fc414b8788924f 0x248e49187109253 0x2495c2470501 0xce22afc5610abe) (w 0x150429e4561869e 0x9ec4118552925b 0xef42b083b8925f 0x24c60f981de8ac3)) (q (w 0x9e2499c4030915 0x15dc2e28935849e 0xa5c36745c58bc2 0x215c1604937852a) (w 0x1dd40e687429273 0x1cac14b872e839b 0x24f6087845e9277 0x176a49fc3d10645))) (q (q (w 0xddc27e45758aea 0x248614d89208bb7 0x128a24dc4430936 0x209433f44a3895e) (w 0x250e14b83089283 0x25160c881cb0451 0x1bea4a3c1d90449 0x93c29f4949852e)) (q (w 0x4441f684629297 0x253e045813a929b 0x108e40a80c10845 0x8924a8c11108bd) (w 0x8924a9c1f503f6 0xf441dd4955836e 0x182e33d860a92af 0x19ec2ff49598bde))))) (q (q (q (q (w 0x256e2a087ae8bff 0x118a4aec10d0f95 0x135c268495f86ee 0x258614d878a89a3) (w 0x10ac2128351066d 0x6940dc8284866f 0x258e19983bc834b 0x1b724b2c32d0645)) (q (w 0x22242a7496785ca 0x25a620283229113 0xeda4b5c05f0771 0xe5422f496d865a) (w 0x25c6086814092df 0x1d22417c82f0851 0x25ce146829b0512 0xad24bac24f0e91))) (q (q (w 0x10ec2a849778306 0x25ee12382d292f3 0xa2a4bec05f0779 0x19fc2ae41a5834a) (w 0x24642f745778aee 0x6022f7c3170002 0x3cc37145a98b52 0xd4419a49198f62)) (q (w 0x22ee45d849492ff 0x121e243831f0911 0x16a2244c377076d 0xa841ff839103de) (w 0x4642ad855d053a 0x164433f8305022e 0x208424a43918bc2 0x25bc23149818262)))) (q (q (q (w 0x260e26584a292df 0x166a4c2c2550509 0x21f409949878d06 0x262616e8151057e) (w 0xd9e1b3836b0bdd 0x51c17680f10721 0xd641a784d286d7 0x9e444d813486b3)) (q (w 0x262e17683048723 0xb3a445c88b0609 0x15dc30e498d821e 0xf8c3a7457788a2) (w 0x118c27d82d2931f 0x229c24c4991821e 0x261c30f4993882e 0x125418085508c3f))) (q (q (w 0x261e41084988603 0x12c1e289958266 0x26660778130932f 0xde24cdc16b1079) (w 0x10aa4cec32307ce 0x11ac22a499f8666 0x25564aa82289343 0x144427f81f30a61)) (q (w 0x114c43c84949347 0x14e43198668934b 0x70c00e49a78c46 0x15ac2ef86008387) (w 0x4fa4d4c00106de 0x224430c49ab82da 0x26b644d82789123 0x185e30b88170929))))))) (q (q (q (q (q (q (w 0x205e20a88950269 0x4c24d7c9870261 0x133a44bc0b7112e 0x12624d8c19f09c2) (w 0x53c35b49b38786 0x17e62fc8316936b 0x15724dbc0c70d6d 0x217c2ab49b990e6)) (q (w 0x186631986189377 0x26f631a85eb1315 0xeda2e6c5ed0b99 0x270619289bf877e) (w 0x1bd24e1c2e5057d 0x4ca4e2c69700b6 0x4c24e3c4971042 0x224c20a49c9816e))) (q (q (w 0x22c14249cb8c5e 0x273e0cf84ce939b 0x13322f9c5f3062d 0x274e26b89d1866a) (w 0x32c06089b50de9 0x275607c8454936b 0x108421580c70899 0x17de2fb831693af)) (q (w 0x27124ecc8190a99 0x1ada4e2c15502ce 0x110c21289db8182 0x3fc36b49dd885a) (w 0x5540af88630dea 0xc5a431c40d0286 0x18cc311495992b2 0x1876400861c8c47)))) (q (q (q (w 0x1252400c0b704f1 0xde427e49bd937a 0x24ec15189b693bf 0x204418249b78e5e) (w 0x27861df84989023 0x156a4f1c3330841 0xa8c44549e59282 0x7e0dd801e93cf)) (q (w 0x73a271c4b109c5 0x12a426e41cf82ee 0xdbe186836e89bb 0x9420e8c17703a1) (w 0x12ac286425182f2 0xf9618783e48a1b 0xcaa0ccc1750331 0x5ec250432b8616))) (q (q (w 0x22d625488b48943 0xa9a289c0c10a25 0xa8c4b942a78e4e 0x26a618689a892e7) (w 0x21b3c30d06cd 0x15ac00045698ad2 0x158e2b180008ad7 0x22b2c5650001)) (q (w 0x15e400840018ace 0x159e2d181808023 0x6022bcc5a50301 0x16ac0c045a38b4e) (w 0x7c62dc81f08303 0xc5a2d2c5f1062d 0x196429143178bea 0x16ae32b85228b4f))))) (q (q (q (q (w 0x148a2dcc65d0a45 0x195429145f18cbe 0x164e34185928a47 0x7c22c0c6610b01) (w 0x18cc2c541f18cc2 0x165631985948b17 0x165a2c6c5ed0b19 0x17b400845978bda)) (q (w 0x17b633d86368023 0x16ba2fac67b0bf5 0x19ec29145af8cf6 0x170633e85c08a47) (w 0x15e22b1c67d0ac5 0x19f42d245798cfa 0x17ee33686388b4b 0x1592319c66d0c89))) (q (q (w 0x19b42d145658cda 0x17ce33685f28b47 0xc5a000c65b0001 0x18a42be43178cb6) (w 0x183e314860e8afb 0x17da2b4c6290ad1 0x177c2db45f78c52 0x15ae2ef856a8b6f)) (q (w 0x128625383110941 0x138a252c4af0949 0x54c4cb44e3837a 0x10e421885f68bbf) (w 0x18de19283b68c53 0xc1231cc0f31385 0x136c2d4464585b6 0x22c0d245a989b2)))) (q (q (q (w 0xb3c0fa81dc8cab 0x195e04781dd85a6 0x105232cc61f0265 0x1bd232dc5511132) (w 0x2d42b5465d8266 0xbac2b6465f826a 0x19b61ee899e8cc3 0x18f233dc49d13a5)) (q (w 0x2214399467d8ad6 0x20b21b4c36506d2 0x4243964683848e 0xd9c22a499785ba) (w 0x270e440845286cf 0x2b422988c90829 0x196a4e9c3e30876 0x270c2ad465b8162))) (q (q (w 0x155a4e1c2e501e6 0x22a4228853909da 0x19c443b868d09db 0x114a4f4c5410cde) (w 0x27ae2ad86390a6a 0xbb443ac8750ab5 0x56c4f6c54108e6 0x27c6058841493df)) (q (w 0x196a41fc247107d 0x15c42a8465b8536 0x150423982ed0ae3 0x14e433d854c93e7) (w 0x14342fb86508cf7 0x13724fbc1ed13eb 0x12824fcc5790c86 0x12fc29c467d8cfa)))))) (q (q (q (q (q (w 0x11824fec41113f7 0x43c23049ff86ee 0x280e04384249403 0x26a2502c01d01d1) (w 0x11cc4e14a07870a 0x2826123853a9387 0x222a505c8a90ab1 0x3b42304a0d85ba)) (q (w 0x284607689c8941f 0x27aa509c3dd0849 0x114a4f5c47301e6 0x195250ac0f108e6) (w 0x199c31046558122 0x269e4d38450942f 0x22ea50cc73d031d 0xe8c2494a1b82be))) (q (q (w 0x224c3168411143b 0x104250fc621118e 0xe841d38493114e 0x137250fca1f08a2) (w 0xf8c50f4a21836a 0x288e0628424943f 0x14fa512c3a90265 0xf742284a27893a)) (q (w 0x28ae0b283049453 0x1082516c8630d6d 0x1432210c4290116 0x28be2ab855b03da) (w 0xd9e099800706cd 0x1332518c64f0a19 0x156a519c33109be 0x1cbc3a285410602)))) (q (q (q (w 0x3e41b388048603 0x289651289a086cf 0x96c17b82ad1431 0x1cac12882cf050a) (w 0x91c36b856b0166 0x3c407b80a70e5a 0x4d41b3853b01da 0x168443b868d0266)) (q (w 0x1bd4517868b0cfe 0x12844d383dd1446 0x17e432785c30c76 0xf042f983170bee) (w 0x1cec24883a1074a 0x10b428c87130e62 0xf744ee43678a3a 0x124616782470a7a))) (q (q (w 0x3b40808a250de9 0x237c16e872d0922 0x1a34454855b05aa 0x18ac31685a110ee) (w 0x15041b384970c6a 0x1adc397874510c6 0x23c4220843d0886 0xc4c51743678e86)) (q (w 0x15b4324865309ba 0x15440f681b504c2 0x203c2ab855b0a9a 0x124c316862f1152) (w 0x218e0b28a2c8923 0x91c4d3c4a10a75 0x26dc2b682850c7a 0xb9c0da828d1276))))) (q (q (q (q (w 0x156c2a6855103da 0x1a34454880f0aae 0x1254315862d0c5e 0x1cbc3a2854110c6) (w 0x14641b38a1f0e6a 0x1d0c389873b0a3a 0x286625284cc86cf 0xd9e1b3846b0e89)) (q (w 0x134a431c8630e5d 0x11d43a24a1f8662 0x28b6081845e944b 0x28862a68a210aa1) (w 0x40c33c88330de9 0x190c22f8a2101da 0x123c20885a507ba 0x1cec1d183a50786))) (q (q (w 0x117a247c4650e62 0x28d61ee8833820e 0x190c5104a378822 0x28dc19386438b4a) (w 0x117a193c7310e76 0x50c37a8103129e 0x19dc3188499103e 0x1194397848f064e)) (q (w 0x150423c88f10e6a 0x1d1423e86d70e86 0xc9e1b3851d0e6e 0x207c1ee8a2d0de9) (w 0x190c19e83c30cf6 0x1994317866f0e5e 0xc9c30a88930c26 0x11f423c85410dae)))) (q (q (q (w 0xe7c398873b0e8a 0x1cfc47884650e86 0x28941b387370a3a 0x9cc142872a864f) (w 0xa34053853d048e 0x123e1f2853884e7 0x1504321866f0d1a 0x128233dc8b10c16)) (q (w 0x19ee2fb867b0c76 0x117c1ba88151405 0x13f2501c73d08b6 0x1262512c50f06ea) (w 0x28b633b863110c6 0x7cc34b83d70a61 0x42437a81db0bbe 0x140c23080ed0206))) (q (q (w 0xf9c191850f06ea 0x28b42a684d71066 0x1b5c33d833d0786 0x1cf423e84790a82) (w 0x103423287310e76 0x1cdc28e85190e82 0xd9c3a1874508ea 0xfb4501467b864e)) (q (w 0x119439b85190e82 0xd9c19384430d6e 0x28ba193c7430cf6 0x190c32786711152) (w 0x193a33dc5410be6 0x18ce5178a210c66 0x185430988a90cde 0xf0433d83df0822)))))))) (q (q (q (q (q (q (q (w 0x146428e83a30786 0xc4c510467b8a82 0x1242516ca2f1407 0x146428e85410cf6) (w 0x1c4c398873b0e8a 0x124619387350e86 0x18ca33dc2730829 0x18b431788a9101e)) (q (w 0x218c24a46338a82 0x18ce1e183c10c66 0x12845178315091d 0x168c30785ed0c9e) (w 0x6d413081810ace 0x155c2a6855103da 0x1a34454880f0ab6 0x124c315862d0c5e))) (q (q (w 0x1c4c39d85410c66 0x1d1428e8519081a 0xd9c24883270e86 0x124642f8494862b) (w 0x21b424a460f8ab6 0x198c2474633860a 0x194430584a1145e 0x28e62fb88b10c76)) (q (w 0x1bd41ec81530d2d 0x18c40628363092e 0x31c0d186690036 0x127421484d30a72) (w 0xc8c519833109be 0xf9c51c83810782 0x1cf427289dd07ba 0x110421687310e76)))) (q (q (q (w 0x1adc39b843d086a 0x6e25a85410886 0x6e00d85190e81 0xd8e2fb8651145d) (w 0x1cfa4acc959091d 0x23c4193801b0a3a 0x1d143a1831506ce 0x72600b81c88037)) (q (w 0x133a18ac5b10331 0x1252193c4d506a6 0xb6c50d43679396 0x277604784609397) (w 0x1ce250dc08d0509 0xc94266401b8036 0x28e61ee8410945f 0x195a1b5c47306d5))) (q (q (w 0x184c51c4a3b8122 0x120c24083229473 0x168c2d981ce947b 0x217e42f855c8b67) (w 0x265e183899711bd 0x1fda51fc50f09f9 0x116a3fbc4050732 0xb741824a4193ba)) (q (w 0x291616e83069487 0x291e166808d05a1 0x22ea524c2590515 0xe641914a4b85ba) (w 0x283e2328a0e949b 0x27aa31bc3650c6d 0x5ac09e49eb85ca 0x18dc2284a4f80b6))))) (q (q (q (q (w 0x18de30988770822 0x4fa528c3330999 0x1bd434b805b136a 0x26d60a1814f02c6) (w 0x2902529c4011055 0xc4c1954a5586e2 0xb42b589a90bfa 0x10442288453001e)) (q (w 0x43432e4313882a 0x10441ee846301da 0xedc1dc83250086 0x19760fc81da8bfb) (w 0x16fa52bc0cb0de9 0xdba11bc2370af2 0x15b22dfc8b10bfe 0x10dc4f845ff846a))) (q (q (w 0x1bd44cd869693e3 0x57c0aa81670dae 0x265c3a2499b938a 0x296651e8460932f) (w 0x10ac053813514ad 0x168443b845107ba 0x26d424a86350c56 0xdcc02188150d6e)) (q (w 0xccc44283bb06ca 0x10b400d87330e7a 0x1044007832a936b 0x22c214400f882a) (w 0xc4a195c9e30666 0x1504516431387c6 0x10861968420945b 0x27f6309868d13f9)))) (q (q (q (w 0xcaa529c40514a5 0x26d600d8733136a 0x10b422189db0851 0x278c2168a2c93b7) (w 0x148c1ee86410c9a 0x1a34454880f0a72 0x18ac316862f093a 0xefc295849714a2)) (q (w 0x6c39984b5136a 0x1d142a0886309ca 0x14ec12382848a47 0xa344db893b0c9b) (w 0x203c2a68551096e 0x1254315862f0d1a 0x26d61b98a3e9277 0x1adc4da85130645))) (q (q (w 0x24ec21684430842 0x1504291873f0946 0x1cf439b88630e8a 0x1d0c39c801b0e66) (w 0xf9c52989e28a47 0x22141e683d10646 0x1ccc29183770e7a 0x25340ed48638036)) (q (w 0xddc27e850503f2 0x1ccc29188630946 0x19fc18045238036 0x18dc180c62b0cde) (w 0x218e00d873307c6 0x24ee1bb89dd1055 0x1cbc4e288df0c1d 0x24ec51e87450a82)))))) (q (q (q (q (q (w 0xddc1db83b9065e 0x1ccc39e88630e6e 0x942431c7350036 0x170416e82e7052e) (w 0x16ac2ad85510a76 0x1cbc27e8541093a 0x1cdc1bb85270e8a 0x1a34454880f0626)) (q (w 0x18b4317861310ee 0x218c1df84930c56 0x13943898731096a 0x170639a801b0e66) (w 0x1d142a089fd0601 0xc02389c73f07c6 0xc9408884631472 0x7e439a83b703b6))) (q (q (w 0x149c1bb84fd0a0a 0x1c4c39b837709fa 0x1cd447885c10946 0x1ce400d87330a46) (w 0x3344cf45238e86 0xc8c0d183e70b83 0xcac442835d06e2 0x24a389c1bd0e7a)) (q (w 0x237c486409d813a 0x218e39e8a3d0e8a 0xc7c4eb88771451 0xd741be81a30602) (w 0x1d04195888506d2 0x135452881bd13b6 0x1cdc39c87430666 0x294426a852b0e26)))) (q (q (q (w 0x9cc2a843698666 0x1a342a089e9082a 0xf8c18087450c26 0x206424a42738e82) (w 0x135c4e2854d136f 0x117a4e2c4cd0776 0xb7446f89d790fe 0x18b4454855b10c6)) (q (w 0x10441ee899b092a 0x15044e28325065e 0xc043a2872f0c26 0x9cc39b801b0e66) (w 0x154417f89968603 0xebc0b384610ab6 0x133434b88630a82 0xf541e887450e5e))) (q (q (w 0x17ac454880f0a56 0x124c31a862d0c5e 0x9cc39b8301077e 0x1ccc1b4873511e2) (w 0x12943a187390036 0x145c39f42738a46 0x148c3a082730603 0xda6076813284e7)) (q (w 0x4d21d7c53504f1 0xf8c31b4523816e 0x1a5e1ca89688c6f 0xeda403c373100d) (w 0xf3449f486386e6 0x24fe1e8896c91bf 0x112a405c80b0c69 0x20124b6c319063e))))) (q (q (q (q (w 0x266c3974997816e 0x184c43b83129337 0x942189c4950c56 0x91c29f42518b86) (w 0x271621a84988b87 0x27762a683bf1035 0x19ca4edc33313b5 0x119449d4673864a)) (q (w 0x9cc235873713c7 0x27a600d87330e72 0x1d0c389854113b9 0xccc52884d509ae) (w 0x9cc23587370602 0x1cd43a087450e72 0x1d0a389c01b0e66 0x1cd4389830113b6))) (q (q (w 0x1d0400d87330e72 0x15341a386428e27 0x276e315866f0932 0x19ee2a88a350cf5) (w 0x4cc07683eb08bd 0xeec26f80430646 0x28da39ec73d099a 0x17f41b8873d064a)) (q (w 0x19dc3188499077e 0x11f436b84650cf6 0x6c399846b0e6e 0x276c34686130b32) (w 0x11d423c84b50a82 0x1cec398873904e6 0x27a425287130e86 0x27a43a083010e8a)))) (q (q (q (w 0x1c4c20688f10e8a 0x1d1439c89e9094a 0x40c1f6845e8603 0x11f436b83010dea) (w 0x1d14235873708ca 0x1cb22fec73904e6 0x1adc32b82a3141a 0x91c09d81690e5e)) (q (w 0x1a3420a853d014e 0x1d0c2a089db0c26 0x1cd4398873b096a 0xddc22f83dd0bfa) (w 0x1cdc232810308c2 0xc0437a801b0e66 0x11d423c847d0dae 0x1ce43a2827308d6))) (q (q (w 0xddc28b87408caf 0x11f436b810308c2 0x9cc235873708ca 0x9ce00d87330e72) (w 0x9cc39f88f10cad 0x1d1418086f50bfa 0x21c4cf42738e72 0x276424c4301811e)) (q (w 0x195e0db81a28bfb 0x1ccc39c899b04e5 0xf8c20a401b8036 0x19ee1f1841084e7) (w 0x4ea37ac5411115 0x232420c47138192 0x1cce1f1872d88a2 0xa0a39cc87b0581))))))) (q (q (q (q (q (q (w 0x2ac1c8473b848e 0x15be2b7862c8e7b 0x11f4307473f892a 0x11f40ae860e8e83) (w 0x266e248855691e3 0x18ba2b8c5410ae1 0x114a4ecc49511fa 0x150443a49dd81e6)) (q (w 0x1bdc05e86b890eb 0x1d1a4f4c15502ca 0x1d7a4fec2d505a2 0xb4416a88bb08d6) (w 0x1d6c28c874c941b 0x28b6290874c9453 0xc4a51ac46b1495 0x202c24c4a3788d6))) (q (q (w 0x25251cc2a31017 0x7a406a83fb04c6 0xc1c08c8117035e 0x18d42f58597060a) (w 0x288c4c7409585b6 0x10b443b845307ba 0xe2c1fd85ac81ab 0x46408b81af03d2)) (q (w 0x1644182830703d3 0x1d2c07980d50bc2 0x3561a287550e2a 0x1b6437b89e910d5) (w 0x98e0a1815f02aa 0xfee1838a4513f9 0x5a42c8c0ff116d 0x16b611887488b2f)))) (q (q (q (w 0x119423584610ea1 0x26f623e89bc931f 0x23f618488fd0bc9 0x27a6176847d1175) (w 0xa8c35c85970db2 0x22942d6826311fa 0x1a643a9875f0eba 0x1034290874d00b6)) (q (w 0xbb42a088f091fb 0x1ae415188fa91e3 0x203c47886d90b2e 0x98c478c4990c5e) (w 0x1d7c3ae88a5078a 0x1a64434840d0ea6 0x23ee47e872b00b2 0x1d2247ec3e31349))) (q (q (w 0x23c43af48fb91f6 0xf143a482630eba 0x21a43a980590d32 0x21841b148f18e56) (w 0x1d441c0854108d6 0xcc41f483ed0646 0x110421e8429084a 0xf1406588f1085a)) (q (w 0x146428e86990eb2 0x1d5c395886900b2 0x23ec3a787550e96 0x1d4c131875d0ebe) (w 0xb3c3a343638e92 0x22ec430c2d505ba 0x2441f6875108d6 0xc042d6899f085a))))) (q (q (q (q (w 0x16c34c80cb0656 0x148428f874d0eb2 0x1d243af826306c6 0xd8e47d874f0ea6) (w 0xb4a478c2a30eb9 0x90411348fb83b2 0x28fe236875293fb 0x292e16081cb0449)) (q (w 0xa8c4f94a578e56 0x1d243af875d0886 0x1d443a9816d0d72 0x21c09f816b0db2) (w 0x27ce086869906c6 0x8ac2d6857514ad 0xb6c24a89cb0c6a 0x35404a84968b5b))) (q (q (w 0x1d1c51f82db0b5a 0x42c36c81730ea2 0x1d5438a80ff021a 0x27cc03580ed06c6) (w 0x16b628e875881ab 0x1d241b180d51079 0x26e452240d58ea6 0x1b640ad87489373)) (q (w 0x3564f980d501fe 0x119423588410ea1 0x3540a0808b0ea6 0x35443049f386c6) (w 0x15043ae48618e92 0x1ae421b874e947f 0x1d4252bc0bd0196 0xa8c2b84a5b86ee)))) (q (q (q (w 0x1d7c4f988610eba 0x2f40448a570d72 0x1d241b180d50282 0x145429840d58ea6) (w 0x110c151863286c7 0x218628f87588ae3 0x15aa4f9c51b0eb5 0xb9c1824a5781ea)) (q (w 0x9942ad4a5d853a 0x159a132c2e7060a 0x291252fc22d045e 0x263a49cc2dd1272) (w 0x85a52dc46b14b6 0x157c0298135001a 0xbac15080f70ace 0xc1c184826508aa))) (q (q (w 0x16f42d088771152 0x18d4315862d0bd6 0x144c4b284288b7b 0x229422186b90182) (w 0x25963ae8757085a 0x72c2de81d90e55 0x1bdc3aa87150e96 0xb743a38a0d01aa)) (q (w 0x1d744b288bb092a 0x1d441b9836514b6 0x24322dec26306ee 0x18b445482d105aa) (w 0x1ae440a8424941b 0x29c05a80a90e9e 0x297c2af8053026a 0x99450681d90e56)))))) (q (q (q (q (q (w 0x1c543a587570b7a 0x16842f583730eaa 0x3b431688a90c6a 0x1d1c22883dd01ee) (w 0x21dc1b289a101f2 0x1bdc1bb87510c56 0x1d743af874901aa 0x25964b284948b7b)) (q (w 0x60252dc0f70ad1 0x2022530c22d045e 0x43c231480986e6 0xb4413482d294c7) (w 0x299e3ab818e94cb 0x1d4a534c5410a71 0x15b2535c75f08d6 0x154417586490542))) (q (q (w 0x203c52e855b1442 0x18b431785eb1152 0x1d240aa84950c6a 0x1c542a080d50dee) (w 0x147419e842d0eaa 0x29b63ae87530ebe 0x59c1e2881b0c85 0x1d4c28e847908ea)) (q (w 0x1d2c12087490d32 0x1cac19e842d0eaa 0x1d742a08a6d0a42 0x41c36c46438ebe) (w 0x1d4c27a847d131e 0x1d443218531099a 0x1d643af8a6d14d6 0xd7428c851d0eb6)))) (q (q (q (w 0x1d62321c35706a2 0x206e3ad85171432 0x11ac3a883b706ee 0x1d341ab835106ba) (w 0x195a4c7c75f0c86 0x13d41db421d843a 0x13343a6821d0a62 0xd5c1dd875909a6)) (q (w 0xd441ae86430e9a 0xd441ae84cd094a 0x16f424a421d8eb2 0x17437b869902a6) (w 0x1d5c41883b710d2 0xd5c1a8831b085a 0x1d6c4c786430e9a 0x87428f872b0a2e))) (q (q (w 0x8cc2ff421d8ea6 0x11d41e483fb0bf2 0x125440f80ed08f2 0x16843188a5d0266) (w 0x87c33c86770bd6 0x12942a084d50a9a 0x1d7c3a4875304c6 0x10b43aa87150e96)) (q (w 0x1a6443486f70086 0x146c39583bb00ba 0x1d7426b85190e9a 0x1d6c28b87591036) (w 0x17fe07682c087f7 0x16f44b2464388be 0x1d243a9846b04c6 0x12241db87510ebe))))) (q (q (q (q (w 0x764506465787f6 0x206e099874701da 0x1cac06a86f71086 0x18d42d0875d0a42) (w 0x98c3af846b092a 0x1d1a434c7530e92 0xea411289d503b2 0x18ac43b88690086)) (q (w 0x35437b846b092a 0x1d243a982630ebe 0x263e290872b0482 0x9bc23e828d0d01) (w 0x1d1c36c82fb11ba 0x674083808d14ce 0x89411381d503b2 0x28363a482630ebe))) (q (q (w 0x18ac4ed84790929 0x283402181330b32 0x1d4422f80ed0a82 0x1d543a58241131e) (w 0x35437b83fb085a 0x101c204840507e2 0x1cac28e87590802 0x98c3af875d0a42)) (q (w 0x195c3a687490ea6 0x21a43a849db863e 0x12c2ef80ed08be 0x1d343a989db0d32) (w 0xc7c20284010cae 0x35437b83fb085a 0x1d3402588688caf 0xf742288365076e)))) (q (q (q (w 0x112c22680c10856 0x21dc10e865707f6 0x54c23584950c56 0x276e21680d50dee) (w 0x1d44512849d14d1 0x1264315868d13b6 0x1bdc2168153078a 0x10ac1ee875d01aa)) (q (w 0x112c3af844d0182 0x1d5c19188630e9a 0x276e32b821d07f6 0x263c506c3ed0ea1) (w 0x30421589db0d32 0x1d34216844b089a 0x87432b832310c6 0xfee3a983fb0eae))) (q (q (w 0x3044348a0d0855 0x1bdc225844d0096 0xc7c10e842d01aa 0x195e1fd83d70d32) (w 0x1bdc4edc0f90bbd 0xb744864a0d8ea2 0xf6c4c787509433 0xfec3fb842d08b6)) (q (w 0x195c1918401073e 0xda2535c757043a 0x8942d0845f0086 0x263c27d86350ea2) (w 0x1d242668155103e 0x14ac37b875307b6 0xefc21680d50a5e 0x1d641cf83fb0fee))))))))) (q (q (q (q (q (q (q (q (w 0x1004290872b0a3a 0x1d5c10e86570646 0x904112436994d6 0x29ae0ec82d08caf) (w 0x22fc31a88350e8d 0x1a640a985270932 0x10c3a983bf00ba 0x29b41ea806094db)) (q (w 0x207a536c6f7077a 0x1d240a9846b0b7a 0xefc1ea86990ebe 0xfec216875314da) (w 0x35437b83690e9a 0x874529885094db 0xda43a6875707f6 0xda4536875086d3))) (q (q (w 0x21462a0854c86d3 0x502536c23b0449 0x1332537c10d017a 0x145c3ac84a50a56) (w 0xda61fd83690eb6 0xfee31586130cf5 0x29c64aa81a70451 0x124a539c0d50ded)) (q (w 0x128c4da4a7588d6 0x13f44c1822694ef 0x16f41dc85270a5e 0x11ac3a48263092a) (w 0x211440d45bd8ebe 0x35437b85bd0086 0x125431a85a10eba 0x1d7c235874904c6)))) (q (q (q (w 0xccc33d874e8b7b 0x16f4395851f0eb2 0x98c24a862b0c26 0x10b43af874908d6) (w 0x112a2dec369064a 0x8742de875114a6 0xccc2518a249037 0x294c19183691036)) (q (w 0x1d5c10e85bd0ea2 0x13ac2ac45bd8ea6 0x89c49882289037 0x29e613580e29263) (w 0x1b6423e856f12c9 0x1d24083826305ba 0x1d1c22f875d0ebe 0xdc4191840112a2))) (q (q (w 0x29043a9821d0eae 0x15bc202844a8adf 0x145c3ac8333043a 0x112e1b485bd0eb6) (w 0x11ac24a86370c55 0x1d4c3af874904c6 0x1d64199874f085a 0xda42de875b0a2e)) (q (w 0x29d22b7c44b0ea2 0xc943af896587f6 0x1d3c2168753077e 0x1d6c28b87590666) (w 0x112c3a883690b7a 0x16f605688d28897 0x1bda225c44b0add 0xb4407681010bbe))))) (q (q (q (q (w 0xbb43a386d903b2 0x17ac1838a4505aa 0xf140b384990c6a 0x8ac12087490d32) (w 0x1d4423585568adf 0x3b4316845f1152 0x234e1e285df0932 0x44404682fb04dd)) (q (w 0x67453382b1020e 0x13d44e884cf102a 0x263c3a8845b08be 0x5542a088d30d32) (w 0x141c28886f70e92 0x1d7c2b7853101aa 0x1d6428c875b085a 0x1d34290872b0a3a))) (q (q (w 0x1024202875d0896 0x8741918401080e 0x205419a426f8eae 0x15042a882a30d72) (w 0x8743ae8369085a 0x207c40c844b0eae 0x1d241df875f085a 0x674267421d84de)) (q (w 0x87610e8a7284df 0x53c158c2dd0de9 0x35437b874912e6 0x1d1c40a841d0d72) (w 0x132411081d912fe 0x1d5c3af821d0ade 0x14643ad8369085a 0x1484395851d0eb2)))) (q (q (q (w 0x8763ae844b0e9a 0x89c3a8804310d1 0x14c426484c5144a 0x1484395851d0eb2) (w 0xbee28c875b0a1e 0x1cac17d856f0ebd 0xbee28c875b0a42 0x1d1c06a845b1419)) (q (w 0xe4c1eb88bf0d32 0x25b420d82fb0fee 0x10b43ab821d0a1e 0x1cac28c875b06d2) (w 0x1d4c225874d0a42 0xbee02f83ba843b 0xda624a887908a1 0x101e22b88c90821))) (q (q (w 0x141427f839706f1 0x49c040812a8897 0x49e0de81a68103 0x4ca2b7c19d0441) (w 0x129426a472b81e2 0xc8c202845e90d3 0x234e17686d290f3 0xeda4b9c24f0a75)) (q (w 0x644497498f87a2 0x24be26684d509ae 0xbf24b8c0cb12e1 0x223c1844a0d84d2) (w 0x11842018a4c911f 0x29ce1a78a4d88c6 0x25f4480c9010775 0x20be41783ba94f7)))))) (q (q (q (q (q (w 0x21e253ec3ed066d 0x6841444a7f92de 0x223e14a888e9503 0x133426a81bd0345) (w 0x2a0e26d891a8347 0xc1a542c24f04ed 0x13f2543c2db02b6 0x4ea32ec5050cba)) (q (w 0xccc26a4a898196 0xef453983b89517 0x2a3619981a294e7 0x14f2547c6750a79) (w 0x29443ee4a91849e 0x267a549c4af0962 0x20be1998963105e 0x106e200841b1061))) (q (q (w 0x258e1ae83530851 0x2a562f0888704ed 0x2a5e1ee82471259 0x10ac212833114fd) (w 0x109254cc3ed14ff 0x10142124a9b889a 0x8c45224a9d87d2 0x4340458140953f)) (q (w 0x2a8e1da84d49543 0xa24552c0890505 0x245e48b8558954f 0x246a1a9c3530671) (w 0x1a4a018c0310066 0x1a82019c04d00ae 0xce01986ff0092 0x1a72026c0b70829)))) (q (q (q (w 0x246e3c086fb02a6 0x1d9437f80ef0dc1 0x2aae23e84949553 0xe42556c51109fd) (w 0x15c37d4aaf816e 0x43c1694ab18ef6 0x22de08688b69567 0x63a55ac1d3148d)) (q (w 0x245c2a74ab78e12 0x1e140e9818e922f 0x2aee3c2818e9573 0x50255ec6631219) (w 0x270a55fc0bd0216 0x4fa4e1c3e30a82 0x1542511ca2301be 0x9fc15749b7936e))) (q (q (w 0xcd213fc1b904ce 0x23438942af864e 0x9ac1664ac18516 0x6fc0dc82209587) (w 0x2b1e19284d4958b 0x2b260e9895305a1 0x1bc2561c2671585 0x1daa565c46b08da)) (q (w 0x30c5114acd8216 0x1bbc22186b29447 0x1f2c22186c4959f 0x1dac23686da95a3) (w 0x2b5607f8a8895a7 0x25c2544c10b1511 0x76408783ed1216 0x126e2a0849a9217))))) (q (q (q (q (w 0xb4a56bc46b1349 0x1940a04ad98122 0x1b9423e87cc95b7 0xf143574add9596) (w 0x1ca42d487ee95bf 0x2b8625485410a8a 0xb2a571c089059d 0x185c1394ae58112)) (q (w 0x112e0ec844a8c2f 0x2742573c1d90a09 0x12bc574c31d0962 0x253e4a7890895d7) (w 0xb3a47bcadd11ed 0x4442318aed8122 0xace30982b295df 0x2ab254aca950605))) (q (q (w 0x63c2518af183aa 0xc7c1ed4af384aa 0x2bde00c80e495eb 0xc8a57cc0430449) (w 0x42422f4afb87b2 0x2bfe235870295fb 0xee232dc43b0cb5 0x10ec3634b0186ee)) (q (w 0x10dc3eb4b03886a 0x1b0a582cb030d9e 0x1ad2583c7b30886 0x3245604b098886) (w 0x2c2e1f184569583 0x2c365828b070f79 0x89a331c6630ab1 0x1fe20dec1c1037a)))) (q (q (q (w 0x23da0e0c31906fa 0x18021bec46508be 0xd5400e46018b6e 0x1a4c0b38704961f) (w 0x57c44148499092 0x212448d488385b6 0x246e5818b069093 0x16fa581c1d514d9)) (q (w 0x57c4f445bf861a 0x253e086894e93d3 0x2b822d4c4a90b51 0x5942b84ae18a86) (w 0x29ee02f8a7a8ae3 0x25243cc87906f1 0x1dbc0c7409581e6 0xace159867a960f))) (q (q (w 0x29ca588c46508bd 0x13240934b1386ee 0x1ebc1e286b08993 0x1a441e286e0962b) (w 0x2c661c98378962f 0x21a419a84a5064d 0xc8425989de864f 0x24419b4869895e)) (q (w 0x2c760ea84a49637 0x1c4a58fc2690509 0x70419c4b2181fe 0xc941b284068383) (w 0x56436e4b238772 0x15e42e782a4964b 0x32450d8712854b 0x173e061813a8af3))))))) (q (q (q (q (q (q (w 0x13fa593c19f154d 0x17b44d34b2983b6 0xb9448649a78ace 0x2cb63f2818e9657) (w 0x286a157c2af09a9 0x3244608b2f8192 0x2cce2a087be9663 0x89a59ac1d9148d)) (q (w 0x7541104b3780c6 0xe5e1cb85149673 0x145650a88810ab5 0xeea03bc05d00ed) (w 0xb3a440c22709c6 0x31c1424a15810e 0x2cf61f185389677 0x63c3f285410fd1))) (q (q (w 0x2d06257818e967f 0x1f2a5a1c253031d 0xb2a5a2c6ef08e6 0xd444b442cb820a) (w 0xb325a3c4250856 0x9ca5a4c24705aa 0xc942684b4b8876 0x2d36066828489a3)) (q (w 0x2c425a7c1a10505 0x67c5a14b1187ba 0x2a025a8c2850512 0x198c29d4b53819e) (w 0x2b0c5628b408cc7 0xf7454782c296ab 0x116e230845b01da 0x63a547c7e1031d)))) (q (q (q (w 0x146c3f54b578f4e 0x3bc3724b598a3e 0x2d76333859c96b7 0x8825adc0f916b5) (w 0x1b4a5afc1910396 0x1b6a5b0c0f301f2 0x53c3534b6381e2 0x1f440c74b658296)) (q (w 0x2da63ee818e96cf 0x22725b5c0b704f5 0xf54298489d816e 0x2dbe29484fe96db) (w 0xaf415f802b039d 0x2a461f18a9096e3 0x73c2db86530a19 0xac0f3838d0b6f))) (q (q (w 0xafc15e855b0422 0x19ac34685750cfe 0x198e16e853b0cc6 0x2dce290851b0f55) (w 0x145617684730a29 0x2dd604880890849 0x11520c4c18912ed 0x25c06d47398e72)) (q (w 0x1ef45868a3881b7 0xcea4bbc6c30f66 0xcee0b48865073e 0x2db2328c6510a19) (w 0x8941dc888109f2 0x23a4432c3d500ba 0x1df425a82350d46 0x2cd43b348818456))))) (q (q (q (q (w 0x1efc51cc2d505ba 0xf1c24b4b778efa 0x1a240c086310bee 0x10f4340855b053a) (w 0x29725bcc1670882 0x27d40c0855910e6 0x15045bc84790bee 0x219435181670466)) (q (w 0x1c743da879111d2 0x8ac5bb877d0f7e 0x1ecc220843d0f76 0x1cd425a88810f7a) (w 0x17da5bcc7bb0a3e 0x6044868b7b88ea 0xa741e383c91152 0x153444585fd0ce2))) (q (q (w 0x1a8c0b382330a82 0x1e4447484b710ca 0x1ef425a871d0f6a 0x2ddc3be87bf0f66) (w 0x147c39a88810456 0xa8c51548818f76 0x22065bc88809457 0x11ac27e83770f61)) (q (w 0x15042ac855b0a0e 0xc1c2f188a916f3 0x1ef443286a302ce 0x2ddc3be87bf0f66) (w 0x12d4474849d0f76 0xcec3804b7d9102 0x1ec448c846b13aa 0x3b443b8b010776)))) (q (q (q (w 0x291449c85e111d2 0x13f43b3816706ca 0x72c10d81d90d46 0x2dbc12085290a5e) (w 0x12d424e8b0d16fa 0x1df43df87b30f76 0x41c230433b9102 0x119423587b106ee)) (q (w 0x219435181671176 0x1ecc3be89e90dc6 0x24664748b770f7e 0x28d43d8837711d1) (w 0x1a8c27e876702ce 0x2dbc120852903b2 0x12d424e833b1232 0x1df43df87b30f76))) (q (q (w 0xb9c330433b9102 0xcec28f87348a53 0x198602c883c8677 0x5540b387010d46) (w 0x2b8c09d48818286 0x57c38086e30202 0xc2416a814302aa 0x246642787670606)) (q (w 0x17e219dc49f0675 0x26ca24fc47908ea 0x11e45bd49b38882 0xe242a485f696f7) (w 0x2dec24b855d0ab6 0x1cd42d388811366 0xb743d987b50f22 0x14845bc879e8a93)))))) (q (q (q (q (q (w 0x22a431887bd0a92 0x1eec24e85e30bd2 0xcec25085fb0c76 0x1ec22a4c2dd0f66) (w 0x22de2ad846b116e 0x1c043718b21113d 0x29140a1815502be 0x2df63d985491232)) (q (w 0x1d9a5bfcb210e9d 0x2ccc2ac4b7d96fa 0x13fc3de85071703 0x2df43dd849d03b2) (w 0x1e7c5bc87bc9707 0x1ecc3dd849d0a42 0x178c4548b830e6a 0x2e0e45c870096f3))) (q (q (w 0xe2424b814302aa 0x11045bd85f70aae 0x1e442a88b0d087a 0x2ccc3de87b30f6a) (w 0x22a431d87bd0542 0x18c42f2880f0bc6 0xbac2b68b7d0bd2 0xcec250863d0f6a)) (q (w 0x2de65bc82e70e3a 0x5940aa8b830d85 0x23bc3614b838286 0xa4c14f874f170b) (w 0xc1c17382eb0ada 0x1c743da8919051a 0x2df45bc829f9706 0xcec250863d0f66)))) (q (q (q (w 0x15744d98b7a96f3 0x76427f85070b4e 0x12743da87910e6a 0x12842fd863b0f76) (w 0x13722d3c7bd0676 0xa74445854f0882 0x169c1178a5f0a82 0x17b4320871d0f6a)) (q (w 0x178c454833b0942 0x17a431885e5101e 0x2de43d98b830f7a 0x1cd22a4c5490ece) (w 0x15245bb82e714be 0x17b43dd871d0f6a 0x15265bc833b0942 0x169e0d08aa51501))) (q (q (w 0xc14320c28d113e 0x1ee439a87b31102 0x2a9619d854905ba 0x9242e6820d1099) (w 0x1b8c45b8b7f0d16 0x5540af86c30e02 0x29740a187b31456 0x1ef45528a5f0a82)) (q (w 0x17b438e87b505ba 0x15245bc833b0942 0xc140d0889e8493 0x1cd40ec8b770442) (w 0x1ef45c18a5d14be 0x152412487670f66 0x1eec3dc871d0f6a 0x8ac19d84a10bda))))) (q (q (q (q (w 0x2dfc371424996f2 0x139c5c045498e02 0x178c45482dd116f 0x22da552c2490f7a) (w 0x9243de85e31152 0x4245768afc916f 0x155c232846b0f62 0x22a43d984e71666)) (q (w 0x1d9c12487bd0bc6 0xbb437182d5154a 0x2ccc3de48b7916e 0xa345a7889e954b) (w 0x1562576c881060a 0xb74552824909ce 0x91c5764aa58ece 0x146c2788735057a))) (q (q (w 0x1ecc552868b0aea 0xcec3dc876705ba 0x1cd2278c8b70492 0x23bc44f4aa58a36) (w 0x28ac18286c3051a 0x1ef43d98b8316f3 0x2e1245bc4f1116e 0x2df6146889f0546)) (q (w 0xb3a137c4e104dd 0x22bc5bfc10504ae 0x2e0652381d304de 0x2a9419d87b9093a) (w 0x22dc16a82ed0dc6 0x662124c24909e2 0x9243df4199801a 0x5540af85488493)))) (q (q (q (w 0xa442b6433b8286 0x9243be44f18532 0x152608489fe8493 0x23ea45bc3dd0a71) (w 0x27fe12c8a49010e 0x11f43d885490dc5 0xb0a2a4c46508d6 0x2ccc4b94b858396)) (q (w 0x27fe0d089fe92e7 0x1b0a5c3c0590279 0x1b8a5c4ca81017e 0xb5417682cf020a) (w 0x1e7c4d983169717 0x1ec41f2882b0c1a 0x1194235847908ea 0x2ccc29c855b07ba))) (q (q (w 0x1ecc12487b50f22 0x18c45c6c7bd0f7e 0x178c2f4868d1152 0xb745228b8f8bc2) (w 0x1ecc44087bf1723 0x28241664b938efa 0x1a042f082d50d1a 0x15244ff889f1232)) (q (w 0x1df43d988810492 0x2ccc5c9876703b2 0x27fe25187bf0f7a 0xd5404d80bd01d1) (w 0x134c19a897f00c6 0x2d245c6497f9072 0x1a344548631109a 0x17842f185e9110e)))))))) (q (q (q (q (q (q (q (w 0x6843a7889f1232 0x1ecc44087bd0322 0x2e4c3b381d90efa 0x25fc4bb4a098f7e) (w 0x1a8c4578b55078a 0x14b4120823f0476 0x27fc3cf8a090442 0x1df43d988810946)) (q (w 0x25de5c9876703b2 0x141c4bfca0b0bc5 0x25dc51c84ff060e 0x2e4c3b381d91666) (w 0x1df43df87b31102 0x147c3dc49778f7a 0x1efc5c8877c93ff 0x93c3318a949413))) (q (q (w 0xb74504833b052e 0x13943be87b30492 0x198e3df87bd1666 0x2e0c3df8b8b0d01) (w 0x1df45be87b30efa 0x1efc3d985490f7a 0x194c1c4850c9413 0x19fc14f84970aae)) (q (w 0x19a434685eb0c62 0x2e0c27287bf0cd6 0x282214fc7b30efa 0xbac14f853b048e) (w 0x14843cf854910ea 0x2ccc33187671706 0x1ecc12489770e6a 0xa7e3de877d0f7e)))) (q (q (q (w 0x13ac22f80ed1271 0x14e42ac87b107ba 0x1a34454846508d6 0x2ccc2f085e310ea) (w 0x146c39a8881148a 0x1ecc124876705ba 0xa7c3dd87bd0efa 0x145c3dd45498f7e)) (q (w 0x25443d84653853e 0x2e2c43a846508d6 0x1df45c187bd0f7e 0x14ec1ee82470f66) (w 0x2ccc2a482490a72 0x190448c45498f7a 0x1efc2a4866b0bd6 0x194c3dc87b30efa))) (q (q (w 0x684146873a8a93 0x1eec2a48aa48c83 0xb745c7429f853e 0x2bca2a4c7bf0efa) (w 0x2fc14482850336 0x8cc2b685f1096a 0xe7c43286a3046a 0x1df438e87b70f6a)) (q (w 0x17c611587bb040a 0x23a457680891501 0xa3444f86c30be2 0x152452e83051456) (w 0xb7414f87bd0f76 0x1df43d988810f7e 0x13ac32187b08be3 0x15641ee846508d6))))) (q (q (q (q (w 0x1a3445485390ab6 0x9242f085e3104a 0x1efc3be82dd0f66 0x227a321c7bd1666) (w 0xc14515828d1712 0x17c428b87b90c86 0x22043df82dd0f7a 0x17c63b3877d0f66)) (q (w 0x57c38085910dc5 0x1df43d9814302aa 0x1a344b9833a8c87 0x1ecc12485e10a92) (w 0xaf219dc7bd0efa 0xa122a4c53b0cea 0x227c2a48247017e 0x1b0c3218305051a))) (q (q (w 0x8243dd833b1456 0xb743d982490a36 0x17c439a87bf0ece 0x1ef4599877d053e) (w 0x1eec5c78b788677 0x1df43d9833b1706 0x244c3a745498f7a 0x2e2c12382590a76)) (q (w 0x1ef45998249041a 0x1cd419d87bf05fe 0xa7c3dd854916ee 0x1a344ac429f8efa) (w 0x10f4220846b08f2 0xc1437a86810bc2 0x9243da879116fa 0x1ecc3be833b1706)))) (q (q (q (w 0x9263df87bd1666 0x146c3dc8b810e69 0xb5417686e30a2e 0xa7c27284a50492) (w 0x9263be87bf0676 0x118a14fc24710b1 0x3d42af433b89f6 0x168e2d18a308a93)) (q (w 0x17c628783730a05 0x140a1f2c3e50a7d 0x89a321c50f06ea 0x2cc2af46538086) (w 0x88e0e582228cc7 0xffc00383450bdd 0x125c2ad838b0042 0x45c0998131092a))) (q (q (w 0x15cc318867f0232 0xafc2ec88250b2a 0x8617280ef08fa 0x277208bc0430445) (w 0x16bc2b3422388da 0x16be28b87b88717 0x230a351caf91085 0x209446146c381da)) (q (w 0x174c46147358bc2 0x1d3e1b983b88e77 0x64e14c819304ed 0x60425085450a75) (w 0x13c2b447b78c76 0x7f4281486580a6 0xf5c57d41fd83e6 0x1e601c807890eb)))))) (q (q (q (q (q (w 0x2094402883f057d 0x3e418385e10b32 0x22060e289ce907f 0x2a9a44fc0a10249) (w 0x9ac14148e98336 0xd6c072491384d2 0x24662a086f086b7 0x1f2a4acc2970db1)) (q (w 0x15424b9c7f508d6 0x155633783050aaa 0x16fa4a1c2311285 0x7d417e4977805a) (w 0x3f24e7c2cf05a6 0x157207ec5650b1e 0xa3c53085f70712 0x28262a0868093bb))) (q (q (w 0x82c505c2270035 0x82e11580430322 0x2722518c2350611 0x156a4d6c0b7135a) (w 0x12442e4a3988d6 0x2a9617686e0952b 0x14843f981d90e89 0x64441c47458a32)) (q (w 0x2a561188a9495db 0x72579c5210f45 0x147c3d4436186c2 0x3c44c04af98a42) (w 0x11ac1e287a09303 0x185a57dc4950932 0x8e41124b3388d6 0x1ae25bbc1d31693)))) (q (q (q (w 0x1af2478c93711e2 0x1b324b0c93712c2 0x4d25bcc6c10a32 0x66c1134b7d80ae) (w 0x3a25c1c23d1703 0x158c2c34b898112 0x11b44c040bb8176 0x260644a85228b0f)) (q (w 0x8c435782970d31 0x1a925c5c307060a 0x1dfa5c6c6b108d6 0x2bfc3884b8f88d6) (w 0x11ec23b85f895ff 0xb04104830688ef 0x166c2cc85d30bc2 0x1e8407986e088f7))) (q (q (w 0x83c10989389723 0xb7407c847b1086 0x12b4254854c9273 0x1ec405b87509727) (w 0x156c1c489f6972b 0x22345b549f78aae 0x1e61218078972f 0x5545cccb970611)) (q (w 0x167410688709737 0x2e76294849e90e3 0x48a5cfc03b0245 0x38a051c4810146) (w 0x7343f84ba18142 0x25de1c18976839b 0xe40eb85110405 0x15942c780fa8407))))) (q (q (q (q (w 0x57c0b3869081f7 0xa5c21a85528acb 0x101420580e48b1f 0xbdc17a8ab6880b) (w 0x25664ac86ee9747 0x2e963a682970f59 0x299e53382971659 0x14fa5d3c15f0dc1)) (q (w 0x12745d4c24f07c6 0x209433f890c9757 0x1fcc23587c8975b 0xbe40ff8122975f) (w 0xaa645582a883ff 0x1b7217cc3df0bdd 0x11b436e43df8292 0x28be517867a9157))) (q (q (w 0xdb607b836d08ad 0x1c420f9c1f3031d 0x26625d8c7771086 0x134c2514bb38292) (w 0x5540a786bc976b 0x5540b286b4976f 0x1b0422187ac9773 0x2ef63e2818e9777)) (q (w 0x1a3a5dfc4430ee9 0x2eec1e286af0886 0x1fd25e0c495092e 0x1aea5e1c6d10886) (w 0x11f43774bbf977e 0x1b8423e87ae978b 0x12542358b14978f 0x11ac5e14bc98932)))) (q (q (q (w 0x2f143fa4bcb9782 0x2f265e58bc8978b 0x2f2e0a981630d69 0x2f2c349814f0d1d) (w 0x9cc44a88049797 0x1c8c3cb8a36979b 0x2bea51bc7c70fde 0x2f245c687cd15a2)) (q (w 0x2ec43e64afb9782 0x1ddc07c87cc9763 0x1fd401086ee9783 0x1dd43cd87270fc6) (w 0x2f3e28d87f09793 0x11325e8c3330851 0x1136212842b06a2 0x1da2569cad30ed1))) (q (q (w 0x6d41524bd381e2 0x261605f898497ab 0x11f45ebc2e50e7d 0x2f6e1bb865c97b3) (w 0x2f2637781491791 0x2f764cc88050dc9 0x28da5efc6e9031d 0x2dfa5f0c51f0a42)) (q (w 0x22450a4be385ea 0x80e1218202942b 0x27d258fc26b163d 0x12ac2d149f58956) (w 0x5460a88a948b47 0x80a010c1490041 0x5242c3420385ee 0x26f60af89bc8b0f))))))) (q (q (q (q (q (q (w 0x63a54ac31b15e9 0x15d415f41f983f2 0x19942764af58c4a 0x10d43b544ed918e) (w 0x270c37347678ece 0x600082509387 0x9463f985170fdd 0x1e8a2d7c5af0f75)) (q (w 0x1eba5f2c7d30a3a 0x11f448c4be78a3a 0x15825f4c55d0ab2 0x1efa5f5c22509f2) (w 0x12523dfc7d9086a 0x145c3b84bed88d6 0x145c3764bef8ee6 0x145c3e44bf18dd6))) (q (q (w 0x11ac3e34bf38f8e 0x2fde56786e697eb 0xb945fcc0ef057d 0x284e2168a1297f7) (w 0x1ea2595c4731655 0x2f9c3f74bfd8a32 0x2cb421a8b6697cf 0x11944154bff915e)) (q (w 0x1dd2601c3dd1803 0x11b43e547678ece 0x301e0c88930980b 0x22f2604c2591699) (w 0x2ee437d4c0b819a 0x58c34e4c0d976e 0x30460b58712981f 0x304e12c80cd0349)))) (q (q (q (w 0x3fc56e88dd0c65 0x17c5988141051a 0x5b445c4633819e 0x26ae02c89aa982b) (w 0x124623584911471 0x5ca60bc0910515 0x41436e4c1980b2 0x306e08586fb0292)) (q (w 0x92260ec259059d 0x195422f4c1f818e 0xf7423283669843 0x1af21b3c46308c2) (w 0x31c45e4c0f981e 0x10d422182490d7a 0x5bc0714c23885a 0x10941244c258132))) (q (q (w 0x1bea613c42d086a 0xfd42df43df87be 0xb4a1fac45508a6 0x30ae0ec8c2984b2) (w 0x21dc1dd862b13c1 0xd942038457064a 0x22ac3bf44078ac2 0x57c0aa86d29157)) (q (w 0x55437f43df87be 0x55438549e18ef6 0x305c6134c2d8f0e 0x30c608283de985f) (w 0x2a0a525c5751495 0x11542a980070052 0x21dc4078845100a 0x18bc16c82d70b42))))) (q (q (q (q (w 0x12542b886350c56 0x130a541c2a301f2 0xc9416184570a6e 0xee41dd81cb06ca) (w 0x8ac10583bf044a 0x18fc31883090932 0x19dc2f5857510ee 0x10c2a986790cde)) (q (w 0x15142c680da8987 0xf2c24c881d0c6a 0x16142b580450026 0xc5c2fc86090af6) (w 0x136c26c85f30b4a 0x211440280070986 0x119c23482a301f2 0xd944e040139506))) (q (q (w 0x18ac22b84110932 0x16742cc88c71126 0xc8a06dc8430b36 0xf2e28988150842) (w 0x2302210c2d51839 0xd9458544c38192 0x145c3c445378ac2 0x173e0b485ce8af7)) (q (w 0x1cda2f9cb590035 0x145c38646098a3e 0x15ee2bd87868c7f 0x5e60bc817b0a7d) (w 0x28da0bdc51f0f8d 0x148428d87b9086a 0x1cde00d8c130a3e 0x19ec29c84bf0fd5)))) (q (q (q (w 0x18b4309868d09da 0x15041f184950c56 0x27062d7825108d6 0x27064e084350b5d) (w 0x276251bc7371856 0x30ce12889d988d6 0x27da210c4210609 0x13b424b87df0f32)) (q (w 0x18c4128846b0a82 0x10842f185e91152 0x110421283dd0af6 0x334619842d087a) (w 0x30ac51b8c09051a 0x18243e344218e6e 0x1cdc6158bf289db 0xa8451844218842))) (q (q (w 0x1cde21a8be08c13 0x1504518c2dd0921 0x1dc45f0c7ef146f 0x30d600d851f0f0e) (w 0x30d40668655184d 0x108400d87370492 0x94232ac5f309ca 0x153239bc57b146e)) (q (w 0x184c407867b0976 0x11ac24a862b0c5e 0x10d43b887770a82 0x256c518877a8977) (w 0x248c29c4a318f5e 0x269431580f90d1a 0xd944df4c35892a 0x231c31584570932)))))) (q (q (q (q (w 0x10c421859b0b32 0x30d457f80f9080e 0x12fe1f18325097e 0x2ec407c8043080d) (w 0x18ac24a846b15fe 0x19ec30d86130b42 0x147451884c3097e 0xf8c32a84bb086a)) (q (w 0x1e1a4dfc4210492 0x12ec21a89bf17c2 0x19324dfc4210492 0x15342a884b7051a) (w 0x18bc346880f0c9b 0x150424a8be18c56 0x1dc43bb8c3588d6 0x1c01480ba986f))) (q (q (w 0x2ec44ea8a83100a 0x248c3c687290f3a 0x28c42618be10a82 0x33420682710a3a) (w 0x18ac43b86350b42 0x1254317880f1726 0x1e1c50c87ee8177 0x125431688a90176)) (q (w 0x1d3a05dc0cd186e 0x1b4428983cb11be 0x1f9c5d880130086 0x4e3ce87290fd2) (w 0xa8c16c8ae10aa5 0xf2c29a86d1057e 0x1fa41b2837308ae 0xa842a9474f8f3a)))) (q (q (q (w 0x28662a28ae10ada 0x286416c8233060d 0x17435883c90bf2 0x1ca43f3874f0772) (w 0x126432683bf0f3a 0x199440785e10c56 0x16742cc85d3118e 0x2bfc07c80130b36)) (q (w 0x1e3428e8a310986 0x11b4234846b0fde 0x30dc39b80bb08ce 0x108432a89bf019a) (w 0x8ec28885308177 0x145c1558773160e 0x1dbc3b88bbf10a6 0x150416e86808c9b))) (q (q (w 0x9442bd873788d6 0xf2c2808aba8e9f 0x1e1435e877b0556 0xaac57888b28a03) (w 0x110c28087371786 0x1cdc3f74501851a 0x1d3c280851d0f0e 0x138c326828d0946)) (w 0x24460b8b4d0336 0x10b4613842907d2 0x10844df80cd0176 0xbb8caa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800769030),(7,846849518089030855946956030024),(8,130868802688602808906743815),(9,64687225723720079613177274254877274697331350639463106312708668955382264356892),(13,1425454),(15,109962371203209),(16,2535548817783202240660741470543901),(24,2028404384167864260245419238465542),(25,927828394320977935),(38,12617969311018801094687),(59,62871780364736984255660168),(60,7674624745370176069774),(64,990895282853224588),(74,58654213782778251633642296189116481565),(78,7859258829188887683222),(81,66196547657538609962229900),(93,569518311280645875590893363232),(106,12215115830),(109,281769918545903117529011477497937288970254),(125,163425615864568328805763072006),(126,222849156487367541195838406662),(139,792729752825061391),(147,128108541165735),(168,2398346971400487747601),(188,24830951459),(189,126458467663919),(192,14905419600110310195234),(196,12416557208),(201,11437526291494759424041),(204,10847144907794660253719),(209,1040455772025569454),(210,1035928531555958934),(222,128104850071694),(224,70730646931632093518160014),(225,109963579097225),(228,70124486732194071539032209),(230,1053944579064004651),(231,10994736874783114616842),(232,10994736881380184383498),(238,1053945129088696474),(244,212523165492200682788326650029407069528578917757329434),(248,128452353101016640017219596),(249,1026919682966642856),(252,1067478468093370536),(254,129206173704365),(255,544750745893543643508466991252),(257,1058448728380383377),(261,3288653839),(270,14564114486),(273,12765583798204147130397),(283,247603725700719154157431570448),(292,1753174),(296,15705358460),(305,819708462857895969),(306,114859759342597481028821024),(311,127008761045161),(313,1540281106246066198),(319,12416606375),(335,443220316574990212290379595807),(338,2028399433919380983149711151349784),(339,36269877760486248263516184),(340,2434136759790973803798492227059736),(343,1040455773099507878),(344,37783396371375504717447200),(345,37783396384898949862441016),(357,846779546229620893),(380,2028456387020017684960776139390982),(381,936862535235526815),(384,127008023109787),(393,144296673199045706213600313230392679481376),(394,14905428604010761609222),(395,14794739153262386675778),(403,1053969320760688806),(405,127008090284239),(411,1035946125889749142),(413,8670992152169519866010),(425,128108541427911),(428,127007620407462),(429,65289705903524282327285908),(432,128104380104841),(433,8634121175972521050284),(435,542278793642921171429886263318),(436,29319845736440270149992480),(437,560806112327559904653583697038207839625245),(438,12765628834200420605963),(439,12175328513094859710474),(446,115459191160925),(453,10884029392041627942946),(456,16926990841650492131688462),(459,130307833028780),(471,11437508292489815449622),(485,1026938926433665177),(487,1026937277300465809),(495,86871888371745),(498,111838108754749273594822706),(506,470970237928200221631537325737655631298570),(509,1589820702147141702),(514,8154420235271450837128),(515,313095338614961025132766470872015713861658),(525,8412692696942356586638),(528,569518311428350450713316040736),(529,8412683686993852940441),(549,8670987648019868377263),(550,968390482211307670),(557,66499000662499789755531306),(571,123314123386407213708361757),(573,86742825904327641916506138),(575,2028478672963555933725056765018140),(579,14832844956),(580,1058466322915647686),(583,111838108835818465202454612),(584,37783211944481459865616416),(589,309521583406471136706843377689),(591,123315045737123898500644930),(592,194620672491619),(593,1884387),(594,1917155),(605,569508637586435971745405419552),(607,21011517109174472350690418631313881809304802517024),(609,932345739924988058),(612,128106460790951),(616,1040455769877454919),(622,1621353597059530792),(625,15637995687),(630,126458468352090),(632,123617129618052973334986786),(646,1639370194860736556),(649,14430150809),(650,37783211917454912755327005),(657,10551929453568162258958),(660,123617277192009961460531234),(667,856724028316249778149726543898),(676,117570471193471488694116358),(682,8357145076113027251948350610014240),(687,1751936541212622854),(688,1035945575932575886),(689,1769950939722104838),(690,702640713217089569),(691,14315123789751604543522),(692,1823994135250550790),(693,1842008533760032774),(694,15089887040847405711394),(695,1040428282691272873),(696,4464548965583463874585),(697,3514655),(698,3547451),(699,37782916774058281973399612),(700,101167351988383),(701,15705358400),(702,3318025),(704,3481873),(707,3579078226246335963158),(709,3514649),(710,3547417),(711,113643491624268673533354039),(712,87971601817753),(713,3416349),(714,3514653),(715,10671595673),(716,3383583),(719,19647258443769736931311642),(720,3547423),(721,32947139636544433371283490),(722,14499591248083033849922),(723,127005942538415),(724,2454431560583041301546289728946210),(725,1765469334891249710),(726,126456051654710),(727,128658297241686),(729,2150183021712667094620374800023562),(731,32947139636541134836424714),(732,1819512530419695662),(733,3383599),(734,26599578080260235488075790),(735,262473514573395310948597170186),(736,1040449725517127863),(737,203421664428114),(738,1445687919737495574),(740,3449143),(742,3547447),(743,824246153520562329),(744,12214599737),(745,3416379),(749,1062978719844098255),(751,3579064710499651502097),(757,3547457),(758,3187043),(759,247613398103517356855681695750),(760,129206509478058),(761,15705358510),(762,3187015),(763,14942313105852063088706),(764,15052993570294320398402),(765,3252579),(766,36574286156395326617550880),(767,1414215499172503594),(768,2711851),(769,3383631),(770,3481935),(772,11806461178465904492561),(773,3187027),(775,37783211944482009621430304),(777,3383639),(779,29319845736440270485192726),(780,3514711),(782,2842945),(783,2842911),(785,3514715),(787,1044962122311065775),(788,122408203798455938494070850),(792,3514721),(793,296761951156356986660792284085953770250272),(795,124829265653040831970082903),(796,11585118278274758623261),(799,128653464494110),(800,1040432130981044275),(801,129207314784426),(802,11806208973589243494429),(805,3383659),(808,1819514179955556396),(809,96768768655375),(811,96218677125262),(812,1562766664964194318),(813,4464634531228745654297),(814,1058470170803519662),(815,8296213655892576140887563882840074),(816,96218006151313),(817,117570471175457090184601610),(818,3416435),(819,3449203),(822,1040449725315334227),(825,113808983597127),(826,3039547),(829,1540281106246066246),(830,32040297801471359153422342),(832,37783211921949166198521888),(833,100615380738099),(838,3383667),(843,1026942225639629000),(849,708154901664426648692720926751),(865,1414215499172503607),(890,37783396371375504784556064),(905,100616052662426),(917,10551947455322220896270),(918,27808651550416138681237526),(921,3394610784962370650134),(922,1445688469694636058),(924,27808651491857247890653210),(925,1878034033922203674),(926,16926990841650492131713038),(927,37783396411922746716946464),(928,37783211944479808718897181),(930,102815813828687),(947,117660227149882),(987,67133518578305132504567109716080394274),(991,117656066662489),(1019,125359158403281),(1020,113813011112078),(1021,2629919),(1022,1445673074652561430),(1023,126454038577241),(1024,11437373169657520209951),(1025,1292568831210160160),(1026,10551947470165694996502),(1027,1058459725644046478),(1028,1058459725644292241),(1029,29319698112935438443741216),(1030,1292568830941724704),(1031,3449209),(1032,1697892797673570336),(1033,837722313356206107),(1034,1026940026482163865),(1035,26599578134303431016497166),(1036,3088737),(1037,14020088509751536091179),(1038,36574286124865180886564896),(1039,12986944725439260139551),(1040,2892063),(1041,3088695),(1042,3383611),(1043,2892091),(1044,36574286084320138245832736),(1045,1058466873409683663),(1046,100617260548153),(1047,8523422700980246069390),(1048,8412692695292820635790),(1049,120960977617053),(1050,15975290227836303171598),(1051,129758144512043),(1052,1058448728514674830),(1053,87971601817742),(1054,10738720910),(1055,3732416480631746550397719739105311),(1056,120960977617055),(1057,10551947470165694996494),(1058,86441775180659589822799886),(1059,1040440377856114857),(1060,10604380193),(1061,968374535870169230),(1062,11437526296992653131814),(1063,11806479192865622130736),(1064,1693422187489067096),(1065,1035953272849572039),(1066,10551974489564368805902),(1067,2629947),(1068,309514328670813196232205615135),(1069,7490080713748104462364),(1070,19647258394216945615552526),(1071,1589839395187032124),(1072,126456051449903),(1073,1058460275534569670),(1074,14942159963120948469775),(1075,932341340871843994),(1076,129207985979598),(1077,87971601817750),(1078,2892097),(1079,1445708812874547232),(1080,10588683330128273858582),(1081,3121473),(1082,125358554357905),(1083,3383643),(1084,564566249888407863631789228186),(1085,2842939),(1086,2580767),(1087,86322065391674),(1088,1040455771153162409),(1089,29319845686888028321480733),(1090,1040449725382910154),(1091,3383607),(1092,36574286156372784414244886),(1093,36574286084320138514333728),(1094,2629943),(1095,19647073926779507122053142),(1096,2810167),(1097,3449175),(1098,2810143),(1099,26599578080272879938953242),(1100,3088727),(1101,2547999),(1102,10588822941716789379103),(1103,66497856869815823421882521),(1104,1040432131183337622),(1105,1396148323769171990),(1106,117659958714422),(1107,2892119),(1108,3416445),(1109,981870487184056384),(1110,932341891634380959),(1111,963869287847886934),(1112,14315123807345938333762),(1113,98967590600828),(1114,1621353595046060072),(1115,203423812059234),(1116,102815075917977),(1117,29319845722916825407553568),(1118,120411020517526),(1119,1062978718233223343),(1120,932341340804694166),(1121,1414163272303042586),(1122,120407261962390),(1123,3416411),(1124,2842967),(1125,968388282987126926),(1126,1558296054712688666),(1127,127006881996969),(1128,7674777888649368551568),(1129,5829873757557927419934),(1130,1044962120432017583),(1131,1040432130981970062),(1132,126457662914590),(1133,128656686170142),(1134,85766269542459),(1135,125358554357967),(1136,1053928081825734717),(1137,13824950319),(1138,13825851456),(1139,19647110820264355939139598),(1140,101167352111273),(1141,981870487116439579),(1142,102816686727318),(1143,102816686727321),(1144,100065759207481),(1145,15704260655),(1146,15704899680),(1147,14631010397),(1148,129206173802669),(1149,1058448728716075162),(1150,29319845736440270485192730),(1151,11806208971939372072977),(1152,8634058125027915120782),(1153,3039553),(1154,716158662750707862),(1155,968361341596418201),(1156,1053962723422486682),(1157,8080642281020750913695),(1158,1711436585998450748),(1159,37783211921949165929889821),(1160,3039543),(1161,103916131229862),(1162,102816753819802),(1163,37783396497499936803749944),(1164,85770028097564),(1165,117657945710681),(1166,1693481561117065272),(1167,1693419986251063352),(1168,13872496542762679066649),(1169,10604159006),(1170,1400686012351053880),(1171,4280086008104023801878),(1172,128649974456375),(1173,828762947891413043),(1174,1666400589724663858),(1175,571996609764109550677930729494),(1176,1053944579131490446),(1177,121510196510876),(1178,1396148323836420118),(1179,83567246254135),(1180,37782289463144991374442527),(1181,129207382008015),(1182,990912328639144095),(1183,118211393175753),(1184,3121467),(1185,96718529974000387191210001),(1186,96216797241383),(1187,1058448728581857422),(1188,711635265403674654),(1189,1666385743700254775),(1190,120410953302203),(1191,1053962723153674399),(1192,120960977617083),(1193,103915594293390),(1194,96218677321870),(1195,113812943978638),(1196,819740898450939932),(1197,113257818792014),(1198,87421577265242),(1199,1058466323049865370),(1200,10201014327),(1201,128107534688406),(1202,37782510941183411804045382),(1203,702630265642000443),(1204,1026942225639637192),(1205,936862535503962271),(1206,14564376781),(1207,120410617782426),(1208,120410952949902),(1209,119854821285981),(1210,100059853578291),(1211,262473514573408822846990909467),(1212,13872496542762007986201),(1213,102815746965555),(1214,932356186829086879),(1215,1445724207648178236),(1216,12654858277971051143182),(1217,15235342503),(1218,101167352160409),(1219,1292586425275514912),(1220,309504657042854804172140847118),(1221,11806479192865420607517),(1222,986391685037965471),(1223,113813011112134),(1224,71032767710572707816292511),(1225,29319698144468883111936022),(1226,29319698112917294823981070),(1227,86441553801713007995387935),(1228,10551803340134145040406),(1229,37783211994024354570240032),(1230,68916704768358342830153928),(1231,1040449725517127830),(1232,12765709902292852490266),(1233,1058473470949195949),(1234,29319845736440270149648410),(1235,61479147827040502342054075154961858594),(1236,32039412254177977467748358),(1237,788217356233130129),(1238,26296202859679909463449626),(1239,29319698112917294823981078),(1240,127008761110697),(1241,12987052816778052313120),(1242,129207784562893),(1243,36574286124867380446691360),(1244,309517654212968340240143351840),(1245,1589839395724034140),(1246,4612122915974116999197),(1248,70730646913566560335126560),(1249,47152719195977302779027515),(1250,12987052816778589241376),(1251,29319845686869884500393998),(1252,10551929453568162258970),(1253,29319845722916825340444701),(1254,116010826260658),(1255,842272098311438490),(1256,8560329705974331457736),(1257,36573400654127492019470361),(1258,12765561280205473407007),(1259,8117553796209854595130),(1260,37783396411922196961099808),(1261,29319808829436374502596625),(1262,2329486767356351424437063343924869841002446768916767563810),(1263,8707921672962785788108),(1264,927828391167115297),(1265,129207314800733),(1266,1418702609883824188),(1267,36574286084320138514137113),(1268,4612122915974116933661),(1269,114860719424487787185266717),(1270,37783396384886302861164573),(1271,37783396384886302861139985),(1272,12618009843415447429145),(1273,128655074705455),(1274,32947139672586426409041964),(1275,63140865388218089759925032312006836290),(1276,259998239548003133278107533346),(1277,1666395640714379335),(1278,96218408689806),(1279,126458199195695),(1280,990912328102273183),(1281,113652309244507546731610189),(1282,534850550051423518200377278608),(1283,32947139645564276338409478),(1284,37783396389389903294038048),(1285,96768164479022),(1286,103915862720668),(1287,120410079993883),(1288,10552235715936553009183),(1289,118207567044691),(1290,12617998487),(1291,3039579),(1293,101167351947414),(1294,12986944727638820380743),(1295,1044962121573015718),(1296,113652309244507546731610184),(1297,64987511270063823201181838),(1298,129207784661197),(1299,203424885522482),(1300,128656686366774),(1301,11806461196059701379097),(1302,113261911916591),(1303,103371717906756760513478743),(1304,510067869770698242040464367648),(1305,127008761372873),(1306,309514329630174497402702397472),(1307,309521583406466637505933828128),(1308,14020088509750865256508),(1309,128657021952174),(1310,1026942225773822109),(1311,100063947694134),(1312,14765744330),(1313,11806479192865622130720),(1314,11806479192865622065184),(1315,12617998506),(1316,102816619479190),(1317,130872714015405558066536474),(1318,8412701700842472407194),(1319,932332544577454225),(1320,1044962122311327951),(1321,1058466323519676623),(1322,120960977592525),(1323,123615100291544634567647238),(1324,8412701696994047139994),(1325,122407096840658888262115334),(1326,11806479223652350337056),(1327,117269494144196338226946082),(1328,122105197422654854925770786),(1329,986403780672577695),(1330,102816485294234),(1331,6715425585332478287929),(1332,1666400589724794962),(1333,1058449279075868826),(1334,96218878656654),(1335,120407194804366),(1336,1035927981598785678),(1337,8412701699742960402574),(1338,12987070831177367224400),(1339,129208052998349),(1340,57128423418805974448898184),(1341,8634058125027579388063),(1342,1035948325248549014),(1343,69823878784448976383066262),(1344,1040432681274695830),(1345,90552358967883720048954968876020908681155780154744857),(1346,1396148323836420134),(1347,11806208973588706598929),(1348,118210050654367),(1349,1040455773166624934),(1350,8523413693780991590574),(1351,1053941280395296874),(1352,13651113082135461191735),(1353,125908511481958),(1354,117112015798416),(1355,1666447872617324665),(1356,8523422703179806228630),(1357,7933054830278253674646),(1358,121510465020054),(1359,96718677547955175890878481),(1360,120410684514446),(1361,8523413689382676512911),(1362,7600761188634916823101),(1363,12349530278),(1364,7600896314770914394139),(1365,12987070831177165439005),(1366,129207784284330),(1367,26296202859679909463449614),(1368,927828388952268815),(1369,986391134678106271),(1370,103366643802285),(1371,810742502202261534),(1372,6899893027719043416128),(1373,98967590600768),(1374,1670904189352116284),(1375,102815008759950),(1376,100616455323807),(1377,102816753819818),(1378,101716571013289),(1379,127008760971335),(1380,842269349196808334),(1381,85768417288283),(1382,87421577068602),(1383,702645111263797276),(1384,981868288160776281),(1385,981886983817895994),(1386,118208238706845),(1387,37782510941183411468107802),(1388,116011027480730),(1389,7600842272125008134288),(1390,119857237205085),(1391,648584323549241423),(1392,69517699266885901120716844),(1393,103366643630231),(1394,846779545692618903),(1395,1058470170803527855),(1396,1040457423172321486),(1397,127008962691278),(1398,1058448728514478119),(1399,120410080772283),(1400,129207784300717),(1401,13825212463),(1402,1562782060006227994),(1403,65289410570967669760229521),(1404,15436726319),(1405,106393515834328600525152288),(1406,990912328639144093),(1407,981871586695684126),(1408,1058466322915647630),(1409,129204361732238),(1410,10201276503),(1412,5829855740962542395422),(1413,1558295504688332826),(1414,14362542169),(1415,109412682432649),(1416,120406858768467),(1417,8670996655768945770638),(1418,927820696397815889),(1419,7600761199081552486428),(1420,119860794867915),(1421,1035946125621092502),(1422,124806315221163),(1423,103916131229846),(1424,100616052662429),(1425,4219253764885110406635521900691482),(1426,702614872478982169),(1427,127005942538409),(1428,8707921672960638042284),(1429,14020088512499241410589),(1430,98967590600824),(1431,101167351980187),(1432,932346290217803935),(1433,37782510941183411803652118),(1434,129205234262191),(1435,7600851288121161269392),(1436,1058442681200779430),(1437,968375087236792473),(1438,1666395640378908759),(1439,98967590600821),(1440,124806650757288),(1441,8412557571359201657000),(1442,981870489063325789),(1443,8412710711340798935190),(1444,788225053955334286),(1445,12618117932005862875158),(1446,118209849516210),(1447,1040432681274720431),(1448,69823878640316744065187990),(1449,8523364137141049614495),(1450,8375664084311025746090),(1451,927840490828922958),(1452,15705358383),(1453,981870484633411611),(1454,3039519),(1455,96768767647783),(1456,711654509138894875),(1457,6862891406993494630427),(1458,79167052046361),(1459,98967590600800),(1460,1035926881885814886),(1461,11437373169657520111647),(1462,1062977069301235857),(1463,129207784317098),(1464,777516413555760094553181634604),(1465,15705161775),(1466,14497276083),(1467,842269349196734606),(1468,128656686120984),(1469,122408351372412926619615298),(1470,10551893420373096783894),(1471,103366643851421),(1472,824255500577480846),(1473,824254950418817166),(1474,1414224295198343194),(1475,788217906391629969),(1476,7969822200590522024072),(1477,96720780832567248749453344),(1478,981863890114289680),(1479,981853444753825856),(1480,8043708243427744768027),(1482,8043744286519219970071),(1483,11843201539279130247199),(1484,215421213946507966182341214239),(1485,240186664156269352916145717279),(1486,20771215915288153484462613428554760226),(1487,66498483964537087903039633),(1488,55617266144289887205113992),(1489,6973711525362110013470),(1490,927841584031473721),(1491,7600761173241754034209),(1492,13651032017342168522807),(1493,13651612981694099316791),(1494,1418702610219368508),(1495,1053962166686457949),(1497,10551974491763392094230),(1498,127558584156326),(1499,83569393541151),(1500,711652310518341665),(1501,927825092632322126),(1502,981883686357368922),(1503,837753100084912186),(1504,981886981669904411),(1505,83571206004825),(1506,85769960824925),(1507,927827291655610446),(1508,6862891422939030634527),(1509,711652313672720417),(1510,27506309415035391927640086),(1511,15704457263),(1512,1040450275608486038),(1513,8043618117555973234715),(1514,2129900615736198756450881027457048),(1515,309521583406471141105158324253),(1516,37783396411920545747304477),(1517,8670987648569691291822),(1518,86446239585456102966550550),(1519,810742502202245148),(1521,12550840477),(1522,15436726368),(1523,15436726396),(1524,114853708810557250100535356),(1525,586854611499638767804115968142),(1526,12987070831177367224352),(1527,128658297012282),(1528,128658296766492),(1529,128658297274458),(1530,8486484127351483146333),(1531,85772108242972),(1532,11584825526706189361181),(1533,11585118260681968443421),(1534,126457662496870),(1535,963869287847886937),(1536,1058466323049865309),(1537,1058466322847604819),(1538,981850695974756381),(1539,1053944579131293735),(1540,118210050850999),(1541,120411020517559),(1542,86871619936289),(1543,684626314707599393),(1544,824246153520562321),(1545,1035946124346056878),(1546,102815008759953),(1547,116010759012502),(1548,6457085592759994351759),(1549,842258348979519521),(1550,103366643867802),(1551,100615582834774),(1552,8486493186233220841626),(1553,8080498129543556177984),(1554,6789108968389319205000),(1555,945838393240854617),(1556,102816619511962),(1557,1058448729051619482),(1558,1035914782559707169),(1559,6752256010987332444249),(1560,842260002139545633),(1561,579425456084734774865587273760),(1562,3712052377263437740611910184402976),(1563,38219077860134004117917001414181601312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140611f819b0441 0x193612a88e9031d 0x39c074816f0039 0x66c1f7831b0802) (w 0x26432682810126 0x1b1405f860f11ee 0xb7437a828d0546 0x1f143bf87cd0a82)) (q (w 0x2bc412484350ed2 0x2ec0bd801b17e6 0x6a00ec4a30842 0x1934142417b8a3e) (w 0x3343e286f5051a 0x1dfc3b487cd05ba 0x2b444da83ca8637 0x147457887a10636))) (q (q (w 0x128c00e84ed17e6 0x108405d87c70f8a 0x30ac28f872e803b 0x1bd205dc7870af6) (w 0x117c12c808b105a 0x7460e82d50176 0x2ec232873e8177 0x2ee1288c1d05aa)) (q (w 0x150430784651841 0xfbe28f87ee8637 0x6c60e82d50636 0x2ee00e80bb1856) (w 0x16ba18dc73f04a1 0x10d4216801d1816 0x10d44ff44218176 0x30ac05d801b1826)))) (q (q (q (w 0x147c3c340bb8842 0x14845ed87a88843 0x13b600d84a30a3e 0x17ca326c2dd0e7d) (w 0x13b600e80bb09da 0x10b421a8c0b0491 0x141c232899a8be7 0xddc32ac4fd08c2)) (q (w 0x1e1c2bd851d0ef6 0x128c611878d0a82 0x1d3e04889cc8e6f 0x1bd4232828d08be) (w 0x2fbc16e831b11d3 0xf1434d431b84a2 0x1dc428e87649337 0xb74474873e937f))) (q (q (w 0x150432a8377137e 0x195639b831b0946 0x141410f808b182d 0x1ebc1bb8a7308c6) (w 0x19543f787e90a3a 0x13b439b84a30636 0x742f9801d0176 0xd441aa80e8803b)) (q (w 0xc6e1158a448177 0xeda276cbfd0fd5 0xa345a6465591be 0x2345f98c331382) (w 0x23c6134737803a 0x7439b87eb810e 0x1e3423e86dc8e6f 0x150446e874091d3))))) (q (q (q (q (w 0x9445f7857b17e2 0x1cdc2f98111020e 0xed41124737803a 0x23c5b785050856) (w 0x304c0ec844b010e 0x27361f18ad69383 0x1e5c3e383130f71 0x27fe28f85210e46)) (q (w 0xb5422a8be90f99 0x13fc52383650a0e 0x27fc00d81d90a0a 0x18ac31688771152) (w 0x3b40828add092a 0x1caa4ffc4a309ca 0x76411285990086 0x1c0400d822b06d6))) (q (q (w 0x1b8c085851f13da 0x1ee438e87910f6a 0x11043d881050efa 0x27044ff87bf086a) (w 0xdae00e84a30e6e 0xdaa371c4350e7d 0x23f21b5c01d0222 0x27343c6471d95ba)) (q (w 0x10c41a861a8e57 0x28c425f84070822 0x1fbc388851d07c6 0x1c7407f872b146e) (w 0x101e12480ed0976 0x150416e882d1115 0x12ee3bf87cd0ed2 0xdac043808d080e)))) (q (q (q (w 0x30d43c64407803a 0x28dc61b44bf8f0e 0x11a416c8ae08e3b 0x2a0c51585510aa6) (w 0x1664368880f0bc2 0x63c00982ab0b3a 0x1c44146819b022a 0x18cc142828b0226)) (q (w 0x1ddc28f801b15e2 0x1fbc3f487290f3a 0x128c25f871d0fce 0xcdc1cf808d0e6e) (w 0xdac0478087080e 0x23404384bb003a 0x743f5836b003a 0x1b744748bd68027))) (q (q (w 0x1d02089c7610f1a 0x3004307440785da 0x1b6c28e88dd0dc2 0x101e2a084070dd6) (w 0x72c24a88270581 0xddc415850508ca 0x1ddc28e88dd0f5e 0x41c08984070fde)) (q (w 0x17cc25180ed011e 0x7439b836b0026 0x145c28e87aa8027 0x14743bd401d89da) (w 0x18fc38541138f0e 0x2ee05d833886d7 0x1a3a1bcc3b106f1 0x44a203c16702ca)))))) (q (q (q (q (q (w 0x1c4a25dc8d902aa 0x147c61644bf8286 0x4c00d84bf09db 0x147402d86e08be7) (w 0x57c0b386eb0d22 0x21c07f813f0842 0x17cc00d80130286 0x1084276801a8843)) (q (w 0xd4c29844218026 0x201c1dd83cb17d6 0x1dec1a9c05d07aa 0x9043c2857b0a3a) (w 0x12fc6168c0d1092 0x23621e5c0130842 0x554384836b06a6 0x21241208c0d0796))) (q (q (w 0xd4e00984bf0842 0x159436e815d0d39 0x3fc09f80590797 0x1ea25fc143010e) (w 0x144c42980e100ba 0x2d342158425066e 0x6419c44ed8482 0x1741ea83bb00f6)) (q (w 0x30340a184bb0673 0x2db225dc8490482 0x13b414584e30966 0x13b6120842b066e) (w 0x12ea2f9c05d0cad 0x234043808f09da 0xd4c25f8c0d1092 0x4e21080130286)))) (q (q (q (w 0xd4e38481550f09 0x4c3f6851f0e85 0x12ee28e87ec8843 0x108426187ad0026) (w 0x13b628b87f0897f 0x12fa25dc4bb0f59 0x14743d644bf8026 0x14de29b87bc8c67)) (q (w 0x14da31fcc2b09d9 0x15cc31188450086 0x10dc153453781f2 0xc144d281eb035e) (w 0x11ac52282650aba 0x1c3c07c815505ba 0x14dc2f486890fea 0x1ef41f1863f0eea))) (q (q (w 0x12fc38787ed04e2 0x4c3e584210f16 0xc1434182be854f 0x125229bc5e90bb2) (w 0x188c31884531426 0x1fd416e846b0a6e 0x33431f877501f2 0x1c3c0aa87ed054e)) (q (w 0x1f2c210878b097e 0x4c3f686330026 0xddc5268488854f 0x12fe0668a7c8843) (w 0x14e2319c3ed12a1 0x19d4461463f9206 0x19d60ad868e8caf 0x1a42247c4a1091d))))) (q (q (q (q (w 0x1aca341c15702c2 0xbb450446758cea 0x19f6188867c8e3b 0x1d2233ac6830ce9) (w 0x3e4229468392c2 0x1cde02586b08e57 0x2f2c3638b650e09 0x1d0e4f087a28e83)) (q (w 0x1ec63ea81550f11 0x1ee638181550efd 0x1bea3d8c7b10e19 0x51636e86bd028a) (w 0x1b323f4c14d0d65 0x1a9a3f5c78902ca 0x58620386c702c2 0x101e3bd85190f11))) (q (q (w 0x201e3e485190f41 0x1fa23dcc7b90f81 0x19fc51c47e9828e 0x20b612382bc9057) (w 0x1c123f5c7eb0fa9 0xf7c3c086e7028e 0x1e8c28c87d4908b 0x26406080e490a7)) (q (w 0x240e14e856691fb 0x25860b08c0f0f01 0xc224e0cba70ef5 0x55c36949cd91e2) (w 0x234c38849e18d6a 0x5143f489e091a7 0x1fa655287ae828b 0x291a4f0c101120d)))) (q (q (q (w 0x1e8a4ffc30505aa 0x17ec32749c19382 0x1f5c0aa870e8bf7 0x4ec60c81408c9f) (w 0x1dec47386fe9413 0x28664ad87ac9427 0x28c63d685190fe1 0x28de3d785190fe5)) (q (w 0x18e659589410c71 0x271a539cbad057d 0x125a4e3c3a90742 0x16843158133074a) (w 0x271c22a862510ee 0x29f6066828a938f 0xa2c14682470b3d 0x16f22cfc1a11502))) (q (q (w 0x3cc39c45bd8296 0x225644a84189507 0x2a962cd88c708a5 0x2d8a093c1270441) (w 0x4d2570c131100a 0xdc44424b078096 0x2d8e43684989657 0xaba5b2c5a70035)) (q (w 0x2c7611c8221163a 0x3bc54387fb0265 0xf042348496950f 0x2e9e07781329727) (w 0x1262165c2590595 0xfcc2f74bad8c56 0xff61fe85ee87e7 0x7222f7c3ed133d))))))) (q (q (q (q (q (q (w 0x7260cf84e1055a 0x3aa5b1cb6311fd 0x1fdc03e40eb8fee 0xe4c1bc40e581ca) (w 0x16742e48b6a86f3 0xd5c1a884889763 0xd5e0d5852886a3 0x11425e5c43b0f15)) (q (w 0x9cc3bf4bd788d6 0x240648083bc97c3 0x2fa6088808b1211 0x169c3c580130f01) (w 0x2ff6009878a97d7 0x25e2165c2f70595 0x15043c648999132 0x2d2c2a0889892f3))) (q (q (w 0x2d2e23587809133 0x300630a88c708a1 0x10dc55588a7082d 0x30660d084d4981f) (w 0x115a610c52d099d 0x225409b4c2386ca 0x93c07789ac9867 0x30de1f18450986b)) (q (w 0x115a32bc6571521 0x2c0c0c7461f8c3e 0x30e643e89c89607 0x1d2261dc2290035) (w 0xb0261ec6bd0162 0x1a0a61fc1ed03ce 0xf8c20c468391e2 0x310e313801a9883)))) (q (q (q (w 0x15b2622c24f0585 0x187c4214c478466 0x2b843b44c4981f2 0xe4c4ef4ae197ba) (w 0x534447439389fa 0x7644ff488f8156 0x27441a784cc93bf 0x2f765d2877a93a3)) (q (w 0xdbe1b78601039d 0x6a300c1d51691 0x69c1104b4993be 0x27e60d889f89897) (w 0xeea1a7c34f0669 0xbd40c74c4d80b6 0x152c5484c4f85ee 0x173405b804d126a))) (q (q (w 0x188433388930c4a 0x10cc2fc454b87c6 0x22447d4c51885e 0x8cc11a890298a7) (w 0x22c2481c307060a 0xc1262ac3c70792 0xb7439c47fd8ffa 0x19ec1f18c008e73)) (q (w 0x1fcc23986ec9803 0x1dd414b876098af 0x1e2c0a386ee98b3 0x2ede5db878098b7) (w 0x168a62ec8fb0035 0x206c15e4c5f871a 0x15ba40dc5d31152 0x224449a456f847e))))) (q (q (q (q (w 0x31860588891882e 0x318e49a888d1485 0x602632c3ab082d 0x28ec4844c6785ae) (w 0x5bc57b4a3b8222 0x1fe61bb87f895ef 0x76411281b71071 0x39c1af8968836f)) (q (w 0x237c033435f81c6 0x414090406790ea 0xab41558bbc92d3 0x31ae50a814098d3) (w 0x31b615582530509 0x31be05b88950a45 0x24ce230893308c5 0x884638c23b031d))) (q (q (w 0x2eda639c2530a02 0x1b1c382814d829a 0x21cc51c4bb7981a 0x2f843be4873860e) (w 0x31d657f870497c3 0x13fa1a9c3530fa1 0x4c43874c7783b2 0x1bc45d3871098f3)) (q (w 0x24540c74c7b8eee 0x2c46074c7d8372 0x31fe0588416981f 0x21c09f4c81886e) (w 0x2922641c05f10ce 0x2ccc3bb4c85833e 0x1cac29a8a389667 0x231c45482bf0e57)))) (q (q (q (w 0x210c07c859b0ba6 0x10d424a4c8788d6 0x7e625981f89913 0x322e30d85a1026d) (w 0x2ab20a6c0d10299 0xaac4c24c8d83ae 0x304607f8c10930b 0x16ca0e4c2450391)) (q (w 0x51c54345b382ee 0x27e625489f8828f 0xbe21f9c30f07e5 0x12b41fa42f9861e) (w 0x277617f89dc87eb 0x4ca543c1d91559 0x200e02482311006 0x6a482c1031209))) (q (q (w 0x10d44db4aad915a 0x25264a486f6991f 0xc14436c86d1911 0x2132648c6fb0e0a) (w 0x82c5b54c93911a 0x194e1158652992b 0x2f4a64bc29b136d 0x1cdc3884bd396b6)) (q (w 0x118443f86da8e6f 0x21fe227846508fa 0x51232cc65908a5 0x1d420a2c143024a) (w 0x1d7a64cc6c50156 0x1f643fa86d11242 0x7fe0ff81249937 0x327635d82a30ee9)))))) (q (q (q (q (q (w 0x1d925bbcb770035 0x327e37f87a101f2 0x1c3a327c64f0f15 0x31643a34ca19292) (w 0x328e14b8a4298b3 0x23f2652c0c11849 0x11ac3d74ca7902a 0x32ae0d382269953)) (q (w 0x237436d82ed0eed 0x32a665487a0995b 0x26e2638c23f18e1 0xe0c2df49b985ba) (w 0x32be05f8a808b7f 0x32c61b98ae702f5 0x7e627e81f90a09 0x32ce00d80cb1181))) (q (q (w 0x30de3be8365186d 0x30dc1de83251881 0x125c315861310ee 0x50c00d805f08d6) (w 0x1e2a61bc77d014e 0x301c13d4c41886a 0x5cc341848115fa 0xf74064874914de)) (q (w 0x18ac2e68613082a 0x1dfc62084990c6a 0xf54659877d186e 0x1e1446080a711be) (w 0x139400d805f077e 0x6444514c078286 0x120457e87611262 0x25c4607877c986f)))) (q (q (q (w 0x1e3460382fb064a 0x303e02f82050286 0x186464089710ef9 0x30dc17d85cb064a) (w 0x29c3c686dd180e 0x81408688c1181e 0x1e0435e878900be 0xcbc4ab497187d6)) (q (w 0x25c44b783230af6 0x29bc4af84c30e92 0x17c3c2810d10ce 0x130c02f8aa08987) (w 0x115c43d82c28987 0x19724abc3e3049e 0x255c5d48365093a 0x199c00d851b0f12))) (q (q (w 0x1d8412782c30baa 0xf7451381a28cbb 0x1a0a4abc99f0666 0x85409b86fb018a) (w 0x255c053827d126a 0x1724333865d0efa 0x17642ea87870ae6 0x1dfc161851f11ca)) (q (w 0x6c3b0824f04e2 0xf8c496878c8cbb 0x255e3b0824f0f16 0x1b7442481431641) (w 0x25c63c0869d02ba 0xb44ab82b701f5 0x114422987490172 0x21dc346897117c2))))) (q (q (q (q (w 0x5740a9862b0c26 0xefc1ea869d0926 0xc4c47283e3081a 0x1c643c0878b086a) (w 0x147c290851b0efe 0x2282016c7790036 0x56c35340fb848e 0x56e1e586e70f02)) (q (w 0x125424c83c3093d 0xac0f185b282bb 0x1c3a1e5c2bf057a 0x7a235ac6b50546) (w 0x8f455b41e9868a 0x2b1407142398472 0x8f60448083058a 0xdaa4abc05d11b5))) (q (q (w 0x255c11c8227033a 0x5c11e810511f6 0x255a11ec143108a 0x3ac0924957966a) (w 0x89c08280990372 0x8e400b807b0e12 0x50c422823d12ae 0xe3423f40eb976e)) (q (w 0x3ae0c280ea8373 0x3ac4228ba316fd 0x8e455a8ab68473 0x3ae42280eb1746) (w 0x18e211cc09912d1 0xf8c32d423d849e 0x18e628e86c088ff 0x1da40788b610db5)))) (q (q (q (w 0x2a94098495796b6 0x1b8416d877a92d3 0x289e28c8a8e92e3 0x2a3e04680830245) (w 0x207a550c2a30db9 0x167444984170746 0x125240fc5990c56 0xc1c182849703d2)) (q (w 0x16642c985e10c56 0x1aba552c2db0b36 0x1aca55ac7d702ce 0x57c35e4aa19542) (w 0x1b9a359c6b30d8e 0x8045b3415782ae 0x26b43824b5b84d6 0xd441914b618ea6))) (q (q (w 0x2bb43b04b7f94a6 0x201413d8aed8086 0x2e8e2d085cd10aa 0x2e8c31a8bed0f19) (w 0x534341878b0886 0x2e8e35e87490156 0x24d4004802501f9 0x173442a813104f6)) (q (w 0x2aac2a886790b42 0x1c643bc878d0a82 0x3f6055814d0886 0x215413d893515d9) (w 0x2bb605585a10b9a 0x2e8c576863501f9 0x1af434187490f16 0x19e44bc892081fb)))))))) (q (q (q (q (q (q (q (w 0x2bb61a483fc92f3 0x35c13d8009009e 0x16342e6885501b2 0x12541c389790b42) (w 0x1c643bc87830932 0x25e6055814d0886 0x173442a821504f5 0x6c4bc86350b42)) (q (w 0x1e2c35e80ab01fa 0x2ff207ec6830e92 0x19524bcc785105e 0xccc40a844706e6) (w 0xf344314ba397a2 0x2e8c53b881497a3 0xb0253bc77b0f0a 0x320c5db49e593ca))) (q (q (w 0x66c0c78113130a 0x1e140ea88a10516 0x148453b4ba38286 0x114c1f1877d084a) (w 0x41c040877f08ca 0x21dc0768c0d07be 0x2060a1808f010e 0x2c841efc9670f19)) (q (w 0x6c0ed81f70102 0xb5412381431746 0x93c3a480870582 0x3b441281cb0586) (w 0x2392040c7810ec2 0xf8c3be81a5133e 0x197445584530e92 0x43407f810b0efe)))) (q (q (q (w 0x234043887701da 0x25e43be41a5811e 0x1dfc235845307c6 0xf7c08a810705e6) (w 0x78412e824f0e92 0xadc0ed82c30582 0x21c43b882501da 0x3f20fbc1cb0f02)) (q (w 0x10944cf8c13102a 0xf8c4d4877d0702 0x1dfc455845308aa 0x7dc3b08111020a) (w 0x2ac402780570bba 0x4cc021805310ca 0x1e1400d81a50df6 0x166407687190ef2))) (q (q (w 0x23c04381cb10ee 0x2ff2027c78109ca 0xb0c12787491142 0x3b402781d90ec2) (w 0x23404381cb104a 0x306c040404f8f02 0x26aa027c781009e 0xed42824081817a)) (q (w 0xb4c048842b066e 0x1e1c0a085170f12 0x2b644cf41a58946 0x112a0d2c1a511ca) (w 0x31c420382210996 0xb4c04882570856 0x23041698b1b0f0a 0x101a0d2c44f034a))))) (q (q (q (q (w 0x19520fbc8c103b2 0x267c25284fb0802 0x23941958333151a 0x7dc00d851f0f0e) (w 0x31f20d2c785034a 0x148400d41f783ae 0x7de0fb82d284bb 0x29ac0ec856f189d)) (q (w 0xbce3c2811311ca 0x1dfa0e3c1c706c1 0x201402180ed1626 0x2dc3c285230262) (w 0x17762a08a9086c3 0x197631a85750579 0xef421580cb00c1 0xccc25148ab87d2))) (q (q (w 0x22ac10f8bb492cf 0x237c2958967077a 0x13f428183d50f0a 0x11ac01648ab8a4e) (w 0x2652016c781089e 0x1e0437d88490092 0x3b41df810d0d3a 0x21240278bac92cf)) (q (w 0x10d44b3801b0986 0x293428188ab0efa 0x1e2c3c083bf06ee 0x149c3c283d107aa) (w 0x89c0d08bfc809f 0x26544e480430e92 0x10d424c86350b42 0xd843b049678f16)))) (q (q (q (w 0x89c0d3857b036e 0x2ff43a485230086 0x10d424c86350b42 0x142427943618f16) (w 0xef424e83650b56 0x157c2b18567099a 0xa4414c83250ef6 0x264c5838045008e)) (q (w 0x1d2405b852316d6 0x8940c881a10396 0x1c643bc8783044e 0x17342d082050f1a) (w 0x1264315864b0c6a 0xd3a279c4b5086a 0x148c3a488d50766 0x168420684f30086))) (q (q (w 0xefc21a84990c6a 0x14741b0877a869f 0x1bec424834f0f0e 0x1e04295852f077e) (w 0x2f821a7c69d0f16 0x10d42068141014e 0x15821b0c4c30f02 0xd8407689a106ca)) (q (w 0x10343c684c30efe 0x126431588770c26 0x1e041df878b086a 0x1af21b0c11300be) (w 0x58e0ad81630b2e 0x1d821d9c69d0f02 0x1dfc4c885a712ea 0xf741f18247051a)))))) (q (q (q (q (q (w 0x150429c853b103a 0x1264315868d080e 0x10344e8849d086a 0x13ec48044f3877e) (w 0x28bc02f84cb12fa 0x17c456877f044e 0x18ac30984f30986 0xd841df84350932)) (q (w 0x14bc1a783b306c3 0x1e343c587810a56 0x14ac2978360869f 0xd863c6878b0f02) (w 0x1641b081431079 0x93c4934361869e 0x101c4a387610a82 0x68424e8749016e))) (q (q (w 0x89c0c8811313a2 0x1e2c1b086fb0a56 0xf54206852f0f1a 0x28f441944f3869e) (w 0x87c281456387d6 0xde4089840709a6 0x14ac29384f30ac6 0x21d41b08845066a)) (q (w 0xf641ea840d0f0a 0xbcc3b04379869e 0x158c3bf80f9080e 0x2e22179c0ed0f0a) (w 0x1cc11080fd04fe 0x76461588fb0816 0xdec43c845f128e 0x1dfc3b0893307d6)))) (q (q (q (w 0xbcc36e80f101de 0xf5c3c2887507b2 0xd8437d896701da 0x1e041a783d506f2) (w 0x1bea039c3bf0a5e 0x32c06680fd81fa 0x119441988e884ff 0x29fc060827e85e7)) (q (w 0x1d8417286dd020e 0x22a42ad82d5166a 0xfb417984970c5a 0x101c3c285410226) (w 0xefc3c0878b0f1a 0x1d2406688a084ff 0x150429d8247049e 0x1d8431581130d1a))) (q (q (w 0x11ac45f849d092e 0x9fc3bf8b190726 0x1e043c5878d080e 0x1cc3be8527077e) (w 0x1d241468bea84ff 0x18bc4078921103a 0x1e043c584430932 0xefc28986bd0a82)) (q (w 0x1e1446f878d0f16 0x9fe039877d04fe 0x4fa172c3b31091 0x2eda179c0590196) (w 0x21d4179834f8a26 0x1df413f814305ca 0x2392039c78500e6 0xb96039827f87aa))))) (q (q (q (q (w 0xb9434e81631091 0xb43bf41638f02 0x1e3428d8789009e 0x20ba016c0730036) (w 0x1e243c388ab0762 0x6c3c2851b0a3e 0xb96065804f80e6 0x2e3a179c07311c9)) (q (w 0x18ac455849706ee 0x4d428d85990f12 0xb43be804f014e 0x1e041df804905e6) (w 0x58c039801b0f1a 0xb9437d404f8d3a 0x2394016877d009e 0xb6039827f00e6))) (q (q (w 0x115a027c9fd0035 0x58e1f1807381f2 0x6a13fc51b0f11 0x147c38542e58a36) (w 0x1f5428b87d285e7 0x1fbc17686ea86c3 0x1f0c59e87b486f3 0x10421bdc4ad094e)) (q (w 0x15046474393886a 0xa2c0e28b428767 0x20121ebc4b10512 0x1ac2279ca430ff6) (w 0x17ac54f452f8092 0x1ed61558ba08c97 0x30a2419c91b13cd 0x321425148798222)))) (q (q (q (w 0x22c043895e9157 0xe641cd8530917f 0x23ec5068a6a8733 0x11942308adc91ab) (w 0x249e28c86e09237 0x259e16a82d11959 0x25624bacc21044d 0x21124bcc28d0e9e)) (q (w 0x69a4bec1430276 0x148a0d3c1bb0026 0x16842e68309192a 0x26a633c89918bd6) (w 0x27462328a4111ed 0x186c30985eb0aa9 0xb541678cac8aab 0x23dc36e89790d02))) (q (q (w 0x23c37786f11232 0x1b824f3cb7507da 0x309a506c6eb0a3a 0x2b3c12480c113ce) (w 0x279e21686ef086a 0x103c517c68d1259 0x264253bcc630bc2 0x1b9a4c8c6d912b2)) (q (w 0x10d437349e793ce 0x23c4be4a918dde 0x2a4412480c1084a 0x25f65fb89e7085a) (w 0x2144e7891501cd 0x26c4e749e7811e 0x292204dc9e70126 0x23b40c4810b18fa))))))) (q (q (q (q (q (q (w 0x9640e982d293cf 0x23b4156810b17be 0x772476c0c918da 0x9644778a4903ee) (w 0x148437041f78216 0x1ba447681f69523 0x32437489e70192 0x23b60648a0883ef)) (q (w 0x22844f3c0130dcd 0x1bbc4768a09811a 0x282437748ed8192 0x246440e4a098192) (w 0x4c58b8a81051a 0x230409d81430dce 0x1bbc47689ab1412 0x1bd2476c0c912fa))) (q (q (w 0x25f437786f1195a 0xdf465688ba9413 0x1a4437389790462 0x50c5048aa102da) (w 0x3244be86ef0276 0x1a441468b2e8d23 0x1b740fb88ed0dae 0x56c02d8a908d23)) (q (w 0x1a445048143027e 0x1b740fb88ed0dae 0x16c41e41f78192 0x2802348c14302b6) (w 0x2fb423288f710b6 0x18c43488a09136e 0x1bc448c85510cee 0x1bbc28d85210dc2)))) (q (q (q (w 0x7dc4ac86e712fa 0x19840ad46918dba 0x1a4634886d70286 0x43c3468a9708bd) (w 0x19bc23288f7131a 0x15444db82d5195a 0x1a4437889190dea 0x25644be86ef0dce)) (q (w 0x1b820fbc6dd03ee 0x18cc12446919602 0x2fc411381a11322 0x17ac18489df0456) (w 0x32b433c846511ee 0x246437a8551136e 0x25f437786e70de2 0x20f60fb86d30dba))) (q (q (w 0x256405f8a8113cd 0x1bbc41e828d1542 0xdf439f483d8dba 0x25f437786f1195a) (w 0x2fc142808d0dce 0x1bbc550828d12f2 0x256447786dd12b2 0x1bbc476c28d1542)) (q (w 0x1a4437649798dba 0x146c29088f7077e 0x1b9c48c89b7103a 0x1bbc41e86d712f2) (w 0x216c577469192fa 0x148416a88f71596 0x246437a89b70a36 0x1bbc50486e70de2))))) (q (q (q (q (w 0xed4370483d92fa 0x26dc28c84d51236 0x12945f8821f01da 0x27fc09986e70dda) (w 0x19e42f585a113be 0x246437a8551195a 0x1b4c4be86ef0de2 0x1b5c348804303ee)) (q (w 0x1bbc47686dd107a 0x7de0fb88450dba 0xe72348c05b105d 0xaba01ec37f007a) (w 0x22b4518437f8342 0xc1c446827c873b 0x23040c88143014e 0x1b5e518822910ce))) (q (q (w 0x1fb241ec05f1461 0x1b5c28b875d11ae 0x1c3c11587f1107a 0x72c387878b073a) (w 0xae415d80ed039a 0x6843f641cd8eea 0x152215cc5170442 0xe7609a8131008e)) (q (w 0x2d8a36bc4351555 0x216e0b282a30886 0x9ea476c9fd02e5 0x21f45d349198536) (w 0xd41b7491b97f6 0xb0422a81e50046 0x164c2e988c70232 0xd621d8c7e8047)))) (q (q (q (w 0x22821b7c2971735 0x684524497984ce 0x26460d0801292fb 0x132611384c90775) (w 0x263a4f3c3a3112d 0x19cc24c4a01865e 0x1664449862b082e 0xe142db46738b3a)) (q (w 0x26e422a81e7005e 0x16de52285e110ee 0x8ec5a78ac31575 0x8843c28c730ade) (w 0x322a504c1d90342 0x2a463bf8be101f2 0x2a444af824100c5 0x1df435e878b0876))) (q (q (w 0x22c06680bf0df6 0x88402180870192 0x28243b081a111ae 0xaba54bc8a1014e) (w 0x68453e895f0676 0x228454b80870116 0x2a445e5877c9543 0x29c50487611542)) (q (w 0x32437d81a114fa 0x10c45080bf0d7a 0x11940a288049523 0x3e430d89d30b42) (w 0x10ec37d877f17c2 0x1e2c550877d0d7a 0x89c0df818f1226 0x21c05f807f1522)))))) (q (q (q (q (q (w 0x2a5c0ea8a7d0192 0x28243b081a10f0a 0x1fe5a788a1014e 0x1fc3c2825518e1) (w 0x13dc0168530828b 0x7540c78881038a 0x5142d3822104ce 0x1cbc0d0878500fe)) (q (w 0x118c159877e805b 0x1df43c08c410f1a 0x30641928a8b076a 0x169c0d0878b051a) (w 0x1cbc01684a5080e 0x6844988091011a 0xf5a03fc72f005a 0x74c16282c915c6))) (q (q (w 0x129431381a100fe 0x285203fc72f005a 0x6220a2cab91226 0x22040a281df017e) (w 0x129403f88a1169e 0x1fe39781a1005a 0x1af437d843b0b79 0x33405f80c90efa)) (q (w 0xc943c582410d3a 0x12940d082211832 0x1fc46b8043005a 0x99c638402d8e5e) (w 0x8840168a811142 0x1cbc0d0878500fe 0x1fe4bd827c805b 0xaf20a2c28d0b4d)))) (q (q (q (w 0x15d40e2ca8516be 0x293a0eac24f0b9a 0x1adc29086c101fe 0x11ac39c41df8cc2) (w 0x119c23488b084ab 0x2ee40ef86b284cf 0x77e0a181610d8e 0x93c54282070579)) (q (w 0x16f631c86ca840f 0x1d3231cc5210d81 0x1eb2330c6990096 0x1f5a359c6af0096) (w 0x54e38786af02a6 0xf8c362843b0f95 0x1aea35bc4170832 0x2dc124472f8156))) (q (q (w 0x1df627687ec8e73 0x1fd41b28b4508a9 0x128c440c7cb15ce 0x10c099859b118e) (w 0x1874440497b8e1e 0x8ac3c584a3060e 0x291c16a897b044a 0x41407684ed096a)) (q (w 0x1c3c62d810b0222 0x1f5a30ec1050216 0x2dc1f1896908da 0xc0445087bd0eba) (w 0x1f2c62d861d0fda 0x414088870f0dde 0x3b4043808d0216 0x22064b987d68c3b))))) (q (q (q (q (w 0x10c02f81350e1d 0x9a430e82d292f7 0x1fa4e9c953165a 0x172411582210322) (w 0x1c3c2ce861d10ba 0x274c021805f12f6 0x1fe3c582d50eba 0x30ac11582b90fe1)) (q (w 0x17c387861d10ba 0x42c63c42b98086 0x1fc42cc88fb01da 0x2d0c18385170bc2) (w 0x235c4a9822b0fda 0x1e2c03f82b9044a 0x187416887e505aa 0xae611f822080ff))) (q (q (w 0x3a440a8cb109d9 0x2dc05587bd0d9e 0x1b3a276c0830fca 0x25ec0a1814b01c6) (w 0x13b413e85cb0ae6 0xb4c12380890106 0x1abc02f870f158a 0x1fb40dd819100ba)) (q (w 0x255430e819d0946 0x52e15c819b0eba 0x267c03f80b70f79 0xbdc3878c4b18b6) (w 0x2cb43ae88c103f6 0x299412c80890122 0x52c30e8a4705a6 0x14c20a5c4bb00ff)))) (q (q (q (w 0x23e463b8b19098e 0x7ec10082211462 0x2cb40cdc07f05a2 0x29942b782b98296) (w 0x52a276c1d90296 0x14c230ec1d90ade 0x24449e848b152a 0xdd411084c700c6)) (q (w 0x7ec4a9820105ee 0xb4403f8b2d11f2 0x52c2768a6505a6 0x2cb2100c61d03b2) (w 0x76453281b71592 0x1ef444e8522898f 0x2443878a7f18b6 0x68402c80890eba))) (q (q (w 0x2a1c11082010322 0x2cb40fd82f70336 0x2994168814b0fca 0x10c0ec82d3048e) (w 0x7640a5856f098e 0x316c4e387d68297 0x4143e587f5168a 0x1fc3d680ed0222)) (q (w 0x52c085870f03b2 0x7ee13787ec8337 0x80648480911565 0x28c2263c19b1079) (w 0xaac0c744ed8336 0x1b3c12c8281055a 0x1f9405b80ad0eba 0x145c3f6461d814e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc430e87bd1516 0x87c0e984c70e1e 0x66c25284ed00fe 0x7ee28b81fa8c3b) (w 0x22c21681710135 0x2bbc2318367189e 0x106204dc2570222 0x1ef43e583e3158e)) (q (w 0x1f5c04d883d9516 0x1fb45518a8b0f7a 0x1740fd818f0a2e 0x12943f287f1098e) (w 0x66c03f81d3043e 0x18744bd859d1126 0x1a0c4c5409b89da 0x1fd414086ef0f16))) (q (q (w 0x118c48a8c4f0116 0x95c3f2811115de 0x224c2f0809b107a 0x2a8c4bd859d0b32) (w 0x7ec0c785170fda 0x12943f287f10c3a 0x13b403f81d3043e 0x131c02e81530336)) (q (w 0x3194291409b89da 0x18d431585a10c26 0x24e43b24153816e 0x66e29087af0f42) (w 0x168a0fdc1df0d79 0x75c523461d83d6 0x3e416e82be907b 0x93c14783ca913b)))) (q (q (q (w 0xe944c9493d835e 0x10dc40f81350756 0x8ec59c43ab815a 0x286465489b692f7) (w 0x274e584870e9317 0x4ec02d80ff02b5 0x20ba504c143027e 0x30143eb4a8780be)) (q (w 0x2a5e5e187d89523 0x4744b78a9d0915 0x31c41104a9d8c66 0x112c434842b1306) (w 0x291c54488c1153a 0x42c53282d30122 0x1cfc15c48698196 0xdf421687f30faa))) (q (q (w 0x742b78c4f084a 0x299454481431182 0x32c52382d50216 0x24443482010fc2) (w 0x42c06588c105a6 0x63c137801c8403 0x42c06588c104ae 0x76425287e103a6)) (q (w 0x3740b942b98402 0xb3c049811b084a 0x50402c8a890572 0xf215cc10b0196) (w 0x14942958c4f090e 0x28cc267826f0646 0xfa404882cf003a 0x87c3f084a50572))))) (q (q (q (q (w 0x8040e981d91216 0x32c0a080591182 0x9b4052403d8216 0x24c06e84090236) (w 0xa5c38e4093884a 0x2e9450c854e814b 0x6943bf40dd8ef6 0x87c267801c8237)) (q (w 0x139404884a505a6 0x24e04982ce834b 0xa5c44385e113fd 0x87c263811b109a) (w 0x91c25284cf0322 0x69419b89090126 0x2a240a188c104e2 0x32c0a0803d09ca))) (q (q (w 0x203c06e40938216 0xa5c18285190bca 0xb3c16a84ed04e2 0x9c41f680910236) (w 0x32c54481431182 0x214a0d2c4d70216 0x131c14b85191316 0x23040a08425085a)) (q (w 0x42c138811b09ca 0x139404981a51212 0x2a244608143007a 0x7201ec10b0196) (w 0x230406a897d1856 0xf6085803d0196 0x1af2049c10d1531 0x46e3c587810936)))) (q (q (q (w 0x46c0b489eb0db9 0x18b42ba88771152 0x12541e286350c56 0x1dec01e87610f02) (w 0x4ec5a58785150e 0x50402c869d0f1a 0x1e2a08dc425085a 0x125c315868d125a)) (q (w 0xf741278781078a 0x1645a5869d0236 0xf43b0878d0282 0x46e3c28a870ef6) (w 0x3fc36e823d0f15 0x1e14049877f0236 0x32c01e87610f1a 0x6960a18ad48237))) (q (q (w 0x32c09f805902b6 0x292c31a42018286 0x9b645d84950456 0xae63b285190ee5) (w 0xcde3e084350f95 0x102615e89410ab1 0x4a2243c827092d 0xfec644409f813e)) (q (w 0x1bba094c46d086a 0x1562111c7d70446 0x6e62a0890d0372 0x98e3a982630e91) (w 0xee426483970a61 0x323a1cbc05d07aa 0xfee3ba876b18b2 0x1e2a24dc3bf0a61)))))) (q (q (q (q (q (w 0x57c3b544c7956a 0x312a264c7610db6 0x1f2a276c18303a6 0x20442a7452581e6) (w 0x2f743d6877b0d3b 0x1e1614b869c8e3b 0x1012292c5250ddd 0x70e20580e70386)) (q (w 0x66613c819904ed 0x1e020abc16502ad 0x55e0fd8157164a 0x2dec51f86471441) (w 0x10163ae874b0eaa 0x93c62c440b901e 0x196a408c27d04f6 0x286423f465b8a82))) (q (q (w 0x21a629087a10f5a 0x224c3158a1d0cf5 0x2592485c62110ee 0x242c22883a1074e) (w 0x24445d443a187c6 0x2af42ee490b950a 0x71612781c49283 0x12921d0c46b0741)) (q (w 0x10d451849659072 0xf8c4f849eb90a6 0x291c10f8c6a93e3 0x289c5ab49ff8216) (w 0xa5c1824a1d847e 0x1e341f1865a9443 0x17ac510877f0d7a 0x29ec19286b70c36)))) (q (q (q (w 0x129402f8974944f 0xc1416a898c92eb 0x221c30c85e10d6e 0x50c341827b0b96) (w 0x4f412b8abf014e 0x1e2c0858b2d0282 0x644192805f0eba 0xbea35bc975033a)) (q (w 0x129435b84cd0a56 0x1ade0858a648a57 0x251c0db8b6f1682 0x14ae02f852b03b2) (w 0x130a4bec0c912f9 0x221c51385e11442 0x354635827b05aa 0x2afc34189750322))) (q (q (w 0x314c0538c830286 0x14ac02f810b0282 0xc9a295c97d0492 0x2994638497583b2) (w 0x8842958aeb0216 0x24762a0891c92fb 0x25d6295897512f9 0x28dc62b8473124d)) (q (w 0x2bac35b818e924f 0x14ac4ba819d043e 0x25d655f86828d6f 0x101c51b89eb0de9) (w 0x50c4ba8a3105aa 0x251c11282c7027a 0x101c08588d4858f 0x249c5f4880692eb))))) (q (q (q (q (w 0xc1c2f188a9121a 0x25d447d8a31146e 0xbd413482c70456 0x4f40a1814105aa) (w 0x9a629582490216 0x2cb40c788330d91 0x89a163cabb167e 0xb1c0db819d143a)) (q (w 0x50c13482fd02d2 0x14ac16a810b027a 0x6f425284ce84d3 0x63a0cec1b7033a) (w 0x14ac0ce8b4115d2 0xf8c4c68806833b 0x6f629d8539048e 0x3742a8834b13f1))) (q (q (w 0x1a342f5866f0606 0x142427381bd0cd6 0x28c451b8541080e 0x37628c8bdd0e36) (w 0x203c163c9eb0aa1 0x374273c5590d0a 0x28dc2a0851917ba 0x139c51840dd9462)) (q (w 0x150416344e7946e 0x17ec28642c79462 0xc0c0de81eb0942 0x19e433785eb0d1a) (w 0x28c42a0838d058e 0x7ac21c89f8837b 0x203c18185510a9e 0x243434586850bd6)))) (q (q (q (w 0x1c9449484e7037a 0x101c2a080dd0eb6 0x96c25a8a31146e 0x6f64ff883881bb) (w 0x92429580dd0339 0x153a06ec269037a 0x184c407841909a2 0x67618485e10bca)) (q (w 0x201a163c0bd0d05 0x6741ee83e31212 0x4e625281430272 0x67647085190fd1) (w 0x4f416380a70271 0x15040ce81010282 0x8ac5188a37080e 0x6f412489ff044e))) (q (q (w 0x1adc295826901ba 0x6844b2837e81bb 0x6c29586b701ba 0x4e61e2849881bb) (w 0x28820ceccad07bd 0x31dc00d41bd90da 0x145c28f87e104d3 0x2a12163c4b3095e)) (q (w 0x12bc2ed43df910e 0xb943f044e78966 0x1f8427387a68a1b 0x139e00d82e50a42) (w 0x176e31382c716d1 0x61c25884af09ce 0x15422fdc18d0316 0x2ffc1a98ab71352))))))) (q (q (q (q (q (q (w 0x1e9c528852b115e 0x1f8416385190fba 0x12cc25884af18ee 0x299c59f87e50eae) (w 0x17ec0c3818d1576 0x2daa1a9c4e70316 0x133c4578ab70322 0x1f74528852b110e)) (q (w 0xc241638a1d0bc2 0x8ac12086ab02ce 0x6340c38abb0962 0x12bc63b87d10316) (w 0x2a4c5ff44e78966 0xf6c0b3881d058e 0x2aec190831d0d56 0x1f440c5818d030e))) (q (q (w 0x1e9a163c7e5077e 0x2cfc16383d50a32 0x61c25884e70a62 0x31dc3f0818d0316) (w 0x9c453384b3095e 0x62c0c681871576 0xb1c2ed8756858f 0x62c0c384b1095e)) (q (w 0x2ffc60042c7831a 0x7e45498365115e 0xb9429087e10f4e 0x6343ee84cd064a) (w 0x12c40c58187095e 0x147c00d87d108d6 0x61c45983530f8a 0xb1c00d818d0316)))) (q (q (q (w 0x1c240b48866858f 0x3b407c86e90d92 0x11ac12a8a830ae2 0x72c1b283770f8a) (w 0x1f843d384ff03f2 0x12cc25785170a3a 0x61c55d82dd0fa2 0xb1c3b7818b031a)) (q (w 0x6340c581871166 0x14320bdc17b0fca 0x62c16384b31652 0x20dc15e41f9895e) (w 0x171c40d85d30fc2 0x299c59f824f150a 0x6440fc86270eae 0x12bc0bd87dd099e))) (q (q (w 0x1dbc16e84b30962 0x61c4598abb058e 0x19540bdc18d0316 0x201407c861e830f) (w 0x6363df87f48317 0x6760ce8cad0ec1 0x7e63538b8d092d 0x95624c88a70825)) (q (w 0x20c2163c5eb1485 0xc760bd841d088e 0x153c2a985410319 0x1d441d0874c8643) (w 0x18e443487530ebe 0xf6e1ba8a4086a7 0x2052191c17b0645 0x5ec211441382f6))))) (q (q (q (q (w 0x108e0bd899c883b 0x1fda0c7c17b031d 0x5ec51e44af82f6 0x12ce0bd882e8963) (w 0x29fa273c17b1499 0x5ec20d450d82f6 0x14ae0bd88de8837 0x2d1a2b8c17b0d2d)) (q (w 0x5ec5a845db82f6 0x187e0bd8a588bf7 0x2c0a210c17b0841 0x5ec43a463982f6) (w 0x3960bd80e48cab 0xd7a0f9c17b03e5 0x5ec1e7435f82f6 0x1a5e0bd8c72879f))) (q (q (w 0x19a355c17b18f9 0x5ec638406782f6 0x1b260bd8b128d6f 0x158a348c17b0d21) (w 0x5ec5bf456382f6 0x1c260bd8a868dd3 0x329a049c17b0125 0x2c448c417b82f6)) (q (w 0x35c57680d88eaf 0xc445344387870e 0x14643c7476f861e 0x1f1619587908f4f) (w 0x19bc2a8842d086a 0xa5c2a0876f0d1a 0x1de43cd87950f3a 0x11ac3ca47a78f4e)))) (q (q (q (w 0xc3418580b70e5a 0x290c3b147d1861e 0x1a343b747dd93be 0x1e7414b87dd0bc2) (w 0x1e9c3cc87790f36 0x1f840aa87788fc3 0x294c0c347e18f2a 0xc3c188894a8fcb)) (q (w 0xc3c18680728fef 0x1ba405b87c480e7 0x72c10985f1026e 0x15d42d0824f0586) (w 0x1cc4290878f0cd6 0x188c03987930fc2 0x1e9c3cc87f70cd2 0x12c419781868f8b))) (q (q (w 0x257c23086df0806 0xddc3e280ed01de 0x14843c780730f26 0x1e643fb86690c46) (w 0x1f163f087310f4e 0x31bc36f81490f29 0x221419787910962 0x10c201852b030e)) (q (w 0xddc364895f08c2 0x1e9c3cc830f0616 0xcac19987e48293 0x4440a447e586ee) (w 0x1f8439885210f1e 0x1e720a4c7c50ec6 0x1f160a487930fa2 0x2edc3e8c46b06d1)))))) (q (q (q (q (q (w 0xc34209879d0f2a 0xcac5e8842d061e 0x1e643e287910666 0x5243c9812d0f4e) (w 0x1f16290878e8293 0x5263f087310292 0x148439882010fb9 0x10d43c8832b0f1e)) (q (w 0x17ac3378551085a 0x1dbc2a0866b0d1a 0x1e6c3ca879d052e 0x1e640a486fd0ef2) (w 0x278436f41498f4e 0x5540af87630dfa 0x1afc3ee8791150a 0x1e643988435097a))) (q (q (w 0x147c2a8854f1242 0x17ac2e6866f0a2e 0x1dbc2a0866b0d1a 0xc345eb4201852e) (w 0x8043ce47a7861e 0x1e5c3bc879b0f2a 0x3b45c241498292 0x8061bb84e70a0a)) (q (w 0xe4e187830b0725 0x139e1c988a71911 0x10d43bc85550f39 0x124a3f0c39309ce) (w 0x10b43e8449388ca 0xcac3c987d18f3a 0x147c3cc87970fca 0xc3402f873105ca)))) (q (q (q (w 0xb1c3b147f7861e 0xf4303879d051a 0x1e5c39883ad16a6 0x1e3c28e8521078a) (w 0x50c0b5869f0fee 0x3fc425813b0086 0x1de4186830b019e 0x1d2a163c1490e96)) (q (w 0x1e72303c1491642 0x1854332879b0ede 0x5a435f84370822 0x1e44187830b0c0e) (w 0x2e1a163c795058e 0x1fdc259460782d6 0x1cc4290878f0d7f 0x5243a580cf1142))) (q (q (w 0x11f4273879a8edf 0x1e443bc815f0f3a 0xb1c36f815f0ede 0x23b2273c7950ef2) (w 0x1e6a3b7c2810556 0xb1c3ca876f1322 0x1cc4064805f027e 0x1e3c0a4874b0a3e)) (q (w 0x8fc5c0476f8a3a 0x1cc402f876f0c72 0x147428f87990f1e 0x18e60a4874b0a2e) (w 0x139e31c84e70f2d 0xe4e3c883930f35 0x5243a580cf0d7d 0x1e7414687dc8c73))))) (q (q (q (q (w 0x1e643988a810d7f 0x18e43c785190a42 0x1d2c3bc8393019e 0x8043b146398292) (w 0x1e4c08787f91602 0x17c46080ed08ae 0x1e643c787310192 0x128c28b851d0a3e)) (q (w 0x186431186390f2e 0x19ac33485eb0aea 0x57c27382470a7e 0xc4418682c70dbe) (w 0x5243a58779061e 0xb6c5fc42018f2a 0x1e54009879a858f 0x1e4a273c1490e96))) (q (q (w 0x12cc1c94619917e 0x29c31080431126 0xc340c580731892 0x80437e8155061e) (w 0x1ce27387950ef2 0x12458083d50d3d 0x62e10086fd0086 0x22c09880ed12bd)) (q (w 0x280430f4639814e 0x4cc36f80ed0d3f 0x186c2d0818b174e 0x1e4c1bb87e50726) (w 0x80437e815500e6 0x1d8c27387950ef2 0xdd4211845e80e7 0x1ce03987c48317)))) (q (q (q (w 0x108e19584af1109 0x29243a788f90d55 0x5243a5895f183a 0x14843c7811106ee) (w 0x1f44195407380e6 0x1bf40aa830f061a 0x139c3ca87790402 0x23241c944af8f26)) (q (w 0x1e3c257879d0f4e 0x1e5403987930a42 0xcac5be878e80e7 0x189421687910b42) (w 0x11ac3d383690e66 0x554187830d0616 0x1e543bc82010dfa 0x1e7403980a709ce))) (q (q (w 0x1cc290878f0c32 0x1cc172879880e7 0x170c5a74073840a 0x1f8430a828d0cca) (w 0x2a2c3cd87910726 0x139425285190f1e 0x1bf40aa830f0622 0x6843ca87790402)) (q (w 0x1d2c27380730e62 0x169c3a5430b8292 0x55435f84e70292 0x1e543bc82010dfa) (w 0xc2c3cc80730e62 0x91c29f866b0bd6 0x4d2185c30f0622 0x17ac2d083090ca6)))))))) (q (q (q (q (q (q (q (w 0x186c0668392861b 0x2d3c053828d061a 0x1bf40aa830b1142 0x6843ca87790402) (w 0x1cc39881490e96 0x29c07d407389ce 0x5260888c2a81f7 0x80619783730645)) (q (w 0xc2e02880f70265 0x4ca187c2ab031d 0x15144fc4311901a 0x176a1b9c5530aa2) (w 0x29940c7439388b2 0x6de0ec81b71592 0x176a04ec3e90139 0x2fb2201c4850806))) (q (q (w 0x294222cc46b1376 0x17ba1aec32b06ba 0x304456d4485819a 0x1dfa257c0c901fe) (w 0x12ca273c78115ae 0x176e12485c3814e 0x186609a887111cd 0xd8a329c4370931)) (q (w 0x6da0c1c183047e 0x148c4e4804301da 0x9e444d8130847f 0x1afe4b18a1e86c7) (w 0x194236fc2f71079 0xe1401481ef0ad2 0x115408c855d000e 0x21dc2c988a90262)))) (q (q (q (w 0x11cc2f085e30b32 0x192426e400780e6 0x7be49288008233 0x30640d083b51261) (w 0xf6c1f583228b27 0xb1a1edc4b108be 0x105a328cbb310fa 0x1bf61d183a51302)) (q (w 0xf741d1849308bd 0x1912249c415082e 0x2c7c04f45c58b8a 0x11ac4378a42813f) (w 0x28843fd85228e63 0x18a603986288e67 0x15aa2b4c0730ad1 0x1cc32f456b80e6))) (q (q (w 0xc5e03983168cbf 0x22c22fbc0730bed 0x1cc2fc474b80e6 0x169603985a48bf3) (w 0x296a2afc0730abd 0x1cc189476380e6 0x1dbe0398a568627 0x16a2018c0730061)) (q (w 0x1cc4fa45a980e6 0x1e3e0398b7a8ef3 0x8224fc073093d 0x1cc432402180e6) (w 0x198e03986628f23 0x11da2a4c0730a91 0x1cc4ee447780e6 0x1e5603989f68f27))))) (q (q (q (q (w 0x31421fec07307f9 0x1cc62a479780e6 0x7a603981e88f33 0x2a920aec07302b9) (w 0x1cc000479b80e6 0xe76039839c8003 0x99a3cec0731739 0x1cc0dc426780e6)) (q (w 0x1ce03983868373 0x255a1c3c11517a5 0x4b442247a7825a 0x1f460858c308f8b) (w 0x27221d5c14f0755 0x1a023eec0b7112a 0x324438747e188fa 0x328c3f847f79942))) (q (q (w 0x1fcc3ad87890ee6 0x20361ee8c6e8ff3 0x205648f855f0e95 0x1c443ec81550f19) (w 0xa5c1d78550905f 0x1bc40828c1c875f 0x1e3416c82e90eee 0x59c40542e985aa)) (q (w 0x27f2405c06b162a 0x24aa418c1a100ba 0x178418282bf051a 0x4cc2cd85990ba6) (w 0xaf401582be906f 0x1cd639a8306857f 0x157241cc0270b65 0x125241ec2e3187e)))) (q (q (q (w 0x184c31884151622 0xff2432c5e10bd2 0x12641a4800308d2 0x18c406c80d7092a) (w 0xd8c01285cb0b16 0x2ac0a7873d04f2 0xc07b8072804b 0x4c442a84950932)) (q (w 0x162c2b9863101b2 0x2692001c0ab029e 0xc5c07b84690a6a 0x25c2c185850abe) (w 0x35c1a6800507fe 0x1612f814f01b2 0x2423483471029 0x215424a849901ee))) (q (q (w 0x16342cc86350262 0x154c13d80050b12 0xc33b85cb1242 0x110c0a780ab004a) (w 0x1eb414d86c08007 0x960688960800b 0x940a180591075 0x2edc0b281590dba)) (q (w 0x3445db402581a2 0x55c02d883a80e7 0x594068814311ca 0x3444b0802500e6) (w 0x146445686e0804b 0x50c2c8407385ca 0x940fd815b1092 0x34604088e4812f)))))) (q (q (q (q (q (w 0x6c290886b0dc1 0x7ec0a180bd0102 0x940fd80d102be 0x2f409f40d1812e) (w 0x16c01281fb0286 0x1be2068c0d1012e 0x233206bc76102aa 0x261a06cc2c110f6)) (q (w 0x294451b414f886a 0x154c2a884d70a82 0x56625288870cde 0x6a049c0cb0125) (w 0x12e429d41fb9502 0xd36055836284bf 0x32a45f3851d17e9 0xd3614d834c87fb))) (q (q (w 0xb0a1ffc9791501 0xd3225cc84d128a 0x215c510434d849e 0x198c13345359186) (w 0x15cc318830b1366 0x99e23587290fce 0x17644268b5f0585 0x325c35d430b8b96)) (q (w 0x4d22c1c775177e 0x125c3a583a50cc6 0x16162b986311726 0x19dc18489f90a9d) (w 0xa2c2c5850bd2 0x1d82001c0ab0b0e 0x24322c3c77f01f2 0x41c4af458988d6)))) (q (q (q (w 0x64c4d3458b87da 0x12cc18e832a8327 0x12ce1988322863b 0x24b22c6c4d710a1) (w 0x6a229c453142e 0x30b43e9473d9262 0x35e06b876a902b 0x89c11481bf03e5)) (q (w 0x8a600c817a83e7 0x270406289ab04b9 0x4fc0ab815b00b6 0x3160ab80c50286) (w 0xcaa41dc5211381 0x6940624851885a 0x69628c8742818b 0xb242ac6551091))) (q (q (w 0x31442a48698a42 0x2154062834e90ab 0x6b60d682a8869f 0xc8a154c5f30035) (w 0x17422f9c8090a26 0x6a404c28d1676 0x17cc3d8485580ba 0x212428f85170036)) (q (w 0x8a22f9c0c5102a 0x50c42285f30632 0x3145db80c51092 0x1d0c28e88148453) (w 0x2e7a114c229018a 0x144c2128323011e 0x1ec22f9c0c10132 0x63c0fa85190a06))))) (q (q (q (q (w 0x5c047812104d6 0x50c47e842501ce 0x3143a180990182 0x1d4120806884d7) (w 0x1d60a180e100fa 0x146424e84fd0f61 0x1534337868d0a76 0x904216853109ae)) (q (w 0x1d0c5408263049e 0x193c41785410846 0x1d0c135807504ba 0xec1cd83950846) (w 0xd3c062832301ae 0x1d611485130182 0x1ec2070c44915ed 0x9ae3a185190a1e))) (q (q (w 0x904298858d105d 0x98c46185d5101e 0x9ac290801b1142 0xb5406b864f0e86) (w 0x10b4076808d0602 0xec2f981230256 0x50c070832300ea 0x144c060834f018a)) (q (w 0x31442480990452 0x6a03ac0c5108a 0x1d45db40e18482 0xbd40904075818a) (w 0xbdc11c40c58142 0x2edc03a81430072 0x392095c849108a 0x63c00b8ca5037e)))) (q (q (q (w 0x30404c80c50246 0x2edc03a8143020a 0x3160958849108a 0xc8c0c782570139) (w 0x30404c8af7002e 0xec209817b020a 0x2114424812b018a 0x5e03a8143176e)) (q (w 0x1d400b81431511 0xee0b58ad4802f 0x1d6214841b0855 0x1fac0af85910dd9) (w 0x3160a187890f62 0x6b2072cc830035 0x20f413e8c8905be 0x22a42e4862b1186))) (q (q (w 0x166c2ce85990ba6 0x93c05b89c9135a 0xeec19288908257 0x12620afc3bf091a) (w 0x127c3cb8417067e 0x2413e416b88f2 0x2dc2cc88870a46 0xfb406584248013)) (q (w 0x6b6318865282f7 0x1fca114c5cd04f1 0x203c2a882398a82 0x91c517426b8bca) (w 0x154416783dd0cde 0x1fe42a0810915fa 0xb543f98baf11c2 0x1194138826b1442))))))) (q (q (w 0x1f02135c789018a 0x1b943bf87cd13d2 0x9f611d801a84f3 0x6a0e9c1d30035) (w 0x2d742ee434f9592 0x9cc3e54395932e 0x3f607e878084e7 0x1c3a1cdc46b136d)) (w 0xeae3c587ad0756 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987304116371462),(1,20106601917395091675351671446889029657),(2,927825091356991543),(3,436943330464079867606855939024829863378959),(4,124824800856404757194203143),(7,846849518089030855946956030024),(8,130868802688602808906743815),(9,126456119107681),(11,1761313),(13,1425454),(14,15705358542),(15,109962371203209),(16,309515236545769524621889232925),(17,4649849668905177246855952763819621033412083729),(18,6509830169),(22,127005874454574),(24,247603725368623709387250311174),(25,927828394320977935),(26,12618117929805699014681),(29,118208171581585),(30,118210050777247),(38,12617969311018801094687),(39,91269197053998),(51,954878031645884559),(57,6494019613304059420700),(58,968387732626915470),(59,62871780364736984255660168),(60,7674624745370176069774),(63,932347938948333688),(64,96217938993297),(73,127008291610783),(74,58654213782778251633642296189116481565),(75,9664471073),(77,102816082419832),(78,7933059316282608001174),(79,66497672402373436857565324),(81,66196547657538609962229900),(82,37783396389389902958297117),(93,69521130730622216419066004),(98,128649974784033),(104,10671104033),(106,12215115830),(107,102265185058849),(108,27808651550404043046469658),(109,281769918545903117529011477497937288970254),(110,8523359635189951356974),(112,11879456814),(114,113810192195630),(117,6899870500373311791134),(125,1040432130980995095),(126,1058445978594639936),(137,15436726336),(139,792729752825061391),(140,1837526379173314600),(141,69823398970913880206139424),(147,8597218666330316988586),(148,36573585121568231732281373),(149,11419096710952451831627124574246324836324486627352),(156,12986944725439192760337),(162,127005875363897),(163,19647221500728248306376718),(164,1058466321506164911),(165,1058448728514576504),(166,2214846489),(167,10588976087196347531296),(168,2398346971400487747601),(169,106690950599804599530684447),(171,10470228001),(172,94002616591713633947025464),(173,10470162465),(174,1010265462141132823407404638240),(175,34396654733286895105354314487809105942),(176,83572547919905),(177,12765556774406822780959),(181,67797768039999964398932169738355474454),(188,24830951459),(189,120411020517535),(192,14905419600110310195234),(193,8634121175972521042089),(195,116562125734086),(196,12416557208),(197,581898317464849825275187888282),(198,14362312793),(199,12081004712),(201,33800682143498843775908235369592869467923790790690),(204,767611684168065468537604784168),(205,65894058065260926329946143),(206,12483526717),(209,1040455772025569454),(210,113260301738017),(211,1035919732711039073),(214,15827743312240775004185),(219,1058448728514576526),(220,63140865400595676616466453327700787228),(222,299610809352780439751368302624),(224,70730646931632093518160014),(225,547234787217611054777789235344),(226,777520042916281023267550462007),(227,15637545097),(228,1040432130579177617),(230,8633913962000344662043),(231,10994736874783114616842),(232,10994736881380184383498),(233,102815948431406),(234,130872714015360478022664247),(238,1053945129088696474),(239,83567246057496),(244,3166841946426044148029137236295895989476368410),(247,299616551602849651702133833759),(248,128452353101016640017219596),(249,833264898855452814),(251,1277980),(252,12987489691780497276944),(253,1040432681274490926),(254,129206173704365),(255,66497783078335928956305556),(256,8671010162719537586375),(257,1058448728380383377),(259,777520038636113978410867761199),(261,3288653839),(270,14564114486),(273,12765849526525684760635),(276,1950089428668399638),(283,247603725700719154157431570448),(284,128650981580906),(286,4612231004014038671389),(287,708172733763010338040922243103),(292,1753174),(296,15705358460),(298,240186967199498103152342990870),(302,1425487),(303,13651113089833116254247),(305,12214255649),(306,114859759342597481028821024),(307,71282305685716634040921000708099268631),(308,1062978719843835950),(309,579392512302747955108801609783),(310,29079742750146929419105613692732178458),(311,127008761045161),(313,12618554797112704032790),(316,981870486714253360),(318,11879686190),(319,15703998511),(335,443220316574990212290379595807),(338,2028399433919380983149711151349784),(339,1035947773344825441),(340,113810863169582),(343,1040455773099507878),(344,37783396371375504717447200),(345,37783396384898949862441016),(348,128656686399546),(351,1414163272303001611),(355,11584848044704326213661),(357,842273747243450525),(370,1425515),(372,100613635940397),(377,126454440779806),(380,247614305056154502556540813318),(381,936862535235526815),(384,127008023109787),(389,8681307118151712408278467210526746),(390,1072108970650359255324858507286),(391,833266547921584281),(392,19647110820264355939172366),(393,17614339990117884059277381986131656736),(394,14905428604010761609222),(395,1805998431794724936),(397,11806713413031996907552),(398,1040449725315358862),(400,1693471115756503096),(401,14228750536),(403,1053969320760688806),(405,127008090284239),(411,119852807954519),(412,569517103240369085382621601937),(413,8670992152169519866010),(422,36572183006858804033962009),(423,842268248410013742),(424,1058466323519627465),(425,65894058047294359328186415),(427,1012672734756945604285275889698),(428,127007620407462),(429,65289705903524282327285908),(430,1040455773166624969),(431,66800678634040638034854036),(432,15705358432),(433,16926990841650492131721238),(435,542278793642921171429886263318),(436,29319845736440270149992480),(437,128658296782878),(438,12765628834200420605963),(439,299610809168213914324107051039),(441,7626485623293390492850671692644386),(444,1035913683047817277),(445,203424282624101),(446,115459191160925),(447,8523413693231168676015),(451,981886975428763675),(453,10884029392041627942946),(456,16926990841650492131688462),(457,8154447287109207810198),(458,309521583185087678279319814175),(459,70729798219254223424815249),(460,127558181560496),(461,309521584107469935555471933472),(462,963203790936997240536834424849),(464,4612122917624928198735),(469,7600770193086667743257),(471,931024605758134528724196319254),(473,37783396411922746649804832),(485,52174349017582079009859655311515041832),(487,116562259992721),(491,8597025012095827361942),(493,1058466322378367130),(495,1860019085455581222),(498,111838108754749273594822706),(503,15436054575),(505,247616118444883924500302872582),(506,57491484122092335728539755907505143818),(509,56221765749391227049426976),(510,1035947774887862365),(511,1040432131384664214),(513,995415378846384278),(514,7626636658930023393472725274656822),(515,15705161792),(516,37783211994004011390222378),(517,8539345091094348562550351582527542),(521,119311441690777),(526,968389382297403545),(528,8670956116774760267930),(549,8670987648019868377263),(550,968390482211307670),(553,37783396389404198421544986),(556,37783211994024354503131168),(557,66499000662499789755531306),(571,15052993577442286829597),(573,86742825904327641916506138),(575,4464634533428104454169),(578,1040451924875927735),(579,1418687215110324256),(580,1058466322915647686),(583,7505368117057443985594019069214804),(584,37783211944481459865616416),(585,7140254997666629847310661516386326),(589,129757942775889),(591,15053106169082507141192),(592,194620672491619),(593,1884387),(594,1917155),(599,927842140230508701),(600,121510733349021),(601,1040449725651321031),(604,52178486814857015110190098567072727066),(605,15436726392),(607,1035948325248549047),(609,986402129592967232),(611,9664659489),(612,102265050841121),(616,1040455769877454919),(622,1621353597059530792),(625,15637995687),(627,65891069251377568889962522),(630,8486344547104082747565),(632,123617129618052973334986786),(633,309512515282083774287235506198),(640,100617059385513),(646,8523382168583801094294),(649,14430150809),(650,37783211917454912755327005),(657,10551929453568162258958),(658,981870488727281691),(660,123617277192009961460531234),(661,14228791503),(663,648586519216644111),(666,36572404390320531703070746),(667,1059731987518848873676346228762),(676,14351832620417824284678),(677,104878779373510317423648799),(682,849264650346164774728439889952),(687,213857293385734),(688,1035945575932575886),(689,120410819068061),(690,702640713217089569),(691,14315123789751604543522),(692,222653386407942),(693,224852409663494),(694,15089887040847405711394),(695,127005338452137),(696,121510599155912),(697,3514655),(698,3547451),(699,37782916774058281973399612),(700,101167351988383),(701,15705358400),(702,3318025),(704,3481873),(705,460559638075388343017011601440),(706,3340836193038695045151628670940637943520772325308301359480674635485536266),(707,981886977643372571),(708,14020088512499644325948),(709,1058466323385409693),(711,113643491624268673533354039),(712,87971601817753),(713,579425762190501391540126408879),(714,3514653),(715,10671595673),(716,3383583),(719,4685689757393953241241532473016346),(720,3547423),(721,32947139636544433371283490),(722,1769969634775760968),(723,127005942538415),(724,299613227610234533879222730786),(725,1765469334891249710),(726,126456051654710),(727,128658297241686),(729,262473513392659557448776220682),(731,170158797597620390137328398109107162447898),(732,1819512530419695662),(733,3383599),(734,126457662865432),(735,262473514573408822846990909450),(736,1040449725517127863),(737,1040449725315268631),(738,19647221536770239666298902),(740,3449143),(742,3547447),(743,824246153520562329),(744,12214599737),(745,3416379),(749,1040445322906222615),(750,111830250545357214578073655),(751,3579064710499651502097),(757,3547457),(758,3187043),(759,1040451924875927702),(760,129206509478058),(762,3187015),(763,1824012830304206920),(764,1837523629186318408),(765,8523238036351483216022),(766,36574286156395326617550880),(767,1414215499172503594),(768,1058442131310518414),(769,3383631),(770,3481935),(771,788217356501598353),(772,11806461178465904492561),(773,3187027),(775,37783211944482009621430304),(777,3383639),(779,29319845736440270485192726),(780,160949132097927575430135726094),(782,32947139636544433706827810),(783,986399382491603098),(785,3514715),(787,1044962122311065775),(788,14942407690241203429452),(792,3514721),(793,120960977658043),(795,124829265653040831970082903),(796,86446867058562757462065183),(799,176479401689170),(800,1040432130981044275),(801,129207314784426),(802,11806208973589243494429),(805,130870831952068450076327953),(806,309521583406471141105561198624),(807,10604183585),(808,29318849468124207614500886),(809,12986944724889504055321),(810,14228791441),(811,35062206468091818094813210),(812,27808651527870649867649038),(813,4612231001816558919705),(814,1589803657770450986),(815,1012721393541430119660534218762),(816,7600878292668978028559),(817,14351814606019314769930),(818,3416435),(819,3449203),(822,1040449725315334227),(825,710640149700285549333606301718),(826,702645114417717281),(829,1540281106246066246),(830,3911169165216524091398),(832,37783211921949166198521888),(833,12215058489),(838,3383667),(840,8523364149783822516369),(843,6899906540717217235110),(846,36574286156377732552261664),(847,8523382164185217736858),(849,708154901664426648692720926751),(853,842274846687944858),(857,927820696128839695),(858,711652308370792478),(859,12081045679),(863,1040449724912812182),(865,1414215499172503607),(868,1058466322848104590),(875,106390084357094681826557981),(879,129205167038621),(881,37783396411922746649837600),(884,1058466323519627468),(890,37783396371375504784556064),(894,217903744039531901117022855190),(900,8523364149784896331926),(905,100616052662426),(910,62266394847470969388761120),(917,63145347823020697107979014712485896223),(918,27808651550416138681237526),(919,6862873374452841963543),(920,309514329630138468605683499040),(921,299607786041985620508739362830),(922,19647258443769187041280026),(923,711647914283884559),(924,117651435413527),(925,1878034033922203674),(926,1053944578527313966),(927,37783396411922746716946464),(928,86871620321313),(929,113260301500449),(930,102815813828687),(933,1747451636638908488),(935,14161477815),(939,11437526309087280939033),(945,14942272545964605792262),(947,117660227149882),(951,15089702383366206349318),(956,4021867635813772754988),(958,15705358456),(962,36574286156377732552253472),(967,14942425704640249831496),(968,1823983689890258959),(969,34712057819312087065533747433459632737751801389090),(970,7707625169460216035147098670899272),(971,15052993577442018517068),(972,14315123814493300858897),(973,47688082829932397421023843468236267546),(974,2535548817784198423395765091368994),(979,981886983817388059),(984,128653464518689),(986,55315034689386229911437448),(987,67133518578305132504567109716080394274),(988,119857371365409),(991,117656066662489),(994,10469253151),(1000,102814739865633),(1006,26297162157928485549760538),(1008,309520072249075010235386822685),(1010,1058472920723677391),(1012,927827290380312637),(1019,55011954377971918168129566),(1021,2629919),(1022,19647258430245742634549270),(1023,126454038577241),(1024,11437373169657520209951),(1025,19647258389713345988214801),(1026,10551947470165694996502),(1027,128657491869786),(1028,968371786687971385),(1029,510068776465049429567603081233),(1030,63774047033422727061168142),(1031,3449209),(1032,11437819095289862340630),(1033,837722313356206107),(1034,126454441230369),(1035,26599578134303431016497166),(1036,3088737),(1037,126035128903319903525101618),(1038,36574286124865180886564896),(1039,710606902247952746125117874198),(1040,2892063),(1041,3088695),(1042,3383611),(1043,2892091),(1044,36574286084320138245832736),(1045,15200680130468276559932),(1046,1414228693312036906),(1047,10604216353),(1048,1040445325658415249),(1049,529884280459922632698105167897),(1050,15975290227836303171598),(1051,30409457654975815814022800758880288782),(1052,262473513392659557448776220687),(1053,113260167028769),(1054,114859537981668596111482906),(1055,3732416480631746550397719739105311),(1056,120960977617055),(1057,10551947470165694996494),(1058,10604478497),(1059,1040440377856114857),(1060,10604380193),(1061,968374535870169230),(1062,11437526296992653131814),(1063,11806479192865622130736),(1064,127008023109721),(1065,15705161824),(1066,113809185431598),(1067,2629947),(1068,309514328670813196232205615135),(1069,36573585072016539659739153),(1070,19647258394216945615552526),(1071,1589839395187032124),(1072,126456051449903),(1073,1058460275534569670),(1074,794823699591872109683300106262),(1075,932341340871843994),(1076,127005874577472),(1081,309520072249192106574746091552),(1083,3383643),(1084,120409074098346),(1087,66196141946244982651985978),(1088,14630715485),(1089,29319845686888028321480733),(1090,1040449725382910154),(1091,3383607),(1092,36574286156372784414244886),(1093,36574286084320138514333728),(1094,2629943),(1095,2398324453952576544793),(1097,3449175),(1099,26599578080272879938953242),(1100,37783396384898398025883670),(1102,94905288935630121780789279),(1103,66497856869815823421882521),(1104,1040432131183337622),(1105,1396148323769171990),(1106,117659958714422),(1108,3416445),(1109,1022419932032606358),(1113,98967590600828),(1114,1621353595046060072),(1115,203423812059234),(1116,102815075917977),(1117,29319845722916825407553568),(1118,120411020517526),(1119,129207314800791),(1120,932341340804694166),(1121,1414163272303042586),(1122,120407261962390),(1123,3416411),(1125,968388282987126926),(1126,1558296054712688666),(1127,127006881996969),(1128,7674777888649368551568),(1129,711654507394080798),(1130,8670811983992618975386),(1131,1040432130981970062),(1132,126457662914590),(1133,128656686170142),(1134,85766269542459),(1137,13824950319),(1138,13825851456),(1139,19647110820264355939139598),(1140,85768417288256),(1141,981870487116439579),(1143,102816686727321),(1144,100065759207481),(1145,15704260655),(1146,15704899680),(1147,14631010397),(1148,129206173802669),(1151,11806208971939372072977),(1152,1053962173465280654),(1153,7870367244415686452791706793541649),(1154,986375740105891990),(1155,968361341596418201),(1156,1053962723422486682),(1157,29622040279825436851494950),(1158,1711436585998450748),(1159,37783211921949165929889821),(1160,3039543),(1161,103916131229862),(1162,102816753819802),(1163,37783396497499936803749944),(1165,37781108803955435071840270),(1166,1693481561385541688),(1169,10604159006),(1170,1400686012351053880),(1172,128649974456375),(1174,1666400589724663858),(1175,571996609764109550677930729494),(1176,1053944579131490446),(1177,986400482137440410),(1178,1396148323836420118),(1179,83567246254135),(1180,37782289463144991374442527),(1181,129207382008015),(1182,52174349017583590204059190791487496238),(1183,118211393175753),(1184,309521583221999196218746953783),(1185,96718529974000387191210001),(1187,1058448728581857422),(1188,819742001720664094),(1190,120410953302203),(1191,1053962723153674399),(1192,120960977617083),(1193,103915594293390),(1194,96218677321870),(1196,819740898450939932),(1197,113257818792014),(1198,87421577265242),(1199,1058466323049865370),(1200,10201727009),(1203,765697708895248445),(1204,27808651527870649867649046),(1205,936862535503962271),(1206,14564376781),(1207,120410617782426),(1208,927827290380279867),(1209,119854821285981),(1211,262473514573408822846990909467),(1213,129204361732262),(1215,1445724207648178236),(1217,15235342503),(1218,12282405017),(1220,309504657042854804172140847118),(1221,539804121272684916643828531232),(1223,113813011112134),(1224,824254950284402785),(1225,29319698144468883111936022),(1226,29319698112917294823981070),(1227,86441553801713007995387935),(1228,10551803340134145040406),(1229,6862837367098044964922),(1231,1040449725517127830),(1232,12765709902292852490266),(1233,1058473470949195949),(1238,26296202859679909463449626),(1239,29319698112917294823981078),(1240,127008761110697),(1241,12987052816778052313120),(1242,129207784562893),(1243,36574286124867380446691360),(1244,37782916774043986778521632),(1246,4612122915974116999197),(1247,126457663143994),(1249,47152719195977302779027515),(1250,12987052816778589241376),(1251,29319845736435318991872026),(1252,10551929453568162258970),(1253,29319845722916825340444701),(1254,11806735945873540644896),(1255,842272098311438490),(1256,13557268573),(1257,711652310518538270),(1258,12765561280205473407007),(1259,8117553796209854595130),(1260,37783396411922196961099808),(1261,29319808829436374502596625),(1263,96722736381154319414001696),(1265,129207314800733),(1266,37783211921946417352228890),(1267,217903744039531901117022855194),(1268,4612122915974116933661),(1269,128656685604951),(1270,37783396384886302861164573),(1271,37783396384886302861139985),(1272,12618009845614806229017),(1273,128655074705455),(1276,31738066224962816346259490),(1277,1666395640714379335),(1278,96218408689806),(1280,127007486197961),(1281,113652309244507546731610189),(1282,534850550051423518200377278608),(1283,32947139645564276338409478),(1284,113810125013025),(1285,96768164479022),(1286,126457662898204),(1287,120410079993883),(1288,10552235715936553009183),(1289,510079051633395754579089604622),(1290,12617998487),(1292,13825384526),(1293,101167351947414),(1296,11806461178467179749408),(1297,64987511270063823201181838),(1298,129207784661197),(1300,128656686366774),(1301,11806461196059701379097),(1302,113261911916591),(1304,15705161848),(1305,127008761372873),(1306,309514329630174497402702397472),(1307,15705161852),(1308,14020088509750865256508),(1309,1053962723153895598),(1311,100063947694134),(1312,14765744330),(1313,11806479192865622130720),(1314,11806479192865622065184),(1315,12617998506),(1316,102816619479190),(1319,932332544577454225),(1320,1044962122311327951),(1322,120960977592525),(1326,11806479223652350337056),(1327,117269494144196338226946082),(1328,122105197422654854925770786),(1329,986403780672577695),(1330,102816485294234),(1333,1058449279075868826),(1334,96218878656654),(1335,120407194804366),(1336,1035927981598785678),(1337,37783396389387154447810586),(1338,12987070831177367224400),(1339,436943330768311068062866956005191537016864),(1340,57128423418805974448898184),(1342,118209782366374),(1344,1040432681274695830),(1346,1396148323836420134),(1348,118210050654367),(1349,1040455773166624934),(1350,8523413693780991590574),(1351,990890335050899596),(1352,119854821253149),(1354,117112015798416),(1355,10201563225),(1357,7933054830278253674646),(1359,96718677547955175890878481),(1363,12349530278),(1364,7600896314770914394139),(1366,932341891298746414),(1367,26296202859679909463449614),(1369,986391134678106271),(1375,102815008759950),(1376,100616455323807),(1382,87421577068602),(1384,981868288160776281),(1385,981886983817895994),(1390,119857237205085),(1391,648584323549241423),(1392,86446239720617418101612566),(1394,846779545692618903),(1395,1058470170803527855),(1399,120410080772283),(1400,129207784300717),(1401,13825212463),(1402,1562782060006227994),(1404,15436726319),(1405,106393515834328600525152288),(1407,981871586695684126),(1408,1058466322915647630),(1410,10201276503),(1411,10551893412126692392977),(1413,1558295504688332826),(1414,14362542169),(1415,109412682432649),(1418,927820696397815889),(1422,69823362217046124644319377),(1423,103916131229846),(1424,100616052662429),(1425,4219253764885110406635521900691482),(1427,127005942538409),(1429,8523382168583667310797),(1432,932346290217803935),(1433,460543014422990903034956218390),(1434,129205234262191),(1435,7600851288121161269392),(1439,98967590600821),(1440,124806650757288),(1444,96722736381093845670412320),(1446,118209849516210),(1447,1040432681274720431),(1449,8523364137141049614495),(1450,8375664084311025746090),(1451,927840490828922958),(1452,15705358383),(1453,1067457027952148576),(1456,450657930411919904025178538010),(1458,127005942538286),(1459,98967590600800),(1460,1035926881885814886),(1461,11437373169657520111647),(1462,1062977069301235857),(1463,129207784317098),(1464,777516413555760094553181634604),(1465,15705161775),(1466,14497276083),(1467,842268247806033966),(1468,128656686120984),(1473,824254950418817166),(1475,788217906391629969),(1477,96720780832567248749453344),(1478,981863890114289680),(1480,8043708243427744768027),(1482,8043744286519219970071),(1483,11843201539279130247199),(1484,215421213946507966182341214239),(1485,240186664156269352916145717279),(1490,927841584031473721),(1491,10551803340134145040398),(1492,13651032017342168522807),(1493,13651612981694099316791),(1495,1053962166686457949),(1496,10588822942266880737311),(1497,10551974491763392094230),(1499,10604445729),(1501,927825092632322126),(1502,981883686357368922),(1503,837753100084912186),(1504,981886981669904411),(1505,83571206004825),(1506,85769960824925),(1507,927827291655610446),(1508,6862891422939030634527),(1510,27506309415035391927640086),(1511,15704457263),(1512,129206509478086),(1514,2129900615736198756450881027457048),(1516,37783396411920545747304477),(1517,8670987648569691291822),(1518,113261912113209),(1520,12618554848789750349846),(1521,12550840477),(1522,15436726368),(1523,15436726396),(1526,12987070831177367224352),(1527,128658297012282),(1528,128658296766492),(1529,128658297274458),(1534,126456118911040),(1536,3394610785512998912070),(1537,1058466322847604819),(1540,118210050850999),(1541,120411020517559),(1544,100615985537169),(1545,1035946124346056878),(1546,102815008759953),(1547,116010759012502),(1548,1040455772025577647),(1550,103366643867802),(1551,100615582834774),(1552,127008761061542),(1553,1558357077607989274),(1554,6789108968389319205000),(1555,945838393240854617),(1557,1058448729051619482),(1558,1035914782559707169),(1559,6752256010987332444249),(1561,26297162157915291007500302),(1562,26296313544650700127199261),(1564,11621840609843316252698),(1565,93469629595694),(1566,819738700904136727),(1567,1414190210337841178),(1569,1044962122311065646),(1570,1414162722278686746),(1571,1012665177679242374300435759121),(1572,27506087995559712257204238),(1574,936862535235395729),(1580,102266795671609),(1582,1058448728715903022),(1583,32947139713105627036581922),(1584,26599578080275080573018137),(1585,37781330205429911982964758),(1587,1000285777286429109445917474850),(1588,8043613682685285965914),(1589,846779544954421390),(1590,842273747780182166),(1591,26297162157928485549760526),(1594,119857371389982),(1597,86445059002895917297958926),(1603,309514329630048393312789061646),(1604,12987052816778924843040),(1606,129207784399021),(1607,36574286124867380379582496),(1609,11843354666614263267366),(1612,8043600154838469697559),(1613,1693453525650997364),(1614,837753097937174585),(1615,8043708259925788049435),(1616,100066161795102),(1617,96718677800160054364004384),(1620,981897974974750798),(1621,8486322025807343845518),(1623,1040432681274695833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d41d181ad0b95 0xeac3de41ad98c2 0x6de0db801a8747 0x19ea1d5c9df0df1) (w 0xf8c2a0831313f6 0x18ac346861308d6 0xe9424c441b97da 0x108e40f8153026a)) (q (w 0x172444983af0829 0x2ccc3b443af901e 0x6c0cd88e48a07 0x143e0c8827a8337) (w 0x6a281c5030ed5 0x2b9c00d458d94da 0x19ee40987c08be7 0x240a3dec2ff1279))) (q (q (w 0x15a42af818105b2 0x16843048135016a 0x126407a86350bd6 0x198434c83c50bbe) (w 0x1fae3a687150eaa 0x1d9c3b284230ec1 0x1bf44e24423816e 0x1fec4ef415382a6)) (q (w 0x140e3b385028dfb 0x2f8444983af04e5 0x1bf411f42739126 0x154c4118a84847f) (w 0x2dc45146fd89ae 0x1d9c1d087768ff3 0xe8612487690eca 0x106c24882dd0e31)))) (q (q (q (w 0x2f323fdc4350a82 0x145c3ad4813816e 0x8ee11d84ec903f 0xeaa276c5410cad) (w 0x7cc54043ab9946 0x1d9c22c877683e7 0x1d7232bc76b0ed2 0x1d243a388a50fd6)) (q (w 0x262435747eb8492 0x3222411c7750e1e 0x53c583485f90be 0xe2c0cc414f878a) (w 0x21ae5d885228717 0x7ce0d083ff03e5 0x1d743fa82dd1185 0x29c2cf486d8f16))) (q (q (w 0x1e9e3d38ae110df 0x26da438c06303e5 0xa3453e8b75085a 0x1ddc2a0846b0b4e) (w 0xe7c3b587750742 0x22044e343a18342 0x31c61748758fae 0x2bec4ed87bf10f7)) (q (w 0x21d41cf87d90d62 0x190444e487d81f2 0x20142cd85d309e6 0xdcc53e87be89e7) (w 0xc2416182d9048e 0x88414681cb060a 0x21f44d982410b4e 0x18ac27987d90e52))))) (q (q (q (q (w 0x16642e9880f0bc2 0x12d4402859b0b3a 0x3e443a81a1005a 0x1906290801b0742) (w 0x6a4188806b046d 0xa3403187290fce 0xb6416b818f0086 0xffc0f98a8105ba)) (q (w 0x25ec32080a70b3e 0x684016839f025a 0x148400d83a101f2 0x214c5d789c68c83) (w 0xe7c1d080f90c82 0xe86290801b0a32 0x3dc220843d0b09 0x271c4db82e705d6))) (q (q (w 0x1ddc2a0846b0d02 0x1d843ba874718b2 0x12d43b5876d0e2e 0x2a140d5838a8b0b) (w 0x99c2f485cb0612 0x14d41b182d905ae 0x1f9c3af824f052e 0x14844e3846b0e52)) (q (w 0xb7429a426781f2 0x99c3ec87530c83 0x11ac4e3426781f2 0x21d413387810f1a) (w 0x12d41d0858501f2 0x169c58e830e84cf 0x30ca187c1a10392 0x152c22b83a9074e)))) (q (q (q (w 0x3e41878263016e 0x2edc06b864f07c6 0x99c00b82491092 0x148400d839f025a) (w 0xb7443784f284cf 0x108c12443a181f2 0xa8c37a43a78ed6 0xea63e586c515a2)) (q (w 0x1e9a211cc690b4d 0x166445481b9022a 0x17842f18445087e 0xea41518a431116) (w 0x150416e84230d8a 0x1f0c0d0897b0f9a 0x6e208ac7cb0ed2 0x22a41c3876f093e))) (q (q (w 0x2cc29a834b07ee 0x1e1444586810bc6 0x15046518c6305ba 0x4543a882970f9a) (w 0x1f2c3b487c30e3e 0x108e09687b8870f 0x99c3bf8807070e 0x99e1cf85210036)) (q (w 0x1eb43a68ca30f5d 0x2eea1c3c77b0eca 0x36a21fc7ad10f6 0x2d8206dc3e301f2) (w 0x229421a824f052e 0x13ce59183ba88af 0x240c30482d918cd 0x1142f5855f0ad2)))))) (q (q (q (q (q (w 0xf544e286990c6a 0x36c02184f3077e 0x1d4c3aa8715016a 0x4b422b8813179a) (w 0x1d3222bc3e301f2 0x66c16e83a10a6a 0x1d9464f87ad0f5e 0x168a0cdc12d0ef6)) (q (w 0x327415084130702 0x12440f689b705ce 0x10b43b5845908d6 0x13943ba87170656) (w 0x1d9c235831283db 0x7b412487170ed6 0x1dd42a084b509ca 0x11ac2748c0083db))) (q (q (w 0x1d9c32b83250492 0x68460c8a8b0ed6 0x7b4252877305ca 0x1d843ba87770a82) (w 0x6a0f6c2670336 0x1fd41c0c9390742 0x14bc4ca44e98f16 0x22ca297c3bf07aa)) (q (w 0xe844bd80cd07fe 0x33619981a1119e 0x31242afc3dd0b81 0x22141dd83650086) (w 0x33400d89390a5e 0xcac216833301f2 0x16161c087d8819b 0x157c27340cd819a)))) (q (q (q (w 0x10b407c80cd0f1a 0x14bc00d40cd8656 0x10c05384f303e6 0x10d406d87fb179a) (w 0x1e02273c3e301f2 0x33412484e70b0a 0xe043f940cd89ca 0x10c06d43818f12)) (q (w 0x1f640c68249044e 0xe843138a8b0a5a 0x146c172802d0342 0x13a406684a50702) (w 0x336133819b03da 0xcac216839b0ed5 0x2dc28140db8eea 0x1ddc2a080db0492))) (q (q (w 0x66c3ba874718b2 0x176a06dc0cd04ce 0x210c40289970086 0x1d7443685d90ae6) (w 0x14ac43141ed81f2 0x1b44113c4470826 0x190411386bc8703 0xccc10e834d0702)) (q (w 0xe543c642278656 0xe5612484570e92 0x56614b81591099 0x153402188350cf1) (w 0x1e3435e8541063a 0x29440c884d702b2 0x1294127834d1516 0xcac113842d043a))))) (q (q (q (q (w 0x36c07c81ed072a 0x336133819b019a 0xcdc2d3828d0de9 0x4542528a8b0492) (w 0x1da43e682dd0342 0x19c43140db8f96 0xea418e8413088e 0x19e19583330f82)) (q (w 0x5bc1428071151d 0xeec46880bf184a 0x45616e86f5051a 0x138c4c289a31779) (w 0x4545938aa71306 0x11945ec86e50752 0x1bd414687c10e7e 0x1f2c0338249066e))) (q (q (w 0x18d208ac76905ba 0xf544e286a50c96 0x1f2c3e08115077e 0xb7403382490036) (w 0x1f22033c12d0ed2 0x1f3406d806705ca 0x3343bf82670f42 0x10b40c886fc80cf)) (q (w 0x36e1958a8b14a2 0x318c37a88511729 0x99c3d087cd05ba 0x19c3a882970ed2) (w 0x19e066877f0f96 0x2332066c12d0e85 0x19bc3bc887708e2 0x2db426b8321122e)))) (q (q (q (w 0x63c0f085110486 0x10c4073828d0556 0x13942a0842d0872 0x286c0914115817e) (w 0x39c038896d06be 0x1c604c80bf01c6 0x19bc1db88771845 0xa341598551064a)) (q (w 0x26408a84f300e2 0x9241f183d50286 0x15045db81c9002e 0xb7447a864f105e) (w 0x35c07c8831105e 0x4b4424842302aa 0x19c13380cd0f8a 0x153441e8bd480e3))) (q (q (w 0x19fc12685750aa2 0x18dc22986250cde 0x1e042358435119a 0x5c12483e3029a) (w 0x1e342a087830e32 0x1c42c387610f16 0x4b442483d50846 0x19c13380cd04e2)) (q (w 0x19ec16e84ec80e3 0x4b406b864f105e 0x108c0aa80170492 0x38e033807104c6) (w 0xedc02183251865 0x152c58583650772 0x38c2c387610f16 0x3341ea842307c6))))))) (q (q (q (q (q (q (w 0x2dc096884904ce 0x5c124807104c6 0x1e41cb406780ce 0x1c61ea805d0482) (w 0x38e216832b0ecd 0x10b421a832b0491 0x48e1f88200822b 0x24c20acc56d0f2d)) (q (w 0x29f20cdc05d0342 0x1fd414681cb053e 0x9040d085a70442 0xf0423c849683db) (w 0x1e405186548403 0x104a03cc16f0072 0x64073861f06ea 0x6a445940a18142))) (q (q (w 0xb5c053823707fe 0xc3417487290fce 0xa345218309060a 0x8140d085a712f6) (w 0x1542051c5eb00d6 0x179460b880f184e 0x89e4738309014e 0x90e2168c0b0ecd)) (q (w 0xc340538c1713ad 0x26dc0ce867908ca 0xa3412186f50aa2 0x6843bb85410b4e) (w 0x1dd43b585210036 0x90e033844f0eca 0x16642f081450609 0x1abc3fa8b0705ba)))) (q (q (q (w 0x2a5c24c41458f5a 0x1664124862b018e 0x1ac458a8b07029e 0x53e05387af0fb2) (w 0x4c44d9876f093d 0x18c424b86950d52 0xe9402a804b0b32 0x291442e85e10bd2)) (q (w 0x22c19d426785ba 0x189c02188d7010e 0x2cdc115852d10ba 0x29c0a2814f05ba) (w 0x51609681a110e2 0x85c31d800d0ad1 0x14f429c82bb0942 0x11940a7c45f07ba))) (q (q (w 0x16ec34688a9121a 0x17842f180ed01ea 0xb7454f880302a2 0x1a841188a190f5e) (w 0x1484019871b0f5a 0x12d409681450036 0xce121806709ca 0x7b418783a30d9d)) (q (w 0x26c20a2c12d0fae 0x305c59f846309f6 0x89c05380ed07fe 0x5460d088e70622) (w 0xdcc190842d1815 0x7b616c82d713f2 0x209409a80fb0579 0x3ee18285e10b32))))) (q (q (q (q (w 0x1ca44d981ed02a1 0x3ec16e87af0fb2 0x10c14681cb028a 0x18d433c85a70442) (w 0x28c120897b13fa 0x90c03384b50342 0x3d40a740a38066 0x1394099885d01da)) (q (w 0x178434685bb0b32 0x5ac2474145860e 0x4bc3b7863d0c22 0x51402982130582) (w 0x18c42ad846508ea 0x2094309868d1152 0xc1c2f085e30bd2 0x14e16e84e5089e))) (q (q (w 0x15642ad8a5d18bd 0x166c2cc88a90bc2 0x2d5c05087b4828b 0x2d4034824900f2) (w 0x1b042b481c902de 0x290c5158a61051a 0x1e9400d812d14ba 0x1a605382dd0e36)) (q (w 0x15642ad824d18bd 0x178c41288a9057a 0x3d455480690bc2 0x514099813501da) (w 0x8bc116820f0412 0x28643d782dd00a6 0x1e9438d87ad0f46 0xcc051801b0a42)))) (q (q (q (w 0x139425a812d0486 0xd9443f403380ce 0x18c41928497075a 0x17842f484290c06) (w 0x1a64738309014e 0x27e424b88190a9d 0x207422082e70f3a 0x13743c786468143)) (q (w 0x2843c286810147 0x11040348233046a 0x150440e83a7085a 0x1db403384b50eee) (w 0x31643a387750e2e 0x1dac3b283c50096 0x15a2034c0330d36 0x79401b414f8166))) (q (q (w 0xaf403682010afe 0x20942c086310cc6 0x17842f385e901ea 0xb74522882310ba) (w 0x1fd412783c5028e 0x1c9c3ae86af0d66 0xe3c24b4037825a 0x160431885f900da)) (q (w 0x17a4220843d0ede 0xc2440580b30bce 0x2c5414b831111ce 0x1d7c39487e70d62) (w 0x197c31d848e80db 0x17e42fb817d0c1a 0x11d42558779062e 0x156410089b301ea)))))) (q (q (q (q (q (w 0x22a43188133121a 0x178c2f485990d1a 0xb742a08a450bc2 0x4bc133406d80da) (w 0x1b433087370c82 0x53a01bc12d006e 0xb742dc8825057e 0x1ebc2f0824f18c6)) (q (w 0x1c6c1c3874d17ba 0x19c22784b5006e 0x15cc331839c806f 0x1ef414785d90ace) (w 0x16d2036c2350466 0x5460e781478ad2 0x318c42c817d8166 0x8cc41180f500da))) (q (q (w 0x1abc35987f5049e 0x4b43f187270eba 0x1edc488819880db 0x10b445e41cf8b62) (w 0x73c2b480f50bbe 0xe4412480a70166 0xa5c1198235155e 0x1ca43f386b1049e)) (q (w 0x1bd20f2c4b50ebe 0x22f43f588a5053a 0x8d40a28b07014e 0x1c5410e86990466) (w 0xb7401984e500ce 0x73a0f6c54100d2 0xd2c0bb81e30f1e 0x1bd434084a90362)))) (q (q (q (w 0x93c14b878510b2 0x79416e854103da 0xdc0368067096a 0x796272803300d2) (w 0xa5c320812f18c5 0x4b40f286610e6e 0xcc034803700da 0x3d40a7412f89ca)) (q (w 0x1ebc3208c630b72 0x4bc38d874d17ba 0x139425a803700da 0x6e201bc0690066) (w 0x178c1fb834b1152 0x1bd4340878500db 0x15041278ca31236 0x1d4c2e8804b05ba))) (q (q (w 0x1f5c3d186a70fb2 0x14843d6404b8f9e 0x1ebc1188052825f 0x1e9438d86a11432) (w 0x1a402580370a42 0xcc033844f096a 0x18ec305848e806f 0x26cc21e85f70e96)) (q (w 0x203c31885510402 0x17942f4840d0d1a 0x12d418483a70bc2 0x1d943b68067089e) (w 0x12e3ba85410ed6 0x14e07683ed0a19 0x1e1422081b10145 0x1a62a086f50d02))))) (q (q (q (q (w 0x15ac051c49f092d 0x14c0998051074a 0x18bc05380b31366 0x153c40788890b3a) (w 0x1ac11b81b10356 0xbac17387170eda 0xe9c03485210eee 0x1dac3bb85410096)) (q (w 0x1d943ba874718b2 0x19c27284b50eda 0xeb2025c0370066 0x1e3c02a83c30652) (w 0x14fc250863b0ad2 0x117c23083dd06ca 0x1de2029c4e508ca 0x125c1fc81e70786))) (q (q (w 0x14c45d855b1372 0x22a431882bd0402 0x3d441286030d1a 0x17842f185e901da) (w 0x93c2728a450e6a 0x14c2ae414f85ba 0x1814333867f03d6 0x175c2ea8825046e)) (q (w 0x13940d787bd051e 0x3d407682dd049e 0x318c0f1817c80a7 0x139407a805310b2) (w 0xf92029c14f049e 0x18f430884750942 0x1541d2856b092e 0x199c09989c900a2)))) (q (q (q (w 0x17642ea85730c62 0x1394227805310da 0x93c3fa87270fc6 0x14e3d685210eba) (w 0x10d431d860d091d 0x11d4202878f062e 0x18c448682011366 0x17a434688a9101e)) (q (w 0x1d542f085e30bca 0x1dbc051417d8a82 0x322202ac055074a 0x22f412488a5080a) (w 0x26cc02a8135014e 0x15d4318880f0582 0x1a2c34486850b42 0x8dc0f581e30ab2))) (q (q (w 0x29745228a43035e 0x1d7c16e854102fa 0x12d43aa8715043a 0x187a02ac4e5089e) (w 0x45c62240a38316 0x12c405180ed0622 0x29c12486f10d7e 0x24d440082c70322)) (q (w 0x17844438825109a 0x45e14b824f0612 0x125c4598465113d 0x5bc02183a500f2) (w 0xcc425880a280f3 0x1e41c880a70852 0xdcc190842d1786 0x221c318866f1366)))))))) (q (q (q (q (q (q (q (w 0x6c40d58a850b96 0xb6416b82370352 0x93c03584b505aa 0x3b43f38729052e) (w 0x73a03cc0ef0de2 0x340d581e30ad2 0x20944268935057a 0x1e451085e1110e)) (q (w 0x93c27284b501ea 0x1e63f38729052e 0x4cc622805102a1 0x172c2e385730ba6) (w 0x2cc11b81ab150a 0x14d41b182d905ae 0x1ca43f3811700f2 0x6c120806b09ca))) (q (q (w 0x127a028c297049e 0x110425480798ad6 0x1a0407a81770166 0x216463186f50f0a) (w 0x28e16e85410c82 0x154127829700a2 0x1ac02580530a42 0x12d40338033006e)) (q (w 0x110423c83f280a3 0x1a0407a80b3125a 0x1904631868d0dea 0x1ebc2f0824f05ba) (w 0xe1c3a68bdd1432 0x14c02887a50e36 0xdc025806b096a 0x1b201bc0670066)))) (q (q (q (w 0x1bd43c2868101de 0xb742a086411946 0x1f5c3ec87530ba2 0xcc02580370f9e) (w 0x922019c067089e 0xde3d68435087e 0x12c414382471791 0x24ec1978983117e)) (q (w 0x2f6c1bb83d5076e 0x184364404b8b4e 0x4b4357880301da 0x169c02580518036) (w 0x1dd43fa82dd0fae 0x305c046895e8097 0x1bba029c1a11142 0x10c1978ba70962))) (q (q (w 0xf5458083b71276 0x166431c805300a2 0x12c1468a430bc2 0xddc3ba87f505ba) (w 0x12c40ce873e8097 0x24ea028c93b08ca 0x83c00d40558962 0x1e6c31c813300a6)) (q (w 0x290407784651396 0x1ca43f380550de2 0x92421a80510eee 0x1861bb8a010fca) (w 0x2e9a036c8bf00a5 0x11944f2821308f6 0xb743738a4101de 0x6c02a85410ed6))))) (q (q (q (q (w 0x280403087d900da 0xcc03383770096 0x3b461c886c8097 0x2dc32886ef0c3e) (w 0x1f5c3f2824f0492 0x280402587750eba 0x186019806706ee 0xebc1b3859d1421)) (q (w 0x1d1c3f28249016e 0x26b2036c37701c6 0x187c127829701da 0x45e16e819d0ebe) (w 0x10d439f81bd0ebd 0x2904232811702a3 0x12c03687e50492 0xcc03383771402))) (q (q (w 0x2dc631406180c2 0x1f94124806d8fb2 0x1843b587530ba2 0xce02580670066) (w 0x2042025c0b7075d 0x29c0c8866b0b9a 0x127421484d30a76 0x137c2248a330662)) (q (w 0x150401086dd0962 0x93c3c187190f1a 0x19c52087610e92 0x279c4d740218f16) (w 0x10d405b836701da 0x1d2407e80210492 0x19c09688e3005a 0xcc3bd87810f16)))) (q (q (q (w 0x18606088bc8043 0x2dc0a941178826 0x3f408b8249086a 0xdd4471802d0e92) (w 0x1e2c033812d0042 0x86019877b0f02 0x9243c6843500a1 0x1461bb87e51402)) (q (w 0x19c01087810f16 0xc3c12e40218066 0x1d0c00b8849176e 0x18a2019c021025a) (w 0x15440f181cf071a 0x6c448682bd0ab2 0xc8416e8541109e 0x22a42f0866f105e))) (q (q (w 0x14842e388870ba6 0x98c2e8824f1002 0x139425a87430066 0x5c32780d70492) (w 0x4b40aa87cf0e42 0x280402a40338042 0xf4c1db411786ee 0x12c45204153865e)) (q (w 0xddc0bec15302ef 0x211403380330317 0xce09680211092 0x1a2430986310925) (w 0x14c428385570cfe 0x2dc47281070482 0x137c1ec886904c6 0x1194258878d0a82)))))) (q (q (q (q (q (w 0x1e0421a812d1092 0x6be3bd80170492 0x494045801914f1 0x26422f83db03fe) (w 0x21245db8143020e 0x1e2c0968845035e 0x62c03380210066 0x84424884500ce)) (q (w 0x107c60b4019825a 0x1e6c05389988043 0xb74077847d0b3e 0x11d40f587788067) (w 0x24342ac82011366 0x17ac4548631148a 0xb7433c86710cee 0x307c36641258a82))) (q (q (w 0xa3415184351502 0x1464092854f0a9a 0x1504252862709ae 0x2d3c123881a824b) (w 0xac42a6828d0ce2 0x150409287ab006e 0x68426b8a3705ba 0xae451884a50c4e)) (q (w 0x1e201bcb730036 0x28da03cc7df0e4a 0x28a412782970146 0x28c442982b9006e) (w 0x6943d840378032 0x101c00c812d006e 0xa5c06d40378032 0x1e72051c32b043a)))) (q (q (q (w 0x19e41e485eb0c12 0x15342fe86f5191e 0x1ddc5538541051a 0x189c0d0869b09ae) (w 0x1dcc07182e51062 0x1db438b87750ed6 0x5dc3774125894a 0x164c19787f50066)) (q (w 0x1f5c3f882e51832 0x92409287e30e4e 0x1522019c4a5090a 0x83c0998135016a) (w 0x191c45a418b94be 0x27142a683470f1e 0x69621a86350cf2 0x17ac2d0818b1489))) (q (q (w 0xb742a0873f034a 0x169c00d82e50fe6 0x10d414682a1053a 0x31ea0c5c4850492) (w 0x19e402185a102ee 0xcbc26b83211262 0x306431381a10b26 0x5de252812d090a)) (q (w 0xac40bb82e50fe5 0x92421a81250316 0xac20bbc033090a 0x169c3f3818b851a) (w 0x1ca20d2c7df05ca 0x1c9417285a70316 0x49421a81a502ee 0x5de01984850492))))) (q (q (q (q (w 0x10c48b84eb01f5 0x24c414682dd0a82 0x6842d384d70fb2 0x5dc3ea88f50c4e) (w 0x121412481250066 0x318c3fa4033894a 0x17bc05380c10d06 0xc543fc40fb8eba)) (q (w 0x3d444380090ad2 0x93c18387350bc2 0xe242848158824b 0x1a2c31a84970aba) (w 0x8cc1cb86ae82b3 0x12520bbc22b03c2 0x224c315816b02b2 0xe742ce85990b42))) (q (q (w 0x5dc2b68567046e 0x2dc3f887270fc6 0xa3c14987f505ba 0x1c9c14981250eba) (w 0x318c3fa82dd0eba 0x3ec12480b70fea 0x1fc43ae851b05ca 0xcc25a87750fae)) (q (w 0x3ee0338019006e 0xccc209872f125d 0x5aa092cb2b0656 0x92405b8b6b06ae) (w 0x17343188309024a 0x19dc1df85550bd6 0x154440e89b70cf2 0x31643bb85410dea)))) (q (q (q (w 0x1c5c3b580e30e8e 0xdc01984a50eda 0x49607d80670032 0x10c644815f1389) (w 0x2dc0258aaf0c5e 0xd541dd404b849e 0x205c07483230086 0x117c1ee808b07d6)) (q (w 0x18bc1a1840a82d7 0xefc4e289930bfa 0x11942a0821d02d6 0x2f6436c8099020e) (w 0x2c3c266416b886a 0x5de0e384a50306 0x5dc1e885630a55 0x29c07480e702de))) (q (q (w 0x87425a809902d6 0x2f6436c82dd02a2 0x119452a84350ebe 0x1d7c17282dd02a2) (w 0x23c42e882970eb6 0x4940518249051a 0xdc07d80670066 0x1d7a073c019094a)) (q (w 0x12e21a82b10096 0x39c025806d0ea5 0x3ec09280a30492 0x6401b8033094a) (w 0x66c172403380ce 0xb92036c8490f62 0xdc03680e780e2 0x1ec442488450286))))))) (q (q (q (q (q (q (w 0xce0198019025a 0x1e24036c51b0059 0x17bc060868281d3 0x3063a4878b01b6) (w 0x322417084f108ed 0xcfc2e9862b1186 0x225c4d7859b0b32 0x10d40778c351766)) (q (w 0x242a440db816e 0x93c24a812b0c56 0x3ee2b183228013 0x159c004849f067a) (w 0xa6421a82e309e2 0x36c36e829b0522 0xbe2004c7190f06 0x105c07a800b068e))) (q (q (w 0x272429189c5009a 0x18b430a84790a9a 0x206c39f86710b36 0x150405b8435049e) (w 0xc94021880c8017 0x120c0c383b908ba 0x2418f8371079a 0x1e2c06d86dd020e)) (q (w 0x7bc3a487190f06 0x10d43c685410016 0x1d2412780c10492 0x19c01b84a501d2) (w 0x1e2c3b087830e32 0xcc3c080190f12 0x212403680e68013 0x4b40048143108a)))) (q (q (q (w 0xcc00c8789006e 0x15cc115830a8013 0x20e2005c8430622 0x209442682c3032a) (w 0x207c3ac4033910e 0x3e414b800a806f 0x221c41284b88017 0x19e30e8558809b)) (q (w 0xe1a036c3cb0a66 0xa5c2f580130b5a 0x150448686810d16 0x26fc5f382dd0976) (w 0x36e0098be48183 0x1d640a7829700d1 0xb7428e87db0e46 0x12f4443884c80d3))) (q (q (w 0x1d3438e85e1049e 0x36c03483870f52 0x150416e80c107fa 0x26fc5f384bb17ca) (w 0x2d3412440698012 0xa9c0e5808d01b2 0x2914146822b044a 0x227206dc2dd1486)) (q (w 0x209443b88a90e56 0x39e16e85e10bc6 0xa41a2838307e9 0x27545f684971472) (w 0x209431186310cfe 0x39c06d886d0bb2 0x25cc07c8c870086 0xb741cf80090f96))))) (q (q (q (q (w 0x20b2014c7750fea 0x87c34582810aea 0x302c23285610aba 0x290c1468a41117e) (w 0x36e0e5837705ba 0x22a41608a0f0ab9 0x3a62f085e3104a 0x19fc2ae84651481)) (q (w 0x36c3ae87bd104a 0x72c0748a43148a 0x1ba427e85050a0e 0x6c0148a2506ee) (w 0x1dd43fa851f05ba 0x2425187e30fda 0x1d9c20d402989ca 0x309a092c7170492))) (q (q (w 0xf7425e827b014e 0x21dc40784510a9e 0x18d4315862f0b9a 0x1e543bc8497070a) (w 0x26dc220843d0aae 0xf1c11b412b88d6 0x125c2a784db0b52 0x1a243428631101e)) (q (w 0x26dc21e851f0256 0x1e5424b412b88d6 0x178c2f488a90c62 0x10f4220812b0612) (w 0x1a044db82e705d6 0x11ac009874718b2 0x1dc42a087170eda 0x155460184148257)))) (q (q (q (w 0x9243b380b707f6 0x1b6a0a7cc590e8e 0x53c2c5887f014a 0x1da41bb80130e8e) (w 0x243bb85410256 0x53e034802909ca 0x1724005820b1099 0x14140e58c450baa)) (q (w 0x6ac41c400b849e 0x15d4421884d188a 0xb5c12785a10b9a 0x2a0b5c53505b2) (w 0x5ac31289d506ca 0x1782005c01b09ca 0xa5c18883090066 0x1ac402e8caa8067))) (q (q (w 0x17dc0c081a9046a 0x119c2d485530882 0x5ac005867908d2 0xb5c16c80330456) (w 0x1d7c12782970a6a 0x1ca428f801b0026 0x1f343f78bc10fce 0xa427280090946)) (q (w 0x16ca005c14f00d2 0x9c0f18a5d0542 0x279407386810eaa 0x11ac64388730c82) (w 0xce16e854101f2 0x1e142f084bd07bd 0x1f1c3a882971946 0xca073c2dd0a82)))))) (q (q (q (q (q (w 0x2c00980e71272 0x1a401484e50012 0x3b429a400b829e 0xfb42c5895f033a) (w 0xce14b804b0492 0x187c42f893f0491 0x3b4230893308ca 0x156434585750582)) (q (w 0xcc3af8a3f05ba 0x141428380130396 0x2c512837709fa 0x242518029029e) (w 0x8ac351400b80d2 0x1a2c0e585b70b42 0xb742a0890d13ca 0x19fc03340298036))) (q (q (w 0x91c41f889d104a 0xa3416e87211012 0xa8c36382a1053a 0xb7441f40338fae) (w 0x10c10f88368097 0x14e2033c505077a 0x15d4333867f00da 0x1b6312862110ee)) (q (w 0x1b40b1836500cd 0x12c05f80990176 0x1b1c019824907c6 0xa3414e82a30542) (w 0x1f3c39080690946 0x23dc23882dd0a82 0x6c32087530052 0x1f4c28f87c10cf6)))) (q (q (q (w 0x1dac3eb87d90012 0x1de2019c4e50016 0x15642a78c3f09b2 0x179441288a9101e) (w 0xcc52185e10bc6 0x19ec014847108de 0x1f5c2a084e50f82 0x147c3b587d905ba)) (q (w 0xa6004800b0fa6 0x3a452180db0ba1 0x141437485070396 0xa4512837709fa) (w 0x1f6428f82dd0036 0x1a4005876b0fa6 0x944005c0090946 0x2c3be40298012))) (q (q (w 0x206c03c40338012 0x178c07a834b0166 0x1e141588c630d02 0x93c14b8ca30c82) (w 0xcc2a08013006e 0x2c5f7802905ba 0x2400583610012 0xa64bf83048017)) (q (w 0xef2019c00b0f19 0x11d42d4404b86ca 0xc94637824880cf 0x2ff44c7893f0e92) (w 0x1b741ee80430c3e 0x3bc4af86c906ee 0x44c3b080ed0b0e 0x1a600580090af6))))) (q (q (q (q (w 0x155c0598027140d 0x4c409982c31342 0x16842ba86230cfe 0x11ac33586690d1a) (w 0xbc14c85b2804f 0xb0c4d0854f005f 0x16742e988c7101e 0x72c538406d8b36)) (q (w 0x155c34585750586 0xd143ca407988d6 0x268204cc497092a 0x21dc54282c3005e) (w 0x18d431585cd0aea 0x93c53982e305be 0xd143bc402f88d6 0xbc24b84950712))) (q (q (w 0x1b4099804300f2 0x9c29d84c1096e 0x114c16f82e307c2 0x4c3a4824f14e6) (w 0x1d843c1871908d6 0x6c28e85170a82 0x155a013c7870a3e 0xb0c23288250cfe)) (q (w 0x4c3a4824f08b6 0x141427e81cb0a0e 0x1a4013877f06ee 0xcc2a087610946) (w 0x2c2bd81130f16 0x2e00587810012 0x9e1e788cb0645 0xc1a017c9e31911)))) (q (q (q (w 0x12ac2ac403394c2 0x3b41b34069895a 0x90419c406d8262 0x212428f8be50036) (w 0x240968815176e 0x2c0aa80170286 0x2ee05b827280f3 0x27f403d81a70f01)) (q (w 0xf5400d805d0482 0x1e1c089851f1092 0x2c0a180790f16 0x63a004c12d0012) (w 0x1e52005c6011706 0xf9c259405d891a 0x1b203cc4250852 0x300c24a406d9042))) (q (q (w 0x10d4036407b902e 0x1e2036c377005e 0x15043e540798826 0xd6a06dc53b0f9a) (w 0x257c2448741010a 0x41c197835102a6 0x22fc1bb81430962 0xb9406288f481cf)) (q (w 0x31606287d481d3 0x3be05c867d1751 0x2f6207ac4350835 0x10f404c40f9886a) (w 0x93c5d480da8133 0x2eec002898a81b7 0xcac3ff40058f5a 0x1b541894107885a))))))))) (q (q (q (q (q (q (q (q (w 0x25ac00d412d8dca 0x54e14d81ac829f 0x2a120b1c3bf090d 0x1fd414d8553097a) (w 0x18d42e686d10fde 0x1f320b5c62f101e 0x54a0bbc6d113e2 0x1b443fa87af0162)) (q (w 0x41e0838b0c82a7 0x1504542825f0a9d 0x76400d418b849e 0x1961028064832b) (w 0x76a0d2c2210035 0x68400d41a7840a 0x16602c801a8343 0x6a0d5c21f0035))) (q (q (w 0x86c00d405f80be 0x6be10c801a835b 0x6a0dcc9530035 0x233c00d41c792aa) (w 0x68e10281a2839f 0x6a0ecc2051519 0x2bc400d41db8896 0x78e460801a83c3)) (q (w 0x6a0f2cb310035 0x1dc00d41e785f6 0x7ae46b801a80ef 0x6a0f6cb530035) (w 0x9bc00d41ef96aa 0x8061028c1283ff 0x6a105c20517b5 0x30ac00d42138a02)))) (q (q (q (w 0x77610281dc8433 0x6a093c1270035 0x2cd400d421b970e 0x886535801a843f) (w 0x28ea112c8670035 0x15bc00d4227840a 0x9064a3801a846f 0x6a121cb4f0035)) (q (w 0x3ac00d424d8d2e 0x976261801a81d7 0x6a12fccaf0035 0xdfc00d42678d6e) (w 0x206040801a84df 0x6a140c8d50035 0x26c00d414b8296 0x1fe03f801a8137))) (q (q (w 0x6a0eac1d50035 0x264400d428792f6 0x7160e2801a8523 0x6a136c26d0035) (w 0x8ec00d42998e12 0xa761cb801a8477 0x6a08dc11b0035 0x52400d403d807a)) (q (w 0xa7e10284ae8293 0x6a0c1c1830035 0xeac00d42a18c0e 0xaee1ff801a8567) (w 0x3a211fc23f0035 0x21c400d40e9840a 0x2e005801a840b 0x6a160cb370035))))) (q (q (q (q (w 0x7cc00d405380a6 0xb0e538801a83e7 0x6a163c30f0035 0x66c00d407180e2) (w 0x6e026801a8337 0x1542026c0170491 0x10220eac1d50cf2 0x141427e81cb0a0e)) (q (w 0x250402642e186ee 0xb743818c750d02 0xb8446c42e58e22 0x93c251892305ca) (w 0x1bec37c871105ba 0x2438782711942 0xbe60b480e485d3 0xbee05380ed03c5))) (q (q (w 0x1592185c9350036 0x5940ef80810b22 0x18c401741df8286 0x1a0c22189b6861b) (w 0x8f436e81690d7a 0x1dfc23582710a82 0xba428f80e504ba 0x1d843c687810f0e)) (q (w 0xf1c2d4423d8226 0x1ac42a184990aa6 0xbe401d8c9b1786 0xb6416b862b0cde) (w 0x3b429a801b033a 0xa5c13880cb03c6 0x1ddc127872900be 0x171417d85348037)))) (q (q (q (w 0xb6614b86f111ba 0x2c4329815f1911 0xb6417c86d102d6 0xa5c00d8249031a) (w 0x6e3f7877700be 0x6f42f4830d11ed 0xa5c37888dd0c8a 0x17c08186c882d7)) (q (w 0xba400d823c837b 0x1da408686c88037 0x8f402f84e50256 0x1f1a095c01b05d2) (w 0x15040c582e11472 0x22a440784a3049e 0x178c2f288870d1a 0xb8665182dd0bc2))) (q (q (w 0x8f414b801b0256 0x4ae28f87708037 0xa5c00d83ef05c2 0xb865f3801b847a) (w 0x1104391800d07e5 0x2a1415f892d08f2 0x3041588c630316 0x20944438297049e)) (q (w 0x179440785e10d1a 0x328c2f188a900d2 0x6c4df82e105ba 0x72c2ff401b847a) (w 0x62a034c6c90586 0x1794443868d101e 0x1f4c3ec8ca30bc2 0x8f414b801b0ed6)))))) (q (q (q (q (q (w 0x50c07281128037 0x6c17487870a3e 0x1f1c23589408317 0x2be41ea805b1602) (w 0x4ac16e80970a3e 0x62c0ef804d07de 0x56a095c2e90036 0x50c040818b8b22)) (q (w 0x86e07f821a847b 0x50c11e816102ae 0x4ac3e9851f0f02 0x21b200dc2e90036) (w 0x12ec41281e301da 0x1fd416e83050bc2 0x125a095c0cb0f16 0x17642ca863103d2))) (q (q (w 0x1bbc5e2886d0e6a 0x12ec0f182f901da 0x1fd416e87e30e4e 0x92409589370196) (w 0xba43ba87d703be 0x58600d878b04e2 0xbe40768bc504d9 0x58425d805f03c6)) (q (w 0x924065812b126e 0x77c3fa877505ba 0xba400d878b0fae 0x149441e412b84e2) (w 0x2c141c482f90ef2 0x2fb42ae8345085e 0x1a43e588810e62 0x2094454863100be)))) (q (q (q (w 0x17842f185e90976 0xb743eb84e5060a 0x149c27e41618fea 0x7a602f8b0106ee) (w 0x1a6580816300d1 0xf1c5228c470f2d 0x25401184970bc6 0x1abc03487cb0a4a)) (q (w 0x1bbc5e280e502da 0x12ec28e805f05f2 0x1c9c3eb84e504e2 0x1fd416e87ed0fc6) (w 0x9b403485248047 0x12ec02f82f9178a 0x24dc149828f0046 0x9c40ef812b02c2))) (q (q (w 0x1dd416e87d705d2 0x147c00d878b0fea 0x14ea00dc01b0fda 0x78a011c4ad094e) (w 0x178405388250d86 0x1a616e8a4318c6 0x1a6c04ac0ff0541 0x1dac3b084c902ce)) (q (w 0x58607b85be8257 0x10c025c3250095 0x21dc09a841908a2 0x18d431585a10c26) (w 0xd94283857682c7 0x8a20b3c50509fe 0x1b4430d82950162 0x10dc30b41df82ee))))) (q (q (q (q (w 0x1b7417c86bd187a 0x97612e86fa8453 0xc0a073c0e71275 0x72c11582bd10ae) (w 0xb92161cc3b1416 0x1c42170c70f1246 0x252408a82e58562 0x1bec37c82710e1e)) (q (w 0x274a174c01b0032 0xb84158842d00c2 0x9c438789490e22 0xb92030c7050df6) (w 0x18412442fb886a 0x9c4387894905f6 0x752030c7050df6 0x384388892305ba))) (q (q (w 0x1840268849086a 0x9c438789490e0a 0x5fc5b840618df6 0x15a42d885b50332) (w 0x6403086f88333 0x3fc48340618036 0x1da449d876483ab 0x2074232846b078a)) (q (w 0x1a6c0ea8bbf0b06 0x31643ba876b0076 0xa844cd42fb84e2 0x1da449d81030eca) (w 0x323c40e846508d6 0x1dac17d82490ece 0xa861388c590eea 0xa840ce87e10db5)))) (q (q (q (w 0x1d8462c87770a82 0xa86138876b0eea 0x173449a85971879 0x150421a85510cf2) (w 0x9c408d878d0492 0xbec2cb868285f7 0x92217dc78b04e2 0x1b7408d878d01f2)) (q (w 0x6c3c5878105f6 0xe2a17dc0610542 0x18d411982350b9a 0x1f9c3948afb1016) (w 0xa6211acbc30d62 0x151440e42998196 0x2f0c14c8b15046a 0x2bea11ac297096a))) (q (q (w 0x328c03485e90c62 0xa5c1278093046a 0xfcc496423583aa 0x2094346838d057e) (w 0xa43408445015e 0xb741588c630bc2 0x1f3c3ec8ca30a82 0x75411a86c70e42)) (q (w 0xee14b824f0076 0x165c0a981bd03bd 0xa5c12784350562 0x328c53b82b0815f) (w 0xec12480af0fb2 0x66201dc297049e 0x24d415f8175001a 0x17844438825150a))))))) (q (q (q (q (q (q (w 0xa5c01d819d1442 0x93c00d84b509ca 0xee17d80610542 0x57403780d30d9d) (w 0x15ac02183c502d2 0x3b416186af0276 0x644006822b01c2 0x2a140e282bf10da)) (q (w 0x221c41285810c62 0x17842f385e9014e 0x1a45218c630f5a 0x1f8c393824f04e2) (w 0x24da006c7f505ba 0x2b7a006c00d0b2e 0x18c40e2849701c2 0x17842f48887104a))) (q (q (w 0x1be0348a430f5a 0x220c24b88270f79 0x79c09185a4815f 0xf243d685ab029e) (w 0x2bc1df83c7078a 0x1bc49b80810d5e 0x1bbc16d87f5178a 0xec3f187d7001a)) (q (w 0x12d427282a105f6 0x1e02006c0610036 0x86c4b0403b81a2 0x55a037c143047a) (w 0x1bc057c15b0102 0x1342006c061001a 0x10445d5858f0322 0x184c346880f109a)))) (q (q (q (w 0x1862f085e5110e 0x17b4250820d1215 0x288418482d714be 0x12d427283e300c2) (w 0x213a030c297049e 0x17ac2e68575040e 0x1274105406f85ba 0x1734346819281a7)) (q (w 0xb7c17186350c56 0x1dfc2a0849117da 0x12d427287e50f1a 0x48e12787830e32) (w 0x53e1bb81030d3d 0x1fec5ec877f0dba 0x45409182490f1a 0x13943c0852111c6))) (q (q (w 0x1bec3c58761001a 0x1da2091c01b0032 0x26dc232846b1276 0x1d9407187770a82) (w 0x54e3ba8c590ed6 0x6438282e90dfd 0x844426415b8036 0xb744438825057a)) (q (w 0x9c41c387af0bc2 0x32c336415d8a42 0x250c2f0868d0a7e 0x1ac41ea8c4c8327) (w 0x10b424e82b10326 0x9c419583330146 0x1f32051c297049e 0x6340b58061029e))))) (q (q (q (q (w 0x9243ec87290fce 0x103c335892c80c3 0x1841588c6300de 0xa5c0ae80a30492) (w 0x14840ad824f0036 0x82432e4061801a 0x10b43e58a3517da 0x14843d6832b0fca)) (q (w 0x40c30f40a385ba 0xe640fe81a68207 0x108449984c50c86 0x28040818a4112ba) (w 0x40e22783770416 0x19ac41282bf01dd 0x290c631806f0bc2 0x26e2077c2dd049e))) (q (q (w 0x17dc2b68a5f0a16 0x53e31d863d0bda 0x29140aec793092d 0x1a342f586310cfe) (w 0x128406d866b0cd2 0x3bc149828f029e 0x2204189842f0866 0x28c12481030f96)) (q (w 0x1f8c3eb87ad0fea 0x93c0ad80610e4e 0x12d4272827102a6 0x3429081230036) (w 0x28e232868080c3 0x36e06b80d10ed5 0x1d0a01dc03b0df5 0x3be42282e1022e)))) (q (q (q (w 0x177429d80d30f81 0x1f642a0806f0cd6 0xa5c07780d10f46 0xec290824f009a) (w 0x64030800d01b6 0x3443eb400d8036 0x6c00c800d0e1e 0x18dc337400d80c2)) (q (w 0x57418340198aa2 0x6e2f0862b0cfe 0x35a01dc10d03c5 0x2449140618256) (w 0x50c0c5896080df 0x1cf2069c05901a3 0x34c09f80a70a1e 0x29ba06bc143001a))) (q (q (w 0x12c1b440db80be 0x1da456983e30252 0xc7436d824901b6 0x17c030876b05f2) (w 0x93c443830a8097 0x2332077c05f052e 0x1f2c29282db15ea 0xbe406d86ef1522)) (q (w 0xdac14b806881b7 0x15ec12880090efa 0x3400e8bef16b2 0x30b404086ca80d3) (w 0x15ec28b8165012e 0x1a406280e906c2 0x2042634069801a 0x35e06b8297126e)))))) (q (q (q (q (q (w 0x462081c32503cd 0x11ac11441198a52 0x46c5ec877f0492 0x1e0428d811504ba) (w 0x101c3c6878b0df6 0x3413887610f12 0xd208dc00900d2 0x1aec2aa83bf0206)) (q (w 0x15044db881d0492 0x146c07182990096 0x1dd462c876b0df2 0x9c43b982b90eee) (w 0x46c006800900d2 0x1b44058815e806b 0xbe431589c51912 0x17c14b80ef0492))) (q (q (w 0x1fd4388829905b2 0x133a025c7d9146e 0xaf40c881cd123a 0x20944078a851186) (w 0x290c2f085e5110e 0x34252800900d2 0x28c2058c2dd049e 0x2c465082970532)) (q (w 0x34004806904e2 0xe3421c83f28163 0x2434158892d0052 0x8c0ba81cd0a82) (w 0x2a1446182bd057e 0x221c412868d1152 0x318c2f085e30172 0x93c004800d1486)))) (q (q (q (w 0x36c518402385ba 0x8c6508297126e 0x9c402580b10492 0x46c0048069001a) (w 0xac2011c035049e 0x1fcc3f88929022a 0x8c28d8b7311e6 0x1a4006811b006a)) (q (w 0x25c04086bc8047 0x9637d8781004a 0x50c51b80e5105d 0x236a01ac00d01d2) (w 0x50c424884500e2 0x3b439d404b81d2 0x35c069813d0b8e 0x9401a82dd0096))) (q (q (w 0x8c0a180e900c2 0x36004800d04e2 0x1bdc38780130e09 0x1ad2011c009001a) (w 0x352012c28d04be 0x3240f94035801a 0xee064803a80c3 0x34c034c0c9027d)) (q (w 0x2c60a180e4812f 0x215400582ab04bd 0x50c04b8849176e 0x2c0cd88488017) (w 0x1a2005c00d04c6 0x704480406980be 0x18602f8060812f 0x2e600680090ded))))) (q (q (q (q (w 0x2e2069c1cb02cd 0x1da05cc00d01aa 0x5cc02080e107aa 0x3fc145801f0312) (w 0x1a40f2808d0a26 0x1d4196832303c6 0x1dda00fc05f0192 0x1dd43b58769024a)) (q (w 0x1f644e187c08083 0x34c06c40698fae 0x4c3fa87cb07c6 0x3fc0ce88f700d2) (w 0x92406481e301da 0x128c01181e90082 0x1de1cf80b909ca 0x23c18f8a231535))) (q (q (w 0x1d400f81e5065a 0x3240f1805f00ee 0xd8200fc0b90046 0x67447b842d04da) (w 0x2fbc04780ff084a 0x33c425857b01da 0x2e400f803b012e 0x14a00fc02300be)) (q (w 0xee05c801f117e 0x1c4416e8c750d01 0x1be4037803b004a 0x2e400f8009005a) (w 0x9600f80b900c2 0x2d9416e828d0d39 0x135c016871100de 0x2e401284a51886)))) (q (q (q (w 0x2437c870f003e 0x684012873d00be 0x8a00fc0b9003e 0x2a012c01f0162) (w 0x7c0a1802501ca 0xd400482f30017 0x1fb400987d2803f 0x7c005851f004b)) (q (w 0xee0648a08803f 0x1f943888aff0c99 0x1cfc4f1870280a7 0x92438882dd0836) (w 0xe7c382811500a6 0x1be437986fb09ca 0x14e004801f0e1e 0x14c030c51b0e19))) (q (q (w 0x20aa029c0090016 0x2bfc03782dd0c6e 0x45c08a87030e22 0x2114424870507aa) (w 0x13437d86f90e1e 0x184004801f00a6 0x354029c0090016 0xa343a74075801a)) (q (w 0x9244db80cf133e 0x15043bf841b08d6 0xe7c38c878d00a2 0x7c08a805309ca) (w 0x257c2658c1680a3 0x324500810d0842 0x7c005820b06ee 0xfc04f407780a6)))))))) (q (q (q (q (w 0x100c0b98189056a 0x67c09d886301be 0x305c3a7808f0a56 0x33c4cf84010d22) (w 0x14c00f83330656 0x184c007403f80ee 0xf243cc85e10bea 0x8c4151885b0612)) (q (w 0x30442e78b8d0da2 0xf8c23388f701fe 0x1ca43f387cd0626 0x139425a800b073e) (w 0xfc124807700a6 0x1d4028801f022a 0x1b940b48578801f 0xac43fd83a9051a))) (q (q (w 0x92400782dd17b2 0x1394029803f0082 0x7c08a839f00ee 0x2c82007c07500a2) (w 0x20cc363405182d2 0x1f6416e854100a2 0x924007878100d2 0x1394029803f0082)) (q (w 0x3e1cf807500ee 0x88c29286230a6d 0xc4c08380c300a2 0x1fd44b983e305ba) (w 0x1f2c3c587270fae 0xfc1248041001e 0x139425a839f00ee 0x3e00f807500a6)))) (q (q (q (w 0x3c01fc27f0015 0x1bb448286cc8083 0x3241588bd90546 0x10428d87730fe6) (w 0x7c007800b022a 0x2c5e7807500a6 0x19343f94041801e 0xfc08a8773175e)) (q (w 0x146c00f800f0082 0x3c0058bcf0016 0x2e007800b11e6 0x2c006803b04c5) (w 0x3e25f800b80a6 0xe404680830241 0xaac0c781f514fa 0x3845b281a5058e))) (w 0x724387800b0522 0x148400680090dee 0x8c382800b0dfe 0x1f8012)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987304116371462),(1,20106601917395091675351671446889029657),(2,65894057912156133265956896),(3,436943330464079867606855939024829863378959),(4,1523743),(5,1695930),(6,1523767),(7,1035948325248385207),(8,130868802688602808906743815),(9,126456119107681),(11,1761313),(12,4219253741310097697963669059199032),(13,308306420481840937629328893057121098478408033208909856),(14,15705358542),(15,6862909458232288419985),(16,968389931717550246),(17,15436562590),(18,15436537958),(19,7933054828629254611086),(20,37783211994006760236449824),(22,127005874454574),(23,871580820129416288927610495008),(24,247603725368623709387250311174),(25,8194885791725961331990504667365408),(26,12483739807),(27,128658296979510),(30,118210050646062),(37,1053942378966294558),(38,704545),(39,91269197053998),(40,100615985537177),(42,1058466322848481437),(44,87420906364974),(46,63140865388218089759947553059124158536),(47,113810124955694),(48,128653464035358),(50,113259362508847),(51,20771641865699894035115444214281109538),(54,4766908537161725260207902129643542),(55,12483543157),(56,70729798219245426123612206),(57,6494019613304059420700),(60,8523382168583398432918),(61,479156623139417778155876111317073861459982),(63,932347938612379694),(64,87421443252270),(73,127008291610783),(74,87421711687726),(75,8634112174271495790734),(76,517287686287241817771462964808039732551712),(77,102813934747694),(78,7933059316282608001174),(80,766338323979404698059998567592840815534500389121257914400),(81,66797763742179984220291104),(82,37783396389389902958297117),(87,87421643767841),(92,1523894),(93,127247486258674562610159647),(96,69520835524122409060278304),(98,15704342561),(102,113254932422687),(104,10671489057),(106,12215115830),(110,8523359635189951356974),(112,11879456814),(115,71032915284523646278934561),(116,15703859233),(117,6899793932026177134622),(122,2535600813986079163033304862834720),(124,37783396411919995991490589),(125,120410215088285),(126,1058445978594639936),(131,113809654857817),(137,15436726336),(140,2535561198696006806133832484716578),(147,8597218666330316947502),(150,296752146051164133074521287361586648055836),(151,13825409071),(156,12986944725439192760337),(162,390664928867130291536367067595805743661088),(163,164379270135814),(164,1058466321506164782),(165,1058448727105011758),(166,2214846489),(168,450646747885004491894305554464),(171,10470228001),(172,39461938150166757315176349699717342854711643226144),(176,17614299410440978063892817466552999963),(177,7160203125073955357503323803738134),(179,581900129045392941349270601788),(187,103371201042082251393392695),(188,24830951459),(189,120411020517535),(190,8523382164185217736849),(192,14905419600110310195234),(193,8634121175972520992814),(195,116562125734086),(198,14362312793),(199,12081004712),(202,129205167022126),(208,127005875298350),(209,1040455772025569327),(210,96768433111086),(213,94019452526638),(214,97318255845422),(215,97318256042030),(219,1058448727105191982),(220,103915459821614),(225,547234787217611054777789235344),(227,93469830922286),(228,1040432130579177617),(231,127006881947694),(232,10994736881380184383498),(233,102815948431406),(236,8523413693780991590447),(237,8670987648019868377134),(238,1053945129088532527),(240,129207784284206),(241,932332544376094766),(245,1040432130646196270),(246,8523364137141049483310),(247,8375664084310824402990),(248,128452353101016640017219596),(251,1277980),(252,12987489691780497276944),(253,1040432681274490926),(255,127008760995886),(256,1035946124346056751),(257,1058448728380383377),(258,69823066965548806469451822),(265,100616723832878),(268,1058448729051447342),(270,14564114486),(271,129205234262062),(272,1058449279075696686),(274,932333094467485742),(275,1053962723153895471),(283,127005002899502),(284,128650981580906),(285,1035930730847641646),(287,4766829272729370187430001906024479),(288,1058448728581586990),(289,1040432681274720302),(292,1753174),(294,6899906540716881657902),(296,15705358460),(298,240186967199498103152342990870),(305,12214255649),(306,114859759342597481028821024),(307,12081045550),(308,1062978719843835950),(309,579392512302747955108801609783),(310,23595764546721376950962168625197482010),(311,8523413693231168675886),(313,127247486258674562610159638),(316,981870486714253360),(318,11879686190),(320,8670811982342277775406),(323,129204227457070),(334,70729798219254223223267374),(335,927842139223859247),(338,2028399433919380983149711151349784),(339,1035947773344825441),(340,113810863169582),(343,1040455773099507878),(345,435600478936107654096075691201383096385566),(349,1040432131384459310),(352,7600851283172821958702),(355,69823362217050521348481070),(357,842273747243450525),(370,391225625667143232788669661214),(377,126454440779806),(384,127008023109787),(392,19647110820264355939172366),(393,17614339990117884059277381986131656736),(397,11806713413031996907552),(398,1040449725315358862),(403,1053969320760688806),(405,127008090284239),(411,119852807954519),(423,842268248410013742),(425,65894058047294359328186415),(428,127007620407462),(430,1040455773166624969),(432,15705358432),(438,12765628834200420605963),(439,299610809168213914324107051039),(444,1035913683047817277),(445,203424282624101),(446,115459191160925),(448,71032398757675186586091544),(457,8154447287109207810198),(468,539787800921694072838285656096),(471,127243907022870158676254742),(473,37783396411922746649804832),(491,8597025012095827361942),(493,1058466322378367130),(510,1035947774887862365),(515,15705161792),(521,119311441690777),(526,968389382297403545),(529,119852807495711),(550,968390482211307670),(556,37783211994024354503131168),(575,4464634533428104454169),(578,1040451924875927735),(584,37783211944481459865616416),(589,129757942775889),(592,194620672491619),(593,1884387),(594,1917155),(605,15436726392),(632,123617129618052973334986786),(646,8523382168583801094294),(650,37783211917454912755327005),(657,10551929453568162258958),(661,14228791503),(691,14315123789751604543522),(692,222653386407942),(696,121510599155912),(701,15705358400),(702,3318025),(708,14020088512499644325948),(710,95119165472814),(715,10671595673),(716,3383583),(720,3547423),(721,32947139636544433371283490),(724,299613227610234533879222730786),(727,128658297241686),(733,3383599),(734,126457662865432),(737,1040449725315268631),(742,3547447),(744,12214599737),(757,3547457),(760,129206509478058),(761,1058470170803527726),(765,8523238036351483216022),(775,37783211944482009621430304),(777,3383639),(780,160949132097927575430135726094),(783,986399382491603098),(792,3514721),(793,120960977658043),(795,124829265653040831970082903),(799,176479401689170),(807,10604183585),(810,14228791441),(812,27808651527870649867649038),(813,4612231001816558919705),(817,14351814606019314769930),(818,3416435),(825,710640149700285549333606301718),(826,702645114417717281),(832,37783211921949166198521888),(833,12215058489),(838,3383667),(853,842274846687944858),(858,711652308370792478),(868,1058466322848104590),(875,106390084357094681826557981),(879,129205167038621),(881,37783396411922746649837600),(884,1058466323519627468),(890,37783396371375504784556064),(905,100616052662426),(918,27808651550416138681237526),(921,299607786041985620508739362830),(924,117651435413527),(927,37783396411922746716946464),(930,102815813828687),(939,11437526309087280939033),(945,14942272545964605792262),(958,15705358456),(968,1823983689890258959),(1000,102814739865633),(1006,26297162157928485549760538),(1010,1058472920723677391),(1012,927827290380312637),(1019,55011954377971918168129566),(1022,19647258430245742634549270),(1027,128657491869786),(1031,3449209),(1034,126454441230369),(1044,36574286084320138245832736),(1047,10604216353),(1049,529884280459922632698105167897),(1053,113260167028769),(1056,120960977617055),(1058,10604478497),(1059,1040440377856114857),(1060,10604380193),(1062,11437526296992653131814),(1065,15705161824),(1072,126456051449903),(1074,794823699591872109683300106262),(1077,26296202859673312393682958),(1081,309520072249192106574746091552),(1083,3383643),(1084,120409074098346),(1088,14630715485),(1091,3383607),(1094,2629943),(1095,2398324453952576544793),(1100,37783396384898398025883670),(1106,117659958714422),(1108,3416445),(1109,1022419932032606358),(1115,203423812059234),(1116,102815075917977),(1119,129207314800791),(1122,120407261962390),(1123,3416411),(1126,1558296054712688666),(1129,711654507394080798),(1133,128656686170142),(1137,13824950319),(1139,19647110820264355939139598),(1140,85768417288256),(1141,981870487116439579),(1143,102816686727321),(1145,15704260655),(1147,14631010397),(1148,129206173802669),(1151,11806208971939372072977),(1152,1053962173465280654),(1154,986375740105891990),(1156,1053962723422486682),(1158,1711436585998450748),(1159,37783211921949165929889821),(1161,103916131229862),(1162,102816753819802),(1169,10604159006),(1170,1400686012351053880),(1172,128649974456375),(1174,1666400589724663858),(1179,83567246254135),(1181,129207382008015),(1190,120410953302203),(1191,1053962723153674399),(1192,120960977617083),(1196,819740898450939932),(1197,113257818792014),(1199,1058466323049865370),(1203,765697708895248445),(1204,27808651527870649867649046),(1206,14564376781),(1207,120410617782426),(1208,927827290380279867),(1211,262473514573408822846990909467),(1217,15235342503),(1218,12282405017),(1221,539804121272684916643828531232),(1231,1040449725517127830),(1232,12765709902292852490266),(1240,127008761110697),(1242,129207784562893),(1243,36574286124867380446691360),(1246,4612122915974116999197),(1247,126457663143994),(1250,12987052816778589241376),(1252,10551929453568162258970),(1254,11806735945873540644896),(1255,842272098311438490),(1256,13557268573),(1257,711652310518538270),(1260,37783396411922196961099808),(1266,37783211921946417352228890),(1268,4612122915974116933661),(1269,128656685604951),(1270,37783396384886302861164573),(1271,37783396384886302861139985),(1273,128655074705455),(1280,127007486197961),(1281,113652309244507546731610189),(1282,534850550051423518200377278608),(1285,96768164479022),(1286,126457662898204),(1289,510079051633395754579089604622),(1290,12617998487),(1292,13825384526),(1296,11806461178467179749408),(1300,128656686366774),(1302,113261911916591),(1304,15705161848),(1307,15705161852),(1311,100063947694134),(1312,14765744330),(1315,12617998506),(1316,102816619479190),(1319,932332544577454225),(1320,1044962122311327951),(1328,122105197422654854925770786),(1329,986403780672577695),(1330,102816485294234),(1338,12987070831177367224400),(1348,118210050654367),(1349,1040455773166624934),(1354,117112015798416),(1359,96718677547955175890878481),(1366,932341891298746414),(1369,986391134678106271),(1375,102815008759950),(1376,100616455323807),(1382,87421577068602),(1390,119857237205085),(1394,846779545692618903),(1399,120410080772283),(1401,13825212463),(1404,15436726319),(1407,981871586695684126),(1408,1058466322915647630),(1414,14362542169),(1423,103916131229846),(1424,100616052662429),(1440,124806650757288),(1444,96722736381093845670412320),(1446,118209849516210),(1451,927840490828922958),(1452,15705358383),(1453,1067457027952148576),(1458,127005942538286),(1459,98967590600800),(1460,1035926881885814886),(1461,11437373169657520111647),(1463,129207784317098),(1465,15705161775),(1466,14497276083),(1467,842268247806033966),(1468,128656686120984),(1477,96720780832567248749453344),(1478,981863890114289680),(1480,8043708243427744768027),(1483,11843201539279130247199),(1484,215421213946507966182341214239),(1485,240186664156269352916145717279),(1490,927841584031473721),(1499,10604445729),(1501,927825092632322126),(1506,85769960824925),(1507,927827291655610446),(1512,129206509478086),(1516,37783396411920545747304477),(1518,113261912113209),(1521,12550840477),(1522,15436726368),(1523,15436726396),(1526,12987070831177367224352),(1528,128658296766492),(1529,128658297274458),(1540,118210050850999),(1544,100615985537169),(1546,102815008759953),(1547,116010759012502),(1550,103366643867802),(1552,127008761061542),(1565,93469629595694),(1582,1058448728715903022),(1589,846779544954421390),(1590,842273747780182166),(1591,26297162157928485549760526),(1594,119857371389982),(1606,129207784399021),(1607,36574286124867380379582496),(1609,11843354666614263267366),(1612,8043600154838469697559),(1616,100066161795102),(1620,981897974974750798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512264 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c3c38289d305c9 0xe637d86b50df2 0xe200fc01f0012 0x7e004801f02de) (w 0x1bdc00580c70409 0xc6c3884039801a 0x271431a85eb0582 0x1c141e280390492)) (q (w 0x1bfc37d86f90e1e 0x68400f86930016 0x8c00680090dee 0xc2411582c08073) (w 0x1bdc0d086fb0016 0x274c09c403b801a 0xec2f486310e0a 0x1bfc37d80390d6a))) (q (q (w 0x8c00f86930016 0x148437f401f8012 0x7c01dc00b0073 0x31c0fd401f8012) (w 0x10d44878249051a 0x1c440378bd908fa 0x8c37d86f90e1e 0x2437b801f0da6)) (q (w 0xfe0048705001a 0x1c1438889d31379 0x1b4c37d803f0d6a 0xe200fc009003e) (w 0x7e00f800b0012 0x8c424800b058d 0x3400486f7176e 0x2401d801f002e)))) (q (q (q (w 0x3401687488013 0x44c0608be4803f 0x3e4506402391ee 0x26fc25d8be517ce) (w 0x2c00789050492 0x8a016c0350186 0xd4005802d00a2 0xb742a088328047)) (q (w 0x1f5c3ec86c7005b 0x16f201dc76b0f02 0x26fc25d8be7005a 0xd4007800b0226) (w 0xff4060400f8046 0x2c007811317ca 0x13ec109400f8012 0x305c1378b4108c6))) (q (q (w 0x324049810d0576 0x684004800b050e 0xb606f82b48047 0x7b415d8ac102f6) (w 0x12944d8826f019e 0x2c01a81a10046 0x9b2011c00f0012 0x110c16d846d01e6)) (q (w 0x1d743a886b90db2 0x13c0d087470ea6 0x3402c8081012a 0xcd200fc01f0012) (w 0x14c454a8359089a 0x138415689b109ee 0x63c1338213039e 0x2d9406482bb182e))))) (q (q (q (q (w 0x684004800b050e 0xaec0168ac0807f 0x33c0f68021084a 0x12944d884d504de) (w 0x7c01a81a1007e 0x3c004800b0046 0x8600588e2803f 0x8e00585210ec9)) (q (w 0xb6061816d1189 0x14843d78bd91776 0x2e400480230016 0x24c01d812f003e) (w 0x304400f800b03ee 0x2405c800f005a 0x2c0068a2c801f 0x243414f8bc68047))) (q (q (w 0xb7454f85e31152 0x1d943d687af0d42 0x2400580210a42 0x2bcc00f800f0046) (w 0x21ca007c01f0016 0x32a44b889e50412 0x28643d787a11722 0x2c01085210eca)) (q (w 0x2e4608800f003e 0x7c0058af30012 0xb7411888728043 0x28643d787a10d42) (w 0x2c47185210eca 0x2bcc010800f003e 0x98a007c00b003e 0x50c004800d1642)))) (q (q (q (w 0x7c0578008803f 0x2c14f401f801e 0x3c131801f0012 0x2c41d4009801a) (w 0x26004800f003e 0x1e2c3c086d70f19 0x3615b80088017 0x241bb84a30be5)) (q (w 0xb4c0488908801f 0x94c004401f8012 0x8e12b80088043 0x22016c2f50011) (w 0x654004403583ae 0xfe08880088077 0x22020c1090011 0xb24004404f821e))) (q (q (w 0x14e080800880a3 0x22034c10b0011 0xb34004406f820a 0x1de168800880eb) (w 0x22040c2cf0011 0x340e8408385a6 0x2560e98008811b 0x2204fc2590011)) (q (w 0xbdc00440af858a 0x2e645c80088163 0x22060c8ef0011 0x291c00440c392a2) (w 0x35e524800881a7 0x2206cc00d1599 0x2b9400440db957e 0x38e0ed800881bf)))))) (q (q (q (q (q (w 0x22072c34f0011 0x245400440ef9512 0x3e650a800881e7 0x2207fcaef0011) (w 0x7bc00441018bf6 0x4165f180088207 0x22084c7450011 0x80c004410b96ee)) (q (w 0x43e1008008821b 0x22088cc090011 0x305400441138432 0x45e60e8008822b) (w 0x2208dc9cf0011 0x87c004412183ba 0x49611080088247 0x22094cc5d0011))) (q (q (w 0x9a4004412b8596 0x4e61138008825f 0x2209fcb490011 0x298c004414f8c66) (w 0x56e120800882a7 0x220aec24d0011 0x31ac004415f8d56 0x5ae646800882cb)) (q (w 0x220b7cc6d0011 0xf5c00440eb81d6 0x5ee455800882eb 0x20c4c8790011) (w 0xa040044001801a 0x52e0a58008801b 0x220c5ca650011 0x1fc004409b8136)))) (q (q (q (w 0x64e559800880ff 0x220cac7d10011 0xf400441998476 0x37606e8008807b) (w 0x220a4c1490011 0x6dc004419b929a 0x69e36f8008833b 0x63a004c23f0011)) (q (w 0x62c07281b7838e 0x11940a785ae81cb 0x150437a8681086a 0x15ec3be8251052e) (w 0x20416a803b006e 0x243a0dec03b06c2 0x15ec2a0847d052e 0xdc3be825117e2))) (q (q (w 0x6f40e0c04106c2 0xa5c1d941bd8076 0x119401b877d04a2 0xd8412480910186) (w 0x30c4b783930af6 0x144044809101fe 0x14601d81bd015e 0x1f2057c03f0105)) (q (w 0x1f617e811f023a 0x1f432a84810019 0x63c06181a50376 0x62c031809104ce) (w 0xfc03ec19d024a 0x3c0288199015e 0x1d244e486fa815f 0x30e2f585a1060e))))) (q (q (q (q (w 0x25bc09383b10305 0x99c0c781b708c6 0x7c0c580830122 0x14602881c10332) (w 0x1f409440af815e 0xec00788450082 0x145c40a400f8332 0x38414e407d818a)) (q (w 0x2bc007807c823f 0x1df40098360801f 0x3c057c14900fb 0x49e5ba8080801f) (w 0x4d407680430339 0x11e403341498262 0x22a440785570a9e 0x178c2f282eb05ce))) (q (q (w 0x150414b813f0052 0x1c7c3e387cd0efe 0xed40ce40678ea2 0x11541ee80ed084e) (w 0x10720c1c36508a2 0x67409483b50122 0x104c0c188f700de 0x52405380ab0da2)) (q (w 0x1784124859910ee 0x1e3414b813f0012 0x60a004c03b0be2 0x168443b8149014e) (w 0x10d4345867f0492 0x11ac22c8557085a 0x243af41498a82 0x141428380670292)))) (q (q (q (w 0xec03f84a309fe 0x17ac1594009801e 0x155c3458ca10df6 0x128c27f89230a0e) (w 0x1c4437b803b00fe 0x26007800915fe 0x153c238846f0b51 0xb9c454880f0aae)) (q (w 0xa42f185e505d6 0x141c2e88781027e 0x1f4c25184ff0a82 0x1fc3e087d90e42) (w 0x2600780090076 0xec00482a91091 0xa625180e28013 0x63a004c00f0012))) (q (q (w 0x1bc0934067820a 0x2fc42d782d5085a 0x2946478681136e 0x1504235857b052e) (w 0x243be8bf304a2 0xd840048037001e 0x66408f88490012 0x26004801d0012)) (q (w 0xec071801300fd 0x59c1f187b2806f 0x2d6c3ec88f7169a 0x1bc03a82d50426) (w 0xec0048113013e 0x3c3e084a3025e 0x2400784a3006e 0x4e009877c801f))))))) (q (q (q (q (q (q (w 0x26004800f00f9 0x114400084ef0a7d 0x22a405a826506da 0x58c2f588770d1a) (w 0xf8c31a862b0c5a 0x4ec08e800c8003 0x49404880891082 0x3602781e10252)) (q (w 0x3e00484a300a2 0x3c0a18225129d 0x24251804f001a 0xa45b78aac801b) (w 0x25a007c4a30076 0x3c00e803d00be 0x362006c009001a 0x2bc006400f832a))) (q (q (w 0x128c01b8012803b 0x3640ce83608027 0xa9a009c05f0026 0x740098be500d2) (w 0x1bea004c00d0012 0x15c40a7400d91a6 0x4e195835d0336 0x1b743c0862b0dad)) (q (w 0x148c39985990f1a 0x744e887f6803b 0x1354021809b076a 0x23a4371401d9416) (w 0x2e5a014c78d0f02 0xde0148a21052e 0xa4c2d081590ce5 0x14605b886b0a46)))) (q (q (q (w 0x1a1a03acb970609 0x1424119855d03e2 0x1d414980310302 0x14402380450ad2) (w 0x1fd43f88bc50d5e 0x1f8c39387d70f16 0x10d44de4031806e 0x1bec650870f0e22)) (q (w 0x6440d580310e0a 0x47c0e581f7003a 0x7fc0c7810504b6 0xb5404a803b094a) (w 0x1d4c23e873e803b 0x1d743af86d9114a 0x240d78c208063 0x41400e8030808b))) (q (q (w 0xec25281ff031e 0x7612482d5012a 0xec2528013008a 0x6ac48040458012) (w 0x11e01d83331516 0x54414b88eb0ff9 0x14605b88f70052 0x1bbc1f180f10fb9)) (q (w 0x240419280510f96 0xc400e87f7035a 0x7fc0c7810511ee 0x11c12482d5012a) (w 0x204022803b094a 0xcdc13c401d8012 0x63c011801c808b 0x129404a800903fe))))) (q (q (q (q (w 0x64401b401d8076 0xc425282af1462 0x63c01682d511b6 0x25401d84a503fe) (w 0x2448483ed0492 0x28da01bc03b003a 0x28c45148407014a 0xb403ac1f711ee)) (q (w 0x7fc0c78081006e 0x2401d84a5003a 0x162451b401d812a 0x178c4548853100e) (w 0x28c451484071442 0x7fc011818e805b 0x7404a8009094a 0x7fc033401d8076))) (q (q (w 0x254252801d108a 0x1fda00ec0090076 0x924011c0290e66 0x10ac422837d0062) (w 0x69c14381e10996 0x24404482d5031e 0x4a4092818b0086 0x2411b814b033a)) (q (w 0x1440184037803a 0x11cc34040518492 0x1c0c38889230da6 0x20a033c6fb1942) (w 0x8c018407d803a 0x117c058824908ca 0x2440c780430026 0x62c072807f05aa)))) (q (q (q (w 0x129411b801f00ee 0x1444cf80748027 0x26c04480b100ce 0x39416a8091031e) (w 0x4c11b80770316 0x8e14b886a8027 0x1d4c5f6846b0001 0x638a8249114a)) (q (w 0x74004801300f9 0x14640664013806e 0x211442480eb00e2 0xdc0098143018a) (w 0x766498a208027 0xcda01bc03f0025 0x167413988c7119a 0x1c64e480b70b36))) (q (q (w 0x1d7c3a880010e91 0x92447b80710eb6 0x400687f68003 0x11c124806f11ee) (w 0x129400980ed0012 0x422000c0370076 0x101c0fb87e905da 0xec009802d00de)) (q (w 0x2112000c001006e 0x4c000800d80de 0x27ac14b89bc8003 0x28c42038a3710a6) (w 0x23c215402d9452 0xc040044047810e 0x146028806680e3 0x1bc091806785aa)))))) (q (q (q (q (q (w 0x4c03f803f00e2 0x38403140718002 0x11c4c18c3b034a 0x14404d404781c6) (w 0x1bc091815b05aa 0x40388037008e 0x23dc46640518026 0xb540614045808a)) (q (w 0x8ac02280d30c4a 0x1bc023824900a2 0x4c038803701da 0x19c06940478002) (w 0xc04037807f007e 0x600980090002 0x401b806f00e9 0x4c0068013008e))) (q (q (w 0x5d448980f88003 0x12944d884cf031e 0x40d0803b012a 0x40c610400d8012) (w 0x6940ae827d0486 0x2400081a1001a 0x78c0dc80de8003 0x1a4000400d80be)) (q (w 0xde02c810a8027 0xb54123801d0051 0x34c09481a701aa 0x9f40d281910492) (w 0x7601e80dd012a 0xb40b480730dd9 0x150423f8b790172 0x7c5148a37100e)))) (q (q (q (w 0x26c0068249003a 0x37404a827d0b1a 0x19d4203401d807a 0x37c04480b10252) (w 0x740a1813b0172 0x2540098037001a 0x401e800901ba 0x44c02f8326801b)) (q (w 0x37404a801303d6 0x340d08001007a 0x10d405d40018012 0x26124878b0e92) (w 0x36125828f04ed 0x1f1a009c34b0231 0x12844af863b0ec6 0x1a34496853b07ba))) (q (q (w 0x239c18885e104ea 0x13940cb820d0612 0x150428f872315f2 0xfb44af401d852e) (w 0x153c0098550803f 0xa5c2f0866f1442 0x159c17586808027 0x3dc3e9866308d6)) (q (w 0x1f1c0998135001a 0x740118249003e 0x221c2cc829715f2 0x1f6c3f785410026) (w 0x36000851f0e46 0x7e200fc09d004d 0x2011c3bf07aa 0x85a013c8150a3e))))) (q (q (q (q (w 0xc242f085bb003a 0x7c124401d852e 0x1ab43658247014e 0x223c426827b16d6) (w 0x1c2c02182150092 0x1784443800115f2 0x23200fc2970612 0x5fc059802b028e)) (q (w 0x3409a8311003a 0x17844da8599003e 0x128c000830915f2 0xa5c385872309ca) (w 0x763f787870fda 0x74117820f0019 0x1fb43c3870b0002 0x443080010a3e))) (q (q (w 0x2052006c00116b2 0x9c006401d8a3e 0x11ac04c8bec801b 0x1664315859b1152) (w 0x4c0d88308803f 0x150414b80278a9e 0x166440785e10fda 0x1f6c39181330b3a)) (q (w 0x3407687870fde 0x1e4400380328053 0x1f1c03786eb06f2 0x12435683d51602) (w 0x139412d80290086 0x1e1c3f787db0e46 0x3b400085210f52 0x15040094029801a)))) (q (q (q (w 0x4cc2cc87ed0027 0x1e1c3f787db0e46 0x1f4a015c1a901da 0x21dc3e383651342) (w 0xf540098b010772 0x10c02486ad0fda 0xa45b481a90056 0x1f6c3f787870f52)) (q (w 0x1484251816b0e46 0x147c00680ed0002 0x218400082f30002 0x360008b590002) (w 0x83c13d888d1399 0x2014c937042a 0x8bc009402b91c6 0x1e9409a8a130b32))) (q (q (w 0x178401340138e36 0x9e2ce8599101e 0x187c23087e90145 0x1ebc03c831906ea) (w 0xf7431f8308805b 0x10b4173842514c2 0x1e8c235898b0d02 0x1e843b1863b0942)) (q (w 0x139425a8001005a 0x28643d7871b0f4a 0x1ce409980ed0f5a 0x2ac05986c1004e) (w 0x28643d68013014e 0x1e9438d87af174a 0x12d4000802b0a42 0x4e0008039001a)))))))) (q (q (q (q (q (q (q (w 0x18ec21284a1116d 0x15443c880a7085a 0x221c346880f04f6 0x2f7418485e10bca) (w 0x1c6c27284b50ef6 0x2e62013c0570f5a 0x2492015c77b17ba 0xce3ab843b0536)) (q (w 0x83c013802b0491 0x3402b8a19042a 0x401c80010026 0x125a009c00116e6) (w 0x10bc4b4845102c2 0xa407e402788d6 0x4c000831d0053 0xa015c043001a))) (q (q (w 0x1f343ec87f5052a 0x1ca43f383810f1a 0x27643674003885a 0x18640558c990d8e) (w 0x2f4420980fd126e 0xccc195842d0006 0x3400980010fca 0x6341d787f48007)) (q (w 0x1ba40e140378f1a 0x14ac0438a4102e2 0x2c0436483d5079a 0xee1bb8a0100aa) (w 0x6a005c00b0db9 0x2f141768433085e 0x256439387e300f6 0x2c30c82970ba2)))) (q (q (q (w 0xddc5008055006e 0x18ac2ce80b70002 0x2e12485230b32 0x9c3c085d10c31) (w 0xcdc1f18c6f0682 0x166431588c7006e 0x9cc2cd866506f6 0x924291859d016e)) (q (w 0xe7c00080030016 0xe006801309ca 0x4c00685c30055 0xec014400b8086) (w 0x10c009800d0002 0x1f641b787f48037 0x3d43c540278f1a 0xa638c877f0f02))) (q (q (w 0xae3e0836f0f95 0xeec1b283250e59 0x10c0b180230772 0xa5c5cc40238092) (w 0xac1f180231102 0x2dc1cf80270052 0x2c12480b70036 0x40018215041e)) (q (w 0x1532001c01309ca 0x24a430c400b836a 0x2e6a00dc51b0f12 0x83c47987891252) (w 0x2dc00d851b042a 0x425281d90492 0xe00680130006 0x13c42d186491405))))) (q (q (q (q (w 0x153413082f1036a 0x203c39f89b70aae 0x18b4317847d1152 0x15421a802f0da6) (w 0x1c0438289230e1e 0x12d41bb87e51402 0x1c4438386f30026 0x6e2728003001a)) (q (w 0x248c3878ca1136d 0xcac3828c75085a 0x6c0018013001a 0x1c1407a870e8047) (w 0x1c443798013073e 0x1c0c011870109ca 0xc03080030036 0x28b400040038002))) (q (q (w 0x2c15240138006 0xbc4177880f191e 0x2b4317847d05da 0x1b401786d90062) (w 0x1d7451f88a500aa 0x1d5438a83771402 0x87419582490ebe 0x3d43ae400b8ea6)) (q (w 0x1c543a9800b0ea2 0xcac124839f0ebe 0x4c4f984e5043a 0x400680030dee) (w 0x2e03781168007 0x3cc0cf8035031d 0x36142828b0106 0x91c49683dd0a19)))) (q (q (q (w 0x14840004013801a 0xa24265816a8037 0x10b414684290202 0x151c173860f0d02) (w 0x110421e805c8047 0x203c17f85510142 0x166c2ce81451152 0x9c1078134804f)) (q (w 0x2eea015c22d045e 0x203c0098551018e 0xc242f085e50d1a 0x442017c7ad0ef6) (w 0x1eb44ad802f051a 0xb5408b402f8f5e 0x10d443283070063 0x1eb43bd802f0f3e))) (q (q (w 0x1e840188872806f 0x139401580ed006e 0x1dec3d6895b0f5e 0x425a87a50e36) (w 0x1e8401f80368063 0xac0188131003e 0x1c6c3d284b50002 0x1ebc3d6895b0ef6)) (q (w 0x7e00184e50036 0x1eb42a8802d1775 0x24340868bc68057 0xac14682ff0202) (w 0x4c346866f0cfe 0x1a843d787ad12b6 0x4e3bd80010462 0x4344b38bc70e7d)))))) (q (q (q (q (q (w 0x7240b78b57006a 0x1dec05684350d82 0x1b02015c0a70f5e 0x2a4080818f055a) (w 0x29840fb8763021a 0x32a43d0802301e2 0x92400680130042 0x1c6c3d280ed0056)) (q (w 0x1a8405387af0f5a 0x4e3bd80010462 0x9c009820f0265 0x12d4000822d045e) (w 0x256c3bd871b0f4a 0x4e27287af0f5a 0xba010c28d0181 0x2c408b4023807e))) (q (q (w 0x7dc14680410202 0x1e7c21a89e91052 0x1eb44ad877b0046 0xb5400540238f5e) (w 0x1e844f6887303ee 0x7c05380130046 0x1ebc3d6895b0ef6 0x45b980030036)) (q (w 0x457c801b0f46 0x2c01c80008017 0x404f81208017 0x6e08780008027) (w 0x44418080f30569 0x2f44209809f108e 0x2c00183330656 0x23ca00dc0030036)))) (q (q (q (w 0x153433b863117da 0x15043e484d7085a 0x1fcc2428a510656 0x6c2528b590fe2) (w 0x428d800b0006 0x35c0af82848037 0x62401a803f117e 0x1c32c401f813e)) (q (w 0xb5407681f7060a 0xd406980830256 0x261414682ad031e 0x1e2c393809f0182) (w 0x1f2c18983e3020e 0x1c9c3fa87d71102 0x428d851f073e 0x2c00d801f0492))) (q (q (w 0xa43c640078006 0x6fc24d82548047 0xa0c27b8325014e 0x13844d8884701ae) (w 0x20c058818f033e 0x23dc0378117020a 0x6343ec83e30626 0x27c12487290f9a)) (q (w 0x1bd401083a8804f 0x7da010c5410922 0xb54176811700de 0x1b1a010c4350042) (w 0x29c05f828d1132 0x63c0cf80d70506 0x1bc08281170162 0x1f041f185150dce))))) (q (q (q (q (w 0x27c01385410042 0x7c00382490046 0x428d851f073e 0x9400580030036) (w 0x1e00180010a3e 0x23ca010c03f0025 0x1fcc01087c901ea 0x1c3f887250f76)) (q (w 0xe7c000851b0036 0x26da003c0030016 0x10b463a84130d6a 0xccc19587e517a2) (w 0x1c0a00dc7050e1e 0x6c38080f5003e 0x1c3c38889230e0a 0x1c37d86f3073e))) (q (q (w 0xbcc00584e50006 0x1c03080070002 0x148406640038002 0x2112003c0030002) (w 0x39c001400b81f6 0x137c19784cc8037 0x6c1b884a50016 0x2114003884902fa)) (q (w 0xd2453a400b8006 0x6cc2e88015086a 0x15a40cb801116d6 0x14e4250863b0afa) (w 0x1734332862b02f2 0x106430d86150c26 0x150428d80b707c6 0x5612285308023)))) (q (q (q (w 0x68c5b384f509c2 0xf541db810d020a 0x243108450803f 0xd9400f815508d6) (w 0xf8c1ea8017076e 0x42004c04d0846 0x18ec3c8813701ee 0x19940bc85390942)) (q (w 0x106430d86150b42 0x20bc2a08009064a 0x98c05b851b01d2 0x12d40a6806b0002) (w 0x1c42488450c9e 0x134005842307c6 0x26140c740078006 0x3a45db8845021a))) (q (q (w 0x400380098392 0x740018bb71092 0x12a003c0030002 0x400380390036) (w 0x62005c003108a 0x2c381892318ea 0x1c3c21a83d51942 0x13442480010072)) (q (w 0x2400387050006 0xc5db88490002 0xe003800105e6 0x36a003c0650279) (w 0xd4a004c11500ca 0x46a005c249161a 0x45c064829f163e 0x460018001013e))))))) (q (q (q (q (q (w 0x25b40c280f31409 0x5cc24582fd0632 0x21409d88f9023a 0x3fc02d83ed07d6) (w 0x257c45f83771276 0x32400140198d92 0x2404980048037 0x27c00640058e9a)) (q (w 0xc0008005019e 0xca002c00300d2 0x28643608829041a 0x10d43a68ba50012) (w 0xc3d680050f3e 0x42908af916e6 0x148447187a30022 0x11b4189400d8002))) (q (q (w 0x13c02987a10dc2 0x143cf8435001a 0x2dcc38d87a30f5a 0x146c28f800315f2) (w 0x20a002c0010a42 0xfa4048818709f6 0x40ec8333133e 0x1bac0b48106801b)) (q (w 0x11ac11889ef136e 0x1fbc35682970a82 0x1d643c387d30fda 0x50402d800d0f8e) (w 0xc00c80cb01de 0x3600280010a3e 0x3425281d916b1 0x125a006c0050002)))) (q (q (q (w 0x18c4022845112ee 0x2e2c2f085e910ee 0x1abc1f182ed0462 0x2e40b687e30dde) (w 0x10d42178337031a 0x9240118433020e 0xea43e6401195ba 0x4540b2863705aa)) (q (w 0x1254315805b07aa 0x1ca418987cc803b 0x17ac00e8b8b05da 0x4424a812d0c6a) (w 0x46124802315ba 0x150430981770ebd 0x8c447f88290bc2 0x1a3a00ec881171a))) (q (q (w 0x83434c86af0eae 0x17ac2e689cd11fe 0x1a0c00e84950c6a 0x445278597161a) (w 0x146c29080230a3e 0x29437340118492 0x196c363859711ee 0x1f043eb87d907c6)) (q (w 0xc01180110ea6 0x1400085210a36 0x1400180190492 0x8e46474011801a) (w 0x24a43f8843504d6 0x92400888f30eb6 0x36000851b001a 0x5ec4d882a70fa5))))) (q (q (q (w 0x20c58f8035031e 0x6c04f81170032 0x14000851f0006 0x160068013001a) (w 0x1600280690005 0xf6426f8015031d 0xd427c83db020a 0x22c0c9815702a6)) (q (w 0x400380890012 0xc00281430276 0x4004800a800f 0x1c0018005002e) (w 0xc00281430e26 0x2a003c00115f2 0x1c09c813b017a 0xc00280170286))) (q (w 0x140a187130002 0x14c41d40078006 0x140018001000e 0x4f402d80d08003) (w 0x14000800f0286 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h73 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1120 82),(R u98 Z2145 98),Z3670⟩,⟨(R u73 (R u65 Z437 65) 73),(R Z1388 u95 95),Z2362,Z3874⟩,⟨Z647,Z1618,(R Z2749 u119 119),Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3395,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3737⟩,⟨Z497,Z1412,Z2511,Z3906⟩,⟨Z718,(R u98 Z1740 98),(R u63 (R u55 Z2826 55) 63),(R Z3999 u112 112)⟩,⟨Z961,(R u55 Z1961 55),Z3467,Z4104⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u120 Z1218 120),Z2240,Z3793⟩,⟨(R u73 Z542 73),(R (R Z1471 u31 31) u61 61),(R u55 Z2607 55),Z3928⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),(R u57 Z2966 57),Z4029⟩,⟨(R u82 Z1009 82),Z2013,Z3555,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z611,Z1508,(R u120 Z2680 120),Z3949⟩,⟨Z794,(R u98 Z1841 98),Z3318,(R Z4050 u96 96)⟩,⟨Z1076,(R u57 Z2070 57),Z3614,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1133 55),(R u98 Z2158 98),Z3691⟩,⟨(R u73 (R u65 Z446 65) 73),(R (R Z1392 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3878⟩,⟨Z654,(R (R Z1631 u31 31) u64 64),Z2762,Z3974⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3432,(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨Z517,Z1420,(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨Z722,Z1753,(R u128 (R u120 Z2900 120) 128),(R Z4015 u126 126)⟩,⟨Z970,(R u55 Z1974 55),Z3493,Z4108⟩⟩,⟨⟨Z308,Z1236,Z2258,Z3800⟩,⟨(R u73 Z550 73),Z1490,Z2630,Z3933⟩,⟨Z781,(R u34 Z1812 34),Z2977,(R Z4035 u96 96)⟩,⟨Z1021,Z2029,Z3575,Z4128⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u82 Z1319 82),Z2331,Z3840⟩,⟨Z615,Z1514,(R u55 Z2703 55),Z3954⟩,⟨Z804,Z1866,Z3325,Z4055⟩,⟨(R u18 Z1088 18),(R u73 Z2094 73),Z3618,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨Z113,(R u55 Z1142 55),(R (R Z2191 u47 47) u59 59),Z3706⟩,⟨(R u73 (R u65 Z452 65) 73),Z1398,Z2453,Z3896⟩,⟨(R u73 Z663 73),(R u34 (R u1 Z1669 1) 34),(R u120 Z2783 120),(R Z3980 u126 126)⟩,⟨Z917,(R u34 Z1924 34),Z3451,Z4081⟩⟩,⟨⟨Z249,Z1190,Z2226,Z3762⟩,⟨Z522,(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),(R Z3917 u126 126)⟩,⟨(R (R Z747 u31 31) u47 47),Z1780,(R u120 (R Z2908 u119 119) 120),Z4020⟩,⟨(R u18 Z983 18),Z1988,Z3505,Z4114⟩⟩,⟨⟨Z315,(R Z1256 u9 9),(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R Z2643 u119 119),(R Z3939 u126 126)⟩,⟨Z785,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4040⟩,⟨Z1048,(R u120 Z2043 120),Z3589,(R Z4134 u112 112)⟩⟩,⟨⟨Z380,Z1341,Z2337,Z3859⟩,⟨Z622,Z1520,(R u55 Z2713 55),(R Z3960 u126 126)⟩,⟨(R (R Z827 u96 96) u112 112),Z1880,Z3333,Z4059⟩,⟨Z1100,Z2117,Z3633,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨Z185,Z1156,(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨(R u73 Z486 73),Z1403,(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z695,(R u98 Z1735 98),(R u63 (R u55 Z2820 55) 63),(R Z3987 u96 96)⟩,⟨Z940,(R u98 Z1942 98),Z3460,Z4093⟩⟩,⟨⟨Z287,Z1211,Z2231,Z3769⟩,⟨Z532,Z1455,Z2598,Z3923⟩,⟨Z751,(R (R Z1796 u67 67) u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4025 u112 112)⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),Z3531,Z4118⟩⟩,⟨⟨Z334,(R u73 Z1273 73),Z2307,Z3821⟩,⟨Z590,Z1502,Z2655,Z3944⟩,⟨Z790,(R u98 Z1837 98),(R (R Z3199 u61 61) u64 64),Z4044⟩,⟨Z1064,(R u120 Z2056 120),Z3595,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z403,(R (R Z1364 u31 31) u59 59),Z2343,Z3864⟩,⟨Z634,(R (R Z1548 u96 96) u126 126),Z2736,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u69 69) u97 97),Z3349,(R Z4065 u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3641,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1126,(R u98 Z2148 98),Z3680⟩,⟨(R u73 (R u65 Z440 65) 73),(R (R Z1389 u95 95) u123 123),Z2364,Z3875⟩,⟨Z648,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3971⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z3412,(R Z4071 u96 96)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1178 u119 119),(R Z2218 u111 111),Z3739⟩,⟨Z498,Z1413,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3907⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u55 Z2829 55) u56 56),Z4005⟩,⟨(R (R Z964 u67 67) u81 81),(R u55 Z1964 55),Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨Z300,(R u120 Z1224 120),Z2242,Z3794⟩,⟨Z544,(R (R Z1473 u31 31) u61 61),(R Z2618 u59 59),Z3929⟩,⟨Z777,(R u34 Z1802 34),(R u57 Z2968 57),(R Z4032 u124 124)⟩,⟨(R u82 Z1010 82),Z2016,Z3559,Z4125⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨Z612,Z1509,(R Z2697 u124 124),Z3950⟩,⟨Z795,Z1850,Z3319,Z4051⟩,⟨(R u18 Z1077 18),(R u57 Z2076 57),Z3615,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R u98 Z2161 98),Z3697⟩,⟨(R u73 (R u65 Z447 65) 73),(R (R Z1393 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3879⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1663 1) 34),Z2773,Z3975⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),Z3437,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z1182,(R (R Z2222 u111 111) u123 123),Z3758⟩,⟨Z518,Z1423,(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z723,Z1769,(R u128 (R u120 Z2902 120) 128),Z4017⟩,⟨(R u18 Z971 18),(R u55 Z1977 55),Z3495,Z4109⟩⟩,⟨⟨Z309,(R u57 Z1239 57),(R (R Z2270 u112 112) u124 124),Z3801⟩,⟨(R u73 Z551 73),(R Z1494 u95 95),Z2636,Z3934⟩,⟨Z782,(R u34 Z1813 34),Z3087,Z4036⟩,⟨Z1023,(R Z2034 u56 56),Z3578,(R Z4131 u124 124)⟩⟩,⟨⟨Z353,(R u82 Z1325 82),Z2332,Z3841⟩,⟨Z617,Z1515,(R u55 Z2704 55),Z3955⟩,⟨Z805,Z1867,Z3327,(R Z4056 u112 112)⟩,⟨(R u18 Z1089 18),(R u73 Z2097 73),Z3619,Z4153⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u55 Z1145 55),(R Z2192 u47 47),Z3716⟩,⟨(R u73 Z455 73),Z1399,(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨(R Z668 u69 69),(R u34 Z1719 34),Z2789,Z3981⟩,⟨Z922,(R u98 Z1932 98),Z3452,Z4083⟩⟩,⟨⟨Z261,Z1196,Z2228,Z3763⟩,⟨Z529,(R (R Z1445 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨(R (R Z748 u31 31) u47 47),Z1789,(R u57 Z2921 57),Z4022⟩,⟨(R u18 Z984 18),Z1991,Z3521,(R Z4115 u112 112)⟩⟩,⟨⟨Z317,Z1262,(R (R Z2299 u47 47) u61 61),Z3817⟩,⟨Z574,(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3940⟩,⟨Z786,(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z1051,Z2044,Z3591,(R Z4135 u112 112)⟩⟩,⟨⟨Z386,Z1344,Z2339,Z3860⟩,⟨Z628,Z1526,(R Z2725 u61 61),Z3961⟩,⟨(R (R Z829 u96 96) u112 112),Z1881,Z3337,Z4060⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3635,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨Z187,Z1158,Z2198,Z3724⟩,⟨(R u73 Z488 73),Z1404,(R Z2461 u64 64),Z3902⟩,⟨Z709,(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),Z3993⟩,⟨Z948,(R u98 Z1948 98),Z3462,(R Z4099 u124 124)⟩⟩,⟨⟨Z288,(R u120 Z1212 120),Z2233,Z3773⟩,⟨(R Z536 u9 9),Z1464,(R u55 Z2600 55),Z3924⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1798 u67 67) u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4026⟩,⟨(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),Z3536,Z4119⟩⟩,⟨⟨Z335,Z1288,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z591,Z1503,Z2656,Z3945⟩,⟨Z791,(R u98 Z1838 98),(R (R Z3200 u61 61) u64 64),Z4045⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2059 u112 112),Z3596,Z4141⟩⟩,⟨⟨Z404,(R (R Z1366 u31 31) u59 59),Z2344,Z3866⟩,⟨(R Z639 u9 9),(R (R Z1550 u96 96) u126 126),Z2745,(R Z3966 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u69 69) u97 97),Z3352,(R Z4067 u96 96)⟩,⟨(R u82 Z1113 82),(R u34 Z2132 34),Z3642,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1129,(R u98 Z2154 98),Z3684⟩,⟨(R u73 (R u65 Z441 65) 73),(R (R Z1390 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3876⟩,⟨(R u73 Z650 73),(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3417,(R Z4072 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3741⟩,⟨(R Z511 u66 66),Z1415,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3908⟩,⟨Z720,Z1746,(R u128 (R u120 Z2896 120) 128),Z4007⟩,⟨(R (R Z966 u67 67) u81 81),(R u55 Z1968 55),Z3489,Z4106⟩⟩,⟨⟨Z302,(R u120 Z1227 120),Z2243,Z3795⟩,⟨Z545,Z1478,Z2623,Z3930⟩,⟨Z778,(R u34 Z1810 34),(R u57 Z2969 57),(R Z4033 u126 126)⟩,⟨(R u82 Z1011 82),Z2020,Z3572,Z4126⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u18 Z1303 18),Z2329,Z3835⟩,⟨Z613,Z1510,Z2700,Z3951⟩,⟨Z796,Z1852,Z3321,Z4053⟩,⟨(R u18 Z1082 18),(R Z2086 u9 9),Z3616,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u55 Z1136 55),Z2170,Z3703⟩,⟨(R u73 (R u65 Z449 65) 73),Z1394,Z2446,Z3881⟩,⟨(R u73 Z657 73),(R u34 (R u1 Z1666 1) 34),(R Z2776 u56 56),Z3976⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),Z3439,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1184,Z2223,Z3759⟩,⟨Z519,Z1428,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z724,Z1777,(R u128 (R u120 Z2903 120) 128),Z4018⟩,⟨(R u18 Z972 18),(R Z1980 u47 47),Z3496,(R Z4112 u124 124)⟩⟩,⟨⟨Z310,(R u57 Z1242 57),(R (R Z2275 u112 112) u124 124),Z3810⟩,⟨(R u73 Z554 73),(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨Z783,(R u34 Z1815 34),(R (R Z3092 u59 59) u64 64),Z4038⟩,⟨Z1038,(R u120 Z2040 120),Z3579,(R Z4132 u126 126)⟩⟩,⟨⟨Z377,(R u82 Z1331 82),Z2333,Z3854⟩,⟨Z618,Z1516,Z2706,Z3956⟩,⟨Z808,Z1872,Z3328,Z4057⟩,⟨(R u18 Z1094 18),(R u73 Z2103 73),Z3620,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),(R u55 Z1148 55),(R (R Z2193 u47 47) u59 59),Z3718⟩,⟨(R (R Z483 u2 2) u9 9),Z1400,(R (R Z2458 u47 47) u64 64),Z3898⟩,⟨Z671,(R u34 Z1723 34),(R Z2804 u126 126),Z3983⟩,⟨Z926,(R u98 Z1936 98),Z3456,(R Z4085 u112 112)⟩⟩,⟨⟨Z262,Z1199,Z2229,Z3764⟩,⟨Z530,(R (R Z1446 u96 96) u124 124),Z2594,Z3919⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1794 u67 67) u97 97),(R u57 Z2922 57),Z4023⟩,⟨(R u18 Z985 18),Z1997,Z3524,Z4116⟩⟩,⟨⟨Z318,(R u73 Z1264 73),(R (R Z2300 u47 47) u61 61),Z3818⟩,⟨Z581,Z1500,(R (R Z2646 u119 119) u123 123),Z3941⟩,⟨Z787,(R u98 Z1829 98),Z3196,Z4042⟩,⟨Z1053,(R u120 Z2047 120),Z3593,(R Z4136 u112 112)⟩⟩,⟨⟨Z401,Z1355,Z2341,Z3861⟩,⟨Z632,Z1532,Z2732,Z3963⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z3339,(R Z4063 u124 124)⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3637,(R (R Z4167 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1161,Z2205,Z3733⟩,⟨(R u73 Z489 73),Z1407,Z2488,(R Z3903 u96 96)⟩,⟨Z713,(R u98 Z1737 98),(R u63 (R u55 Z2823 55) 63),Z3995⟩,⟨Z950,Z1955,Z3463,(R Z4101 u126 126)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1214,Z2235,Z3774⟩,⟨(R u73 Z539 73),(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),(R Z3925 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4027⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3543,(R Z4122 u124 124)⟩⟩,⟨⟨Z336,(R u18 Z1293 18),(R Z2324 u111 111),Z3824⟩,⟨Z604,Z1504,(R Z2670 u56 56),(R Z3946 u96 96)⟩,⟨Z792,(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),(R Z4048 u124 124)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,Z3603,Z4142⟩⟩,⟨⟨Z405,(R (R Z1367 u31 31) u59 59),Z2345,Z3868⟩,⟨(R Z643 u9 9),(R (R Z1552 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z3967⟩,⟨(R u18 Z886 18),(R (R Z1903 u69 69) u97 97),Z3357,(R Z4068 u96 96)⟩,⟨(R u82 Z1115 82),(R u34 Z2135 34),Z3651,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1130,(R u98 Z2157 98),Z3688⟩,⟨(R u73 (R u65 Z443 65) 73),(R Z1391 u123 123),(R (R Z2378 u112 112) u126 126),Z3877⟩,⟨(R u73 Z651 73),(R (R Z1630 u31 31) u64 64),Z2753,Z3973⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3424,(R Z4073 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3745⟩,⟨Z512,Z1418,(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨Z721,Z1751,(R u128 (R u120 Z2899 120) 128),(R Z4013 u124 124)⟩,⟨(R (R Z967 u67 67) u81 81),(R u55 Z1970 55),Z3491,Z4107⟩⟩,⟨⟨Z305,Z1235,Z2253,Z3799⟩,⟨Z548,Z1481,Z2624,(R Z3931 u112 112)⟩,⟨Z780,(R u34 Z1811 34),(R u57 Z2972 57),Z4034⟩,⟨(R u82 Z1012 82),Z2026,Z3574,Z4127⟩⟩,⟨⟨(R Z350 u69 69),(R u82 Z1316 82),Z2330,Z3837⟩,⟨Z614,Z1513,(R u55 Z2701 55),(R Z3952 u112 112)⟩,⟨Z797,Z1854,Z3323,Z4054⟩,⟨(R u18 Z1083 18),Z2091,Z3617,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u55 Z1139 55),Z2174,Z3704⟩,⟨(R u73 (R u65 Z450 65) 73),Z1395,Z2450,Z3895⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R u120 Z2782 120),(R Z3979 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1923 34),Z3445,Z4079⟩⟩,⟨⟨(R u1 Z213 1),Z1187,Z2224,Z3760⟩,⟨Z520,(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3916 u124 124)⟩,⟨Z735,Z1778,(R u128 (R u120 Z2905 120) 128),(R Z4019 u96 96)⟩,⟨(R u18 Z981 18),Z1985,Z3498,(R Z4113 u126 126)⟩⟩,⟨⟨Z314,(R u57 Z1248 57),Z2276,Z3813⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨Z784,(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨Z1046,Z2041,Z3582,(R Z4133 u112 112)⟩⟩,⟨⟨Z378,Z1337,Z2335,Z3858⟩,⟨Z621,Z1519,(R u55 Z2712 55),(R Z3959 u124 124)⟩,⟨Z814,Z1875,Z3331,Z4058⟩,⟨(R u18 Z1095 18),(R (R Z2111 u97 97) u121 121),Z3632,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨Z184,(R Z1150 u31 31),(R (R Z2195 u47 47) u59 59),Z3719⟩,⟨(R (R Z484 u2 2) u9 9),Z1401,(R (R Z2459 u47 47) u64 64),Z3900⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2817 55) 63),Z3985⟩,⟨Z934,(R u98 Z1937 98),Z3458,Z4091⟩⟩,⟨⟨(R Z272 u2 2),(R Z1205 u56 56),Z2230,Z3765⟩,⟨Z531,Z1447,(R u55 Z2595 55),Z3922⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1795 u67 67) u97 97),(R u57 Z2932 57),Z4024⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3525,Z4117⟩⟩,⟨⟨Z320,(R u73 Z1267 73),(R (R Z2302 u47 47) u61 61),Z3820⟩,⟨Z588,Z1501,Z2647,Z3943⟩,⟨Z789,(R u98 Z1836 98),(R (R Z3198 u61 61) u64 64),Z4043⟩,⟨Z1058,(R u120 Z2053 120),Z3594,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z402,(R (R Z1363 u31 31) u59 59),Z2342,Z3863⟩,⟨Z633,Z1534,Z2733,Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,Z3341,(R Z4064 u126 126)⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),Z3639,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1167,Z2211,Z3735⟩,⟨(R u73 Z491 73),Z1411,(R u57 Z2499 57),Z3904⟩,⟨Z717,(R u98 Z1739 98),(R u63 (R u55 Z2824 55) 63),Z3997⟩,⟨Z952,Z1958,Z3465,Z4103⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u120 Z1215 120),Z2239,Z3784⟩,⟨(R u73 Z541 73),(R (R Z1470 u31 31) u61 61),(R u55 Z2606 55),Z3926⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1800 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4028⟩,⟨(R u82 Z1007 82),Z2011,Z3546,(R Z4123 u126 126)⟩⟩,⟨⟨Z346,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3825⟩,⟨Z610,Z1507,(R u120 Z2679 120),Z3947⟩,⟨Z793,(R u98 Z1840 98),Z3317,(R Z4049 u126 126)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u57 Z2067 57),Z3613,Z4143⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1369,Z2351,Z3873⟩,⟨(R u73 Z645 73),Z1617,(R (R Z2748 u119 119) u125 125),Z3969⟩,⟨(R u18 Z890 18),(R (R Z1904 u69 69) u97 97),Z3372,(R Z4069 u96 96)⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3661,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
