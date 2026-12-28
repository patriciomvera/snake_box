import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2569983 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 8191345281055680184474) (lf 3375473)) (node (lf 25840603750407) (lf 103366643826858) (lf 1639371844329701452) (lf 10469621788)) (node (lf 963853893275631750) (lf 12175256454401242972170) (lf 8121032793) (lf 12482887738)) (node (lf 18144022470673) (lf 7852433429) (lf 3244331) (lf 16107044966))) (node (node (lf 13355835527) (lf 62126769446953) (lf 105181121517887267174711324) (lf 3391869)) (node (lf 82209907429036952849072136) (lf 12685107357) (lf 1657386792527921200) (lf 639006)) (node (lf 1269787) (lf 13758980237) (lf 139104060407996) (lf 12885737536)) (node (lf 88521223381137) (lf 5839052823) (lf 3375425) (lf 88521223381137))) (node (node (lf 1812062219) (lf 133603213631667) (lf 1585320401323098192) (lf 117657408552976)) (node (lf 10403094675) (lf 680003) (lf 134706483716275) (lf 16107044899)) (node (lf 120407060603019) (lf 62127843434513) (lf 3178761) (lf 786510)) (node (lf 88859811120682653817520134) (lf 66526963769431) (lf 3342667) (lf 88859811120682653817520134))) (node (node (lf 1207006482650996746) (lf 100617260679318) (lf 66528037642281) (lf 10201186328)) (node (lf 17044108140563) (lf 5973352521) (lf 136355885498580) (lf 138550143057966)) (node (lf 121506840682651) (lf 133605361361107) (lf 3490077) (lf 14630559834)) (node (lf 1400971) (lf 1117012018828214424) (lf 3490139) (lf 1400971)))) (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 999919527894007962) (lf 3539313)) (node (lf 81605370723237347941498886) (lf 1548349) (lf 1974509) (lf 10469810204)) (node (lf 10330573015638421454868) (lf 119860459298954) (lf 16712016089) (lf 12483076154)) (node (lf 35736342749209) (lf 14295916693) (lf 3457327) (lf 133057014022256))) (node (node (lf 7305658333200028598407) (lf 16174686383) (lf 121510733389981) (lf 3539325)) (node (lf 7674566190327676371080) (lf 16980123837) (lf 132507057856721) (lf 835614)) (node (lf 50029859676187) (lf 15906611405) (lf 3162371) (lf 138551351017536)) (node (lf 105563922071704) (lf 122610110881943) (lf 3522881) (lf 105563922071704))) (node (node (lf 5033385995) (lf 133053122240658) (lf 1982691) (lf 9664512016)) (node (lf 14161207443) (lf 1679561) (lf 134156727894194) (lf 100067235512366)) (node (lf 837755303000948874) (lf 101553901283135817486237712) (lf 3162383) (lf 16241279054)) (node (lf 12215181446) (lf 53332287332377) (lf 3490127) (lf 12215181446))) (node (node (lf 10537246859) (lf 16711688345) (lf 16108036296) (lf 10201382936)) (node (lf 30238650327059) (lf 15638012103) (lf 991335) (lf 12214452278)) (node (lf 8117288054694580748428) (lf 133605361344659) (lf 3440927) (lf 136354072559706)) (node (lf 12550758539) (lf 1558296054712647706) (lf 3375457) (lf 12550758539)))) (node (node (node (lf 1543626759) (lf 1071953480082866318) (lf 68725987057755) (lf 3252619)) (node (lf 95667176464522) (lf 68723570860061) (lf 16980517101) (lf 136349911810076)) (node (lf 10805780631) (lf 7315529805) (lf 1711436585663037500) (lf 136351925076026)) (node (lf 53330676293663) (lf 14832803989) (lf 3326259) (lf 138554706460786))) (node (node (lf 9740205152083120300038) (lf 12953460881) (lf 1135028616763703500) (lf 9663922192)) (node (lf 7674638256168252833928) (lf 175926223011888) (lf 1085498367650955440) (lf 16912449566)) (node (lf 50029859659795) (lf 1504246261309063182) (lf 3260675) (lf 786499)) (node (lf 352291) (lf 999917878962176198) (lf 3227973) (lf 352291))) (node (node (lf 13624254603) (lf 7852236853) (lf 7047274567) (lf 138548129792016)) (node (lf 7748434236364146507923) (lf 1630279) (lf 68727597867061) (lf 11677581358)) (node (lf 981886983751221386) (lf 114912656949392) (lf 3424531) (lf 14362083414)) (node (lf 1400875) (lf 103972048106303450790821912) (lf 3277139) (lf 1400875))) (node (node (lf 1171471) (lf 1531963) (lf 16040878283) (lf 138548666662936)) (node (lf 47832447049751) (lf 14027399305) (lf 942167) (lf 12214640694)) (node (lf 8117414157133615890572) (lf 1744981) (lf 3178789) (lf 16241279072)) (node (lf 1941675) (lf 122610379350219) (lf 3490145) (lf 1941675)))) (node (node (node (lf 11208302727) (lf 35737416622121) (lf 53332555767837) (lf 3449251)) (node (lf 44531361898509) (lf 11658900734477227950108) (lf 16175194287) (lf 12214255646)) (node (lf 10805780617) (lf 7315496973) (lf 139104127525053) (lf 117660629778496)) (node (lf 53330676293661) (lf 5973401671) (lf 3522875) (lf 53330676293661))) (node (node (lf 109961364504713) (lf 1466419) (lf 1135028616360984732) (lf 102264245534736)) (node (lf 1812127763) (lf 12953460897) (lf 7852679219) (lf 639011)) (node (lf 85232590957988797898440714) (lf 53331750412365) (lf 3482023) (lf 16643981379)) (node (lf 1368103) (lf 999917328870719638) (lf 3162439) (lf 1368103))) (node (node (lf 11476885643) (lf 3691307031) (lf 66528037642343) (lf 100065759117336)) (node (lf 86321931657363) (lf 13423403142) (lf 136905641320661) (lf 11677777966)) (node (lf 85837127537679366701088780) (lf 102158438002440724053245970) (lf 3424537) (lf 133055269191766)) (node (lf 11745452171) (lf 119311441666201) (lf 3277145) (lf 11745452171))) (node (node (lf 43433863553039) (lf 1414163272302936090) (lf 130857723052202) (lf 100066027552796)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 712759) (lf 136351656640566)) (node (lf 1288047087694594062) (lf 6241853525) (lf 3326245) (lf 16107044965)) (node (lf 1548429) (lf 122610245066907) (lf 3211625) (lf 1548429))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189349391) (lf 999920078253867162) (lf 3457393)) (node (lf 43432789794823) (lf 103366643826842) (lf 1639378441399468108) (lf 117658213859356)) (node (lf 1253401) (lf 14698520779) (lf 1693419988130267224) (lf 117660227125306)) (node (lf 35736342749213) (lf 14564368595) (lf 3309867) (lf 16241279078))) (node (node (lf 11208417415) (lf 62126769446929) (lf 139103053766869) (lf 3416479)) (node (lf 114909770817679) (lf 16980091067) (lf 1657386792527724592) (lf 14362001438)) (node (lf 17044376608787) (lf 14832771277) (lf 1139544861982818492) (lf 131954281152576)) (node (lf 106113677893785) (lf 122610110882003) (lf 3408193) (lf 106113677893785))) (node (node (lf 2885804043) (lf 133602945163411) (lf 1585320401323098144) (lf 119856431841296)) (node (lf 12013707411) (lf 630857) (lf 134706483585203) (lf 16241279011)) (node (lf 120409073885339) (lf 62128917192781) (lf 3178765) (lf 827470)) (node (lf 100617059360903) (lf 53332287348761) (lf 3359055) (lf 100617059360903))) (node (node (lf 1207006483456303114) (lf 12953510041) (lf 108807751456828358694338600) (lf 117657945423896)) (node (lf 17044108140551) (lf 7047159881) (lf 138554908754132) (lf 102266795671606)) (node (lf 121508719730843) (lf 133605361377491) (lf 3522845) (lf 14630568026)) (node (lf 102816082649227) (lf 1794139) (lf 3539291) (lf 102816082649227)))) (node (node (node (lf 9799024774) (lf 1360112928808026126) (lf 1810525) (lf 3178869)) (node (lf 96216999387275) (lf 35738222026805) (lf 16980484301) (lf 10469818396)) (node (lf 10330573015638421454856) (lf 5436448843) (lf 136905574121688) (lf 12483084346)) (node (lf 53328528793625) (lf 14832836821) (lf 3506479) (lf 136355548954736))) (node (node (lf 1122313) (lf 106114751783057) (lf 139103053766813) (lf 3383707)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 1085498367919587536) (lf 16107044894)) (node (lf 50029725442067) (lf 14832738445) (lf 3187075) (lf 639043)) (node (lf 105563922071696) (lf 122609976631447) (lf 3547567) (lf 105563922071696))) (node (node (lf 5033517067) (lf 133053390676114) (lf 860261) (lf 131951059927056)) (node (lf 12013756563) (lf 1745097) (lf 134156727763122) (lf 102266258800686)) (node (lf 981870491076804746) (lf 132505178579089) (lf 3457297) (lf 16643981390)) (node (lf 3288670247) (lf 66526963769417) (lf 3539279) (lf 3288670247))) (node (node (lf 10537279629) (lf 12886392984) (lf 16644907208) (lf 131951596797976)) (node (lf 47830836371475) (lf 13490512009) (lf 991319) (lf 117659958689846)) (node (lf 8117414157133615939732) (lf 1089990970954121427) (lf 3473695) (lf 138553095848026)) (node (lf 1450155) (lf 1558296054712582170) (lf 3408225) (lf 1450155)))) (node (node (node (lf 2617434119) (lf 1071953480082833550) (lf 53332555816989) (lf 3277175)) (node (lf 95667176464518) (lf 35738221977629) (lf 16175177933) (lf 138548935098396)) (node (lf 10805780629) (lf 5436448781) (lf 1711436585662906428) (lf 138550948364346)) (node (lf 35736342732825) (lf 16443416725) (lf 3359035) (lf 138555109113976))) (node (node (lf 84122371432583) (lf 16174817457) (lf 995415378645057692) (lf 9663963152)) (node (lf 1204243) (lf 175926223011872) (lf 1085497268139327664) (lf 12214255651)) (node (lf 32437673615371) (lf 1504246261309030414) (lf 3293443) (lf 835651)) (node (lf 417827) (lf 999917878962176150) (lf 3260741) (lf 417827))) (node (node (lf 10403045515) (lf 7852171285) (lf 7047274535) (lf 85772107743256)) (node (lf 1220629) (lf 56630687948871) (lf 112434528969722038816768052) (lf 117659421818926)) (node (lf 1286173) (lf 1728595) (lf 3162391) (lf 14362124374)) (node (lf 1342097980609806346) (lf 136903762043093) (lf 3342675) (lf 1342097980609806346))) (node (node (lf 17043571204107) (lf 33539064422427) (lf 16040878251) (lf 10469228572)) (node (lf 84023517546404981246148614) (lf 15638143177) (lf 942135) (lf 12214648886)) (node (lf 17044242358287) (lf 5973385299) (lf 3227941) (lf 16643981408)) (node (lf 1548465) (lf 122610379350171) (lf 3514795) (lf 1548465)))) (node (node (node (lf 13355786375) (lf 35737416622097) (lf 68725987057741) (lf 3187075)) (node (lf 44533509398541) (lf 12953559227) (lf 1958063) (lf 12482723870)) (node (lf 14563942553) (lf 14027432139) (lf 139104597410012) (lf 119859653066816)) (node (lf 53328528744465) (lf 48934106488855) (lf 3277117) (lf 53328528744465))) (node (node (lf 1138699) (lf 63225475784723) (lf 14967070935) (lf 105562780467216)) (node (lf 5570224147) (lf 106115489988768) (lf 64329148424243) (lf 14362001443)) (node (lf 102814874558611) (lf 53331750412361) (lf 3514795) (lf 16912449603)) (node (lf 56628003282983) (lf 1777753) (lf 3211591) (lf 56628003282983))) (node (node (lf 13624369291) (lf 12282388647) (lf 62129454243913) (lf 102264782405656)) (node (lf 117108525703317) (lf 1646665) (lf 139104664576213) (lf 131953073193006)) (node (lf 85837127663781805736280084) (lf 120410953392339) (lf 3522841) (lf 136353804124246)) (node (lf 1433771) (lf 136903762043033) (lf 3359067) (lf 1433771))) (node (node (lf 25840603750411) (lf 1414162721943142426) (lf 129757540335786) (lf 102265050841116)) (node (lf 118209782145171) (lf 1663051) (lf 13798705061769037660214) (lf 138550679928886)) (node (lf 1288047087694561294) (lf 7852466261) (lf 3162407) (lf 16241279077)) (node (lf 1941693) (lf 122610245001371) (lf 3244397) (lf 1941693))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 999920078253801626) (lf 3482023)) (node (lf 43433863536647) (lf 103366643761306) (lf 16980517101) (lf 119857237147676)) (node (lf 48929945346069) (lf 13758980235) (lf 16712114409) (lf 119859250413626)) (node (lf 53328528793629) (lf 14832804051) (lf 3359023) (lf 16643981414))) (node (node (lf 13355901063) (lf 12953460911) (lf 121510733455517) (lf 3473789)) (node (lf 114909770817677) (lf 139100906021021) (lf 1657386792259289136) (lf 14630469662)) (node (lf 17044376608779) (lf 15906513101) (lf 1958111) (lf 133053792796736)) (node (lf 106113677893777) (lf 119311441748119) (lf 3473729) (lf 106113677893777))) (node (node (lf 5033287691) (lf 133603213598867) (lf 1585320401323032608) (lf 9664462864)) (node (lf 10403111059) (lf 696397) (lf 133605898215603) (lf 16643981347)) (node (lf 120409073868947) (lf 62128917192777) (lf 3244301) (lf 835662)) (node (lf 12215238823) (lf 66526426882073) (lf 3408207) (lf 12215238823))) (node (node (lf 86321394720907) (lf 16711688375) (lf 136905372803273) (lf 119856968712216)) (node (lf 30238650343447) (lf 14027399367) (lf 138555110105300) (lf 105565330604086)) (node (lf 121508719763613) (lf 120410953375891) (lf 3359007) (lf 131956025983066)) (node (lf 12550791339) (lf 51133398212635) (lf 3244381) (lf 12550791339)))) (node (node (node (lf 1105927) (lf 792729753094504590) (lf 53332555817045) (lf 3309941)) (node (lf 96216999387271) (lf 35738222026781) (lf 2072813) (lf 131951865233436)) (node (lf 10330573015638421438472) (lf 6241755211) (lf 2072701) (lf 131953878499386)) (node (lf 35736342749201) (lf 16443449557) (lf 3522863) (lf 138554572243056))) (node (node (lf 13745036271623) (lf 132504104607919) (lf 139103053717661) (lf 83572547584016)) (node (lf 7674638256168252850316) (lf 16980091037) (lf 1085498367919587504) (lf 16241279006)) (node (lf 50031738724379) (lf 44535523139599) (lf 3195139) (lf 14362001475)) (node (lf 105563922038928) (lf 118211661586583) (lf 3178821) (lf 105563922038928))) (node (node (lf 9597722763) (lf 7852171315) (lf 893029) (lf 133050571571216)) (node (lf 14161240211) (lf 1745101) (lf 133605831098546) (lf 105564793733166)) (node (lf 981886983818403986) (lf 132505178546321) (lf 3490065) (lf 16912449614)) (node (lf 7046766631) (lf 53332287234073) (lf 3211601) (lf 7046766631))) (node (node (lf 112710479126669) (lf 16644489368) (lf 16040960227) (lf 133051108442136)) (node (lf 30238650327047) (lf 14564335817) (lf 991287) (lf 119858981978166)) (node (lf 8117414157133615939724) (lf 981902380739747986) (lf 3490079) (lf 835680)) (node (lf 1548459) (lf 1558295504352788506) (lf 3440993) (lf 1548459)))) (node (node (node (lf 4764917767) (lf 1071952929991475342) (lf 68725718605853) (lf 3342711)) (node (lf 95667109314694) (lf 68723839311925) (lf 16980484301) (lf 286750)) (node (lf 10268876937) (lf 7315628109) (lf 1711436585126035516) (lf 12885450816)) (node (lf 53328528777241) (lf 1761367) (lf 3391803) (lf 53328528777241))) (node (node (lf 110511187435657) (lf 16174686353) (lf 1135028616763703452) (lf 95667175669776)) (node (lf 1543675923) (lf 1441187618913386528) (lf 1990771) (lf 12482723875)) (node (lf 50029859659787) (lf 1504245711217672206) (lf 3326211) (lf 16107044931)) (node (lf 434211) (lf 972895731106496662) (lf 3293509) (lf 434211))) (node (node (lf 11476787339) (lf 1499191) (lf 6912794663) (lf 10200793112)) (node (lf 29138736029715) (lf 98531217821732469624815622) (lf 112434676543674628493180980) (lf 119858445107246)) (node (lf 51131384569883) (lf 63228026200147) (lf 3211543) (lf 14362132566)) (node (lf 1342104577679573002) (lf 119311441764505) (lf 3178841) (lf 1342104577679573002))) (node (node (lf 25840603766799) (lf 1414163272303001642) (lf 130857723248842) (lf 10469269532)) (node (lf 118207768879251) (lf 14564270217) (lf 843863) (lf 131953610063926)) (node (lf 10551681742394114621454) (lf 7852433491) (lf 3260709) (lf 16912449632)) (node (lf 1450125) (lf 121510733373595) (lf 3539297) (lf 1450125)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 53332555702301) (lf 3219847)) (node (lf 82209907356971112272592904) (lf 106115557187741) (lf 1974385) (lf 12885426206)) (node (lf 14563877001) (lf 14832738507) (lf 139104597409980) (lf 12885688384)) (node (lf 53330676293657) (lf 5973401623) (lf 3326269) (lf 53330676293657))) (node (node (lf 1006739467) (lf 92487031301390908245950482) (lf 14967062742) (lf 9664225296)) (node (lf 5570453523) (lf 581699) (lf 7718199347) (lf 14630469667)) (node (lf 120407060603027) (lf 62128917192783) (lf 3547567) (lf 14362001486)) (node (lf 56628540203047) (lf 53332287348821) (lf 3342663) (lf 56628540203047))) (node (node (lf 13624500363) (lf 12282388631) (lf 62129454243881) (lf 105563317338136)) (node (lf 116558434312338) (lf 5973286983) (lf 139104933028053) (lf 133052584837166)) (node (lf 85837127663781805736280076) (lf 133605092925651) (lf 3244315) (lf 138552827412566)) (node (lf 12550758539) (lf 136903762026649) (lf 3391835) (lf 12550758539))) (node (node (lf 43432789794827) (lf 103916399583387) (lf 130857051963562) (lf 105563585773596)) (node (lf 118209782145159) (lf 50033081294923) (lf 2039929) (lf 105565599039546)) (node (lf 1318945) (lf 5973385237) (lf 3211559) (lf 16643981413)) (node (lf 1941645) (lf 120410684874907) (lf 3309933) (lf 1941645))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 990912328639266970) (lf 3506545)) (node (lf 43433863667727) (lf 102816283967642) (lf 16175177933) (lf 10469769244)) (node (lf 48929945346057) (lf 14698504331) (lf 16712114393) (lf 12483035194)) (node (lf 18144022437905) (lf 16443416787) (lf 3408175) (lf 16912449638))) (node (node (lf 13356032135) (lf 11879702673) (lf 139103053766861) (lf 3506557)) (node (lf 6493974569610265067656) (lf 12953559197) (lf 132507192107241) (lf 786462)) (node (lf 32437673631771) (lf 14027432077) (lf 1949918) (lf 136352327729216)) (node (lf 106113677861009) (lf 122610110881991) (lf 3506497) (lf 106113677861009))) (node (node (lf 2885902347) (lf 102266796662930) (lf 1585320401054597152) (lf 9664503824)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 134156727894226) (lf 16912449571)) (node (lf 120409073868939) (lf 62128917192721) (lf 3326221) (lf 16107044942)) (node (lf 11678310534) (lf 66526963769429) (lf 3457359) (lf 11678310534))) (node (node (lf 9731940491) (lf 16711606425) (lf 16644964585) (lf 10201333784)) (node (lf 47830836387863) (lf 14564270279) (lf 991347) (lf 12214362166)) (node (lf 6936696433977169445004) (lf 133605092909203) (lf 3408159) (lf 133055537627226)) (node (lf 11745452171) (lf 1558296054712647754) (lf 3318163) (lf 11745452171)))) (node (node (node (lf 1006706695) (lf 1071953480082866342) (lf 53332555817037) (lf 3342709)) (node (lf 79174434898054) (lf 68723839311931) (lf 1941709) (lf 133051376877596)) (node (lf 10268893333) (lf 6241787981) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 53328528793617) (lf 16443482325) (lf 3309875) (lf 136355683172466))) (node (node (lf 40133852274697) (lf 132503030849681) (lf 139103053652125) (lf 85771570872336)) (node (lf 7674638256168252850312) (lf 1581121) (lf 1085498367919390896) (lf 16643981342)) (node (lf 32437673615379) (lf 1504246261309063238) (lf 3227907) (lf 14630469699)) (node (lf 319523) (lf 122609976533143) (lf 3195205) (lf 319523))) (node (node (lf 10403029131) (lf 4094074901) (lf 958565) (lf 136349106503696)) (node (lf 14161436819) (lf 14228750536) (lf 2007157) (lf 11677491246)) (node (lf 981886983818403978) (lf 131955422757064) (lf 3522833) (lf 119861129461846)) (node (lf 3288670217) (lf 66526963769369) (lf 3162451) (lf 3288670217))) (node (node (lf 13758603405) (lf 16644571288) (lf 15906660555) (lf 136349643374616)) (node (lf 47830836371463) (lf 15638077641) (lf 942183) (lf 12214599734)) (node (lf 8117414155484147122316) (lf 1089990970819895442) (lf 3522847) (lf 16107044960)) (node (lf 1400973) (lf 122610379350227) (lf 3473761) (lf 1400973)))) (node (node (node (lf 9597689991) (lf 1450033) (lf 68725987057749) (lf 3424633)) (node (lf 1187857) (lf 68723839311901) (lf 1974511) (lf 11677319198)) (node (lf 14563877013) (lf 6241755149) (lf 14020088509751603462204) (lf 12885540928)) (node (lf 53328528777233) (lf 5973401683) (lf 3506491) (lf 53328528777233))) (node (node (lf 109961364447366) (lf 132504104607889) (lf 1135028616763637916) (lf 100065222246416)) (node (lf 1812111379) (lf 175926222913568) (lf 7852679251) (lf 12885426211)) (node (lf 50031738740763) (lf 1712209) (lf 3350935) (lf 16241279043)) (node (lf 1315106070263562274) (lf 999917878962077846) (lf 3342661) (lf 1315106070263562274))) (node (node (lf 13624270987) (lf 3691405335) (lf 1908841) (lf 95667712540696)) (node (lf 29139004497941) (lf 118210990497927) (lf 139104933028083) (lf 11677728814)) (node (lf 51131384569877) (lf 63228026183699) (lf 3277079) (lf 131955757547606)) (node (lf 12550791339) (lf 136903762043081) (lf 3211609) (lf 12550791339))) (node (node (lf 43432789811215) (lf 1414163272303001626) (lf 130857723248810) (lf 95667980976156)) (node (lf 118207768879239) (lf 15638012041) (lf 843831) (lf 133053121708086)) (node (lf 1288047087694594070) (lf 5704933397) (lf 3309861) (lf 835685)) (node (lf 1941681) (lf 122610245066955) (lf 3178857) (lf 1941681)))) (node (node (node (lf 11208351879) (lf 62125695688721) (lf 68725987057693) (lf 3375485)) (node (lf 82209907429036952849072140) (lf 139101174472891) (lf 1657386792527921232) (lf 548894)) (node (lf 7969714099905612644488) (lf 15906480331) (lf 139104597278908) (lf 12885729344)) (node (lf 53330676293649) (lf 5839151127) (lf 3350935) (lf 53330676293649))) (node (node (lf 2885787659) (lf 102816619585683) (lf 53332555800657) (lf 9664315408)) (node (lf 82814444134824463330082835) (lf 614467) (lf 134706483716307) (lf 835619)) (node (lf 102814874558603) (lf 53331750412305) (lf 3383707) (lf 14630469710)) (node (lf 56628003266567) (lf 53332287348809) (lf 3162443) (lf 56628003266567))) (node (node (lf 7453250302387237781643) (lf 12282290327) (lf 66528037642313) (lf 10201096216)) (node (lf 1237015) (lf 4899528713) (lf 138555110105330) (lf 136351119769646)) (node (lf 85837127663781805736230924) (lf 118211795902611) (lf 3391773) (lf 14630518874)) (node (lf 1532075) (lf 136903761928345) (lf 3473755) (lf 1532075))) (node (node (lf 43433863536651) (lf 846779546229620890) (lf 1941613) (lf 10469531676)) (node (lf 819738705199775878) (lf 50033081278475) (lf 8121131097) (lf 12482797626)) (node (lf 18144022470681) (lf 6241820693) (lf 3162411) (lf 16912449637)) (node (lf 1062952877965000844) (lf 999920078253867210) (lf 3285391) (lf 1062952877965000844))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5610f82230d99 0x1e5431a821d0c75 0x1e5e19e832e8f2b 0x15923ccc2ed059d) (w 0x1e762d0879b8c56 0xf3c334479f82ee 0x1e8e31585a08f43 0x19aa3d2c79d0569)) (q (w 0x1e9e3c5876f079e 0x6443d4c13702ed 0x1eae3b486af0e22 0xadc2d4c53d0b51) (w 0x1e143d0876c8f5b 0xadc29d85a68f43 0x48414147af8ada 0x185e30c86168f63))) (q (q (w 0xb3a3d9c1370e0d 0x18ac2c247b587b2 0x1ee60c884468f6f 0x5ec3ddc79b0bd1) (w 0x1efe31585928f7b 0xd1c32447c18bd2 0x1e8c2c247c38f02 0x1f1618d87988f47)) (q (w 0x17ea2b7c53d0add 0xb1c24185b10c22 0x15362f9854c8907 0xa123e3c1e50429) (w 0x5e4103812103a2 0x1f2629f85650b0a 0xa123e5c4bf08e9 0x87415b47cd8242)))) (q (q (q (w 0x1d94209868c8f9f 0x1624302856a8fa3 0x1f560dc82608fa7 0x1d523ebc0f7076d) (w 0x1d6a3ecc4e909d6 0x1f6e3ec878509ea 0x6443eec13702f1 0x13ac27c86f88fbf)) (q (w 0x1d6c27686ea8fc3 0x13b437947e38fc2 0x13dc3c247e589d2 0x19123f3c7e50df2) (w 0xada3f4c191031a 0x91400547eb8b42 0x1fbe27487628fdb 0x1fc617282ed076d))) (q (q (w 0x11e23f9c2e505b1 0x12243fac21100ae 0x5e23fbc1db0452 0xa243d847f98fa6) (w 0x15ac15981790f63 0x162429f85390b42 0x3940bd45858b0a 0x1efc2d047fb8316)) (q (w 0xa3c15982750ffb 0x121425547ff8322 0x200e26b84ca9003 0x5ea402c48508e9) (w 0x1c4a403c2b50f3a 0x1bf2404c729053a 0x202640482ab054a 0x202e31086230bd5))))) (q (q (q (q (w 0x1194285480d888a 0x14fe29f861e901f 0x169c408c5f30be1 0x171a40ac4451027) (w 0x17cc2e445c78c0a 0x159240bc58b0b93 0x1eec222453f8a7e 0x168a0bac1750acb)) (q (w 0x176a40cc6210c46 0x20762f4881b8c56 0x165240fc53b0b2d 0x207c2f045958c46) (w 0x208640d861e903f 0x15e416385370b6d 0x14840fb82ba9047 0xf543da48258552))) (q (q (w 0x209e1b183b08f6b 0x1622414c8130569 0x169410485898a72 0x53c004814c9057) (w 0x53e11c8276829b 0x20b63ae84eb0f25 0x20be3a584ed0dd1 0x20c638c84f90dc9)) (q (w 0xaea2c6c53d0b19 0x20d61548833844a 0xb3a41bc4f90df5 0x188c3104839884e) (w 0x15b629d856c8c43 0x20ee3a884eb0ee5 0x14ee29d85f10889 0x1c4241ec5ad058d)))) (q (q (q (w 0x1aba41fc70309d6 0x1aba420c6a309d6 0x211634c884389da 0x14de0db85370af1) (w 0x2c2bcc0530429 0xa1414080cb04b6 0x1edc2f4484783ae 0x212e0f284789093)) (q (w 0x1c9c426c4e70e49 0x1b942768726909f 0x1bbc276877290a3 0x215641582b490a7) (w 0x17a42e1c62b0b85 0x111442cc33310af 0x217631185dc90b7 0x15aa42fc4d70a15))) (q (q (w 0x218e19988618b8e 0x5ea432c2330575 0xa34345486790c6 0x1ebc0bd48698e16) (w 0x78c2bc828490d7 0x4a43af45798a4a 0xd7c1d9486d8d0e 0xbbc235435f87aa)) (q (w 0x1d62437c4af095a 0x1a2a438c4f509de 0x21ce38586a9024e 0x21d617682f30961) (w 0x129443bc5390c05 0x1dd420a875e90f3 0x7ec23c487b8d0e 0x86c15b487d83da)))))) (q (q (q (q (q (w 0x220611f828290ff 0x14a240cc8190565 0xc2b888838c36 0x85c2574885836e) (w 0x81c3d182b4910f 0x14ac29480029113 0x14ae29e85988a53 0x187a29ec47f0a29)) (q (w 0x16c23e45998f7e 0x15c23e488b80b2 0x121423b405580aa 0x14e629c85a4911b) (w 0x180a447c38f0865 0x121428d45398a72 0x108e21188388c07 0x7cc108483987fe))) (q (q (w 0xe3c290489183da 0x16b430d85ce9127 0x16fe30d85be8b9f 0x192a44ac29f0a3d) (w 0x80410e86db0436 0x22661b18408912f 0x226e01180270771 0x12aa44ec38b059d)) (q (w 0x11fc443446b88d6 0x227e23f8478910f 0x142a450c385059d 0x133c28548a389c6) (w 0x11a428548a588ae 0x22a60e38260914f 0xb1c00188830b59 0x1a415381668b5b)))) (q (q (q (w 0x22ae12082609107 0x6da456c241050d 0xe3428d48239046 0x22c62958276915f) (w 0x10da414c8290885 0x111a21ac435059a 0x17cc3034437868e 0x22ce0ef82868c0f)) (q (w 0xd8c1d948b58482 0x109c1818404916f 0x1f5e3da87d69173 0xeca45dc38f098d) (w 0x2aa45ec3b905ce 0x2a45fc3230656 0xaca460c0fb01fa 0x1eec22148c38b42))) (q (q (w 0x100a463c177118b 0x5da464c409063a 0x90426648cb81ce 0x233e3118566919b) (w 0x234617e82ff0b59 0x234e0c182971185 0xaca46ac1fb0a35 0xbac01b48d7852e)) (q (w 0xa3c37d48d98036 0x233e46785dc91b7 0x237609b83eb0f52 0x5e446fc7bb088d) (w 0x238e03b833f11c3 0xda472c12702ed 0x5e05880ad002e 0x110a473c41107d5))))) (q (q (q (q (w 0x23ae1f488e9903a 0x17c2476c48b08e9 0x90426446078c0e 0x23c61b186d491df) (w 0x111c479c857065d 0x23de1e983b491eb 0x5da47cc489114d 0xf4c47c48fb91be)) (q (w 0xcf424f48f989b2 0x23fe0c5869691fb 0x22b2480c4f70d91 0x13a436c490383d2) (w 0x23e647c89058dbe 0x1b4a483c33b088d 0x1b6447c890989ea 0x242e48486d891f3))) (q (q (w 0x110a486c4e90dbd 0x7c423e490f8bd6 0x244e16c83b49223 0x16dc16349159182) (w 0x245e19b84448b6f 0x1fb248cc4a90a15 0xb641d8491b83d2 0x247e3dd8176923b)) (q (w 0x24862fa85a911ad 0x248e1d880250765 0x110a492c28f0d99 0xa4413b49279242) (w 0x2476491891c9253 0x1a5c0c5813711f5 0xeec1ed80df0cae 0x24ae36583b10772)))) (q (q (q (w 0x2422496c33d0945 0x123c167492f8876 0x207422248f991f2 0x4dc0c883e91263) (w 0x24d613386569267 0x5f40c882bb0d99 0x235646a851e926f 0x1b322d8c5b1058d)) (q (w 0x1b2c49cc28f04ca 0xc1423d493b8482 0x144c49d8900927b 0x1b642f885f30c4e) (w 0x1b8420884cf099a 0xeec22084c709ae 0x1b6c368833d123a 0x131c26b86e10822))) (q (q (w 0x250609b8696927f 0x48447f88fb0d2d 0x24ac1dc890301be 0x195c1dd82d90016) (w 0x13dc364891d07b6 0x24ec15948ff8db2 0x11042f885f30b4e 0x195c0ce83bb0822)) (q (w 0xaca495c91d07b6 0x17cc144893b8b4e 0x111c37085f10a3a 0x994366819d1256) (w 0x226c07e82610a0e 0x23e427b86c911fe 0xf6c32b83bb0db2 0x1b6c368833d123a))))))) (q (q (q (q (q (q (w 0x24ae09b86ca91ff 0x1a5c143818b11f6 0xee406f80c7018a 0x195c47f800705b2) (w 0x247419e83bb07b6 0x24fc36d84730da2 0x24fe26b851a91ff 0x149a4a1c2fb08f1)) (q (w 0x235c36648ff91fe 0x1b6427b86c904ca 0x24741ed8657032a 0x11042f885f30b4e) (w 0x1b4448e833d0776 0x10a421186770dc2 0x1b5418183ff0816 0x1b5c36d82cf11fe))) (q (q (w 0x23fe28384ca8be3 0x246c365813704f5 0xb641da88ff0472 0x74421d86d50d2e) (w 0x23fc01383b49237 0x9e24a2c2411156 0x251436581371272 0x10ec36a86971236)) (q (w 0x74436c84f70d92 0x11140c589349237 0x164c31585e9126b 0x13dc36486971236) (w 0x1b5436b84110db2 0x78446045938876 0x23e423c85931237 0x1b5c368833d0a4a)))) (q (q (q (w 0x1b6427b86c90db6 0x2c12188fe9273 0xb441da48ff922a 0x171422087970776) (w 0x177431586230bd2 0x1b2c09b83eb0bb6 0xc1446088ff128a 0x1a5c208893905f6)) (q (w 0x1b4419e843b0daa 0x13dc36486db0dae 0x1f0413a45c58db2 0x11e4365844103a2) (w 0xa2411c82410776 0x132c453840b063a 0x1b8426b893f0a3a 0x23e427b86c90b8a))) (q (q (w 0x1b4419e85250db2 0xb3c2f886db0dae 0xfaa2e2c6d91212 0x16d416345db826e) (w 0x177627284c68b6b 0x171636c85c51219 0x149a2f8c34b095d 0x1f062e2862b892e)) (q (w 0x24fc28e831d10f9 0x111247fc49709ae 0x1dc49cc33110ae 0xbec4a2c33f031e) (w 0x7ac11a84790c6a 0x24aa4a3c497095e 0x37c460817503d2 0x18d42c9818f00ee))))) (q (q (q (q (w 0xcdc18d834b08f2 0x125c27b86c9128e 0x171447f86e10822 0x1b6436888f9059e) (w 0x1b5c21e87c10d2e 0x1b6448687c107c6 0x125c497852682eb 0x173e2e782c68f83)) (q (w 0x17140ba87c10da9 0x216422341758db2 0x1f061e9891c8b8b 0x63c36682370c69) (w 0x17cc2f048598322 0x5d43e0890a8bc3 0x23fe0a384088f83 0xb6423c80050611))) (q (q (w 0x1b2412e88f70b26 0x10444a3833709ee 0xf8c29282cd11f2 0xf4c34b86d7114e) (w 0x1b440ba84d90996 0x23da2c9c6d90f82 0x237400280df05b2 0xbec18486cd0332)) (q (w 0x21f415486770d96 0x1474205842d0546 0x149416688f9127e 0x1f0434b86d707c6) (w 0x1b820bac17509b2 0x1f020bac1750b26 0x5d60ba83e3087a 0x1f040ba892f0da9)))) (q (q (q (w 0x125c23541758db2 0x11d402e830888d7 0xe3448e459388ee 0x104428d86e08f83) (w 0xbec23a48f78816 0x1b640ba890c9257 0x2436063800a82eb 0x5e22ccc5990a25)) (q (w 0xb44199492f80ee 0x25264318178928f 0x37c3ea494b80ee 0x226621d88988fab) (w 0x13520e9c1b103a5 0xaf416a44d5889e 0xc0615f830085ab 0x118a0eac1b103a9))) (q (q (w 0x113c26944638896 0x6ce0d9823c89a7 0xd6211ec44d0901 0x6bc0e043598582) (w 0xd7e07a835e8383 0x2342240c4990fed 0x14cc00147f7857e 0x14d629a80028a67)) (q (w 0xa296c52d0005 0x14c4001452f8a5e 0x2fe2a880be8007 0x6da298c571036d) (w 0x15d40db45518ae6 0x6de2bb81b68ae3 0xb1a2b9c5af058d 0x184c27d42c78b66)))))) (q (q (q (q (q (w 0x13ee30a84fa8aeb 0x15622afc6230abd 0x186405f45598c32 0x152e302854a817f) (w 0x153a2b0c5f30ac1 0x16ac2ad454f8b56 0x158e2d585628ab7 0x15222bbc61b0b71)) (q (w 0x186c2a945498c36 0x15ee30d857a8aa7 0x14b22bfc61b0afd 0x18742b9452d8c3a) (w 0x14be308852e8ae7 0x16c22a8c6110aa1 0x17fc00145ab8c22 0x15c62ff85708007))) (q (q (w 0x14ca163c5ff058d 0x179c2da45338bce 0x151e2cf85468b5f 0x16722c8c59f0b21) (w 0x167c29a459d8b3e 0x167e0c788e28a6b 0x91a2d8c12d1251 0x640e345b384ba)) (q (w 0x16e600f82608b6b 0x19da2f3c28d0565 0xca425745f3825a 0x1c06488a88bff) (w 0x144c3d883e88c0b 0x184e1c288ba8c23 0x185626483870999 0xcd430cc86102f1)))) (q (q (q (w 0x3bc07585348c37 0xa9c15d461d82f6 0x1ec627284ca8c47 0x8e445dc3530995) (w 0x186630c833091a3 0x61c471c0770682 0x25361ab87f69253 0x143a4a7c5a90565)) (q (w 0x233c1f449518a7e 0x255623f84ae92a7 0x12ba4abc79d0565 0x11fc23a49598912) (w 0x257606f83b692b7 0x17f24afc01f0015 0x2a4b0c23d0b5e 0xffc20180c500b6))) (q (q (w 0x16c24b1c3b31246 0x105425e84b70b32 0x16c609081768b33 0x12924b2c4dd0a35) (w 0xfa24b3c2b70a72 0x18124b4c129082a 0x841dc4605819e 0x25b60cc882892d7)) (q (w 0xb3a2e7c5cf06b1 0x22ba4b7c42d085e 0xe8c29348af8716 0x25ce0ce82b292e3) (w 0xedc1d880c906dd 0x17ee2fd823c92eb 0x12aa4bbc35307d1 0x12b24bcc2e905ca))))) (q (q (q (q (w 0xada256c4af05de 0x8dc258497b842e 0x136c1ae84c692fb 0x260607c83b692ff) (w 0x17d24c1c2ad0a41 0x24dc34b494f929e 0x16ac2f28420930b 0xcbc02283008843)) (q (w 0xc8405440458666 0x179624b88008b57 0x258a400c2d1076d 0x10e24b1c43b06c6) (w 0x110a4c3c8990282 0x110a4c4c5131016 0x2636159898b9026 0xc1c16482cb130d))) (q (q (w 0x101a4c3c36302ea 0xcc2203c147060e 0x14824c7c07105f6 0xa344b64991890a) (w 0x12143e5860292db 0x25e41d84603892e 0x264e2b281768f97 0x265617682f30bc9)) (q (w 0x1f2e24b84850f96 0x14724cbc3071131 0x53a4ccc593097e 0x266e20184cb0242) (w 0xa6c4cec1df0509 0x254e4a98176933f 0x26862148425059d 0x1112488c91108e9)))) (q (q (q (w 0xba4451494f929e 0x1142df883c9147 0x16fe16b83b6808b 0x12ba405c80b0a29) (w 0x92c13049a3846e 0x269e18182ce934b 0xb3a4d4c465059d 0xb3a4d5c3d707a6)) (q (w 0x1b621eec3df07ba 0xc8c3cc43df89de 0x21f429047998716 0xa3c15949ad891a) (w 0x26c614782b4935f 0x1482476c30311d9 0x11ea4d9c48d0546 0x22e4245852104fa))) (q (q (w 0x32c12448b98606 0x26de14089b5850a 0x22e647685251171 0x2a476c2fb12b5) (w 0x229424f48819102 0x18842f788770a1e 0xa844ce48a58bd6 0x4dc0ef86ca92b7)) (q (w 0x26ee24689829373 0x19de20584130cee 0x253229dc3370a75 0x2504365435586aa) (w 0x253614788289283 0x13221efc3df0db9 0x249413a49bd8a0e 0x8e412086cb04ca)))))))) (q (q (q (q (q (q (q (w 0x23e423d81d1137a 0x22b44a0492587ae 0xbec090892508e6 0x14ac40d83e707d2) (w 0xcf422085f50bd2 0xeec4b884970db6 0x5d41a984f70d92 0x1b6427a86d307ae)) (q (w 0x23c420883df120a 0x13d436983d702ea 0x23c648283df0db2 0x24960ba82e90769) (w 0x24941a989b907d1 0x12ba48dc6971236 0x240c4604971866e 0x48409b89250d96))) (q (q (w 0x24961f383eb06a6 0x24d642e85eb1269 0xec2492c697124a 0x24924dcc17505d2) (w 0x17c431a4925867a 0xcc4222807710b2 0x24d649a869690b3 0x249417d84791236)) (q (w 0x8d431a4925867a 0x18d619b833f095e 0x21742e385eb10b1 0x24c21f3c3e70bbe) (w 0x21f40f5891b126e 0x1a5c1f382fb08f2 0xd4c1ae82cf0c6a 0x249436d846502ea)))) (q (q (q (w 0x22944c2844487cf 0x1b6c0fb81fb067a 0xf9c23f88f908ca 0x13dc36486e10822) (w 0x22d436446358db2 0x4844a086d909ee 0x26e41a9893507d2 0x149424b86db067a)) (q (w 0x1b8420888f10c6a 0xf7c36c84f70d92 0x18d636c8909120a 0xa0234bc8190a25) (w 0x206612086db83be 0x1a5c144828f0d96 0x99c3668657033a 0x13dc36c485984ca))) (q (q (w 0x142c26788590d92 0xf7c48284110c6a 0x26e231ac6e111e2 0x216648583630876) (w 0xecc36c88c11201 0x258c1b1843b130e 0x24061b484cc914b 0x18d436a88a51215)) (q (w 0xf7c36b86e111e2 0x1b2c2f988ea8c6b 0xd4c151819d085e 0x1b3449f851d11ee) (w 0x99424581750cae 0x1b244d583d707b6 0x1b6427a84f70da6 0x10ca0bac4d70776))))) (q (q (q (q (w 0x26e4453835d0592 0x14742928497055a 0x123433b893f07ce 0x1b5c0ba850b07c6) (w 0x13dc36986c909ae 0x24fa0bac6d909ea 0x17ce47c83e78846 0x142a32bc3d71215)) (q (w 0x1b542f9865710b2 0xf7c31a84d702ea 0x8d42594175920a 0x5da2f9c49307bf) (w 0xc7c1ff463581ca 0x109c49f46578652 0x1b2e06f83b88cef 0xd8c21d86571355))) (q (q (w 0x1b3612082828caf 0x195e4d586570ced 0x10ca33bc06b014d 0x135c49f851d054a) (w 0x1b66248851c8daf 0x229a370c17307d1 0x147242cc2cb09ba 0x8d425748a5891a)) (q (w 0xb3a47bc48911e3 0x101247cc42312ca 0xb2c21949059342 0x242e11085369213) (w 0x4840bc491b856e 0x16bc30684d2924b 0x24d618e889c8c1b 0x183249bc2310575)))) (q (q (q (w 0x240a128c25106f6 0x3ec1d94941828e 0x1364263496586ce 0x944287498586ba) (w 0x51420442518a2a 0x22bc167436986d2 0x17d24c3c485132a 0x8cc25749b98f5a)) (q (w 0x27061228286937f 0x111a450c31d1141 0x111a24fc49f0c0e 0xe0c1b749c38782) (w 0x207e40f8278938b 0x110a0bac1750da1 0xe3427146d19016 0x271e09683e89017))) (q (q (w 0x8e01180c90015 0xa124a6c4111299 0x64434c49c983c6 0x249e20f89269397) (w 0xa1a4e6c5f50889 0x251c1db49cf83ca 0x20544d849478b86 0xa4428a49d18822)) (q (w 0x22c0f3821093a7 0x275e1e7898c93ab 0x145a3d1c7a3040d 0x17f40db84d1047a) (w 0x208a268c3c70b5e 0x4cc29a4517878e 0xa5415949d9825e 0x277610c853093b7)))))) (q (q (q (q (q (w 0x14ca4efc0e307a1 0x25b24f0c131026a 0xa2c159496d8826 0x279610c81b693c7) (w 0x131a4f3c41311d5 0x17a4f4c38d0706 0x79414249eb83ce 0x27be114821093db)) (q (w 0x27c620280cd07fd 0xc224f9c2fb0669 0x27d623e8477063e 0x2a24fbc2310c45) (w 0x3040b849f991b2 0xbdc00b40c182da 0xcf437449fb8162 0x2c3f6890093fb))) (q (q (w 0xa1406582809203 0x2806094817893ff 0xeda0cbc1970ce5 0xd42011c3b10046) (w 0x27141db4a038636 0x281612384cc938b 0xecc503c2e705b1 0x282e1b28a098772)) (q (w 0x2812506c3630999 0x6743324a0586c6 0x28460e389a4941f 0x6ee0df81bb1109) (w 0x147c28e83290865 0x227e17d889e9427 0xeda50ac3bb0a15 0x18250bc2f305d2)))) (q (q (q (w 0x281a50cc52f0a8a 0x281e1dc83b30042 0x70250dc21b1361 0x12aa50ec52d0afa) (w 0xc7c23e4a1f88ca 0x13d43c0431f88ee 0x21c3184a218eae 0x1d431f4a2380f2)) (q (w 0x1b92511ca230d42 0x1d12512c72109ee 0x1db2513c6e909ee 0xcca514c6ef09ee) (w 0x13dc3c042d385a6 0xcf424f4a2b8dea 0x28b614b8686893f 0x18ea517c06d0161))) (q (q (w 0x28c638e869d031e 0x28ce35184f50d51 0x28d627a84f70dd5 0x28de3aa84f90de5) (w 0x28da51cc4f70dd1 0x49c3404a35946a 0x110a51bc7010d42 0x3944354a3b883e)) (q (w 0x125c2448476947b 0x1bb427c874e947f 0x2c43f48a309483 0x13dc3544a4382fa) (w 0x13dc37d4a458d32 0xcf41984a478f0e 0x11dc0fd82849493 0x1c5c043869c9497))))) (q (q (q (q (w 0x83c029895e949b 0xa144ff895f8422 0x1382528c1d7149f 0x1484529c51d071e) (w 0x295e0fb847694ab 0x296624c822912bd 0x296e264861509c9 0x26ca52ec499041d)) (q (w 0x294e151848d14a6 0xdb252fc2a3136d 0x224c2704a61870a 0x224e0ed821489c3) (w 0x298e0eb88910509 0x1d1a26fc4e109bd 0x1a4a270c33f068e 0x194a532c4110826))) (q (q (w 0x1992533c691079e 0x19ea534c769079e 0x2822535c7070826 0x70c1304a6d86ce) (w 0x1a1420f876a94df 0x135c28e4a7194ca 0x29d602b889894e7 0x1f1a29ec6210a79)) (q (w 0x133c45d4a778936 0x21ee538887a9177 0xd3a0cfc19f0d4d 0xbbe19282ef0952) (w 0x25bc19184230865 0x122423c44a9871e 0x76c51f4a798936 0xc1c0a08404947f)))) (q (q (q (w 0x29f6166835094f7 0x47a53fc33d0889 0x2a0e0d38a81806a 0x12a628e84a90a41) (w 0x1aa24a7c413129d 0x125c2574a8589de 0x2a2624881f3150f 0x2a2e25781eb08f1)) (q (w 0xcc2546c4970959 0x2a3e2e189439286 0xb3a548c05b0291 0x50c2014a93869a) (w 0x25d400382d8952b 0x67c318497586de 0x2a5e20886a4833f 0x1a6254cc3070015))) (q (q (w 0x102c2904a9b89f2 0x20364068512953b 0x148e4b782ad0a45 0x199a54fc29b0509) (w 0x1dca1e2c3c1078a 0xf161e2866f0786 0x2a863a883cf0cc5 0x92a551c3cf0ca9)) (q (w 0x1d6a552c4c3019e 0x2472550c3c51542 0x149a553c3b105d2 0xf0c3b84aa98936) (w 0x79c3fa4aab8cda 0x2ab627486a88feb 0x24fa31ac17f0c69 0x1fa40cf4aaf8816))))))) (q (q (q (q (q (q (w 0x1fa619f86e8833f 0x1bd2558c0870dd1 0x13d437949fd93fa 0x2ad60c786ee9567) (w 0x1a6255bc33d088d 0x10ec4134ab5956a 0x212e24d884a904f 0x17ca0cfc19f1461)) (q (w 0x76c53c45f38696 0x29be07e8a6e9463 0x173a3fac49b0fe9 0x113c30645cf8582) (w 0x6ee0d781ba889f 0x24604880050125 0x1662049c4271171 0x6744eb45998522))) (q (q (w 0x22e600e896a8c1b 0x5224b5c1c31349 0x1bd24ebc005000e 0xcfc3284a79890a) (w 0xcfc3404ab98e9a 0xc6c1844abb8c5e 0x2afe16c83b6957b 0x1d02560c1c30015)) (q (w 0x52a1a0c6450682 0x76c52e4ac3818a 0x25a44108512958b 0x2b1e17b80369043) (w 0x296a564c0c50505 0x10ec2934acb8482 0x124426f86d8959b 0x2b460f88280959f)))) (q (q (q (w 0x2b4e106825b0501 0x1ba256ac38709c5 0x15c42cd4ad780ee 0xa1402d814a8ae3) (w 0xd8c491459b93fe 0x494091853495b3 0x2b6e07185348247 0x84256ec30711fd)) (q (w 0xa1256fc499045e 0x23410a4ae18542 0x2b96224847a95c7 0x9fa573c2410501) (w 0x314143427f8276 0x242e48585b695d3 0xecc1dc82e71139 0x77c5738a52913b))) (q (q (w 0xb9c1f04aeb8536 0x2bbe24d847c95db 0x22ee1f488bb0a25 0x202c27183871245) (w 0x16402e8898870f 0x138e41582b080bb 0x27fa405c3a102f5 0x10ec39f482b83ae)) (q (w 0x2bce25484ae95e3 0x1f7457ac1270d09 0x125c4464af782f2 0x2bd609b8af4911b) (w 0x19ca57cc4f70f05 0x191257dc12d026e 0x1f720c3c1870316 0x81a57ec2070fa6))))) (q (q (q (q (w 0x22742014aff9092 0x2c0621d83631192 0xbce17482f3104d 0xbb617282ed104d) (w 0x22641798935154d 0xbce1b1843b0806 0x2c0e53f80870f79 0x1a9a582c0870669)) (q (w 0xa8c40c4b078306 0x1a9c04387409613 0x2c360f9820e9617 0xaca587c21d0569) (w 0x11c0e94b118312 0x118a0e9c27504ee 0x2a0e6c453039a 0x233c4b4427581ee))) (q (q (w 0x59c03684309627 0x1d44354b1582d6 0x16443074b178436 0x93612681b309a6) (w 0x134e44b87950e45 0x83a2c8c22b0575 0x2082307c28104b6 0x132a20ac297082a)) (q (w 0x12144d147958482 0x7dc0564821892e 0x1d40bc489783fa 0x6443514b19826e) (w 0x2c7638c87511637 0x292258fc2950a6d 0x10c0ea4b218b86 0x106c20b85b69647)))) (q (q (q (w 0x2c9e1bd844e964b 0x822594c30708f9 0x241a591c2051646 0x292439e43cb8796) (w 0x2cae1e385ae920f 0x1c4483c2fb120d 0x2cbe043873c965b 0x1d52598c0df02ed)) (q (w 0xc542414b3389ee 0x2cd620884448907 0x2c9259bc18f0d45 0x23b45244b398a6a) (w 0x107c34148ed91fa 0x2cf604381789677 0x1114221833909a1 0x20441e585a30c42))) (q (q (w 0xf2c4b044d18b4e 0x169c31088110a22 0x13fc4c64b3f8b46 0x4cc2944b418d2e) (w 0x15462a885fa9687 0xad22fdc1270d05 0x1baa443c515110e 0x18541b64b339666)) (q (w 0xb842e7436d899a 0x2d1e4b08250968b 0x22ee310885d1175 0x1f8a311c1a30c45) (w 0xe042274b4984d2 0x56c289831105c2 0x107c2218515088a 0x188e11286229697)))))) (q (q (q (q (q (w 0x14a25a6c3471669 0xb842d64b4f81da 0xe0405a801116a3 0x11142898313007a) (w 0x56c0bc81770886 0x15b4408861f02ba 0x9dc2cb87bf0ac2 0xe061488127083e)) (q (w 0x264a5a9c0cf048d 0xada5aac1370822 0x12b44b74b57902a 0x2a725acc4910a42) (w 0x2044251844508fe 0x2d6e2d285a710ee 0xf1c2db4b5d856e 0x2d86256842296bf))) (q (q (w 0x7221f7c3ef0995 0x5e25b1c20f003e 0x10143a74b658f36 0x9da5b3c121026e) (w 0x271a5b4c7bf04ae 0xab428f4b6b8826 0x7ec28f4b6d89ae 0x17d25b7c4d7127e)) (q (w 0x135c28f48b19162 0x245e48b84ae96e3 0x2bce24884ad15e5 0x12bc43a8329059d) (w 0x2d0e0978b4290eb 0x81a5a7c0e9169d 0x12145434b73842e 0x21d61c5887496eb)))) (q (q (q (w 0x2dde10d807509c5 0x53c20881371175 0x115c50a4b79826e 0x144447e8447099e) (w 0x169c31088771022 0x115e19e85a30b4a 0x11fc320822f095d 0x14543ab8337067e)) (q (w 0x168c3108a7f088a 0x263a288c5a71022 0x12bc1088479066e 0x170c114848903b6) (w 0x1144022498f8b42 0x2cb423c404588b6 0x285629281db0422 0xb8c02282c70ae9))) (q (q (w 0x11fc50a8217094a 0x1d5c19e8457088e 0x9543a9872d131e 0x170c1f184b509fa) (w 0x20442d288770b42 0x144420b841b0b4e 0x1d7414782b30a4a 0x64459987db0e06)) (q (w 0x116554873d0ea2 0xf42171c1db08f1 0x10f2288c5730bae 0x1163518aa9008a) (w 0x15d60f581f708f1 0x12bc25884931351 0x263e1a58a928927 0x1f5410549a98926))))) (q (q (q (q (w 0x8e43cd87b702f6 0xa3c15987ff0b42 0x102c5b347d58322 0x20440bc890714fe) (w 0x16842d3879b0b86 0x18ac3ab821d056a 0x114369873d010e 0x1d7414786a30322)) (q (w 0x27ca3ffc7030ea2 0x276427d857508aa 0x170c0bc82090026 0x201c2d0879b0f6e) (w 0x1aec3968217056a 0x114369873d010e 0x13f425a86a30322 0x1d443ae828f0fb6))) (q (q (w 0x14943818b3304aa 0x74454744fb8ffe 0xacc3ea84890b42 0x2ccc381875d051e) (w 0xcdc04387510322 0x114369873d12b2 0x13ec3ff85250d46 0x11fc483847889f7)) (q (w 0x168422b81d10b86 0x1d5c10e82b51112 0x21c3ff852509f6 0x64402286d30e7a) (w 0x1d7414787510d46 0x245a022c7db0e06 0xdec4b0445788fe 0x188428a85130622)))) (q (q (q (w 0x27444a685a305c2 0xb86208828f056a 0x188440884570a29 0x2c9a22bc5a30b4e) (w 0x276c289833b0672 0x1d5227dc4450886 0x116022875909de 0x1c623eac0df0f51)) (q (w 0x2cbc4834045808a 0x241e25684a88fff 0xfc418e87f50611 0x11e4539893f03e6) (w 0x2d6a48bc48d03b6 0x27ce39e82b7067a 0x76c23b89170891 0x1b4c3ed8527091a))) (q (q (w 0xcdc5444917808a 0xad42d38811088a 0x29cc49f82890816 0x28563aa8871090a) (w 0xa243a7894f0d05 0xd2c25488f9055a 0x2dd42568641066e 0x121450a82170436)) (q (w 0x1ffc351494f8ea2 0xad42d085c310fa 0x1d5c10e87510512 0x245c38c87db129e) (w 0x8744f947ff808a 0x253c3ab87510ffe 0x245c38c80450fb6 0x1ffe38c87511636))))))))) (q (q (q (q (q (q (q (q (w 0x12343ac8aaf14fd 0xad42d384ef1022 0x245c1448b5c922f 0x1d5410e833d0fb6) (w 0x125c36987570e7a 0x11438c87510936 0x1c643a88b1b0ffe 0x1ffe04387dc8da7)) (q (w 0x38c18c803f1431 0x57413c851501c2 0x158c295862111ca 0xa442fa85eb0ade) (w 0x27dc369403f824e 0x13ac278878e8633 0x253e1ca843c922f 0x111a4f9c33f0e95))) (q (q (w 0x13ac3a547bd8f7a 0x28662758726942b 0x5ba544c4eb0c9d 0x484547cae103de) (w 0x2a3e1508a8e9527 0x110c22283c113e5 0x2a3c0a1894e93e7 0x4e2557c1130356)) (q (w 0x16c209cc52f0aba 0x7a4005455d81be 0x5ec3e9820a8b63 0x2c6e29989e48fa7) (w 0x7ec593c1f10509 0x2cbe45d8566965b 0x3ac189803d0b59 0x5dc0bc815d01de)))) (q (q (q (w 0x245c12088b30242 0x157c40884450fc2 0x169c1df83bd0f36 0xa5c49385a10b46) (w 0x1a4435788d7083e 0x1df436287270f26 0x2abc0d084eb0e72 0x1e740bc403d82fa)) (q (w 0xe5401e883a81df 0xef63f48636807b 0x23ac221839f123d 0xe5c1ce8952877f) (w 0xeec41443bf877e 0x170c40583328b5b 0x1fa62fa85e90ade 0x111c1ce839910cd))) (q (q (w 0x1ba403b83998fd2 0xef627c8637077a 0x201a2b8c5710531 0x123c23c486780ea) (w 0x2abe260847c92a7 0x2d9e27c84f10ded 0x1c40438a6302e9 0x2dee0ef8a4a94c7)) (q (w 0x2df603e80830271 0x2aca571c1e515c5 0x8d44d44ab389f2 0x2e061338ab296ff) (w 0x77c4a9403d807a 0x219e10d886692a7 0xef25c1c4f90ddd 0x2e1654d81a702fa))))) (q (q (q (q (w 0x27cc22183c10c9d 0x1a4455d89c293e7 0x1e4c55c89c29577 0x270e4f98abb083e) (w 0x138431f833d0c95 0x27ce120891689c3 0x2e12463c129118d 0x98c5c1803d04c6)) (q (w 0x584141403d807a 0xfcc4594abb82ca 0x27ca5c2cabb086a 0xf45c28ab31702) (w 0x104419f873e807b 0x8425c0c443088e 0x2ac434c4b85844e 0x2e1e01e826a9563))) (q (q (w 0x5ea09cc6bd0271 0x2e2e0738b89810e 0x9045c6c4f10f05 0x9225c3cb8709ea) (w 0xa9409d816116e2 0x2e460f88520971f 0x21fa5c9c491095d 0x2e5e2fa8b958b52)) (q (w 0x1556079852d0aa9 0x192a5ccc4850f15 0x27844f24b9b890a 0x2b461518ad0973b) (w 0xa12463c413118d 0xa8c0f888d507e6 0x26d60f889b4973f 0x29ca5d0c48d0079)))) (q (q (q (w 0xa8c4ce4ba38546 0x2e8c1248145174b 0xf41ca843d1742 0x2e84568803c9743) (w 0x135c1f7893e9747 0x2e845d18b6707df 0x2e8601e8395087a 0x1112593c2a3164d)) (q (w 0x241c2494aff95fe 0xa1436c81eb09ba 0x241e29282a3164e 0xfcc5d1c2a31321) (w 0xcf437a4ba7920e 0xcf45ad87ce9753 0x2e843f04bab843a 0x24b610e892c8fc3))) (q (q (w 0x29525d0c2670fc1 0x29561418241164e 0xfcc4d94b278546 0x253c15183f394aa) (w 0xf601e87e11742 0x181e496860714fd 0x1f8637484f30e91 0x201a52ac21d1499)) (q (w 0x2abc1244ba1852e 0x149414089ff0b36 0x19442088642955f 0xadc0bc869c975b) (w 0x11142fa85a90ade 0x5d451184e109a6 0x16dc1b88492975f 0xcdc19d8339163e)))))) (q (q (q (q (q (w 0x18f431986470ca2 0xacc22282170432 0x16842f482b710fe 0x205443f44938a4a) (w 0x5e43188647867e 0x1592249c4930f36 0x1a7431d8179067e 0x288c0908baf0926)) (q (w 0x134c57f449382ea 0xd4240ac17509c2 0x205425684af0646 0x7440f581ef02de) (w 0x14942498b2d050a 0x124e0ba8a230542 0xb1a54bca970d61 0x21fc2ec830d0e3e))) (q (q (w 0x171c2d083d10662 0x1e6c15e82dd06f2 0x5e44a5859f0ad6 0x2eb454b8a93067e) (w 0x13f451384930816 0x252e0ba8a230542 0x7bc549c40b02dd 0x50c39e82850926)) (q (w 0x124e150894b0876 0x16843db82590411 0x86c43f8b171297 0x1a9c38e86ef0c8a) (w 0x5f40818a230926 0x6ac0898175007a 0x1d5c59688f08927 0x111453f8121066e)))) (q (q (q (w 0x169c3cd881102f2 0x107c04388d70b42 0x1cf43ae86a30d06 0x2d2a57fc5250e32) (w 0x204425a815b04a6 0x169c3f0855f0c42 0xa5c46b86970b46 0x1c5c39586810252)) (q (w 0x13f4578874d0d42 0x239c196844484a7 0x16842d3881b1022 0x1ac4352867311ae) (w 0x1e32196ca4d010e 0x52a3f0c68d052e 0x27fc58bc0ab00a6 0x1f8425781f103fa))) (q (q (w 0x11141448217066e 0x17a415987cf056e 0x29125a5c5250b42 0x4845a5879b02f2) (w 0xbf419d8b469697 0x111453f844306e6 0x17a4279896911ce 0x159c3cd885d0c42)) (q (w 0x1c6c33e86e502f2 0x1c7c38a87290d3a 0x13f4090832d1696 0xf4419d844491cf) (w 0x169c2ea837b1022 0x249c46b85290d2e 0x1a94339812b052e 0xcb435886950d3e))))) (q (q (q (q (w 0x1494531808500fe 0x1f8410b897080ff 0xacc3e782b7088a 0x21629285a10bd2) (w 0x4ae34681290ec9 0x29fc196c8130f9d 0x2c0ee805e8d2b 0xb441da8029019e)) (q (w 0x28c198833305f6 0x12bc0e28337014a 0x17e5968525046a 0x17c355812b02f1) (w 0x2143cd85c30d2a 0x22cc59684fd00fe 0x2bfc21d825311ce 0x1c8a03fc17d02ea))) (q (q (w 0x171c2f4805f14fe 0x19f4500856b0f36 0x1fc34e871b149a 0x21ec12988e71166) (w 0x5d40be8aff0876 0x21c07788d680bf 0x1d04343843b10da 0x1d443ba86a70e3a)) (q (w 0x46424981a100be 0x5f4081811b0222 0x192202fc175007a 0x21631b807f89ee) (w 0x2492051c2dd0a21 0x7442fa82850ade 0x2962708815088a 0xcfc077c4ed0c9d)))) (q (q (q (w 0x17d45ca80ee8223 0x2d02077c111088a 0xce428b4111852e 0x44433942538526) (w 0x1f9a149c6b10d5e 0x191c03f405f80be 0x124e323863680ff 0x5d4249807f02e9)) (q (w 0x5e4090890680ff 0xcfc22285f50ade 0x1fc34e863b014a 0x1dea03fc1751446) (w 0xf442ec82c709e6 0xafc186837905ba 0x17d41988333088e 0x29619f8b950b96))) (q (q (w 0xde61528b910509 0x14841bc8b8f15a1 0xa94513807f0816 0x1fe02f817d0356) (w 0x5d442880ef0925 0x1d8421040ef905e 0x24b42768b9886f3 0x108623f8b950c12)) (q (w 0x14842108bab1735 0x24b453c44218816 0x2e54249c47f0c12 0x102c29084210c6e) (w 0xa9441780ef10a2 0x1fc0ba817d0356 0x1f242d0407f80be 0x1a9c152887f01df))))))) (q (q (q (q (q (q (w 0x191403c821b0356 0x5f403f871d0e82 0x1d5203fc05f02ea 0x16843db8209037a) (w 0x8745d58289056a 0x1a8c0438ba70eae 0x1c6439e86eb087a 0x10864da8ad0837b)) (q (w 0x12340ef8aaf0a39 0x12bc1a584328a2f 0xa8c21d85168f93 0x6840be81bd0a2f) (w 0x205428b8750902b 0x2d845d145178342 0x20562928491046a 0x2d7a077c0ef056d))) (q (q (w 0x110c09188518672 0x20440bc83cb088a 0x239e2d085a70f36 0x12142928b610a41) (w 0x2eac3ab80ef042e 0x16da483c175010e 0x110a4b8c41d0832 0x48c4b8844510a2)) (q (w 0x5ec0bc83cb01da 0x16842d3879b1022 0x21c48382890566 0x1d6c21e86a30d06) (w 0x1d4438c873d0dd6 0x5d439687530d76 0x19e43d78a008dd7 0x1114129844290a3)))) (q (q (q (w 0x17a410c82b30796 0x104c3cd80ef0b42 0x1b043bc878b02f2 0x1a3439a812b0eca) (w 0xe3c3e44253810e 0x149436c84911746 0x14741a5888e8f93 0x241e2428b750a42)) (q (w 0x10ec07789b5842e 0x1f22531c175010e 0x298c12947c9846a 0x21140ba843b1756) (w 0x29fc3e4872284a7 0x104c500879b0bd2 0x19f434e8a4d0e36 0x94e0ba843b04a6))) (q (q (w 0x21dc524889f1259 0x16842d281d10b86 0x149410e82b51112 0x255c0bc47c9810e) (w 0x94e1518252908b 0xadc14489b50edd 0x1e6c2d082b30f9e 0x1d7c094808702f2)) (q (w 0x94c38e86870d4e 0x145c375843b105e 0x5d402f807f0342 0x111202fc03d02fa) (w 0x99c02f407f8816 0x86c03c80ee84a7 0x1cf40be86a30542 0x5d432087190356))))) (q (q (q (q (w 0x340e34079807a 0xad406f88e71156 0xa5c0ba80871742 0x134446b4517883e) (w 0x1d6428b821d0432 0x1d7414b841f09ce 0x1d6c35d87530e5a 0xa2407744d182ea)) (q (w 0x822375c0870a2f 0x168447387b70026 0x21c37582b5100e 0x87440a8756905f) (w 0x1cb40be882f113f 0x68434186bb0ea6 0x25c2473c1750d46 0x2e409280130a6a))) (q (q (w 0x20440bc82090796 0x16842d3879b0f6e 0x21c37582b5100e 0x1344473889f0dd7) (w 0x684341843d0d46 0x1c6439e875b00f2 0x1cb43a986bb0ea2 0xf40ba805f02fa)) (q (w 0x145c5a0407984a6 0x1a843a6821b0822 0x288c3a5863f15e2 0x2e5420889cc913f) (w 0x1e4c3278769067e 0x11145a08ab891cf 0xadc14485a71022 0x82a4b8ca2301de)))) (q (q (q (w 0x22ac2c281d10372 0x19322c2c24115ce 0xa242c289cd89ce 0x25c410d86511682) (w 0x25c60ba8a2301f2 0x5e405c83e50271 0x54444879b0096 0xadc43582890b42)) (q (w 0xccc19882bd01de 0xcfc10d8b950b96 0x10ec1388971175a 0x239c55681751446) (w 0x4e60ba843b113e 0x1dcc44fc4e90ed9 0x4e60a9813911cf 0x18fc350821b01dd))) (q (q (w 0x14424b8c1751446 0x111c16e830d081a 0x17d41998331088a 0x1da419f8b950b96) (w 0x1ce43be87730c9e 0x144607c858485bb 0x1444077821b1399 0x2ab415281751446)) (q (w 0x273627387708b0b 0xa944b8858505b9 0x17c0be81030272 0x288c0d5843b04a6) (w 0xf601e817500f2 0x5e40898121151d 0x17d4120856f1576 0x5f42088445109e)))))) (q (q (q (q (q (w 0x4e621d871b0d3a 0x5e439281210d99 0x16162fa856f09ce 0x148456882411099) (w 0x20242c284450816 0x1a7419f81390e52 0x1c7438b87270c76 0x5f40d58a23007a)) (q (w 0x1e4129817504e2 0x4443a6403d80be 0x21ec3a0874b0d02 0x12dc27d41118876) (w 0x16842f489690a26 0x159c3cd885d0c42 0x1da434882971402 0x21ec39c87730f26))) (q (q (w 0x16840908b648273 0xa2415988b309f7 0x1a3a2c2c2410a22 0x2d0414b880989ce) (w 0x213e2738790909b 0x4e42c289cd109a 0x161621d887b010e 0x4442c282930d4d)) (q (w 0x223a088c43b10f6 0x147403881eb117e 0xa8c2888ae70a42 0x1d241208ad10232) (w 0x5f43a586a109ce 0x46621d81a102ea 0xcdc3c58b9911e1 0x1e6c2f4844514fe)))) (q (q (q (w 0x1da434884131402 0x5d404385250ee6 0x161615185108527 0x8743b282a3120d) (w 0x1cbc342882f042e 0x20ba426c7610d7a 0x1cdc3bd8789136a 0x17a42738a7f0d86)) (q (w 0x21c4048a010f36 0x1d92426c84d0546 0x1a14375821d1746 0x102c3b086bd0e5e) (w 0x10ec0438585109a 0x223c2098808911f 0x10ec0438585109a 0x21c1498585139a))) (q (q (w 0x1ab2149c1750876 0xa4c3578b0909ce 0x5d40be81110232 0x68402f807904a6) (w 0x85c4ac4119807a 0x29fc10483370e46 0x16242f481b9088a 0x1c942b5879b1156)) (q (w 0x1c6c2738a010826 0x1c9c33e869d149a 0x68408c871d0e2e 0x1e421d80f9007a) (w 0x149402f817504a6 0x3c4433403d82fa 0x1bbc3228707051e 0x4dc1df405f8eea))))) (q (q (q (q (w 0x1b4c1de805e80f3 0x5f41de8b8280bf 0xf43698a9b0da6 0x46627c86e281e3) (w 0xa34129c1271089 0x1a6433c8087077f 0x5f408c84f90dd2 0x1b4c07881a102ea)) (q (w 0x3c61338831007a 0x5ec1ce87e90f71 0x1a023f4c33f0f5e 0x1ee2418c73f025a) (w 0x5f431c833f172e 0x193c3f4874a909b 0x1fa60be8a2309d6 0x1b4c3f4821b1511))) (q (q (w 0x1fa601e817501e2 0xa34447c4eb0d21 0x5e4093888e917f 0x223e15a85a10f36) (w 0x223c478c0871429 0x94c348488f917e 0x241e5ba874684a7 0x22fc47884eb04a5)) (q (w 0x5f441f87e90342 0x3c401e86d302ea 0x3c442080f11076 0x1b4c0788a1884a7) (w 0x1c4a078c03d04a6 0x102c20880a516da 0x13f438281030c8e 0x94c13386e284a7)))) (q (q (q (w 0x94e380843b072a 0x1fa60be841116ad 0x140430184a50e19 0xb4417d840b076a) (w 0xccc19884450e1e 0x172c2fa860909ce 0x1c4c4268b950776 0x13b437180f90fd2)) (q (w 0x86c19f82530e22 0x5f438087050c72 0x94e0d58a230876 0x180e3cd85a110fd) (w 0x288c578863f0fbe 0x1d9414787c88fd3 0x9645bb47c98ed6 0x1bb43b5828f10ce))) (q (q (w 0x180e30187fe9077 0x2db4052483b9076 0x29627e86470816 0x7442e384931285) (w 0x1ffc57e856b0ade 0xcfc41d80a50dda 0x21408185250436 0x288c21d83950fd2)) (q (w 0xde2052c17504ce 0x13fc3dc4379878e 0x105c20d8811167e 0x286c24e8b410b4e) (w 0xcfc3b587c9051e 0xde21e3c72f0ec2 0xf2c22287b9062e 0x152c2f4809f813e)))))))) (q (q (q (q (q (q (q (w 0x1cbc19f856b0f36 0x1534408809e862f 0x81a04fc72f067e 0x169c2c582b504e6) (w 0x143418b8179013e 0x180c10d8769078e 0x16541478b78813f 0x193c2748648862f)) (q (w 0x94c05287e9013e 0x5d4511843b02fa 0x3c40d58153007a 0x1d7c3018644813f) (w 0x5f404f87070e82 0x3c421d803d02ea 0x1c4c4bd8b74813f 0x29fc19b870d11a6))) (q (q (w 0x1e6c2d085e9088a 0x19ec0438a6b1402 0x9e2052c7010e0a 0x169c2cb82b50406) (w 0x2d41898b508407 0x1ea4222844306fa 0x15b4408815b02ba 0xa3420982030ac2)) (q (w 0x1d0c57888310d02 0x21c03d872b0d72 0x2d1205ac43b0102 0xdcc05e8313097a) (w 0x57413b84450886 0x1a04146841316d6 0xe543a18af11062 0x179c342415d8876)))) (q (q (q (w 0x2d457b879b0b42 0x13dc34542538876 0x16842f383138cf2 0x2d457b82670f36) (w 0x5721bcc43b02ea 0x159c42e85950abe 0x2d457b879b0bd2 0x13b4348415d8876)) (q (w 0xbf4595437d8cf2 0xf2c2ed83c78886 0x103c20685ae882f 0x279220bc3cb082e) (w 0x19d4348841713c6 0xadc2f3867f0d12 0x17a41bc825302ba 0x159c3cd885d0b42))) (q (q (w 0x5f405280b515ee 0x3c421d803d02ea 0x255a052c09f0342 0x1a1c3ff80b5851a) (w 0x29438387410ebe 0x5d40be809f0342 0x27e078843b007a 0x2912052caad0d5d)) (q (w 0x27c0aec0a504ce 0x10444dd8728813f 0x6ac19f84450816 0x1c5c38e817d0c76) (w 0x1c820d5c43b0e36 0x17641e8825389d2 0x110c19d8373058e 0x104c38a871f088a))))) (q (q (q (q (w 0x104c5b585db05fa 0x17a40d581a10cfa 0x1f742b3879b10ba 0x1a7438b8a4d0e36) (w 0x10ec04f871d0dfa 0xf40ba80f1072a 0x82a01ec10302fa 0x6441de409f83a2)) (q (w 0x6ae1338a1481e3 0x25821bcc19110a1 0x14821dec50f0622 0x1f3a210cb710842) (w 0x12f63cd84938b42 0x1cf42a6c4f90dd1 0x165e035816c8ac3 0x52a2f3c5b115c1))) (q (q (w 0x169a301c005000e 0x1f3c3f0453b8a76 0x14945bd46898566 0x15840d5873c8f93) (w 0xccc05187b88357 0xa140f781668147 0x50c4ad45618542 0x106405147e1887a)) (q (w 0x191c2e585f5083a 0x1904341833f172a 0x40c078872d0ea6 0x6ac0ba80870322) (w 0x2d9a051c4fd0fc2 0x6f457f441d9006 0x5d40c880a31566 0x99c051c7e30fc2)))) (q (q (q (w 0x1a4446b8792837b 0x5e43cd85a109d6 0xfca323c1910242 0x168432382b30512) (w 0x64409081790f36 0x22ca323c175010e 0x28c0de864713e6 0x6f60d5843d0fc2)) (q (w 0x191e0c886eb105d 0x86c3ab88150c81 0x1d6c2688647043a 0x1d4c35d868304ce) (w 0x1f8405181bd0e5a 0x6440ba81ab087a 0x1400381508147 0x6f614481fe8357))) (q (q (w 0x1346051854d0da5 0x10bc4b783dd1501 0x1ac15680d90182 0x1bae15685968c8f) (w 0x85c05883370731 0x6440058033056e 0xe623a9c06b010e 0x1d4a3f0c4f91752)) (q (w 0x5e43cd85a1007a 0x50409e80870242 0x134421e819100be 0x1d4e0ba80a30da6) (w 0xccc3dc839b02f5 0xcdc3cd85c31022 0xacc05885a10b4e 0x5a414481f3022a)))))) (q (q (q (q (q (w 0xe6e035819102da 0x10945bf81910fc1 0x10f404385250736 0xf402f875302ea) (w 0x1b4c26881750322 0x91c20e405f8146 0x3c4375813d07f2 0xf421e805f0856)) (q (w 0x17e13380a30da6 0x46427c83bf0cf1 0x6440ba854d010e 0x99c02f80a30da6) (w 0x3c6208807880bf 0x466043819110d5 0xa3c3c9842b0dd5 0x20a4205839a87f3))) (q (q (w 0x1ebc0bc812107f2 0xcfc3278119073a 0x21c0c8888f0732 0x1e4a08cc1750e96) (w 0x1e2c147839b8922 0x14fc12843f9843a 0x13c41ce843f02f6 0x187459286d0873b)) (q (w 0xe744ab81790266 0x11fc1fc839b0322 0xcdc19c833b095e 0x85c10e878b0732) (w 0x1b143a580870232 0x64429287390efa 0x241a08cc175107e 0x13ac08c439b866e)))) (q (q (q (w 0x28c369805f087a 0x99c513405f807a 0x4664a5886a8147 0xe760438191056e) (w 0xfe604381910a2d 0xdec19d87f70669 0x111422a81bf0262 0x1bcc0bc82090a26)) (q (w 0x1edc2e186211022 0x16842d185a70f36 0x10441fc82b51052 0xe7437886b30dda) (w 0x6fe0ba80870322 0x1bec1bc82a501dd 0x10ec0c8839d0dda 0x5d421d81bf010e))) (q (q (w 0x1bb427b8762837f 0x17c1fcc43b06f3 0x1ddc3998b1a883b 0xcec2a8825089a3) (w 0x17a422184450672 0x10442b3879b0c42 0x5e409a8b4e8a2f 0x1cd44ee851702f6)) (q (w 0x21c0c887790d82 0x14fe14a8219043a 0x11fc3bb873304a1 0xcdc19c833b095e) (w 0x18842f48443088a 0x153629285670f36 0x3b409a86bf09a1 0x15340bd817901d2))))) (q (q (q (q (w 0x64427b84f30a7e 0xa540438411042e 0x3b627786f281d3 0x1b9c35986f10a2e) (w 0x5e4090899c89a3 0xa2414a80e909a2 0x21c10c821d0322 0xa14150812a81d3)) (q (w 0x1edc10581d108ae 0x96409082b30b42 0x14944ab817b02f2 0x87410b80870322) (w 0x1bd422b82b28257 0x149420880e90256 0x87410b843b0322 0x149459684ae81d3))) (q (q (w 0xa8c15086928257 0xcdc5ba878688af 0x13463cd85e9088a 0x1342210c4210f0d) (w 0x13dc3c084210816 0x135c07686f68a2f 0x1bec29fc6f50db2 0xcdc03f45178a2e)) (q (w 0x20443c0812b0842 0x13dc12c820b0b16 0x96614281d102ea 0x1b6426b86470491) (w 0x1bec37a86370cf2 0x37c090828304b2 0x145c0bd81791402 0x115a124c175010e)))) (q (q (q (w 0xacc2d0879b1402 0x107407482490512 0x87410b80870322 0x17c05181bf0436) (w 0xb62051c175007a 0x3a618483b5000a 0x28a0dfc4d70db1 0x9263f380a384ce)) (q (w 0xa843a5808701dd 0x6443d78a010d22 0x1d2c043843b0ed2 0x11fc1bd850e84b3) (w 0xce419d84af0b6e 0x17a42228443066e 0x14942b3879b0c42 0x3411f85e686f7))) (q (q (w 0x5e409089e10506 0x2c7c08889e506f6 0x1ce42868411052a 0x10ec3b486c50efa) (w 0x85c0c8874b010e 0xa2410e878b0432 0x1e4c5ac8292883b 0x85c2928289083a)) (q (w 0xb7412c821d0f16 0xe543a580870876 0x17c12481030322 0x155212cc0a302ea) (w 0xa140e8820b0026 0x5e409081350262 0x16843cd87b702f6 0x1ce41ca81030566))))))) (q (q (q (q (q (q (w 0x21c21d87690d8a 0x4e2149c2550e96 0x1e1209cc2a10546 0x4e414942dd89de) (w 0x1d2c043843b04b2 0x5d402f82490322 0x139c3a440a38146 0x92627487448273)) (q (w 0x204419a83cb078d 0x744105858b0b92 0x27840098285002a 0x27940bc817b0242) (w 0x104414a8b1f06f6 0x85c14480870322 0x1f9405142598432 0xdee2088b408527))) (q (q (w 0x3ba1e3c4e70ecd 0x9643c440ef8322 0x87427387370ef6 0x144421d83c701de) (w 0x5d404382890322 0x1e24567879084b3 0x87427e825909ce 0xa240c8851101de)) (q (w 0x1b0a077c175010e 0xa2428880ef09ce 0x3be0ba8191010e 0x10ec0c88511078d) (w 0x446150811084b3 0x96427387670b0a 0xa4c04384fd0322 0x10ec05181750492)))) (q (q (q (w 0x6bc105425980be 0x48459343c78362 0xacc2d0879b02f2 0x21c27e8511109e) (w 0x644077837b02ea 0x3bc151811081df 0x92414984fd0322 0x96402f80a302ea)) (q (w 0x1da413383f88147 0xbbc44b40ef8876 0x1d2426b8a730a16 0x1d1a088c07109e6) (w 0x13cc25e8749037e 0xa3c3a681110fbe 0x1ba40c881750512 0x1ea45b488c28223))) (q (q (w 0x4dc0c882030ada 0x6fc4ab87de837f 0x1fa437483db0222 0x6440ba87010e96) (w 0x1c2c14787868223 0x236c37141bf89ee 0x13443c041bf837e 0x1e0c2868b710816)) (q (w 0x85c10e870b0ffe 0x5d41ce84f709e6 0x9660df82890322 0x6fc12c8bab0a7d) (w 0x28c07781110322 0xa240ba803d00be 0x255c3ff41bf8fce 0x5d427b870b04b3))))) (q (q (q (q (w 0x96437142938322 0x4440c881bf0526 0xf402f80a301de 0xab4539403d82ea) (w 0x2d643c94111891a 0xa24146828f0d22 0x8743c582b30a4a 0x1e6c3d785a1042e)) (q (w 0x99c388874b0ffe 0x6440ba80ef007a 0x1fba01ec0a300be 0x13a438540ef8876) (w 0x217420b89e4837f 0x1ffc3cd85e90ace 0xafc30d42938322 0xf1c149439d857a))) (q (q (w 0x16242748777073a 0x21c3ff856b0f5e 0x6fc09b828b0492 0x28c01e80ef0322) (w 0x922149c17500be 0x3bc14981bf04b2 0x28c01e819102ea 0x99c377403d80be)) (q (w 0x28e29288f680bf 0x28a2077c0650151 0x99c4734259807a 0x11e201ec259007a) (w 0x29fc37a42598612 0xf2e29289f48527 0xd561f5835507d1 0x17c201ec03d02b9)))) (q (q (q (w 0x1e1a0aec525090e 0x20dc3ae43f98822 0x21c45c68754882f 0x10860cc8680883b) (w 0x5a222bc40d0b6d 0x7b423b44bd83f2 0x2d4c26444d18a4a 0x13dc3904511898e)) (q (w 0x14fe01e8a248a2f 0xcfc25782350c75 0x14fa2a6c525066e 0x13a4393453f84ce) (w 0xf601e87210a7e 0x19f229fc2530e4d 0x104c33e4551830a 0x16162a9883c8aab))) (q (q (w 0xcf439184910a99 0x172621985208a9b 0x1bda076c4f301d9 0x5e22f3c0ed15f2) (w 0x2c6431f45f1824e 0x61457b461d8d42 0x1cfc3528685010e 0x1594500463f8e0a)) (q (w 0x63c31746478826 0x280431f462f830a 0x1c4c3ee86b08d27 0x18bc0cb86308da3) (w 0x1c04043869a832f 0x1d4e21d87628c5f 0x23923f0c33d0c8d 0x14f425747e5830a)))))) (q (q (q (q (q (w 0x1a4e349867a8a7b 0x9a43f347e995ee 0x1a1a417c03d102b 0x17ec38148318302) (w 0xf4131882e8bf7 0x20be14d8936807b 0x20de335819d0e45 0x20ee0c8818b0cb9)) (q (w 0x21360c8819d0ca9 0x199432d87ff0ca9 0x13dc334484f8cc2 0x69449b48518cb2) (w 0x62c118862c90e3 0x1840ac487f831e 0x17441ac82c506ee 0x1ec29780030a8a))) (q (q (w 0x62c0c2865282b3 0x19540ca8672858b 0xcf446f42c5858a 0x1e2a1bbca151716) (w 0x23821bbc37709d6 0x196c043833d024e 0x1516329866b0cc2 0x17ec59e437786ee)) (q (w 0x80401e83768ba3 0x23ec119839a86ef 0x12743308a3701ce 0xcdc1198b928737) (w 0xddc1cd80870732 0xfcc100803d0a4a 0x80401e8aa1087a 0x1d5a1bbc2650552)))) (q (q (q (w 0x102c19e85210922 0x1e6c2f48443088e 0x21c57585fb02f2 0x2a8415483770e7a) (w 0xdde100803d04ca 0xe6e33083cf0e95 0x158c5008b1902b1 0x110c47585f50ade)) (q (w 0x104c27380e101c6 0x1d2c51b8af1118e 0x1c0435c872b0d02 0xcf43e84159872a) (w 0x1e6c2f48443088e 0x15140ac80870fd2 0xfce21d8201007a 0x80401e81590cc1))) (q (q (w 0x110c205899082b3 0x21c3f4879b0bd2 0xfce21d83f302b2 0x15162928b99137d) (w 0x15141e788210c59 0x29fc19b833f0f4e 0x17a453484130c8e 0xe6c04387e90f36)) (q (w 0xf457583f314ce 0xaa41bb843b0402 0xfce04387e086ef 0x2921bbc26506ed) (w 0xb141bb854584ca 0x26ea1bbc201007a 0x13822fdc43d0856 0x2baa3f0c825034a))))) (q (w 0x102c3f0482184ca 0x2d623f0c443088e 0x17a43f088258466 0x21c451181790f36) (w 0x14943808af1026e 0x88f8556 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(11,62871522110311706454532236),(17,8191327264457341853834),(30,14966702233),(31,480499473145944359174848778923432426545168),(34,1135024766727962710),(42,130857051480203),(46,1094495120404078731),(47,136899466100790),(60,29319845736439718850330655),(63,1585388571379499040),(66,12214992912),(72,11678122127),(73,1139534965237194939),(79,1360181098864492558),(81,132506118127761),(82,2031646),(90,1292568831142920221),(95,127242468005662085500534803),(96,8117414157133615882380),(116,539807147055730809612118065302),(118,1491059),(119,62870046285209169762017416),(120,37782510941182860168790047),(136,139104933011613),(140,794777152295140920940162179086),(145,123615100178952994481725446),(149,8892335060606667587738),(156,16241336398),(166,119859250954395),(167,1414228693312036890),(172,337597164577132085917034136485529664094239),(174,1085490119501545617),(186,1425454),(195,79167052046361),(203,85771571437601),(207,12886081569),(213,119859250946183),(217,11289920813158069854226),(219,1819509228529057826),(221,255045873673483133110011969546),(222,1062946280492335165),(223,12483239994),(224,10847144912192706764806),(230,1621361843598065703),(233,11585897383967863488558),(234,163831125205002),(257,1059696320886729280101571313679),(286,200118633341004),(292,991310),(294,36272091640008663909163026),(296,517249969341432039186687935647780430217282),(297,12885893184),(300,8781713148458265034890),(314,968358042658816138),(319,6936818042713054355603),(329,871582329921136333856434470944),(354,85772108308513),(355,14794739153262386675778),(361,12322888959833724805134),(362,12027736550504451858438),(366,16643981427),(368,20771459311632247167015871874968453152),(369,130857723052207),(374,1094495120404390089),(375,15906709713),(377,1094502817254269082),(384,1486237360156401674),(393,12215091228),(395,1032515439619671655611617468447),(396,7896044221049846505558),(399,130857051988138),(406,1589832795231215648),(416,79172421288017),(426,57491443542417847953778846112267059206),(428,12470512451469814947858),(431,999917329071677587),(436,8966117539350199099539),(438,8966135553199758000274),(443,76472786207777513626411055),(444,14631223386),(445,37783396411922195417628704),(446,136351656935452),(448,20771215915279992755492794126762762269),(451,9298262528114126676103),(460,29319661219454985995280398),(461,1116976276981882958),(462,2914887322415409610766),(478,63140865388219903148654454255768895554),(479,2398342459554523226126),(482,136349643120727),(483,166029410197518),(485,1017936125963354250),(494,136903761952921),(495,1085497268139327633),(499,9335174031210750632136),(503,76473745663678469447049394),(505,279803768687284828511060353053),(508,1134963187700703323),(515,990912328639144075),(522,37783211917454912755327005),(523,138552827887740),(526,1982678),(528,702614873418768417),(529,139103053766856),(538,138553297944732),(539,12987016787981636993041),(551,297140974714950986839901093940),(555,1010189298781447905144931418178),(561,13282196222757367775272),(565,1117025214578426056),(576,16174669963),(577,37480722248672668763619394),(585,1855545173246074912),(591,34156139369260888915304480),(596,1139540462124204220),(598,1085498367919333552),(606,8117418660733243310228),(616,129757540507837),(617,8855301942176215605295),(618,13724936101522781667380),(623,1117027414004564156),(624,131951059804241),(625,2398346971951317434382),(637,1445740694684819470),(648,1099011914909302966),(651,12885426231),(657,1139544861982654621),(660,14351864145614343323654),(661,3547451),(662,14499438098204019736582),(663,14647012050793696149510),(664,1747451634491129890),(665,14942159955973048975366),(666,15089733908562725388294),(667,1842027226665910306),(668,3023169),(669,1445770385861345312),(670,1032514839326225955247297888316),(671,16644571200),(674,12953509918),(675,3350797),(676,3186959),(677,3481873),(678,76472786203226629965733952),(679,3547409),(680,7084252339176946802719),(681,3186967),(682,7084252339178893434944),(684,3449113),(685,3547417),(686,1288114715712815135),(687,3416349),(688,842261101785858196),(689,3547421),(690,1292586425543950368),(694,3514655),(695,3547423),(696,307039355139028688265290203164),(697,14499591248083033849922),(698,15973564593),(699,3187015),(700,8228094636420488282251),(701,3186983),(703,3186987),(706,10293733599277256081474),(708,3481903),(710,3547439),(712,869298093920878737),(713,1071986468854644940),(714,3416379),(715,8117414157133615939729),(716,4612203982417885093917),(717,8043694750228364476572),(718,3350845),(719,3579064710499651502097),(724,3547457),(725,62871706699349633019265160),(726,65587804796810836253736992),(727,14942313105852063088706),(728,102815814008966),(729,102266595106962),(730,11678310537),(731,15052993570294320398402),(732,824256598411174023),(735,8191327264457543041159),(737,3383631),(738,29319698112943135964528654),(739,3481935),(740,76473265935729366899589276),(743,282280555275775397087943393298),(744,5801299041201998267590826514448415),(749,12765561280205473407007),(750,9298276039463033012434),(752,3514715),(754,139104396050640),(755,1982646),(760,10551803340134145040398),(761,132506722082961),(765,139103187943581),(767,8892402621749313249456),(769,119857237680263),(770,116010759078035),(771,279807093454708262015361998880),(774,4464548965583463874585),(775,71938023085115898131243178),(776,7708172360418669915138071471022162),(777,133605831188693),(778,133605831123122),(779,3449209),(780,24181431311140196295327758),(781,23879015370781403396653070),(782,86443509174609665346363424),(784,3416445),(785,106114617417881),(789,1974494),(791,102258474082319),(794,10551785325185745502233),(799,86446239720617422464172079),(803,29319808793381737081315342),(811,9335174031209609765079),(827,6493974576207536177288),(836,96723363809133160428855328),(841,47524322875165184820519540624801914894),(842,34155733486838174628306976),(843,4612208486566060326944),(869,999917328870719511),(870,1094478076094898330),(872,86447494099196842124509198),(873,117660630597718),(875,626472924476854018960980017339),(876,139104597450940),(877,12617998514),(880,104575478007447634317598735),(885,9335043381186522202257),(937,122609975738458),(970,1099011913835569335),(971,12322934001327489499206),(972,14832836817),(973,3383583),(974,2629919),(975,1445673074652561430),(976,136349643227225),(977,1445681871819456526),(978,1292568831210160160),(979,1117024659184681049),(980,10551947470165694996502),(981,708176663915671775896394014742),(982,238048629882912),(983,157784281055264),(984,9298276039462093471922),(985,837722313356206107),(986,119311441690777),(987,3383599),(988,12986944725439260139551),(989,2892063),(990,29319698112917294823948302),(991,3383611),(992,9039904513446752436424),(993,1080943082252017745),(994,119311240405195),(995,1071959527396786318),(996,124259780747418),(997,9335137990867450216649),(998,103366643761179),(999,1441214007527989280),(1000,8855419025868775497821),(1001,14206428078128464511811598),(1002,10552217703737335218207),(1003,8191322754810400415879),(1004,1753209),(1005,2031830),(1006,10551947470165694996494),(1007,86441775180659589822799886),(1008,871586261070304775251123961888),(1009,16644751542),(1010,10551974491763392094230),(1011,2031798),(1012,5801308944722312600155028415832078),(1013,226503757791264),(1014,1094477525801844870),(1015,14630723674),(1016,999917328803635350),(1017,14027382918),(1018,129754184671371),(1019,2028466290842674116885172300431366),(1020,1364608281359892494),(1021,10551974489564368805902),(1022,2629947),(1023,86441553765684210439553055),(1024,999917878961684551),(1025,1139547611231568050),(1026,1139543212849643722),(1027,19647258394216945615552526),(1028,133051376934940),(1029,10551929462364255281166),(1030,37783211944482009084559392),(1031,1121530463808848073),(1032,3514721),(1033,2892097),(1034,12953501849),(1035,2744623),(1036,133603280773303),(1037,3383643),(1038,2892123),(1039,1562782060006162458),(1040,139101174456503),(1041,247613398103517356856889901090),(1042,9335137999662066663581),(1043,1094495120471548102),(1044,29319845722916825407553568),(1045,103366643802259),(1046,138555109851260),(1047,106115422748817),(1048,702614320642777105),(1049,106115489980576),(1050,139101174358176),(1051,8855301930079440609313),(1052,9335052420824927125704),(1053,864774697848676383),(1054,14315123807345938333762),(1055,136353804664890),(1056,16644751390),(1057,16643448862),(1058,2398346963154150572046),(1059,8781496958632311775366),(1060,2892079),(1061,129755929600175),(1062,83569393803297),(1063,86446239720615220084998168),(1064,12215058456),(1065,16644489312),(1066,19647258394225192422604814),(1067,2892111),(1068,1139547611030290645),(1069,29319845686895725640941582),(1070,3416411),(1071,1139547611231748312),(1072,2744607),(1073,1292577078822617102),(1074,132504104698016),(1075,19647258389713345988182033),(1076,837755299443515453),(1077,2398292919958622093326),(1078,981870487116439579),(1079,1117025214712873136),(1080,106115489833105),(1081,102265051201563),(1082,8892402621749917253808),(1083,3481969),(1084,1914091971019407408),(1085,138553096110173),(1086,15973564605),(1087,7121240433155325042719),(1088,6936818045460759527558),(1089,7121163874714264961163),(1090,247607957051741242705001398278),(1091,63144820767615710193695396619493015584),(1092,19647258394225192691040270),(1093,130857051578507),(1094,139104396001450),(1095,2821347835212334656847945079967529840834510879),(1096,130854568714382),(1097,130853629116558),(1098,1139544860908855483),(1100,1094495120404332698),(1101,999917328870465671),(1102,8191349782456284315798),(1103,991328),(1104,121510196502728),(1105,76171514204260216671379655),(1106,16980541628),(1107,1121530463741739208),(1108,824256600021844102),(1109,1094477526070509718),(1110,1094477526070542490),(1111,139104060383445),(1112,1589803657770450970),(1113,12550815898),(1114,133603213631642),(1115,8966117539351138853014),(1116,999917328870269063),(1117,1032515441575152628765896966170),(1118,999917328870744214),(1120,118209782145162),(1121,226503757889568),(1122,1292586425544015904),(1123,29319808829410534100279318),(1124,999919527894032538),(1125,10551929440923711389721),(1126,1094498968359362743),(1127,2842911),(1128,134156726722611),(1130,16980541660),(1131,1441220604597633053),(1132,13355909257),(1134,27808651491856696322809878),(1136,29319698112917294823981070),(1137,34155069322960886986653713),(1138,10551803340134145040406),(1139,2031712),(1140,1562802403186245664),(1141,29319845736440270149648410),(1142,7464753750029482054391912708300814),(1143,1099011914909311159),(1145,1589814654229102662),(1146,29319698112943136233275424),(1148,9335174027361318961352),(1149,29319698112917294823981078),(1150,13577312604388730871887),(1151,8191340772507713495179),(1152,8966135553747701547142),(1153,1094477526070411403),(1154,8191340768109532520602),(1156,995415378108162204),(1157,18777373889419200718953653516160606242),(1158,98416425255046),(1159,1873550777474809888),(1160,15973761226),(1161,7969961829224554872966),(1162,65289927305007555733962886),(1163,16644980823),(1164,9187577559523492823249),(1165,1012731670370424791560173666336),(1166,999917878962176200),(1167,1589788262728417302),(1168,1589839392300859421),(1169,999917878962176135),(1170,1288114707726852110),(1171,4612122915974116802589),(1172,34155069322960336895287313),(1173,130857723248715),(1174,111225344855148633803726895),(1175,10551893412126692425745),(1176,1562802403186180128),(1177,240188176272891670370858786847),(1178,121510599155912),(1180,29319845686895725909377038),(1181,235299850911776),(1182,1062973770632085643),(1183,1139547611231781084),(1184,1094495118525128843),(1186,3579082724901046706193),(1187,1022605575802674515217025196046),(1188,24181431293125797785845774),(1190,309514329630174497402702397472),(1191,14967062615),(1192,1292601820317581404),(1193,130855642677435),(1194,1085498366040080493),(1195,157784281153568),(1196,132507124760752),(1198,999917878962077719),(1199,8781442908838840983698),(1201,1094495670428696791),(1202,8966117537701804040339),(1203,4169432579004432777248),(1204,12765709898993713274909),(1205,73146875099735434166681735),(1206,29319808829428677921341469),(1207,139103053611165),(1209,1441205211435073561),(1210,599230082440865976838977642696),(1211,1558361475721682970),(1212,1085498367919333575),(1214,8892402627796627103889),(1215,1139544311555875029),(1216,8191327264457341984921),(1217,139104060407965),(1218,1121529913046393045),(1219,139104395927756),(1220,37783211944482009621430304),(1221,1445708812874612768),(1222,3579082729848245288992),(1223,132505379938449),(1225,29319845686869884500394006),(1226,139104395927753),(1227,1094495120403939467),(1228,626471110903657156280055333052),(1229,6369280803736230665563365718851643),(1231,12953542810),(1232,121510733349021),(1233,8892402629995650359441),(1234,8929061901822569136274),(1235,120410751983816),(1236,9187564047073665220753),(1237,136903762043084),(1238,139104194625738),(1239,1441220604597854240),(1240,11806479192865622065184),(1241,16980345019),(1243,1089974476467519658),(1244,194068164771872),(1245,16980344989),(1246,1121529913046409394),(1248,1094477525197996179),(1249,871585959133831136440144814112),(1250,599230082440861471039386992786),(1251,12765561280206010277917),(1252,846779546028163211),(1253,819708462857895969),(1254,16241336416),(1255,102816284008602),(1256,309514329630138468605683433504),(1257,14020088505352482938909),(1258,1071953480082661515),(1259,102265051635847),(1260,123615100291544634567647238),(1261,1441220604597805088),(1262,117269494144196338226946082),(1263,6977446036167375821851960610578439),(1264,122407096840658888262115334),(1265,1441187618846318624),(1266,122105197422654854925770786),(1267,29319808829438021958082586),(1268,133605831155925),(1269,7453272820385374634123),(1270,103366643802266),(1271,1085498363825438862),(1272,999920078253801619),(1275,106113610784913),(1276,62871485144761566481203340),(1277,70427603630808318149271692),(1278,1080963972637270070),(1279,103366643761299),(1280,10551947455322220896270),(1281,114912589840528),(1282,73450582456316567458594962),(1283,999917328870326415),(1284,999917328870326406),(1285,8191340775253002576006),(1286,1094498968963571890),(1287,8043465016613079097377),(1288,73146875099734884410867846),(1289,9335151499467107565724),(1291,1049460773398061206),(1294,2068969203979630533421375311396870),(1295,9187564047075276095689),(1296,16107880560),(1297,9664061455),(1298,12886392896),(1299,1491022),(1300,1491040),(1301,16107618416),(1302,702630267789516861),(1303,62871706577752443885592712),(1304,16174891183),(1305,1753118),(1306,1753270),(1307,102265051004955),(1308,12214657102),(1309,12987070831177165439005),(1310,19647073926776208520060942),(1311,16175087791),(1312,119861130215514),(1313,62871226962395530910769183),(1314,1490974),(1315,16912924796),(1316,12322934001327489499150),(1317,1071980968678867098),(1318,105557411618831),(1319,8781496958631842013354),(1320,1071960077957988527),(1321,139104865894587),(1322,864753254150823951),(1323,130857051758762),(1324,1085463728873496722),(1325,1135043461848514738),(1326,1085464278964977830),(1327,1139543759182545066),(1328,995415378779332754),(1330,1134992874514653275),(1331,9150287705671201398812),(1332,9150566928848098377817),(1334,8966117537147685855366),(1335,968374537145409671),(1336,1135026963334570077),(1337,1139547611231781052),(1338,8966104026349072146571),(1339,102816082608270),(1341,999920078253432971),(1342,117112015749264),(1343,12987016787981905813536),(1344,65289410570967669760229521),(1345,65289410719586457463455889),(1346,942110),(1347,132506990543024),(1349,1085498367919390922),(1350,132506990485680),(1352,914332989407846546),(1353,6936682921528617173085),(1354,8191345281055680061597),(1355,1135026959375114270),(1356,120410147537030),(1358,139104060145757),(1359,106115422830746),(1360,136353804386393),(1361,684613670324084766),(1362,134704335896755),(1363,1049460773465284818),(1364,1818799),(1365,1089954680358510679),(1366,991262),(1368,100059182391311),(1369,1491031),(1370,100059182276625),(1371,12987016787981637378080),(1372,1134986279256858705),(1374,119860794843274),(1375,8191327264457475932294),(1376,824254950284607626),(1377,981870491076845706),(1378,132502963740838),(1379,128103306305670),(1380,846779546229465235),(1381,9298276039463032807607),(1382,15973703895),(1384,139104127246514),(1385,56826413428426639160983694),(1386,138554908754131),(1387,819684821075894287),(1388,8966117539351138852999),(1389,1012654900665982928595003260938),(1390,999919527893885067),(1391,1085463728873414798),(1392,102815746990234),(1393,8781492448434473541767),(1394,133056746307754),(1395,1094478076094898346),(1396,842270998262898835),(1398,1117012018828206232),(1399,124258371362986),(1400,122609975640142),(1401,1139543212849332400),(1402,981870484633411611),(1403,86446239585456102966550542),(1405,85768014356507),(1408,1094495120403939478),(1409,279803768724178316658479456278),(1410,12322780866295170981919),(1411,52780920479773),(1412,139104529899703),(1413,6442835983),(1414,1071960626908446886),(1415,11806425149670160719904),(1416,1441187618913247257),(1417,10588994098295986184221),(1418,5111707026057354508643886771110033),(1419,4422080329850899015947756206391432),(1422,117660629778465),(1423,123617277192009961460531234),(1424,15237519564973598654478),(1425,11143175525098584399910),(1426,123315045737123898500644930),(1428,1071980970826350731),(1430,15906332826),(1431,710651031360953757292124667930),(1432,1288112508703596570),(1433,14362787926),(1434,12987070831177367158816),(1435,963823652342865937),(1436,20771215915288153484462596383238602758),(1437,7895909093815544946774),(1440,37783396411922745173442592),(1441,117570471193471488694116358),(1444,117660697673881),(1446,106390084321065885076029457),(1450,309514329630138465305336471574),(1451,3579082725450198679584),(1453,794833976715789493584905240608),(1454,626454483561325360477209231392),(1457,8781469930986696687759),(1461,12765583798204147130397),(1463,139104933011676),(1464,1139547611231649980),(1465,1360184397399408654),(1466,139104395854000),(1468,8458542304514273450104985848602655),(1470,14955417426364607916704153666395979791),(1471,1121528814340046993),(1472,106393515469506790379749393),(1474,1071952929991303310),(1475,76170554748372457272647767),(1476,10551893420373096783894),(1477,86441406191725022686732313),(1481,1139543212849496240),(1486,136128068075627420567365118791552516448262),(1487,9335151509913206481083),(1490,16980074650),(1494,9298140877039728304144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569983,get4 s2569983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225e31c87ff0c85 0x82423081af1439 0x1d92230c21f094a 0x118245fc70d0ffe) (w 0x4dc388446189d2 0x225c45f84610ed2 0x3840718049057e 0x213c0bd81790662)) (q (w 0x16342b785c310ee 0x13842fa85e90bde 0x80401e88710fc2 0x223c21d80870556) (w 0x149441244618bf6 0x118623087e18556 0x1ffc412c3cf0e21 0x223e534839b109e))) (q (q (w 0x29fc17d840b1359 0x1f8427087a70662 0xe6c155852510e2 0x15ac3cd85c70bd2) (w 0x11841cd8087111e 0x9942fd843b1042 0xddc100803d04aa 0x193c1e7862c88c3)) (q (w 0x110c222839b067e 0x5f443f82ba8bf7 0xaac100803d08c2 0x18c21bbc54506ee) (w 0x5f40cd82bb0462 0x1f745d286fc88c3 0x1c64090843b0e36 0x17d42b78b8b02f2)))) (q (q (q (w 0x111420589ba8fc3 0x20ec32e854d0fc2 0x1c62410c201007a 0x208438b48d38876) (w 0x20861bb869d149a 0x111c38d83c311a5 0x19742a686470fc2 0x19f4100803d1076)) (q (w 0x1a7438b8a4d1042 0xbc04e437786ee 0x150c2de806305aa 0xbf429485350c72) (w 0x38c09a887109d2 0x1c44198833301c2 0x5ec0bc86b50dfe 0x54c05287ff010e))) (q (q (w 0x170c2fa854f0ade 0x21c4318454d8bd2 0x1f8443888968fc3 0x17d42b7854d067e) (w 0x21c45d6454d87c6 0xf8c2238443067e 0x15342b7884e8fc3 0xf43f0854d8bea)) (q (w 0x1d32410c3e30402 0x1e6c2f484430822 0x208438088710c3a 0x1532410c3e3129e) (w 0x15361f18201007a 0x213e33883cf0f25 0x1044438854d0bf5 0x20841e2839b109e))))) (q (q (q (q (w 0xf161328201007a 0x17d42b787ff0149 0x1a6c31786928a9b 0x15340ac86a08d27) (w 0x15bc1f1843d0d26 0xf8c43d84430bea 0x15342b7869282b3 0x2922a6c3e30bea)) (q (w 0x1454314856f111e 0x208653383e30522 0x1e9a412c8250cb5 0x29fc23f83371346) (w 0x153441085fb088a 0xf4412839b0a4a 0x80401e884f0402 0x5660ac83e310f6))) (q (q (w 0x2721e2c265078a 0xb0c017806380c6 0xccc2de854305aa 0x38c19f89d90a52) (w 0x225c017c12f0266 0x21c4274817902f6 0x19943978769010e 0x80401e86a50d7a)) (q (w 0x17d42a7856f02a6 0x190204ec5e90b86 0x13a40bc817b005e 0x1cb43ad808710e2) (w 0x10ec35186630d76 0x54c100803d013a 0x170c2fa854f0ade 0x2bc439e402f8bd2)))) (q (q (q (w 0x54e4388642813b 0x54c21d88710c81 0x20fc21d870482a7 0x54c19f8447005e) (w 0x2e2c337402f813a 0x15bc1ca84eb1082 0x288c0bd41538bea 0x1a8433080e710e2)) (q (w 0xb0e2fa856f02a6 0x21c4270823312b1 0xbc1618447066e 0x994100803d0a4a) (w 0x10ec534402f878a 0x174435142c39542 0x150e04e863f0876 0x21ec21d8b3b0eb9))) (q (q (w 0x17d42b785428a9b 0x232a2a1c54d0886 0x54c3508661146e 0xb0c2a185f50ade) (w 0x1a420a9c201007a 0xe54275882d083e 0x16f6051878c8a9f 0x1746340841f0e99)) (q (w 0x54c35dc54f0885 0xf14161802f0a86 0xbe1328201007a 0xaec43f84610ca9) (w 0xf401783c582fa 0x104455c402f8402 0x1902230c4470886 0x27419f86430876)))))) (q (q (q (q (q (w 0x1d3435c803e9043 0x17d42b787ff0d02 0x20962708446807f 0x20b62fd8411109d) (w 0x10f40a182330255 0x209441083951386 0x4ae223833704ca 0x4ac438854f0a99)) (q (w 0x80401e82c30886 0x1182095c265005e 0x1f843a64461905a 0x15362218a650822) (w 0x180c4ff8ac7162d 0x12bc59681f103fa 0x1e9c118833712fa 0xe6c5328a7f088a))) (q (q (w 0xf8c230854d10e2 0x80401e85250256 0x1d2a095c265005e 0x5e405241398272) (w 0x9942b7899f0242 0x288c017812b0bea 0x39c04e454d90e2 0x5e40bb80870cc2)) (q (w 0x1a9421d8840813b 0xf44cf8121013a 0x17d4132856f0402 0x202204ec02f0256) (w 0x48434882830482 0x13922a7c1791402 0x139c3ca835906e2 0x174c1a9874b0272)))) (q (q (q (w 0x231c4b480e10a6a 0x198435c872b0736 0x1ec04086810e9a 0x80401e854f010e) (w 0xf8c21e80a5072a 0x206c2b7854d013a 0x4ac2fa82650bd2 0x80401e83c5005e)) (q (w 0xb0c35d8542805f 0x564100803d02a6 0xbc132829b054e 0x1ec15382c480f7) (w 0xbe0178201007a 0xe6c03dc33d0f4d 0x1952040c443088a 0x18b204ec18f0336))) (q (q (w 0x27604e86310316 0x4ae3ae84f50f0d 0x1a3209cc3c30cd1 0x1d2a0a9c66b032a) (w 0x13d439041598492 0x11621d80450337 0x17d42b787ff0e2d 0x11438d84110886)) (q (w 0x1a7441d86fd0e52 0x18ea022c201007a 0xcdc19f87230146 0x17a4124c44514fe) (w 0x1c5c20887ff0f36 0xf0c38c843b0e36 0x1ca437e865d008a 0x80401e869d1076))))) (q (q (q (q (w 0x2e2a022c377005e 0x1c6438b83c3118a 0x1a7441d865d0876 0x5b21e2c201007a) (w 0xa0c1428b8703de 0x10ec15081430e32 0x104420f871b0cfa 0x7022a1c7290816)) (q (w 0x81c10584ef0396 0x15f412081d10e4a 0x14b41508283050a 0x38c33e8121026a) (w 0x5ec50081790172 0x110c2fa858d0ade 0x1c6c38a86b704aa 0xf432e883b0a86))) (q (q (w 0x72e1bb802f0402 0x1fdc2db83390661 0x2e407181350a6a 0x15bc2e1817b02f2) (w 0xf3412485f50bd2 0x1c5c52681cb0792 0x20ec2a183c50e36 0x80401e865d0d3a)) (q (w 0xbc38f87150d6e 0x372017c04506ee 0x1160b3816d0722 0x72e118823309c1) (w 0x92613283950fb5 0x2062141c4731199 0x7445543778536 0xabc017862a878b)))) (q (q (q (w 0x5dc3dd80808a87 0x10241ff81210816 0x153e16587c08a9b 0x11c4272838f07fd) (w 0xffa2beca5b0996 0xf844d089e908e2 0xecc50489d705ae 0x15f412e8b010772)) (q (w 0x9943ed83630a4e 0x153e2a784e48afb 0x40c157802f0af9 0xc660d283188afb) (w 0x17a453f862b0ead 0x1cf420887ff0f36 0x18b63a7875d0e06 0x15bc34987a90c7d))) (q (q (w 0x1aee43d80810bea 0x1a40ff82b902e1 0x4844c94703854e 0x102c15c81cb02ce) (w 0xa9c034870303fe 0x22a400580df0d76 0x87c45f41cb8402 0x16342b78209112e)) (q (w 0x13840ac84470bea 0x1b8431f42b99446 0x17a42b7881b0fd2 0x21ec35d80810bea) (w 0xae40d28b148d77 0x6e401383b70776 0x72c0d580fd04c2 0x296c239846d054e))))))) (q (q (q (q (q (q (w 0x37424b82af005e 0x111c2308a688397 0x13840bc879b0bd2 0x5c409081a51446) (w 0xca449e46e182de 0x1a40f086e10862 0xc2423d4703854e 0x1c7e0f7806f03fa)) (q (w 0x5642f483e1128d 0x2041648a2309c2 0x59c2058431034a 0x1c0c0a8871f0dc2) (w 0x72c262825d054e 0xd9c1ae80dd0d76 0x99424b810306a6 0xbc124862d0a4e))) (q (q (w 0x72e0c5857d055e 0x288c27085c502b1 0x1a4c01f863e8dc3 0x20416085f50ade) (w 0x2ac035887b0d76 0xd3c37080970462 0x23641dd83e1059a 0xee41d982d105ae)) (q (w 0x132c12e8a09140e 0x125c13281cb0a9e 0x9242be862d0206 0xabc01785270316) (w 0x1dac5348b80807f 0x72e2fd8461175a 0x1c42230c6d10ed5 0x1daa2a7c70b09d2)))) (q (q (q (w 0x1e2a2bec713026e 0x111c21b87c309d2 0x18b619184308bf7 0xeda349c1a513ed) (w 0xbd601b88d905ea 0x1e0a01fc377007d 0x193a35dc4e709d2 0x17ec3e186d189d2)) (q (w 0x17ee3cd85e9088e 0x1b863a4833f0c99 0x1876380861d0e7d 0x1df43c983810d21) (w 0x1c0e38887390d8a 0xb7635d82dd0f1d 0x18144d280271421 0x1ef2302c3b3076e))) (q (q (w 0x1d5c39e8087067a 0x1d3e27787808e3f 0x1d5e3a284ef0e91 0xfc3e0c26505b9) (w 0x18bc09b873e807f 0x1f860bd8177010e 0x1fa634588c70ec5 0xd8c50684710a99)) (q (w 0xaa4236852088e3 0x122c15485208a9b 0xe941d682f9059e 0xcdc2a684cd0c2a) (w 0x110c223802b0816 0x1e6c2ac85e90216 0x1c7c23887e10ad2 0x119c06f818b0206))))) (q (q (q (q (w 0x150c124826504ba 0xfc157802f0a4e 0x92615488a48057 0x1e2c3b483f30d21) (w 0x2bb41dc42f98e96 0x108c4dd43a58766 0xee458082e713ae 0xeb61b18a090766)) (q (w 0xaa424686930b91 0xae401183e10592 0x22a40dc8005004e 0xabc01783ad04c2) (w 0x2a9412442b98402 0xac081835d0572 0x150c13287db007e 0x22bc1f042b98316))) (q (q (w 0xecc1dc82e7091a 0xbc08187db0572 0x994015803f055e 0x2c0c2468a9c8057) (w 0x9943d3839b0552 0x218c44742b981be 0xedc043833d05a2 0x1e9c550839b075a)) (q (w 0xac15c83bb04ca 0x62c08182af005e 0xae3e08543007e 0x99452942b986ee) (w 0xae15c803f0056 0xfe25284510665 0x9da015c02b0a89 0x4a438242b995f6)))) (q (q (q (w 0xcca1cdc67b06ef 0x16342e1820908aa 0x19a21d6c6090c02 0x3e43ed43f389d2) (w 0x11c601381c688cf 0x19ba2a1ca23040d 0xac131826507e6 0x1d6c1dd88268057)) (q (w 0xccc169844705a2 0x15ac3cd85c70bd2 0xbe4043833d02f2 0x6143c587850e96) (w 0x4fc54f42d38d22 0x1fe410342f983ba 0x1516277866887e7 0x153634584f50d05))) (q (q (w 0x17263b184e90ed1 0x29c05682f1006d 0x1c7e153886485e3 0x134a3d3c43b15b1) (w 0xc6436944d38402 0x1f060638ac88633 0x219a241c44d0905 0x6141c047f9831a)) (q (w 0x202624d8ae28703 0x191a410c199124d 0xcfc1984647830a 0x20b61658a7c904b) (w 0x20fe45c80211389 0x2392420c12d13cd 0x27343b9484f81ce 0x1d40c08a0090c7)))))) (q (q (q (q (q (w 0x1ab432687670d1e 0x191441886a68303 0x126c23b4197832e 0xa9c41948318892) (w 0x219655481749067 0x2572433c17f0d0d 0x116c411487185a2 0x1c0c3b9445b88ba)) (q (w 0x1c0e1b1840288bb 0x227a411c02b10c9 0x21fe55481750056 0x271a447c1db0421) (w 0x1efc40d827711a2 0x22962748780912f 0x126c0ba802b0ee5 0xffa43fc87f0a4e))) (q (q (w 0x15bc3ea48af86c6 0x18e403a8a008fab 0x238a45fc7050cf6 0x239434548c5826e) (w 0x22fc34d48c78d52 0x234e0a08996917f 0x174108895f14e9 0x132c1c683a491b7)) (q (w 0xd9c4b2824301f6 0x20ec426869c91bf 0x81452a820a909b 0x1bf40ce865a91c7) (w 0x23de0e388aa91e3 0x241e11f80fb1151 0x17d42b781770149 0x51c09f8a710886)))) (q (q (q (w 0x249e00589030242 0x249c49bc4e90f41 0x126c46f88a901be 0xb742938241109a) (w 0x2ada493c7db10fe 0x25cc2d387451022 0x1c843c08669051e 0x21fc2a784e90f0e)) (q (w 0x24dc43f884d124e 0x24de0c88aac924f 0x149c24d846711ed 0x2822233c92705ba) (w 0x1e1c4a6876306c6 0x1f642a784e901f2 0x24dc43f8253043a 0xb740ba887f04a6))) (q (q (w 0x2294554892708ce 0x1d8c2088696927b 0x153c27484ff051e 0x251e27487869287) (w 0xd8c12989371286 0xf0436980f90766 0x119c16e893d0776 0x2bba233c87f124e)) (q (w 0xa8c142492780b6 0x250e19e8716927b 0x252e0f182a315cd 0x2a4a0eec1dd1279) (w 0xcf43a240d381a6 0x253648387da927b 0x110c29a834508ad 0x115e1e780e1088e))))) (q (q (q (q (w 0x5d449e832d088d 0x129429c87ce865b 0x24f44a7c21d0a02 0x21fc12984e9065a) (w 0x24dc129432d82ea 0xcb643f832d126f 0x1b4a2a8c5510d39 0x256e1dd83c10766)) (q (w 0x20f2196c32d1149 0xa24069495d8a92 0x19415981090886 0x17ec2ac85a10bd2) (w 0x5dc33485690f36 0x34e06f80f90fd2 0x3cc1b881030749 0xc2e9855706b2))) (q (q (w 0x1f7400880bb0a6a 0x17d41a9856f0f52 0x2ee09b844311d6 0x16842db89e31235) (w 0x5dc47d879b068a 0x278c26a850286b3 0x20f42d4861708be 0x14a42fa85ed0c16)) (q (w 0xd6407080e308ae 0x6843754359826e 0x117e0bb85fb08af 0x115e11184570c91) (w 0xcf41a2895d0111 0x169c4088447086e 0x8040088457056e 0x13a43bb87330076)))) (q (q (q (w 0x168422b82b6868b 0x117c1a287dd0f36 0x103434583590cd2 0x2ec205840f0826) (w 0x9543b1813701a6 0x139c3ec803b0a1a 0x1ddc39986bf09d6 0x21a430640bb89d2)) (q (w 0x3e4205842b0cd2 0x34e1b18b010806 0x4404485490a61 0x29fc11182210516) (w 0xadc15987a90fba 0x206c2d4856f0bd2 0x4609b83e90bc6 0x104c345845712cd))) (q (q (w 0xd4c008840b087e 0x14043d080f912b6 0x1ddc06987630176 0x153c27480a50d7e) (w 0x21fc12987d90d76 0x460ee803b0402 0x22624d81e71651 0x46196801108cd)) (q (w 0x257a05dc94b05b9 0x16a415b82170936 0x2b2069c4470bea 0x19240d082d90fe2) (w 0x259c0a682170446 0xedc35d850106c6 0x1e8436980f90766 0x24f406983bb0782)))))))) (q (q (q (q (q (q (q (w 0x21fc05d825309d2 0x13c004832d08ce 0x46008805900a6 0x34205dc35d0995) (w 0xd9c4b288df022e 0x1f6c07d86bb0486 0x94e0d0816681a7 0x34e00880d30015)) (q (w 0x1f6a196c5550e35 0x2c06680c51412 0x460698011068b 0x34e0cc81910ce5) (w 0x64435043598aa2 0x10ac20143c18e2e 0x1c840c886a8886f 0x4443f893688af))) (q (q (w 0x240c16e4011914a 0x117c4a6800a88bf 0x21dc2e3803e88bf 0xcf43ff80870ad6) (w 0x1c4410e86af0e96 0x117c3b487850dbe 0x443c5887f0e4e 0xfe3ed82dd132e)) (q (w 0x25b434880d911bd 0x2c041dd80d10ed2 0x3ec4b2824306ce 0xfc00587db05ba) (w 0x1b7c10e845f0e22 0x21fc00887270f16 0x78c45682dc807f 0x75c4e0445f807e)))) (q (q (q (w 0xfc22f800b05ba 0x1294145845a88bf 0x2822145c877056a 0x17a406f881b12ee) (w 0x116e19e8a7f1326 0xd4c1f682fb13d5 0x193c40d8a0900ca 0x23ec2cf85e901be)) (q (w 0x15aa233c74b088e 0xa2e3cd85a10516 0x13561e689e31215 0x6841db87f30159) (w 0x19426a866f01f2 0xa2c10b82230c9e 0x1ce4362879b0b42 0x1d2c19e87850efa))) (q (q (w 0x3841e844d58776 0x15cc2db85d70a6a 0x20c1db82d905b6 0x13543d587dd01be) (w 0x1ce436284670776 0xec43f87270efa 0x103c19e878509ea 0x116c2098691081a)) (q (w 0xfc357874b026e 0x1e2c22f87110fb6 0xa2a233c0110ed2 0x22c3ee864f0446) (w 0x103c206846700e2 0x1d2c19e813708b6 0x1df439c86c50ed2 0x21fc39387850f16))))) (q (q (q (q (w 0x1f6c357845f0e22 0x1a4201fc011007e 0x265c01f445f8856 0x9ba01fc7db05ba) (w 0xd9c4b280d1022e 0x1f6c16e80fb0486 0xfe43f803f0016 0x1d2a233c49b13a9)) (q (w 0x104c3ed84d588b6 0x51c35786910ed2 0x484008878b027e 0x135435744eb807e) (w 0x1e2c01f87db0242 0x1ffa26ac0110ed2 0x8743a5833d0516 0x1c443be87390d8a))) (q (q (w 0x842145c6af0ed2 0xa2c36f849b0aea 0x1da426a840d081e 0x164029805b0f0a) (w 0x21fc393803f09d6 0xb72145c0110f16 0x2aa436f42d385a6 0xa2c0a086af05a6)) (q (w 0xd1401f81210022 0x644357403f807e 0x44393803f0517 0xe0c55f401190fe) (w 0x2b201fc36f0596 0xfc50442d38342 0xd161478b40807f 0xc221c1c62b0021)))) (q (q (q (w 0x272444044d5863a 0x1c841a2878689d7 0x19f21a2c54f09d2 0x1d8a280c729083e) (w 0xfe6274834507f2 0x140e06580cd0999 0x186a286c38b1239 0x115423c853185f6)) (q (w 0x21c103820903a2 0x154607d8b008a93 0x2b922aac027076d 0x20fa247c1df091e) (w 0x136c05d45d3800e 0x90c1b384cc8177 0x175e07d8a0a89b7 0xeda2f6c2e50761))) (q (q (w 0xfa22fdc021003a 0x1836467860b826e 0x20b431646178f52 0x199c0c386a68c5b) (w 0xf043a0409d813a 0xf060c8871a830f 0x1a9235dc5e11275 0x8ac05643c18782)) (q (w 0x19740bf869c815b 0x624329417f8cfa 0x194e507871a8457 0x19f658880e50f3d) (w 0x10c236fc14f1175 0x221a375c2c90596 0x17d42f585a90c42 0x190c147833f088a)))))) (q (q (q (q (q (w 0x1e7e578875f0e36 0x111410b853d0bd5 0x1a84318833f13a2 0x132a29ec28f0d4e) (w 0xe141c7852b029e 0xca428a84310c52 0x1b7a0a7c40b08fe 0x1b7e2d085a30f7e)) (q (w 0x53c25782171362 0x102c316853d026e 0xc24518453d851e 0x8bc315815d13aa) (w 0x125c4ac415d892e 0x17d42d489ae8f57 0xcdc3f9c4450fd3 0x102c35382350f56))) (q (q (w 0x1ffa41fc4970a7a 0x26c40ba85a10f36 0xb82440c217045e 0x22043a087430e56) (w 0x26ba170c49d042e 0x132c11c82770ffa 0xc8c2188385071e 0x4dc0a782e1095e)) (q (w 0xa3c24b853d107e 0x57401e8526829f 0x67c24b86a7109a 0x17c3b942e1829e) (w 0x1db433384e909ee 0x53c17081910312 0xcfc2b2892e80bf 0xd4c42e860a829f)))) (q (q (q (w 0xbc3ff891d0ace 0x13dc372815d02ea 0x1bac205814f0c76 0x4dc390871d0e2e) (w 0x1b92170c05f0d3a 0x13a439384f704ce 0x1c7439082e1109a 0x1e7c315405f80be)) (q (w 0xf0424b840b0c5a 0x17fa170c05f0ebe 0x14ec051453d8646 0x10c41c2891d135e) (w 0xf0417082350a7a 0x102c02f875f0e36 0x182a02fc4970dd6 0x1ffa170c137103e))) (q (q (w 0xca4235453b8c1a 0x1a4c41645ff8646 0x8cc29e84310f56 0x17e24b805f086a) (w 0x183618e85750a79 0x1db413284f70ddd 0x1d141328a388c5b 0x13dc13286368e87)) (q (w 0x53c38f81a50c92 0x1c7a3cfc1370816 0x244a3cfc79f02fa 0x27ea3d5c007018e) (w 0x8dc0d284b304d2 0x8de19583290646 0x1ff613284f70dd9 0xd4c19b85bd1239))))) (q (q (q (q (w 0x21742f4860b088a 0x5d43ff85670f36 0x6440a7865102ba 0x1bac24e840b0e52) (w 0x1ac409b874d0eea 0x91a0aec05f0ed6 0x251c3c9449d8f56 0x10d2416c05f103f)) (q (w 0x1dac3a687750f3e 0x20b40ae805f0d62 0x132c132849c80bf 0xfe20aec385071e) (w 0x9c4274876d08ae 0x6442f58a7e87f3 0x1e2c39386af062e 0x102c1fc87730e96))) (q (q (w 0x53c32443f980be 0x20cc24ec17d034a 0x1e7e3b6802b02ea 0x5f40d2814f0c9d) (w 0x1dcc01581751066 0x29409b879f09d2 0xfe421a87e702b2 0x16ca1fcc5c90816)) (q (w 0x1b7c4d745b3818e 0x61c147882d826e 0x20fe20587170d42 0x238c10e84530949) (w 0x126c0e8833d02ea 0x11ec35486ab0d4e 0xd4c25f860b1222 0x99c42648818816)))) (q (q (q (w 0x1aac353888794fe 0x74413c8137148a 0x220448e852508f2 0x14ac40d88771022) (w 0x189c194831d0b1a 0x10c4314861f0c4a 0x1bac267838f0a26 0x102c02f83f9107e)) (q (w 0x17c37583f9114e 0x189c408888684f3 0x229c20584cf0a26 0x1c8438e84f70dca) (w 0x1bac1fc82790e46 0x29fa13cc05f107e 0x206c2f482671076 0x189620583530c16))) (q (q (w 0x130453781e71229 0xbc23c847502ea 0xc74312891d0a4a 0x1bac1c784310652) (w 0x229c38e805f0e46 0x1a7439084f70dca 0x1bac41f8279051e 0x2de213cc3f900be)) (q (w 0x189e2b386258b2a 0x18a60c580e51605 0x20ee3a0802b144d 0x1a9c27b802b0d31) (w 0x5f429d883f8d52 0x2dcc15d453b9076 0x21c2f182890b1a 0x14ec41f860b05c2))))))) (q (q (q (q (q (q (w 0x74424d81751076 0xd4c25f847b08ea 0xaea170c8a7123a 0x291229dc2a70aea) (w 0x13dc31b483b84ca 0x4dc514849d029e 0x99424ec1a502fa 0x1d0c41d853b0816)) (q (w 0xca418e82e10a4a 0x10d4375815d059e 0x9e402f82710816 0x133c406415d87f2) (w 0x1d7c19e88a70782 0x102c38d828f0dd6 0x5743b2873f07f2 0x1ff43b1427980be))) (q (q (w 0x5761fc827902ba 0x9e60c889310bb5 0xcf41a989330d61 0x102c3758775123a) (w 0x1e34394874d0ed6 0x244a170c05f02ba 0x13040ba835314de 0x24443ff860b114e)) (q (w 0x15bc40d87930df6 0x17a427484f701be 0x11144c982fb0bea 0xcf409b819104f2) (w 0x149437587750d62 0x102c394878705c2 0x1d3402f878d0ed6 0x1a4c328405f82ba)))) (q (q (q (w 0xb821e0c14f05c3 0x1ac409b83c1031e 0x1dac02f84350eea 0x17e205815d0e9a) (w 0x243a0aec1830455 0x1dcc35783170322 0xc5c487422b8e4e 0x61e38b86a1030e)) (q (w 0x227c49b82710689 0xeec205822b8456 0x1cfa170c05f0b92 0x21d20c3c741030e) (w 0x1fa42214345892e 0x1dbc10e88648783 0x1b7c4d88217068a 0x199c14781370312))) (q (q (w 0x102c3af871d0d4e 0xf6c1c584310646 0x102c1dd83c087f3 0x1a743ff88648783) (w 0x17d42b783c10e36 0x61c1fc884d0886 0xeec20582e107b6 0x21fc42942e180be)) (q (w 0x1cfc19e876487f3 0x1b7e43f87e68a77 0x18da316c2e10c5a 0x37c07283b913f2) (w 0x116c5aa83531172 0xcf40c5859f11d6 0x28ac4288137093a 0xcac191862b148a))))) (q (q (q (q (w 0x102c1dd83db144e 0x1b7c316882306f2 0x17c1c584350862 0x8ac2e442e185c2) (w 0x102c1f0803d0c46 0xb8437584350776 0x20b2115c05f0716 0x199c353828f0312)) (q (w 0x5d2311c75f0e3a 0x1d0e3ff862d83b6 0x17d438d869d0ade 0x188c42684430782) (w 0xf6c1dd840b030e 0x1bac49a84790456 0xb8421883290a4a 0x1a9a0c3c05f0716))) (q (q (w 0x110c1e0c75f0ffe 0x162c2b688110c3a 0x8b40ba8a23040e 0x8dc1a2809d042e) (w 0x8b61dd82710816 0x5d403880ad0c6d 0x1ffc3ee859f01ca 0x62c24e813716aa)) (q (w 0xde422085f50ade 0x28ac5228851067a 0x8b41328a29144e 0xf6c23c81d1030e) (w 0x24d4194832b0456 0x10d437584310f32 0xeec20582e10a4a 0x176a056c05f0716)))) (q (q (q (w 0x207a0c3c19111d2 0x70c449422b815a 0x8de0ba822d8936 0x4dc22d87ff00e2) (w 0x18ac3c686b108c2 0x110c2fa856f0ed6 0x1d3427b86fb033a 0x102c1ed867104e2)) (q (w 0x1ca411587870776 0xb86056805f0eea 0x149423c87430d61 0x110c2fa856f05c2) (w 0x8ac1ed8671033a 0x1d341dd840b0e52 0x1bac49a87750ed6 0xe2c2188329015a))) (q (q (w 0x99437d405f80be 0x17c115878709ee 0x13a4348405f815a 0x24ec056c869051a) (w 0xfa42f0822b84e2 0xb8616b87d6851b 0xd6438e8b070d0d 0xd661178212868b)) (q (w 0xd4c2fa87d50769 0x116e09b88eb0886 0x47a24ec8a50f15 0x2b22c5c0d901ea) (w 0x121454640ad84e2 0x187616489088bc3 0x172457d828d0a7d 0x102c30e891d06a6)))))) (q (q (q (q (q (w 0x1a8419e86aa851b 0x16fe07e85be8c47 0xa343f3896f0706 0x22c2146c8e700be) (w 0x2ec22282890472 0x11ac21983370952 0x187420584850bfe 0x29fc408822a8177)) (q (w 0x1d0e27487810457 0x2ec3a1822b0f15 0x14fc0ac80a515ea 0x5d205dc05f0816) (w 0x162423c854903ce 0x23743d0856b05f6 0x37c07c88c10f52 0x1aea0f3c1370fce))) (q (q (w 0xd4c4cc860b0512 0x85c22d81e7076a 0x79e24285e112f2 0x3e44c9807b08b5) (w 0x1ee09b80df075e 0x8ae0ba848d05c5 0x17d417d856f0ffe 0x127419e8a7f04f2)) (q (w 0x56429f80a503ce 0x149421682cf0816 0x239c14680bb085e 0x29205dc5c900be) (w 0x79e473853f0322 0x125c43e40bb8176 0x284c45388a1051b 0x4441c284d70c3a)))) (q (q (q (w 0x2ec26b850b154e 0x16cc40143af80be 0x228407443ab8756 0x1214539887d063a) (w 0x149426b861d114e 0xebc1d5811101d3 0x2ee02f82710176 0x164404e43ab8dbe)) (q (w 0x8cc2f043af82fa 0x11ac15484a888b7 0x11ae30e805f090a 0xb6401382250425) (w 0xfa40388353076a 0x17a42b7881b15ee 0x564052807b0bea 0x98c47382c50102))) (q (q (w 0x11ac30e85250816 0xeac57d80bb0fce 0x5d401788e680f7 0x2ec3f382af00f6) (w 0x25ba03dc5c90756 0x1ec05d805f08b6 0x84e0d285908103 0x1a9c09b84e90f3d)) (q (w 0x102c22dc7730e82 0x1e7c0a786d088d7 0x11ac0ac80a5026e 0x98c20583af0426) (w 0x116a1d7c05f0556 0x102c1d78175005e 0x2ec3f3807b055e 0x13a416a445b8756))))) (q (q (q (q (w 0x4bc071852d0b76 0x24bc0bd83330266 0x15bc2e1864300ee 0x5d42fa85e90426) (w 0xcf4220818b05b6 0xb0c332896f0056 0x1da43af87650d4a 0x116c39786bd0e7e)) (q (w 0x1ec15582630102 0x102c1ca83ab0fce 0x92203dc05f0176 0x2ec03d808189ae) (w 0x108438b407b80be 0x10cc30e85fe8177 0x261a109c07b0716 0x1ec02f8213085e))) (q (q (w 0xaae24d82e28427 0xaac0ba821d0561 0xcf422085f50b52 0x14fc24e8159015a) (w 0x84c1dd840b11ce 0xe2c219831d0652 0x182c05240ad80f6 0x22742f483531036)) (q (w 0x4419e80fd0882 0x102c3f3849d02b2 0x84c03d88e70776 0x172402f80ad085e) (w 0x1ffc17d822a8427 0x14fc0ac80a5030e 0x213422185f50ade 0x14941dd840b11ce)))) (q (q (q (w 0x17c056842f0f6a 0x2b62e4807b0426 0x18741f082630fcd 0x61e056807b0716) (w 0x1f9c01783af02e9 0xabc47381870dbe 0x20da056c5c9015a 0x110c22080bb067a)) (q (w 0xae446883e88177 0x206c2fa852b15f6 0x18fc0ba41878bd2 0xc8c13888750932) (w 0x15bc41482170866 0x1a140ca84430bea 0xa243af840b0776 0x17c26b838b1426))) (q (q (w 0x1ec05683db0cca 0x225c46141958e36 0x1a1c38e812d0326 0xa241ed84d70cce) (w 0xa340c380ba8427 0xf6c26b83bb0426 0x25ca109c0810512 0x65405d85f50b52)) (q (w 0x199414483bb0e36 0xc74109875f07b6 0x135c1c58a130866 0x1ec056840b00be) (w 0x2b402f84d70492 0x1ec05683d712de 0x1394477405f80be 0x19540c9867280f7))))))))) (q (q (q (q (q (q (q (q (w 0x23da056c17f02ba 0x22fa05dc8ab0aaa 0x1c4c33d869b1626 0x5944f6415d8e0a) (w 0x262c3e7416582c2 0x1c5c3a38661033a 0x21c51e417f8e82 0x1dbc3538667043a)) (q (w 0x199c0c4871d0dde 0x26f20c9c71d0d4e 0x130c45341958482 0x17c2a74213923a) (w 0xca418e884a8457 0xa360c88a7e8493 0x296a155c3850a19 0x1a6215cc28708e6))) (q (q (w 0x1ba437a86ef051a 0x11cc0b18ae6851b 0x1ec18e89530572 0x1bac21a82ab0862) (w 0xe3c3ca407b8482 0x14944a942b9870a 0x10c418e807b0757 0x8ac3f3807b8572)) (q (w 0x1c2c27b86e2875f 0x1842210c05f07c3 0x1a5222dc85d0c42 0x28ac27b876d08ae) (w 0x291c22d85eb051a 0xd4c2678a25144e 0xa3648e88a70426 0x214431486950dc9)))) (q (q (q (w 0x64c4268a2b148a 0xeec1ed817f0327 0x5fe0ba840b051a 0xa3648e84bf114d) (w 0x9241d7862b02fd 0x1bac15584310842 0x18ac10986da82ff 0x27c1424213853a)) (q (w 0x5e4199812108aa 0x1bcc2c6856f0b86 0x18a40c585f50bd2 0x29144288441010e) (w 0x289c5158a29067a 0x5d410983bb053a 0x2aa421082690c56 0xebc21a840b02fe))) (q (q (w 0x29642b0409f8dd6 0xe3c265824502ca 0x92421883850722 0xc744a9416583ca) (w 0x84e01e826a82ff 0x27c1f0843502ca 0xe3c453416580be 0xe4637584311356)) (q (w 0xf40ba8193144d 0xf840b283910492 0x27c1d7805f0816 0x267c0b0871e82cb) (w 0x5840bf839082c3 0x27c29281650842 0x183204fc3af086a 0xcdc42d4161892e))))) (q (q (q (q (w 0x5d42ba862f095e 0x8400288930612 0x9741da82d105b2 0xe141c784cb04b6) (w 0x102c24481610862 0x17c38387010dd6 0x5844d54165892e 0xebc34d819102ca)) (q (w 0x59602f8707013e 0x644103884914fd 0x11ec34d862f03a2 0x874380840b051a) (w 0x5fe3868aa902ea 0x5fc1ed88f10d29 0x1bf42058aa902ea 0x81a0bfc7010e1a))) (q (q (w 0x1634316821d0c5e 0x7440c88a7f0bea 0x5fc29284790d36 0x1c341c88329063a) (w 0x1c0437e870702ca 0x1bac1d7805f0816 0x3f42d8847a82cb 0x2ee05d828d12ca)) (q (w 0x11cc57381631159 0x10d429380bb032a 0x92418e83290dd6 0x27c15c843102c2) (w 0x10c418e83ab075e 0x99404f81650572 0xde404fc3af013e 0x1a540b087648177)))) (q (q (q (w 0x1c6c03d82670ca6 0x1b5439f875f0816 0x2ec15c84310492 0xac04f805f0e0a) (w 0x1d7c21882490daa 0x27c38280bb0572 0xa2c3b9407b80be 0x2ee4e586ee813f)) (q (w 0x58626b82a31425 0xe2c45382a30db1 0x135c210861d02c2 0x1b5a0b0c07b0fce) (w 0x584217842d091a 0x58603d84210fce 0x166366805915cd 0x1ec0b08b090455))) (q (q (w 0x18bc0e8888882c7 0x125c29e8479042e 0x8742d64165863a 0x14640b2870d114e) (w 0xaac50984330512 0x19ec383861d0332 0x17c37e84d70816 0x1ec0b18aa902ea)) (q (w 0x1e6446080e882cb 0x5841178b750fea 0x3a603d848502c6 0x18bc32383370145) (w 0x19ec38280e902ea 0x1ec0b181110e0e 0x284a074c05f0d36 0x229c1c5893510fa)))))) (q (q (q (q (q (w 0x4a40a7863901d2 0x1c1c30e869b01a6 0x44433d81650a4a 0x102c38287010dfa) (w 0x1ec0b184d700be 0x5840b18b0904ca 0xaac4ba405f80f6 0x1e3a03dc05f123a)) (q (w 0x1be2069c4ed09e6 0x34e06986f709ce 0x2a2a074c45d0d5d 0xa4438541118912) (w 0x1dc0bd41618d16 0x7942cd8aee82c7 0x5fe00e85d282cb 0x21c10e81190f9d))) (q (q (w 0x64e0eb81fe8233 0xcca0cac2550bcd 0x10443b3419990e2 0xf241e685b68457) (w 0x9263ce89ae845f 0x12c1f9428b8fba 0x48c29a82d10c36 0x37c07180e1076e)) (q (w 0xcca025c08710d6 0x6640bd428d902e 0x1d220ccc79b0b86 0x2dd43c842ab810e) (w 0xac10e87248573 0xca63b881950dee 0x70c4d281d70419 0xbd21c5c00701fa)))) (q (q (q (w 0x19c10680ab04be 0x1bdc1c5826703b2 0x1ac0d4438b832a 0xe5c2e7438f8156) (w 0x99c555437386e6 0xe4648b81950dee 0x180422283150945 0x3ca1cbc3430bd2)) (q (w 0x8240bc80130172 0x1edc15583ab82f6 0x154c16383970f36 0x40c1e885d50bb2) (w 0x6441c887370ef6 0x65437b802b0e4a 0xe5e27e87710d5a 0x1c921d7c2ab0d59))) (q (q (w 0x65437b802b0926 0xd0c43c43d18ee2 0x17dc41e85a5039a 0x38c0238529056e) (w 0x8240bc820701c2 0x1e6c3db83af02f6 0x13f41cb866d07a2 0x64436187370ef6)) (q (w 0x65437b802b0e4a 0x1d220e6c7710d5a 0x1e3c4a78343867a 0xac3928191039a) (w 0x1dc435681950dee 0x6641858584839b 0x1d2404383350756 0x1e6c3db85c305a2))))) (q (q (q (q (w 0x3e401e85a1076e 0x1e3c1e7866d056e 0x1d641dd87370ef6 0x1c940c882010722) (w 0x1ab40ca86f70056 0xce40cc430b8ee2 0xadc2d08749010e 0x1bdc01587250322)) (q (w 0xcca1cbc771032a 0x170c3a483ab810e 0x1ab43ac83b705a2 0x1b821d7c3910776) (w 0x2b5424884b3046a 0x23521e8c3370a0a 0xd2404b81810846 0x1244291868f0096))) (q (q (w 0x16843cd86c30e6e 0x1c943568191056e 0x1dc40ca86f70056 0x12e3c4850b08ca) (w 0x12c3c8823d04a1 0xebc310843f07a2 0x173415b85a10b46 0x16bc2b985b70bfa)) (q (w 0x1c940c883b3072e 0x13f43b886ad0056 0xc2c133866d0776 0xe443ac81cd0f12) (w 0x1dec39b81950dee 0x644155886a8097 0x65437b802b0e4a 0x1ab402580df0ee2)))) (q (q (q (w 0x4840e88ae08097 0x5e4103868f0e1e 0x1e6c3db8a010fbe 0x1bdc01587250322) (w 0x11120c0c771032a 0x1faa0e6c339081e 0x1d243b380870302 0x1c940c8804b0876)) (q (w 0x1dc40ca86f70056 0x12e1c887590d5a 0x20f42ec89df0a51 0x1d9c0e68135058e) (w 0x2e4315843b0e92 0x1e6c408817b02f2 0x64415b85a10b4e 0x1dc436187370ef6))) (q (q (w 0x13f41c887590d5a 0x8f613287248303 0x6060ca86f70302 0xb72163c43b0ecd) (w 0xd1c05041818302 0xa8403581928143 0x2d0c091870f0d1e 0x11fc18a883d0b6e)) (q (w 0x1cdc3bd84450946 0xd0c11387710d86 0x20440bc80a10c9a 0x41c3cd88770a96) (w 0x16842d285a701c6 0x99c15b886b0cda 0x1dc40c881950dee 0x5d40c0878905ba))))))) (q (q (q (q (q (q (w 0x1d22050c6ad0096 0x8f437b41078666 0x282091c2dd032a 0x1ab4091822300ee) (w 0x64e4308a488303 0x111a11ec43b0795 0x230420e430b8dc2 0xc560ca86f704c2)) (q (w 0xd1e24c822915e5 0x9e21cbca1708d1 0x1ab4205833d1256 0x10ec29087490ece) (w 0x1c3c09187711552 0x10741a387890892 0x2aa213cc49b091a 0x7b4224841d047a))) (q (q (w 0x234326423d84f2 0x2d7410b822315a6 0x2c3c48749067a 0xa8c142882b14b2) (w 0x19b40ce823d03ae 0x1dc40ca86f704ce 0xfc20e423d8246 0x211c0a3825d0a4a)) (q (w 0x1415181dd0502 0x65437b81d90012 0xd1e3f8834e84f3 0x149412f84950716) (w 0x257c10681ff0c9a 0xcf45ae82170446 0x13c52c8789083a 0x99c336819d00a6)))) (q (q (q (w 0x76400481230ee2 0x1d240ca86f7047a 0xc9412f8346875f 0x19c1c5820d03fe) (w 0x85c111864d0116 0x12643c4833d16ba 0x99c336819d0a4a 0x8f40ec81230ee2)) (q (w 0xd1e3a481950dee 0x6b432380450d1d 0x1c4045804d0dc2 0x99c09182af0ee2) (w 0x1ab400481950dee 0x1e243708b5a87a3 0x85c1148227056e 0x1bdc133866d033a))) (q (q (w 0x10860918771032a 0x8441e882c70839 0x1072163c1d90a4e 0xebc21082c7068e) (w 0x17c435642c7847a 0x29c326434780e2 0x10641e681a90302 0x1d2419e8a7f088e)) (q (w 0x1dc4336819d055e 0x1e2417a868f0246 0x1074292849904be 0x20441a38891041a) (w 0x1a3c2d085a70f36 0x7cc15681f912e6 0x9e438782c70512 0x67411e800503b2))))) (q (q (q (q (w 0x65437b82670cda 0x2820c0c1230ee2 0x57c030809b0132 0x8bc227854701ae) (w 0x204428a84450622 0x168c2d3855f0c42 0x235c1e683c90d2e 0x1dec14b8821083e)) (q (w 0x48c3b8819d0e6e 0x25e04b86e080c3 0x89c10885250715 0x1dc419b80970c9a) (w 0x5ba04bc1d9083a 0xd6c10680dd03e6 0x241db83b104be 0x10ec0a0806903b2))) (q (q (w 0xb6416588a280d3 0x102c208876700d2 0x67422384450776 0x1a3c00281230ee2) (w 0x1e4401d841d00c2 0x13f4133866d0302 0x18604b81950dee 0x85c387828915a5)) (q (w 0x16a415b89af0566 0x19b40ce80610bea 0x1e44091877104ce 0x65437b81d90302) (w 0x1a3c144804480c3 0x19b40ce88d70566 0x2ce2022c1230ee2 0x111407080e3079a)))) (q (q (q (w 0x1e6c4088163088e 0x1ab402285a10b4e 0x19340d687490dc2 0x1840458053009a) (w 0x1cdc3bd80090076 0x19b40ce82af0d86 0x1dc40ca86f704ce 0xee0c087910246)) (q (w 0x2c94022c0e10a69 0x5e40bd8049079a 0x1ab41988447088a 0x3404687490dc2) (w 0x67436187370ef6 0x1e6c03881230ee2 0x169c40885a10b86 0x1861118788809b))) (q (q (w 0xcc459280490a69 0x12644aa4069888a 0xcf419c878904a2 0xf340348337087e) (w 0x13f436187370ef6 0x1bdc133866d033a 0x1e440918771032a 0x10ec2eb408b8302)) (q (w 0x110c2088767012f 0x5e40bd80e30116 0x89c20e87490d5a 0x1c40918771033a) (w 0x18842d085c30f36 0x2cc2d388110b46 0x6043c8804d0016 0x65437b82670cda)))))) (q (q (q (q (q (w 0x19b4026808f0076 0x1e440ca86f704ce 0x9fa026c03b0302 0x184326408b847e) (w 0x2c00f808d14ba 0x1c3c14481d70116 0x26bc15982170d1e 0x67402682b711ae)) (q (w 0x65437b82670cda 0x6043c881230ee2 0x70c53b804d8076 0xc52030c1950dee) (w 0x1bdc00581c30496 0xec0058061032a 0x18624d88908077 0x8ac53f408b809a))) (q (q (w 0x65437b8749012e 0x67420e80070ee2 0x48c3b882670cda 0x1bdc01d81810f22) (w 0xee2d38811032a 0x1c3a04cc49913dd 0xadc4d7821715a6 0x67404c87890076)) (q (w 0x65437b82670cda 0x6043c881230ee2 0xee0ed808b009a 0x3e4356884d10d5) (w 0x1dc40ca86f701be 0xb72026c123055e 0x644356403b8076 0x12bc19b81068117)))) (q (q (q (w 0x1e243c1845503e2 0x16242e382070652 0x1b740bd87d30ad6 0x7ac0e880df0076) (w 0xec15586dc8137 0xaac04d40a18d5a 0x26e01d86dd0d5a 0x35e091808b0ee1)) (q (w 0x81c19484970f11 0x21c5c4856b0b12 0x74406f803b0dba 0x1ab43a480d70136) (w 0xf341e4804a8137 0x12e01d86dd0ee2 0x41e084824f13c9 0x3e4336837f0211))) (q (q (w 0x15640ca86f7083a 0x1e6c2f484430ad2 0x1ab406f80a102f6 0xaca0afc0d70ee2) (w 0x1b0c3bd804d020e 0x19b401d86dd0246 0x65437b841d01f2 0x1e6c2d085690ab2)) (q (w 0x35c06f80a102f6 0xcec3a4404d8d5a 0xc3c0af804d0b5e 0x1cdc3bd84470886) (w 0x5ec3cd85e90ee2 0x1ab406b80df0142 0x1dc419c8748809b 0xc341988748820f))))) (q (q (q (q (w 0x171c3b88107088a 0x5ec3cd85e90ad6 0x1ab406b80df0142 0x124403381fe820f) (w 0x41c1178b1f0f22 0x8643c482b30512 0x13402582170652 0x2840bd879b0b42)) (q (w 0x107446080f90cda 0x1bdc36187370ef6 0x1b740918771032a 0x26c06b80df0076) (w 0x12c185404d8d5a 0x65437b80f90cda 0x17a4091821b0ee2 0x193403a817b0f36))) (q (q (w 0x37c01d86dd009a 0xc2a04dc6ad01ae 0x1dc404d87590722 0x1d40bd879b0bd2) (w 0x1ab4026864d01ae 0x13601d86dd01be 0x16a404dc2b70245 0x2863b884470bea)) (q (w 0x93c08682df0061 0x27742ab80f30566 0x12429480030a82 0x5e405c880b002a) (w 0x21c5c483ab0662 0x28410d82190e92 0x16a42b7855b0b86 0x1dec22385f50bd2)))) (q (q (q (w 0x1dc40ca86c30e6e 0xe01d86dd0246 0xc19b82950571 0xcd200ac123042e) (w 0x2c9422a844310ae 0x12410585710382 0x2d0c2998047024a 0x2e2405c858d010e)) (q (w 0xc62bd85370ade 0x4c105827303a9 0x27742bf80310002 0x1dec159801513ca) (w 0x21c0ca86c30e6e 0x8643b880030676 0x15bc5c4858d0246 0x63a4803b0dba))) (q (q (w 0x6400f806b0155 0x2dfa00ac03b038e 0xedc1da85250712 0x6c01080aa8033) (w 0x1ac0b7801905b2 0xa240aa868f0a12 0x13409184650566 0x85c20e840b0242)) (q (w 0x26ac14286048033 0xec0f885f303f6 0x1340ca86f7083a 0x12c425985250043) (w 0x48410b80190063 0x42fa844305ba 0x1dc400186e1066e 0xcd428488008003)))))))) (q (q (q (q (q (w 0x12cc232890505f6 0x85c20e843b009a 0x8425385268033 0x1a3c3b3843b0032) (w 0x1dc42218a3b0822 0x141428d4019883a 0xc45c98021894e 0x102c16e80190f22)) (q (w 0x169c2e188110886 0xcdc09080010b42 0xec36e80870dc2 0x85c3b880030e92) (w 0x12658f82b28003 0x35e2488791164a 0x1dc436187370ef6 0x50c4d240f38246))) (q (q (w 0x1a3c3b3813d002a 0x1e4451d84110032 0x1bdc07984af0042 0x1b7410c804d032a) (w 0x110c20581230076 0x12ca00ac2170ee2 0x110c16e801501ae 0x1e6c2e385a10bd2)) (q (w 0x86400081790ad6 0x1b0c39b877b042e 0x21c37083370246 0x1d2419d803b0dba) (w 0x14d2000c7710006 0x81c05c8013008e 0x1edc5c481790412 0x2232009c0870f36)))) (q (q (q (w 0x2c940e887910892 0x16843db8013040e 0x1b0c39b877b0136 0xcec01d86dd010e) (w 0x43b880030e92 0xc4dc84428007 0x1ab409187710002 0xe1c780ae8003)) (q (w 0xb6402984650061 0x236400185fb012a 0x13415783b704ce 0x85c0ca86f705ba) (w 0xec36e821b0c9a 0x86c32680a30246 0x1d6401d86dd0246 0x5600083bb0722))) (q (q (w 0x5402582670cd9 0x40ca86f705ba 0xf40cc87ea802b 0xeec091804b0cda) (w 0x1b7404383910eb2 0x1d9a00cc6ad0076 0x6641ad85e9166a 0x21c02687710766)) (q (w 0x1a3a010c03b0dba 0x23e43b385230c8e 0xcdc3b884dd1232 0x38c07087f68063) (w 0x15bc2e18b890662 0x104422285f50bd2 0x10ec3368767079a 0xc43c88021007a))))) (q (q (q (w 0xd2c4c7837105ba 0x6410d864d069a 0x1d240438015066e 0x41dd83910eb2) (w 0x1dc4361877b0d5a 0x601d86dd0246 0x43c483290141 0x1dc41a1803b0dba)) (q (w 0x6200ac0010f12 0x1e241948771067a 0x5401d86dd0002 0x2dc0bb40018e92) (w 0x200ac0e10212 0x63b881230116 0x6608f87990161 0x186a010c32515c9))) (q (q (w 0xcf42e24031810e 0x12e1e78442808f 0x22a2026c3210611 0x8fc574408b8b72) (w 0x28622489268137 0x2c2017c02f0e39 0x26205bc1f303f2 0x2a9c285409983b6)) (w 0x35e4ba836a8173 0x1c72079c4911305 0x83c84d0312 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,62871226962402128585408648),(8,9150666046528579223649),(9,8377647825138995449960361045000223),(10,86448526675461624815624211),(11,62871522110311706454532236),(12,4482848325663525781442146834940040),(16,1089986022547734698),(17,8191327264457341853834),(21,106115153797167),(23,1004408282301333551),(24,23879015370789649801011226),(29,16241778802),(30,14966702233),(31,73148203422956718444920966),(34,1012654900665982928595003195398),(35,34155733468823776454246414),(36,1012731670813146649328397598752),(37,12987052816778924392473),(38,119860391682186),(42,130857051480203),(44,1094478076094898315),(46,1094495120404078731),(47,133605495619799),(48,12685009038),(49,45199187740554295383354310704821780488),(52,2158003661430264906565246617357488003359393888857611157510),(60,29319845736439718850330655),(61,8191349784105954500808),(63,1585388571379499040),(64,139104933011649),(66,12214992912),(68,124259512213643),(69,824256600021844111),(72,11678122127),(73,1139534965237194939),(75,986406528176251014),(76,16174669966),(77,842273747041968275),(78,10201727009),(79,136347495440417),(80,1089967328500867211),(81,132506118127761),(82,2031646),(86,105563586494497),(90,1292568831142920221),(91,936852637080494216),(92,9187577549076723065042),(93,100059920646177),(95,127242468005662085500534803),(96,8117414157133615882380),(105,16644980918),(107,73148203422957272362016968),(116,76171477058537498595442720),(118,1491059),(119,62870046285209169762017416),(120,37782510941182860168790047),(121,139104395952285),(131,864774693553692697),(136,132507124760778),(140,34155069282441135797829663),(149,16913186940),(156,684603224963620951),(166,119859250954395),(167,29319845682366284873023505),(169,8855139800492855271457),(172,2031694),(174,5111707018198156017429247556968480),(176,837755300987322429),(177,10551893412126692392977),(178,8338910209402127900828),(186,1425454),(191,8929224050653896237191),(195,874059421176295198406792937531),(201,10588940058398791647246),(203,10470162465),(205,12885614656),(207,12886081569),(213,119859250946183),(217,11289920813158069854226),(219,1819509228529057826),(221,255045873673483133110011969546),(222,1062946280492335165),(223,12483239994),(229,871585959134110364018242494496),(230,12986944727088460570656),(233,11585897383967863488558),(238,139100771532939),(243,16644571169),(257,1059696320886729280101571313679),(265,122608432890030),(278,100617059156103),(279,123314123386405014953541657),(283,100614844506158),(292,1292601816894627872),(294,36272091640008663909163026),(297,56825306493165181198278796),(300,8781713148458265034890),(314,968358042658816138),(321,8966194095595055407275),(325,37782289463144990367801358),(326,1364634672860545038),(329,871582329921136333856434470944),(353,9150589446846235230297),(354,85772108308513),(361,62870636581023926715531404),(362,12027736550504451858438),(366,2031858),(368,8191322754810601742471),(369,130857723052207),(374,1094495120404390089),(375,15906709713),(376,53198639705774138227523718),(377,1094502817254269082),(380,106115422724235),(384,1486237360156401674),(393,12215091228),(395,1032515439619671655611617468447),(396,963872585375948886),(399,130857051988138),(406,8043645193034236928064),(416,79172421288017),(418,12886179873),(426,57491443542417847953778846112267059206),(428,8892402596457726746766),(431,999917329071677587),(436,8966117539350199099539),(438,8966135553199758000274),(441,34458075608697675058839570),(443,8043618117555973234715),(444,14631223386),(445,37783396411922195417628704),(446,136351656935452),(448,2535548817783202240660741470543901),(449,1117014765660586081),(451,9298262528114126676103),(459,1080992018573484182),(460,29319661219454985995280398),(461,8043618171433854951451),(462,2914887322415409610766),(466,74961592138866218084008086),(469,12322785372643577421855),(470,111527207249060129654824974),(478,63140865388219903148654454255768895554),(479,2398342459554523226126),(480,86446239315251122252668960),(482,8965959893569615552647),(483,166029410197518),(485,1017936125963354250),(494,136903761952921),(495,1085497268139327633),(496,12483739706),(499,9335174031210750632136),(503,76473745663678469447049394),(505,14508844018487257410519054),(508,136354341593184),(515,990912328639144075),(522,37783211917454912755327005),(523,138552827887740),(526,1982678),(529,139103053766856),(539,9335052420824926757018),(555,105559962165281),(559,9335169515515353694236),(560,86447494243346117275418638),(561,13282196222757367775272),(563,96768768483467),(568,13356089511),(576,16174669963),(577,4575283473772280610882),(583,133054665932987),(585,1855545173246074912),(590,16644964464),(591,34156139369260888915304480),(598,1085498367919333552),(606,8117418660733243310228),(616,129757540507837),(617,1080969473349263407),(618,121510666264714),(621,1094498968694874259),(623,1117027414004564156),(624,131951059804241),(625,2398346971951317434382),(629,6936818045462168944774),(637,1445740694684819470),(640,9298023790046486437952),(641,133605830647955),(648,1099011914909302966),(651,12885426231),(660,14351864145614343323654),(661,3547451),(663,14647012050793696149510),(664,61355900246275644908060686),(665,14942159955973048975366),(666,15089733908562725388294),(667,1842027226665910306),(668,3023169),(669,1080983763846643793),(671,16644571200),(673,1360166255524700202),(674,10201489432),(675,3350797),(677,3481873),(678,14362574876),(679,16644522042),(680,8966104026351018393747),(684,3449113),(685,3547417),(686,1288114715712815135),(689,3547421),(690,1292586425543950368),(694,3514655),(695,3547423),(697,14499591248083033849922),(698,15973564593),(699,3187015),(700,8228094636420488282251),(702,9298140900131283918875),(708,3481903),(709,65289927079803932852248712),(713,1071986468854644940),(714,3416379),(715,8117414157133615939729),(716,4612203982417885093917),(717,8043694750228364476572),(718,3350845),(719,3579064710499651502097),(724,3547457),(725,62871706699349633019265160),(727,14942313105852063088706),(729,12483715223),(730,11678310537),(734,9298163430225458724976),(735,8191327264457543311495),(737,3383631),(739,3481935),(740,16644784218),(744,1134992874514653262),(749,12765561280205473407007),(750,9298276039463033012434),(754,139104396050640),(758,8191327264458147504329),(765,999917878961627271),(769,119857237680263),(771,279807093454708262015361998880),(773,12765561280206010277919),(775,71938023085115898131243178),(777,133605831188693),(778,133605831123122),(779,27808651527885493341773846),(780,24181431311140196295327758),(781,23879015370781403396653070),(784,3416445),(785,131947905556510),(786,1032515439619671655611281924127),(787,710651029405472784137509625887),(788,279803768724178321057532600345),(789,1974494),(791,102258474082319),(794,10551785325185745502233),(803,3579078221848289452046),(811,9335174031209609765079),(827,6493974576207536177288),(830,19647258425742143007178777),(836,96723363809133160428855328),(841,12953297041),(842,34155733486838174628306976),(869,999917328870719511),(873,117660630597718),(877,12617998514),(897,8966117539901095993498),(935,16107069552),(937,122609975738458),(939,1982542),(971,12322934001327489499206),(972,14832836817),(973,3383583),(977,1445681871819456526),(978,1292568831210160160),(979,1094495120471548039),(981,7969961829224555110547),(982,238048629882912),(983,157784281055264),(984,9298276039462093471922),(985,837722313356206107),(986,119311441690777),(987,3383599),(988,12986944725439260139551),(989,2892063),(990,29319698112917294823948302),(991,3383611),(992,103366643605651),(993,1080943082252017745),(994,119311240405195),(995,1071959527396786318),(996,124259780747418),(997,9335137990867450216649),(998,103366643761179),(999,1441214007527989280),(1000,8855419025868775497821),(1004,1753209),(1005,2031830),(1006,10551947470165694996494),(1007,86441775180659589822799886),(1008,86446239720557494717898774),(1009,16644751542),(1010,10551974491763392094230),(1011,2031798),(1013,226503757791264),(1014,1094477525801844870),(1015,14630723674),(1016,999917328803635350),(1017,37782510945682611908337696),(1018,129754184671371),(1020,2398346971400487747601),(1021,10551974489564368805902),(1023,86441553765684210439553055),(1026,1139543212849643722),(1027,19647258394216945615552526),(1028,842269348726972551),(1031,1121530463808848073),(1032,3514721),(1033,2892097),(1034,12953501849),(1036,133603280773303),(1037,3383643),(1038,2892123),(1039,16913465468),(1040,563003285641371677),(1042,12322861933837510909966),(1043,1094495120471548102),(1047,106115422748817),(1048,133056746086570),(1049,106114617442461),(1050,139101174358176),(1052,9335052420824927125704),(1054,14315123807345938333762),(1055,12952395806),(1056,29319808829438023770046493),(1057,16643448862),(1058,2398346963154150572046),(1062,105563317608481),(1063,86441406101644783734988825),(1064,12215058456),(1066,19647258394225192422604814),(1067,2892111),(1068,1139547611030290645),(1070,3416411),(1071,1139547611231748312),(1072,2744607),(1073,16644980832),(1075,702614320642777113),(1077,2398292919958622093326),(1078,981870487116439579),(1079,1117025214712873136),(1081,102265051201563),(1083,3481969),(1085,138553096110173),(1086,15973564605),(1087,136354341593271),(1089,7121163874714264961163),(1090,247607957051741242705001398278),(1093,130857051578507),(1095,130853696299150),(1096,130854568714382),(1098,1139544860908855483),(1100,1094495120404332698),(1101,999917328870465671),(1102,8191349782456284315798),(1103,991328),(1107,1121530463741739208),(1109,1094477526070509718),(1110,1094477526070542490),(1111,8966117539901095993546),(1112,1589803657770450970),(1113,12550815898),(1114,133603213631642),(1115,8966117539351138853014),(1116,999917328870269063),(1117,1032515441575152628765896966170),(1118,999917328870744214),(1120,118209782145162),(1122,279801954855811037397201969169),(1123,10552240227782786023446),(1124,999919527894032538),(1125,10551929440923711389721),(1126,1094498968359362743),(1129,1094495120403964043),(1130,16980541660),(1131,1441220604597633053),(1133,601710798259604159010306146443),(1134,27808651491856696322809878),(1136,29319698112917294823981070),(1138,10551803340134145040406),(1139,2031712),(1141,29319845736440270149648410),(1142,7464753750029482054391912708300814),(1145,1589814654229102662),(1146,29319698112943136233275424),(1147,8965959893570152480902),(1149,29319698112917294823981078),(1150,13577312604388730871887),(1151,8191340772507713495179),(1152,8966135553747701547142),(1153,1094477526070411403),(1155,7932942225442417565830),(1157,18777373889419200718953653516160606242),(1158,98416425255046),(1160,15973761226),(1161,7969961829224554872966),(1166,999917878962176200),(1167,1589788262728417302),(1168,1589839392300859421),(1169,999917878962176135),(1170,1288114707726852110),(1172,34155069322960336895287313),(1174,111225344855148633803726895),(1175,10551893412126692425745),(1178,121510599155912),(1180,29319845686895725909377038),(1181,235299850911776),(1183,1139547611231781084),(1184,1094495118525128843),(1185,864753257372328000),(1186,3579082724901046706193),(1187,16912449657),(1188,24181431293125797785845774),(1192,1292601820317581404),(1193,130855642677435),(1195,157784281153568),(1201,1094495670428696791),(1204,12765709898993713274909),(1205,73146875099735434166681735),(1207,139103053611165),(1209,1441205211435073561),(1214,8892402627796627103889),(1215,1139544311555875029),(1216,8191327264457341984921),(1218,1121529913046393045),(1220,37783211944482009621430304),(1222,3579082729848245288992),(1223,132505379938449),(1225,29319845686869884500394006),(1226,139104395927753),(1229,6369280803736230665563365718851643),(1232,121510733349021),(1235,120410751983816),(1236,9187564047073665220753),(1237,136903762043084),(1238,139104194625738),(1239,1441220604597854240),(1240,11806479192865622065184),(1241,16980345019),(1243,1089974476467519658),(1245,16980344989),(1255,102816284008602),(1256,309514329630138468605683433504),(1257,14020088505352482938909),(1259,102265051635847),(1260,123615100291544634567647238),(1261,1441220604597805088),(1262,117269494144196338226946082),(1264,122407096840658888262115334),(1265,1441187618846318624),(1266,122105197422654854925770786),(1268,133605831155925),(1272,999920078253801619),(1278,1080963972637270070),(1279,103366643761299),(1281,114912589840528),(1282,73450582456316567458594962),(1283,999917328870326415),(1284,999917328870326406),(1286,1094498968963571890),(1295,9187564047075276095689),(1296,16107880560),(1297,9664061455),(1298,12886392896),(1299,1491022),(1300,1491040),(1301,16107618416),(1302,702630267789516861),(1303,62871706577752443885592712),(1305,1753118),(1306,1753270),(1307,102265051004955),(1309,12987070831177165439005),(1311,16175087791),(1312,119861130215514),(1313,62871226962395530910769183),(1314,1490974),(1315,16912924796),(1316,12322934001327489499150),(1317,1071980968678867098),(1318,105557411618831),(1319,8781496958631842013354),(1320,1071960077957988527),(1323,130857051758762),(1327,1139543759182545066),(1328,995415378779332754),(1334,8966117537147685855366),(1335,968374537145409671),(1336,1135026963334570077),(1337,1139547611231781052),(1341,999920078253432971),(1343,12987016787981905813536),(1344,65289410570967669760229521),(1345,65289410719586457463455889),(1346,942110),(1347,132506990543024),(1352,914332989407846546),(1354,8191345281055680061597),(1355,1135026959375114270),(1356,120410147537030),(1360,136353804386393),(1361,684613670324084766),(1363,1049460773465284818),(1364,1818799),(1366,991262),(1368,100059182391311),(1369,1491031),(1370,100059182276625),(1371,12987016787981637378080),(1372,1134986279256858705),(1374,119860794843274),(1376,824254950284607626),(1377,981870491076845706),(1378,132502963740838),(1381,9298276039463032807607),(1382,15973703895),(1384,139104127246514),(1387,819684821075894287),(1389,1012654900665982928595003260938),(1390,999919527893885067),(1391,1085463728873414798),(1394,133056746307754),(1395,1094478076094898346),(1402,981870484633411611),(1403,86446239585456102966550542),(1405,85768014356507),(1408,1094495120403939478),(1409,279803768724178316658479456278),(1410,12322780866295170981919),(1412,139104529899703),(1413,6442835983),(1414,1071960626908446886),(1415,11806425149670160719904),(1422,117660629778465),(1424,15237519564973598654478),(1425,11143175525098584399910),(1426,123315045737123898500644930),(1431,710651031360953757292124667930),(1432,1288112508703596570),(1433,14362787926),(1435,963823652342865937),(1444,117660697673881),(1446,106390084321065885076029457),(1450,309514329630138465305336471574),(1451,3579082725450198679584),(1457,8781469930986696687759),(1461,12765583798204147130397),(1463,139104933011676),(1464,1139547611231649980),(1470,14955417426364607916704153666395979791),(1471,1121528814340046993),(1474,1071952929991303310),(1476,10551893420373096783894),(1477,86441406191725022686732313),(1486,136128068075627420567365118791552516448262),(1487,9335151509913206481083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43623a831b0b25 0x48e24c822914a1 0x2e12092c1890cf9 0x60c340415583b6) (w 0x57e14482a10566 0x1d420c0c39f02ed 0xc643518683030a 0x65658e817d105e)) (q (w 0x6543208b370ea1 0x6662088442832b 0x75c14d8225149d 0x1f3c04387a28383) (w 0x2d8c10841d5843a 0x81e2088a7e83b3 0x73c007824f1109 0x42c15b80150212))) (q (q (w 0x2a44201400f82f6 0x284005410b87fe 0x70c27589ff15ce 0x182050c2a303ca) (w 0x16843cd817900e2 0x484355818311ae 0xa6c39180a10f1a 0x20c2030c2a10d1a)) (q (w 0x7ec0f68061115a 0x1840e184ea80c3 0x51c09f81648143 0x70c05080cb0016) (w 0x75c0308ae70892 0x18603081d70502 0x184050c49b1619 0x14c275416583c6)))) (q (q (q (w 0x594002849b042a 0x7020b2c06103c6 0x73e132887f0a4a 0x16843cd87cd125d) (w 0x83c5868217056e 0x192c355818d0e8e 0x2c03087c7011a 0x73c3918165047e)) (q (w 0x184130849b03ca 0x3e00782b280c3 0x9740eb80a10501 0x842030c06104be) (w 0x176c33d408d8936 0x1c32050c6730d0a 0x8120b2c765026e 0xa6c30741cf843a))) (q (q (w 0x75e292822503ae 0x24b20f1c4ef0001 0xc6c2d542058a72 0x8161028b0e8417) (w 0x2af20d0c1a11501 0x4ec0b3420d80ae 0x88c3d2892e842b 0x8f624f86a68457)) (q (w 0x150a11fc1e30ed9 0x62c334424b89a6 0x1a9a0c5c6a90eda 0x41e4268667020e) (w 0x1d32127c4f10001 0x1e3433886511252 0x8618d802084a3 0x4064d583dd0201))))) (q (q (q (q (w 0x1a2c32482970ff1 0x1aaa139c7210f0e 0x2c3c390423d847a 0x2e243cd81e30b42) (w 0x9e654b86a683c7 0x9fe5c488611609 0x1dba14aca2d0e39 0x21ea14bc4e10682)) (q (w 0x292a155c147027e 0xab629281e91116 0x19e002806705e1 0x5d4015826510c5) (w 0x1b6a0ebc1d70482 0x17a0ebc1d70536 0x1f64157c525159a 0xaa428e852109be))) (q (q (w 0x213c22f42b9891a 0x15bc3ad86af087a 0x75c38884430bea 0x102c337883502fa) (w 0x137c1578aa10572 0xaa424685210a3a 0x1eec51d42b984c6 0x1d6c33782c3109e)) (q (w 0x1da435781850876 0x39c3de42c784c6 0x19bc161833f00ee 0x5f40d281a30c9e) (w 0x1d6c16386911066 0x1da421d86af0e96 0x4dc0a7874a8587 0x5f40d2864f0d5e)))) (q (q (q (w 0x1c4416184111066 0xb1e15c879303ae 0x2f41ba84bb0499 0xa4420888411312) (w 0x22ec2f581cc849b 0x2f42cc878f06e6 0x4b414884110efa 0x41433740bd8472)) (q (w 0x178c2b1815b04c6 0x4160968b6b0c2e 0x19bc1e680bd0e95 0x1abc074810504c6) (w 0x1a443c982910822 0x22c205ec1d70e22 0x95405e8a3b049a 0x1a4409687930522))) (q (q (w 0x1aba05ec1d70e22 0xb1c34880bd030a 0x75c38887930586 0x98c16240bd8572) (w 0x4b60be8832820b 0x2f2082c175020a 0x56e0eb8175037e 0x6fe1128525111d)) (q (w 0x12bc23f850f0f0d 0x1114221833709fe 0x159c3cd86210bd2 0x8942928aad0fba) (w 0x69c334424d89d2 0x111422183cf0f86 0x13a43ee879b0bd2 0x2f40df8071049a)))))) (q (q (q (q (q (w 0x69e05e8aad0572 0x68c3cd85e90395 0x104443d84610d26 0xf8c15c81d7034e) (w 0x1f720d3c1bf00e2 0xec3548787165e 0x83c27384e904b6 0x29c457d828903da)) (q (w 0x1c40d388330576 0x414112815b037e 0x2f415c852507c6 0x1d4c3ec403b82ea) (w 0x2f4100803b09d2 0xee13288e704ca 0x2f6154848d0a41 0x5d4132802b11cd))) (q (q (w 0x6044b441058076 0x1aa440d879b0252 0x1c82094c4f50b42 0x4a627a812911ae) (w 0x2062018c03102e9 0x93c1ca854d0542 0x89c0ba41298252 0x1c2c0948ab282b7)) (q (w 0xac3a0412989ea 0x606554802b82ea 0xfac05082910ed5 0x159c2ca885d04ee) (w 0xaa0d3caf515ee 0x22aa015c1810076 0xf12012c027004a 0x1f04005401f803e)))) (q (q (q (w 0x26c06482828077 0x26c24d88f68137 0x46c011409b800e 0x38407586610e7a) (w 0x288c0c18177014e 0x10c2c0852f0d42 0x1e6c3db81cf1646 0x7e40f985a10d02)) (q (w 0xa2427182b10542 0x1d1c38b8ae7043a 0x34239872b0d72 0x16d4238808b000a) (w 0xac24d8175038e 0x6e4293862b04e2 0x22d4090824104c2 0xdb41fe847a801b))) (q (q (w 0x7ec5658507076e 0x22d404d827d0546 0x9042648025119a 0x1a82011c5271032) (w 0x1c5c3a68681082a 0x4fc0a382a30e7e 0xac011800b00b2 0xd4c45a85270136)) (q (w 0x3426484cf119a 0x16840af400d8482 0x1a840c181770f36 0x22cc09087170d02) (w 0x37c01582410542 0x16fa006c819001a 0x1dd2011c2cf1356 0x10ec457402b8322))))) (q (q (q (q (w 0x22e26b84c68087 0x25a04dc007120d 0x16401d4097800e 0x16616482e08077) (w 0x53a064c4970221 0x33c3d540eb831e 0x2360f2808c819f 0x236a088c4fd0705)) (q (w 0x1e940bc411b8012 0x1e9a03ac0750436 0x21c0ba414f87b6 0x6060c9817a82bf) (w 0x21fa0c1c2a30a3d 0x223c0ba4105820a 0xdda0c9c071010e 0x99408241b995ea))) (q (q (w 0x6fe19c8300820b 0x199a0e5c5b30995 0x1aba0ebc2c510ce 0x24fa025c6a70096) (w 0x29fc02586ab0922 0x25cc34e404b8d4e 0xa240c3869b112a 0x19cc20984d716e2)) (q (w 0x1aa20c3c5f50b52 0x1abc350823d08b2 0x41434c41e58d56 0xa244b984ed0d3a) (w 0x12140f2423d8a42 0x1abc1e7823d08fe 0x12c2fa85a9030e 0x1a9c33984130d42)))) (q (q (q (w 0x28c318404b8d4a 0x1aac19b8187867e 0x1a744908a7f088a 0x1ac420986a1020a) (w 0x19cc16282af0096 0x195421d86a50d4e 0x2af423c404b948a 0x76c2408229095e)) (q (w 0x18942d141e58912 0x1f7a11ec28f1362 0x842126c28f0c4e 0x12ba127c05514ae) (w 0xc7c243810d03d6 0x98e244859284b7 0xc07484e904e5 0x37c02580371486))) (q (q (w 0xed401e8175020a 0xb64108816f048e 0x1402a888b055a 0x7dc0fd81f10796) (w 0x8e4157834f03fa 0x131c1c9897f130a 0xb3421d859306ba 0xb2c30a80cf0a4a)) (q (w 0xb342c9848913d2 0x2b2001c43b0a4a 0x1bb2056c17d02d6 0x15e2074c66501ca) (w 0x13c0b841c98392 0x5aa132c151029a 0x24941424273897a 0xa8403581ef013a))))))) (q (q (q (q (q (q (w 0x4840be817884fb 0xa8413e816f02e2 0xa8c568852084fb 0x19444e886428507) (w 0x1a72151c6390c76 0x1a9434d86b113a2 0x1cfc09b87008553 0x5a416242b18d42)) (q (w 0x1344290416982fa 0x57451181a68573 0x1d0411e870082bb 0x21dc47642c38e7e) (w 0x29fc2f485ef0b86 0x7f42c942c78a4a 0xf9407442df80da 0x18242b7817902f6))) (q (q (w 0xbec23a847f11fa 0x3a4208857c85c3 0xcf417081810c32 0x3a613c8a2b1452) (w 0x3a451482c71455 0x3a621d8525144e 0x60629281db03b1 0x1d94386824d0e45)) (q (w 0x7ac52b42c78f1a 0x1bca170c1810a4a 0x15bc02387fb08a2 0x17d452288511456) (w 0x33c26642f5888e 0x215c53f40cf86ce 0x289a185ca271492 0xc2e185830f810e)))) (q (q (q (w 0x5bc515887b0096 0x1c0d580dd02d2 0xf400182af0876 0xbd4074416982ea) (w 0x27427083bb144e 0x2c05580cf1446 0xb240b48095006e 0x2444086859305f6)) (q (w 0x7840f781f11452 0x14940ef81eb03da 0xde21d8175007a 0x5f4515830b1451) (w 0x5bc15d887b0096 0x1440fd80dd04d6 0x295c004888b05f6 0xdc1e5847d08ee))) (q (q (w 0xabc170803d02ea 0x256292843b0006 0x33e15681df0795 0xfcc42e81b90141) (w 0x288c12584d30b0e 0x12c0d482c9002e 0x164c17d80ad10f6 0x24440a8816f021a)) (q (w 0x7b40f081ef03e2 0xabc29281d103d6 0xf406e810502ea 0xc04a84db019e) (w 0x181c15840a18876 0x942074c86d02ca 0x288c074817912a2 0x21ec02581a905e2))))) (q (q (q (q (w 0x11fc0fd80ad02de 0x222c02a82fb00a2 0x11f423b8a57000a 0xbc06780a10796) (w 0x149401e817501ba 0x136c00182af0876 0x5e2028c095020a 0x5ba04acaf70736)) (q (w 0x28613981ad05be 0x76c067c24f0795 0x10ec292805101d3 0x1494074803c80a3) (w 0x76c29280ce81d3 0x9043f340cf8876 0x1e6c511809482cb 0x12c0d485a100ce))) (q (q (w 0x7ec05080ad0d12 0x11dc52b8105005e 0x222c02a81e10a22 0x3a406e8525055a) (w 0x131c1b380030876 0x14426780cf02ea 0x5c0ae4055855e 0xb2443d804b0352)) (q (w 0x164c0b782fb015a 0x6ac4888105021a 0xdc0f881eb03de 0xf2c0f6800b03be) (w 0x374067817500aa 0x8e41a9836701d2 0x14426784c9098e 0xc157843b0a4a)))) (q (q (q (w 0x10ec12d82628007 0x1dba001c5250006 0x14c0a84017858e 0x14601e809c806f) (w 0x242a02ac09f0e4d 0x17a425189e3039a 0x15ac3cd88770b42 0x12342c94067867a)) (q (w 0xae204fc5250876 0xc157809f0916 0x52c30181c88007 0x3740d68170813f) (w 0xb2416688a707b6 0x15d404f805b0612 0x704091822703ea 0x91421d852514a2))) (q (q (w 0xabc00184c10482 0x2af204fc165050a 0x7fc2578479009e 0x11e2050c2330912) (w 0x1360fe804f009a 0xe41d483a70051 0xb2434988a70122 0x16c184859b0016)) (q (w 0xa601e82850876 0x2142f48b4d1451 0x1e6c5158a4706f2 0x2ac511883f04fa) (w 0xed407f801d0c06 0xbbc16582e901ba 0x142c453817d05ee 0x15d423c89ab0576)))))) (q (q (q (q (q (w 0x284026802912a6 0x10ec29281c504d6 0x60c1208245098a 0x5d401e8165050a) (w 0xabc00184c1013e 0x604109401d83be 0x90400e829b03e6 0x139428383b4803b)) (q (w 0xb2416684cb05b2 0x2c1848ac306ce 0xa8443e860300b6 0x10ec29281df0502) (w 0x7445982af0506 0xe8c1ea87b0803b 0xe611281808053 0x1a4c189404d820a))) (q (q (w 0x3ac45d80850522 0x291c09b81050822 0x28a41f087dd0ace 0x4140438379020a) (w 0x289c21d8105148a 0x41400e804d02ea 0x1a4c4198050809f 0x76401e405182fa)) (q (w 0xaec0f681050a4a 0x5f402881970462 0x75c0254091809e 0x13c0288091013f) (w 0x27c0c0803c809f 0x41402881970462 0x28ac53f8a268123 0x9ec0e884790912)))) (q (q (q (w 0x1e6c17d85950bd2 0x149404a81a70ace 0xc3c21d8af510f6 0x1340ba8a2907c2) (w 0x41400e804f0472 0xe401e404d8122 0xe6082804d0096 0x7bc0fe806f04b1)) (q (w 0x30c01c82a702de 0x13c12380090196 0x74157843b0a4a 0xe615780bd020a) (w 0x1a843a682c30e2d 0x1c0418b87168097 0x13e00b86aa809b 0xde41f088c50109))) (q (q (w 0x13e0cf804f148a 0x1be32284e10545 0x13c03780771489 0x67c29082fb0096) (w 0x89c0fb81f30aea 0xf40c081e5042e 0x74157843b0a4a 0x1044075404f8072)) (q (w 0xde409b8a47010a 0x28a45138a4507c2 0x492048c01d0876 0x1c0438b8661051e) (w 0x2d5204ac6e90562 0x89c0c0409f81ca 0x93451240918122 0x254043837907c2))))) (q (q (q (q (w 0x5d45228a29148e 0x13c00e843b0122 0x2dbc3f3404f8072 0x64a027c04f055e) (w 0x2dbc1374091842e 0x24411e4095855e 0x199432d8671049a 0x24633386610cba)) (q (w 0x1dc0ba82270ca1 0xcf42de40a1810e 0x28430c83371572 0x28610b8137047a) (w 0x24bc0ba82270c89 0x26c42d0879b0782 0x85c09b80a10eea 0x89c4a2806e8143))) (q (q (w 0x1ca40ba841103ca 0xbec050802f0e3a 0x28629282170aea 0x10440f28a7f058d) (w 0xbc38e872902ea 0x120c033402f8a4a 0x2adc53f83cd0792 0x822033c79b0bd2)) (q (w 0xf2422a85af13ca 0xcdc2238333079a 0x7942448a8702ea 0x1dfc3c38067002e) (w 0xe740e6824d0d8e 0x15ac2e38589026e 0x1e6c2d089e30bd2 0x1dd200bc1930fba)))) (q (q (q (w 0x17a401780170516 0x2840c987dd0f36 0x10ec08380950122 0x168c15940178a4a) (w 0x1c5c026802f851e 0x25400b87410e9a 0x28c31c4017820e 0x29fc19b833f0e1a)) (q (w 0x2e743d6404d888a 0x1f8404380e302f2 0x88425240678ade 0x278419981b708a2) (w 0x18e2051c0e302e6 0x58c056c193044e 0x5e205ec52502f6 0x2f405180eb015a))) (q (q (w 0x5d40f2870d067a 0x170c43b89db00ce 0x17a42f785a90ade 0x1c2c208804d0bea) (w 0x1bfc38487130dfa 0x5c38387010d6a 0x10ec08380950122 0x56c32140178a4a)) (q (w 0x24bc043804d8326 0x1cfc292895702f2 0x74a033c28f0876 0x27742c1858f0366) (w 0x5ec07185290a66 0x28e29282170326 0x6cc0e981bb10a9 0x38c29985830b1e)))))))) (q (q (q (q (q (q (q (w 0x1dc02640ad82f6 0x28c056404d810e 0xa3c4d785a10f7e 0xeac0df8b048147) (w 0x1a2056c85508aa 0x14ec55b8069879a 0x1d8439786bd0eca 0x1a422340bd8e7e)) (q (w 0x2b410b84af066e 0x2f40f2848902ea 0x16842d385c31022 0x27642e080a313c6) (w 0x924026817b01c6 0xa3c033812f0266 0x1dac382871b0ec6 0x1af439787610e7e))) (q (q (w 0x95425a80170ebe 0x10ec08380950122 0x1fcc35840178a4a 0x188a026c69b0d3a) (w 0x9e40268337030e 0x41c00b86a10d4e 0x244a00bc43b012a 0x99c27280290596)) (q (w 0x3e41b382430996 0x7401c804f002e 0x15b43ee85c88053 0x1c421d82671276) (w 0xf40ed85250422 0x7401c804f002e 0x1d7c5908764809b 0xbec05085a100ee)))) (q (q (q (w 0x89c02582b500de 0x79402682170aea 0xe40278017007a 0xa3c292843b003a) (w 0x1e4c38887270097 0x5c13386af00aa 0x136027801d0072 0x99c29f804b0a9d)) (q (w 0x13c00e8039002e 0x19e11384668097 0x1a7435582230c61 0x12c4a340698552) (w 0x7940cf84e100d2 0xe40278017007a 0x134292843b003a 0x19c560820e809b))) (q (q (w 0x90c473804d044e 0x149401e826703b6 0x740278039002e 0x1a9c025877480d3) (w 0x2c033819f009a 0xf40348a6f0052 0x7401c804f002e 0x45408980b68053)) (q (w 0x834005808f01a2 0x29bc0f988910fea 0x130425f814d0a42 0x23544d689bb091a) (w 0x5c01e80f90052 0x149400e8039009e 0xe00182af0876 0x291200bc7b50b15))))) (q (q (q (q (w 0x3d4068401d820a 0xe6132816a8053 0x12e36981051665 0x29ca026c9430e45) (w 0x1c32027c48d10fa 0xcec5924067867a 0x1f9a034c443088e 0x26ac1c683a51182)) (q (w 0x16c4b183030f6a 0x10ec02184031336 0x26ac3d3406f86c6 0x31c460800b0fce) (w 0x226458088c9060e 0x132c11c82770242 0x1bc2058513099e 0x18842ca843b06c6))) (q (q (w 0x23e16286a680df 0x8aa048c0d90429 0x7bc5734095831a 0x226402f40a183f2) (w 0x1c0018a6c8147 0x10ec1b188b8815b 0x2f63f689ce816f 0xd44501832307fd)) (q (w 0xfb2061c2ed06c6 0x6443b740cf826e 0x1c4b540d18d56 0xacc10b81bc81bb) (w 0x4141be40e9856e 0x1f3c4098ab6821b 0x48e00185268227 0x1aa2097c0030c55)))) (q (q (q (w 0x12c20a5c4f7030a 0x119424b8a1f03ee 0x52c3b6414d9342 0x1f2c21c414b89ee) (w 0xc48e82c90596 0x17aa0adc14d06c6 0x110c037c16100de 0xeec32b876d0f0e)) (q (w 0x534345814b02b6 0x102c3f384f704e2 0x412a84f91666 0xbb448e414b89e6) (w 0xc1b1814b0f32 0x13cc00084f91666 0x13e4599805f04aa 0x52e12a84f30002))) (q (q (w 0xd7426c81cb0765 0x13dc0c5414d8006 0x121c28484aa82b7 0x13e459984971356) (w 0x115a0aec2550fce 0x1db40b0c18b04d2 0x58e27b82550fce 0x231a0b2c2551029)) (q (w 0x1a2c1c0824904ae 0x1aa435f87770e66 0x1ac169416989ee 0x5e43248071046a) (w 0x1aa43a28249125e 0x58c0b2872102d2 0x13cc0008b6f0f0e 0x9543f3814b0eda)))))) (q (q (q (q (q (w 0x1c0c1bc416589ee 0x1aa40b28121026e 0x13e4599800309ee 0x52c279800104aa) (w 0x2ccc0ae896282cb 0x954279800109f2 0xbec064415d8296 0x104435480e511ba)) (q (w 0x594428815d06f2 0x1db45b7878702c6 0x9543f384f30002 0x2472064c4f70296) (w 0xc16583d306ba 0x10445b78a4682bb 0x1d140a5813701d6 0x5744c780850eda))) (q (q (w 0x2ccc27980010fce 0x95427b80c909f2 0x5962f6891c8297 0x52e27b814b0d51) (w 0x263c0a580c306f1 0xc3f380c902ba 0x412a84f91666 0x1bc22040c389e6)) (q (w 0x1e1c021840b0852 0xeec4d586570606 0x28ac27b8745067a 0x413887e70186) (w 0x95427c8b3309e6 0x29fc17d88f280df 0x3d409e818b0146 0x217c21c88d30016)))) (q (q (q (w 0x2a9c168840b0592 0x209c3d38963123a 0x1d1419e806f116e 0x1f9c0618a2b0006) (w 0x95427c8b3306c6 0x13dc3b684f30002 0x13e459987e702ba 0x1be279800104aa)) (q (w 0x206c2f4816114fd 0x1db420886a90c16 0x1d141bc80c31456 0x1bc02f8b6f0f0e) (w 0x427b84f91666 0x32612a87e709e6 0x37c354816116a9 0xc06483530766))) (q (q (w 0x17c5b7878706f2 0x427c8b3300de 0x1db419e87e709e6 0x1d1412a80c31456) (w 0x27c35440c989ee 0x1bc1bc83db10a2 0x1d140618a2b067a 0x2ccc3f380c90eda)) (q (w 0x27e27b825509f2 0x2ccc3f383db02b5 0x24fa061c25509f2 0x30c04f8a470916) (w 0x2ccc02f80c91356 0x1f9c279800109f2 0x1db2037c06f04aa 0x102c49c409f8272))))) (q (q (q (q (w 0x30e204840305f6 0xbec2f4807f07fd 0x4840bc86190f36 0x114117407f8186) (w 0x1034207883c808b 0x26ac0a682ce8187 0x4e650680008193 0x18da0a5c6250001)) (q (w 0xeec470414d95ae 0x4140ef8a5e82b7 0x193c0c7877282c3 0x4145a441698d5e) (w 0x5bc040826c82df 0x2040c10502c2 0x2b4000412f825e 0x5860cd8718815b))) (q (q (w 0x2b12028c0510589 0x2a8c357416f8452 0x6061b1800082e7 0x20c1c4cb0001) (w 0x131400041878fda 0x63625a836e8317 0x20c7c4d70001 0xd9c000419386c2)) (q (w 0x66e1208000832f 0x20d3c4d90001 0x90c00041ab848a 0x6ce44c8000835b) (w 0x20dbc4b50891 0x240c00041b98bba 0x6f649f80008377 0x20dfc8ab0001)))) (q (q (q (w 0x209c00041c18c26 0x72632b8000838b 0x20e5c3690001 0x281400041d393d2) (w 0x76e480800083b3 0x20f0cacb0001 0x2b9c00041ed8f4e 0x7c6539800083df)) (q (w 0xe1a0fac8190001 0x17400041f7896a 0x7e61f3800080bb 0x20fec2f30001) (w 0x2c0400041ff85da 0x83e25a8ae4841b 0x2108cb710001 0x12d420e421387de))) (q (q (w 0x88e25a82dc842b 0x2112c4b50ead 0x12d40bf422791ee 0xfe25a803e82ff) (w 0x208dc11b0001 0x12d4247422b8aa2 0x8f628180008467 0x2069c4b501a5)) (q (w 0x10c000405f80be 0x90658480008087 0x26da121c8ad0001 0x12d406b4245896a) (w 0x22e045800081af 0x211fc4b5047d 0x22d4000400d801a 0xee01d8000848f))))))) (q (q (q (q (q (q (w 0x2010c4b50041 0x12d40f1414f829e 0x7e00f800083c7 0x2012c0250001) (w 0x13c000424b96de 0x93e4b18000809f 0x2051c0a30001 0x234c00040038006)) (q (w 0x286050800084a3 0x2126c24d0001 0x12d406e41238246 0x2f605e800081bb) (w 0x212bc9410001 0x5740004259916e 0x2de05b800082bb 0x1f6a000c0c90001))) (q (q (w 0x5b2064c2230006 0x23d2060c0c102a2 0x614377425b867a 0x13a437942638d32) (w 0x2ec34986e484cb 0x98c33c8ab50c6e 0x4b413186788177 0x98e11c8182825b)) (q (w 0x1b92136c00f0dc9 0x17a137c0bb135e 0xf7a069c7e301a6 0x3ca13dc465069a) (w 0x9ee248827b12de 0x1be213ec4f30175 0x31c106426584ca 0x31e0ec8139047a)))) (q (q (q (w 0x1bd431b82350155 0x1f9a0ecc33d067e 0x28ea045c1810116 0x1a6404586fb123e) (w 0x2a5420186790242 0xc1dc80df0176 0x71437783bb0302 0x2b74005408b818e)) (q (w 0x23244d581ed047b 0x4e40d581810006 0x8c40d44139818e 0x6c0a680a90156) (w 0x5e406f80710772 0x1e6c34c80bb02ee 0x53c1dd84430bd2 0x76c191832b03da))) (q (q (w 0x4840a181470872 0xc05d81b90272 0x70420580c70302 0x22742b78b308157) (w 0x2ac22184270bea 0x1a640f683bb0dde 0xc05d814703b6 0x2ae20580c70302)) (q (w 0x2aa09cc13904c9 0x23d2055c1390242 0x1ba4377832103b2 0xeec0e987c5059e) (w 0x2dc0f682d70036 0xbec0a382d103b6 0x2ac02184030116 0x60400180bb018e))))) (q (q (q (q (w 0xc0c4d587e68037 0x269a045c1ed0086 0x9640c182e7071a 0x2c06280cb0772) (w 0x10c201805b0116 0x98a02dc1810006 0xa444c48277099e 0x22e37d80bb0dc6)) (q (w 0x2ac40a688090d91 0x1ba405d82d1008e 0x226c4c986cb0d32 0x72c0a3800b0d32) (w 0x19e405181210116 0xc4d08423126a 0x14ac19e840b0302 0x16c3778ab70bea))) (q (q (w 0x11e05d83bb0dd2 0x1bd402383d70fcd 0x109c0458678808f 0x5dc06f889d0852) (w 0x60400181210d32 0x110c2fa852b0ade 0x102c1dd80bb0dde 0x9bc37d408b80b6)) (q (w 0x19e431b842b12fa 0x102c05d88e5128a 0x6cc06f82fb0d32 0x1b8c04581fd041a) (w 0x17d42b785a90f32 0xeec05d86ef0886 0x125c374805b0816 0x25f4136408b808e)))) (q (q (q (w 0x25140bd80410c6e 0x1ed406f865902ee 0xfd418e81fd041a 0x1b9c35986f105f6) (w 0x156c2b785a90f32 0x2ec37784430bea 0x1ba402d840b0776 0x2ae02384970d32)) (q (w 0x18dc55883590d91 0x3ac0bc80b71136 0x72c47f81210016 0x22c34c80ab0146) (w 0xc3748047092e 0x110c2fa856f0302 0x102c1dd80bb0dde 0xa4c377404780b6))) (q (q (w 0x17a44e986fb0bca 0x11fc2b3879b0c42 0x1a6433c847911ca 0x2b74128805d0dc6) (w 0x2ec1fa80c50016 0x37c0f6805b0816 0x59455386e904b2 0x22e0c08003008e)) (q (w 0x20c03e8535045d 0xcbc19a84430672 0x15ac3cd85c70bd2 0x29fc1e483bc8157) (w 0x17a430f84450886 0x1f9c50f86f48273 0x1bec09c85c30f2e 0x1b8c47286790856)))))) (q (q (q (q (q (w 0x2ac5c486c9017a 0x2ec37386b30de2 0x37c168805b0816 0xb6416d86e902ca) (w 0x2cc23782fb038a 0x2c34c80f50cb2 0x24340c184cf0036 0x96404581b3060e)) (q (w 0x60402381ed0006 0x2c0c377401b8dde 0x126c37a86c90d32 0x37c374801b092e) (w 0x16c205804704b2 0x203a00dc0bb0006 0x12140fc818f132a 0x16e07e80dc808f))) (q (q (w 0xf82045c40b14fd 0x414076406f80de 0x2ce0c6805e8157 0x1407f81a31105) (w 0x1407f810f020a 0x34c01c40bd820a 0x5040d1810f04d2 0x3fc05e82a7027e)) (q (w 0x9d405ec105000a 0xb3421480b281a7 0x268409e816a81bb 0xb0415f80ce81ff) (w 0x43e27b8732819f 0x1c5434f81910e61 0x171c3cb87308273 0x1cb427a8732829b)))) (q (q (q (w 0x1bfc3f2867e82cb 0x37c12b82510d3e 0xc3988a090016 0x43c37380970302) (w 0x197c0ce825a82d7 0xaf40f6814f0776 0x1b9c0828715057e 0x1cd40b28731021e)) (q (w 0x15bc0b58164831b 0xafc39887970b96 0x5ae0c682bd0e6a 0x5ac39c84e90e65) (w 0x2b7c367416b8e56 0x3ac31e861b010e 0xafc15e812100a6 0x1c5434f819102d6))) (q (q (w 0x1cc408786e7020a 0x14c18381b280a7 0x42a029c72b00ba 0x14c2058a7b080e) (w 0x14e0c080030012 0x1ccc4d584e90e71 0x176021824f0606 0x6fc44e84290291)) (q (w 0x2c44d80fd041a 0x604001810f0dce 0x1b9c04b805d00a6 0x12241714053821e) (w 0x14e029816480bb 0x592075c05f0495 0x2084398412f825e 0xedc39d867f0776))))) (q (q (q (q (w 0x97c12081f50542 0x149438a81c7004e 0x1b9c0b281050936 0x4e413f4027821e) (w 0x9c13080df0d3e 0x1494006849b0d9e 0x66c08282bf057a 0x48c013c10f0dce)) (q (w 0x9e0138526821f 0x9c029810f0879 0x33c0a685de804f 0x14c39782bf057a) (w 0x1cd439580270dfe 0x1cca013c69f025e 0x1c82013c02709de 0x584001805389de))) (q (q (w 0x1f409a8178819f 0x9c0708ada821f 0x4be001843c8247 0x7ba09cc95702ed) (w 0x1ebc0bc414d8542 0x10144f8814882c3 0x59620888ea8293 0x79204fc09f0ea9)) (q (w 0x69c0c1416b8a4a 0x12b40db81ad059e 0xfdc0e1800b10de 0x5bc114816b0606) (w 0x1224240805d147e 0xf0c223405d8a4a 0x5be27a866882d7 0x4dc38581b70f91)))) (q (q (q (w 0x85421d86a90ec6 0x344391418d8242 0xa840ef824481a3 0x68e3a78002833b) (w 0x1dbc3b281650f19 0xeec1a981810482 0x91c1db83b90242 0x1d3c515802501fa)) (q (w 0x12e40c140258346 0xe041488989099e 0x52441c840b0f1a 0x22f41dd89ab0606) (w 0x2421d849d0766 0x32c06287790d82 0x6140a2870d019a 0x1aac09e868d0ede))) (q (q (w 0x8aa062ca21004e 0x3145108a2b0e9e 0x32e07a889c818b 0x5163e881530885) (w 0xa20a4c0f50765 0x9c41e4029832e 0x596013857282a7 0x120a0cbc0270a51)) (q (w 0x9c1de41a7804e 0x6ae0138b7c8353 0x4a0d6c027045d 0x9c0074013804e) (w 0x1a60138068801f 0x112061c0270185 0x26343914027804e 0xa24152829f0fa2))))))))) (q (q (q (q (q (q (q (q (w 0xf8c02f8a20808b 0xf8c3c680450422 0x6ec2ae86aa808b 0x26c012800b044e) (w 0x6642fa856f1456 0x28aa012ca21008a 0x28aa012c02500c2 0xa244ab4045820a)) (q (w 0x37c07e803b1712 0x98423883b68077 0x1c8c0ba81890076 0x28ac08280610336) (w 0xee00186ab0e8e 0x3c3fd804102ed 0x17d42d4856f0ab6 0x102c37a866b0886))) (q (q (w 0x100c06f80fd01ee 0xc3608779041a 0x6440f683bb0302 0x4240ab8442801f) (w 0x15a43cd85590bd2 0x64407281250c6a 0x66c07e82608083 0x1e34181883880c3)) (q (w 0x19ac02c87b51042 0x4840a1868d0082 0x1dbc0228723001e 0x18437a81ed0776) (w 0x1aac00181811136 0x3140c08003047a 0x12741338a2a801f 0x127201dc03b0cd6)))) (q (q (q (w 0x1d9401d83bb004a 0x114068876f001e 0x9612a806e801f 0x23a01dc0090179) (w 0x126c0aa404183ae 0x1860598a60808b 0x1ee4222840f0359 0x191403a86a680df)) (q (w 0x31c51a40758e3a 0x13d4025408f81da 0x2f621d812a8167 0x82a063c1810805) (w 0xac39440d18066 0x114414682088057 0x4261d684a508a6 0x32015c1050055))) (q (q (w 0x1c4001808d02be 0x1ac446581790eba 0x48415985a10f36 0x7d4121828903e6) (w 0x19c4082872903be 0x1ac2001c81f04ce 0xd22001c0030056 0x65c2e6807300fa)) (q (w 0x103420780c302ca 0x1ce19e807e8057 0x23620885650fb9 0x49621d8a85025d) (w 0x55621d8225025d 0x1a2a098c131032d 0x10ec09784ef01e6 0x10ec09784ef0f0e))))) (q (q (q (q (w 0x5144dd878c81e7 0x102c20980f30876 0x3ce08184430332 0x20c070802b06a9) (w 0x1afc0c6817902ee 0xd52015c33b09de 0xaa070c1790106 0x17d42f4856f1036)) (q (w 0x49421d812f01e6 0x13bc0c6402b82aa 0x5d2079c43b025e 0x238403880870132) (w 0x68c0aa812501e6 0x1c4022402b8056 0x2384043809982ea 0xac19e8649031a))) (q (q (w 0x4bc2778155024a 0x6342cf402b8876 0x13bc0aa81250056 0x24ba015c43b025e) (w 0x4bc277856f031a 0x3ce09281550876 0x15ac016854b00c5 0x151c2bb892f05aa)) (q (w 0x1bc17f815307ca 0x209419981cd088a 0x1dc32385cb0bea 0x4941ca80f3067e) (w 0x10ec09784ef02aa 0xf341e48105019e 0x6d414c402d8056 0x103c0d680270b3a)))) (q (q (q (w 0x54a031c0e30822 0xcc416a82fd0aee 0x11142f485c30666 0x5ec07182b300c6) (w 0x16a42b7810f0fba 0xcf432383cd0792 0x118c0d388fc80c7 0x5e43cd87eb0442)) (q (w 0x59420883e50bf2 0x182419881cd088a 0xf2403185cb0bea 0x128a031c33d079a) (w 0x10443d68609034e 0x2d5c19e83cd0792 0x20741aa406f867a 0x2fc2b44077888a))) (q (q (w 0x5dc1ab823b01aa 0x6b401381970a6e 0x63403b840f0186 0x20c03782210d7e) (w 0x13bc19e806300fa 0x1e1a031c3cd09ce 0x1be0db8781100a 0x21741f6807785f6)) (q (w 0x65c0bb83570ace 0x103c208807d004e 0x9e4a483cd0186 0xb5401381350261) (w 0x9e1e680c30aee 0x15ac2e380770661 0x9c04180e302f6 0x33c03184ef0a4a)))))) (q (q (q (q (q (w 0x4bc0928155020a 0xac20883950876 0x19d413d86c4804f 0x9c36386c10c66) (w 0xb427384110826 0x414067802b00c6 0x10ec097812502aa 0x6340704027872a)) (q (w 0x17a42b7881b0d7e 0x49401384450bea 0x10ec09784ef02aa 0x5da013c02b079a) (w 0x1ba016c10f0246 0xfac25b82fb0352 0x159c42e862107d2 0x13bc292818d005a))) (q (q (w 0x9c21f8339035a 0xe5408280cf00c6 0x55401583c9079a 0x1afc21d812f024a) (w 0x9e21d812f09de 0xae21d80ed025d 0x13bc3b14027804e 0x10ec0978027005b)) (q (w 0x10ec09784ef0eee 0x4bc1338544804f 0xac06480270876 0x10ec11f812e804f) (w 0x152013c0270057 0x4b2031c3db09ce 0xf601e810509e6 0x1be21d84e7025d)))) (q (q (q (w 0x1bc02a826704f9 0x9c21d812f007a 0x9c0288106807b 0x102013c03d0056) (w 0x19da015c09d0d26 0x17ea01ec039022a 0x1ac0058171022e 0x19dc4d08041804e)) (q (w 0x9c005803300b2 0x4543f880b080a3 0x5040b681671342 0x9c03580510076) (w 0xee0be82a70056 0x36407f83d91505 0xac153803b01ea 0x4741d9403b82fa))) (q (q (w 0x3041298019019a 0x2407a80d900d6 0xe140304009804e 0x6601c80270766) (w 0x1ed408e8799145d 0x165a00cc0390032 0xecc030803d006e 0x9c00c80db022e)) (q (w 0xac00480d30012 0x26153803b02fa 0x10200cc1050339 0x2c019867700be) (w 0x14414e82f90032 0xa7403582f90122 0x8c40be802b0012 0x9c0c283f88013))))) (q (q (q (q (w 0x43200cc02b04d2 0x64004802b04d2 0x41405d82691086 0x13b40b440098056) (w 0xac08280bb04d2 0xc142ba40098012 0x2bc19380a68033 0x67c06887b48057)) (q (w 0x240be8043020e 0x41a01cc0b703da 0x7b401c89a107b2 0x41c0318009068a) (w 0x7cc0b640398012 0x2a201ec0b10077 0xe403580418bf6 0x41c1a2819f0066))) (q (q (w 0xe6004817d004e 0x5f401380330081 0x240838009033e 0x104035819e8083) (w 0x10600483450012 0xf2028c4570ed9 0x1c002801f02a2 0xd14036817d0152)) (q (w 0x13dc028401f833e 0x5fc06e801f0176 0xe400380271172 0x1b40be80330152) (w 0x240cf83450f6a 0x7e00481070082 0x41a01cc009033d 0xce00480390066)))) (q (q (q (w 0x7b40c582810181 0x248c002802108f6 0x7ac19283270416 0x164167802b03e6) (w 0x3dc08f80db0bf6 0x7c1a281070066 0x5f4004819f004e 0x16449182cf01ba)) (q (w 0x47c06d8007004e 0x41c019817d01ee 0x152003c009068a 0x7e02883db09d2) (w 0x1e0048107000e 0x9c1b2813d0801 0x8453d800a8043 0x241a28007004e))) (q (q (w 0x28c27780508043 0xd14003800b0282 0x682015c0210012 0x3d406c89a10f6a) (w 0x41c01084290056 0x86004819f068a 0x5a015c0650075 0x9cc21489a1006a)) (q (w 0x5f4183800b01b2 0x67c1a28107000e 0x4f400540338012 0xd1401080330282) (w 0xb62010c0070012 0x41a019c2e5000e 0x260200fc009003e 0x9405d4039804e))))))) (q (q (q (q (q (q (w 0x2400f81070072 0x3d4056401f8066 0xe600481e68067 0xee01f80f904f9) (w 0x1ec1648035002e 0xd14003802700be 0x5f408383db033e 0x9c01d40178012)) (q (w 0x68406b403b800e 0x3d406c835f1412 0xd1400380270076 0x2408383db033e) (w 0x2ea01dc0210072 0xaa01ec0f909ee 0xbac05880a9006e 0x19401e83b705b2))) (q (q (w 0x5c01d80330016 0xd140108007004e 0x41c1ed8051033e 0xe4004817d003e) (w 0x7fc02b80ee802f 0x32c4d0800b006a 0x60406381b31192 0x1c0be80270286)) (q (w 0x240cf8345020e 0x17c0b6401f802e 0x5c0be813f00ca 0x4ec06c80288043) (w 0x5c003800b030e 0x1e0048345020e 0x67c00f82a10041 0x5c0048345000e)))) (q (q (q (w 0x9c21e40078076 0x5e1f8804e8013 0x198c00fc4f5013d 0x21f40fa4021804e) (w 0x66c29288b307f6 0x51c0ee40298012 0xce01382148057 0xf0c59980290095)) (q (w 0x860198021004e 0x84013801f0ea1 0x50c14a8138803f 0x66c38e88b30242) (w 0x8605e86a7020a 0x17a44f1853700d1 0x201c3cd82190b42 0xa3c07380871716))) (q (q (w 0xd641086828053 0x3240c78b9f0425 0x9c599804b0336 0x22cc0a18034806f) (w 0x243a880370006 0x2ccc025819b003e 0xcc0138719004e 0x149400b824a806b)) (q (w 0x1ad40d540178192 0x26bc0bd80150e02 0x17d42d4856f0ab6 0x2084073816b11f6) (w 0xa402e8174802b 0x1ddc3a286bf0e16 0xa600f876d006a 0xa4510833d0029))))) (q (q (q (q (w 0x7c013876d0e8a 0x5c05e80cf07c6 0x24019803509ea 0x17a451d854c802b) (w 0x4840a188cb0f36 0x540cd80211166 0x9c0048017017a 0xd40738033003e)) (q (w 0x9c519400984d6 0x28d2004c1070012 0x260138009020a 0x24013816f0cc5) (w 0x1ecc3af400984ce 0x5e062800a802b 0x9c51a80090191 0x2aa200fc62b0013))) (q (q (w 0x106c22240218012 0x6b403440278672 0xce01081748053 0x1a3201ac0090a4d) (w 0x21c03f833d077e 0x73c36040378012 0x4dc2e44039835e 0x31c3ed403b8a9e)) (q (w 0x4843c986910856 0x21ca01ec009024e 0x13a40c08787086e 0xf400481210fb2) (w 0xee111803b0a9e 0xf600480fd0221 0x56c2fd4041841a 0x422027c00900e2)))) (q (q (q (w 0x1e2c02ac21d010e 0xcf402782370e96 0x1d2c3c587850022 0x1f6c00f87730012) (w 0x8b2008c03b0fce 0x1db4088833d009e 0x1f3c24e404f8012 0x13e027817480af)) (q (w 0x13a424e815900ae 0x13a02bc79b0b42 0x13a424e8159010e 0x4400f805702f2) (w 0x463f387db0076 0x8b201dc00900e5 0x14c4021404f816e 0x22f41dc89a105a2))) (q (q (w 0x444020803d13ae 0x93a01ec0090302 0x2adc53f83bb0816 0x1dcc0a5802e8083) (w 0x1c44008828f0ed2 0xdec44f402f8446 0xbc2a787ef051e 0x3f454c402f8022)) (q (w 0x484115820d0366 0x15e01782230fb6 0xc202cc28f0271 0xb44021822d05f6) (w 0x281c1dc89d71342 0x37c1068a09117a 0x1d2c004818100b2 0xf4116815e8063)))))) (q (q (q (q (q (w 0x2408880b702b2 0x1f6c01884e90eda 0x44111854f00ae 0x5e2008c7e7005e) (w 0x4429f402f816a 0x4400387da8023 0x1dbc14780948023 0x1d0400a86450eea)) (q (w 0x19c38040318e0e 0x15e0a585a2807b 0x202cc4ef0e15 0x2a1c258848708ca) (w 0x3ec0564001892e 0x1e6c249874e80bb 0x89402c80330ffe 0x422016c02d003e))) (q (q (w 0x1c043178061843a 0x1c2c01e80330e1a 0x124c125878c807b 0x1ffc043879b049a) (w 0xa3c02b89b080c7 0x1d1c10e824b0e9a 0x17c010817500c6 0x92c078812a80af)) (q (w 0x15c02580790816 0xb400f8011007a 0x1d9402a8032805b 0xb43b1853b0e7e) (w 0x263c000402d803e 0xa3c4d88075042e 0x12c0ae80eb0eea 0xf043cd84f50b42)))) (q (q (q (w 0x4411f8aa902ea 0x543a0876d0e0e 0x1f7200ac009005a 0xc412483c10132) (w 0x12c02f824b0eea 0x4400a84ef09ea 0x1d7c3a0876d0e0e 0x21cc0174015805a)) (q (w 0x224005402d8d16 0x5404b81b700b6 0x4cc1868300805f 0x5e452485c114fe) (w 0x1e6c2e180130bea 0x21c10e87eb0f5a 0x1d3c35f802f02ea 0x7c02c83e309de))) (q (q (w 0xbe1128215002a 0x2018c2510015 0xcdc19f8639046a 0x60401d807f0e1a) (w 0x21c38580b30012 0x9fc16881c48003 0xbec06f80fd0202 0x604204820d1192)) (q (w 0xbec582403d8012 0xee421482d10086 0x50400b88c10046 0x15ac2e3801f006e) (w 0xec01e812102f2 0x21c0c0805d02ba 0x2dfa00bc0090002 0x10e2128037892e))))) (q (q (q (q (w 0x48430d83a10271 0x10c1ff840305f6 0x21c1cc833f0c92 0x10e004828f09ea) (w 0xe6419f80370c91 0x10c0c984f5010e 0x2884023812b005a 0x21c27a8399067a)) (q (w 0x5d400b804b0002 0x5401780110042 0x63c0e480b88003 0xc200bc0090302) (w 0x48451b820d01fa 0x1d341478845005b 0x17401640378e02 0x37c2e88992805b))) (q (q (w 0x1145048031052e 0x1c402e8181009e 0x141c0c140318012 0x9dc06f82390766) (w 0x16842b687bf02ee 0xc40ba8b0f0406 0x1d341478037005a 0x17400f8747002e)) (q (w 0x2438080110302 0xbc00087450166 0xb611f8001802a 0x46c08580190871) (w 0x13c24d800b04a2 0x57402e80090302 0x13ec5874019802e 0x640ba8b0b007a)))) (q (q (q (w 0x17400b8775051e 0x2cc3b787410e0e 0x4016876d003e 0x23a000c0150022) (w 0x660008015036e 0x2ea016c01b1469 0x1c0ca810509f2 0xc60b180ba805f)) (q (w 0x17c046824b148d 0x1f9c37689fd1562 0x1bbc0558a350036 0x840ba8105004a) (w 0x2431581050062 0x8408283e08043 0x241b281488043 0x76010801c806f))) (q (q (w 0x7da010c00915b9 0x2401f403d8012 0x10e0048396807f 0x8a006c0090019) (w 0x80404d40098012 0x1e00381948047 0x5e125801700bd 0x1a022c21d0941)) (q (w 0xf6c01b404789e2 0x204404581bc806f 0x2c3c10285a708fe 0x102c23f8606809f) (w 0x13c144821103e2 0x1a7435386ab0d42 0x7400880a4809f 0x1b9400c869880ab)))))))) (q (q (q (q (q (q (w 0x5200cc025003a 0x743728699005a 0x740294015804a 0x940008a84804b) (w 0xea00cc019003a 0x1ca4046871b0302 0x441cc804b002e 0x1c5c38e804d149a)) (q (w 0x7437e87230d3a 0x102008c0190066 0x27442d386a51022 0x13c3588a331362) (w 0x1a9c19e821d00aa 0x434d86a10d56 0xcc00c80150022 0x13d40284001803a))) (q (q (w 0x7c0008007003a 0x1e01380288003 0x2008c2710001 0x7a4000401583be) (w 0x760a380008033 0x2012c1430001 0xa040004027853a 0xb614280008053)) (q (w 0x2025c2870001 0x24c000404d8542 0x1464d98000809f 0x202ac1e10001) (w 0x7d400040218042 0x8e011800080af 0x202cc2330001 0x44094405b8486)))) (q (q (q (w 0x3600680008023 0x202ec2470001 0x284000405f8556 0x196040800080c7) (w 0x2033c2410001 0xc0004069829a 0x3e00780008007 0x2902000c02b0001)) (q (w 0x4659984170022 0xae0d880390d6d 0xe61838019041d 0x6401c81fb0059) (w 0x4005401d803a 0x13c4d588590012 0x60198023036e 0x14424684d5041d))) (q (q (w 0xa240f14009802a 0x37c12e8029044a 0x240028019007e 0xcc01181050002) (w 0x162000c0ed0e9e 0x10c28589ab0606 0x7400580fd007a 0x1db2002c0330046)) (q (w 0xeec11284ef0226 0x3f401e80430a16 0x894581823e8013 0x97400c804b00be) (w 0x2401f800b01be 0x40298023000a 0x1d3c01980ed020a 0x654282150446))))) (q (q (q (q (w 0x1600382190091 0x2004c5a10bd2 0x1143bc4001803e 0x200cc44b089a) (w 0xcb453f4001808e 0x7639187170e3a 0x8e00080171469 0x8e011800100cd)) (q (w 0x5cc08940298fce 0x48402d402d8d4e 0x21c0ea816103a2 0x874000800d005a) (w 0x41c29f849d0066 0x5e4090805c805b 0x3401980870002 0x7c01640398002))) (q (q (w 0x1a014c0230052 0x28a442880078026 0x168410e8a27148e 0x29143e785a71022) (w 0x1edc43b802b0032 0x28943e785a10b4a 0x3c08380330052 0x1437d40138002)) (q (w 0x1637886ef0cb2 0x28a442887770011 0xf1c00284f7148e 0x1e6c2c485a10bd2) (w 0x21c4358b890ad6 0x86c4d48636800b 0x2624b8033042e 0x1eb42d085f5000d)))) (q (q (q (w 0x1acc3788009056e 0x28a4428815d01ca 0x400287e7148e 0x4c5228a270066) (w 0x28d40148a25020e 0x104103871a800b 0x13d400f8719001e 0x1c8401c879b0bd2)) (q (w 0xc006869d0e3a 0x41c01480050002 0xacc14480568007 0x401c879b0b42) (w 0x44c00f86aa800f 0xcc000800d0786 0x9e41dd824e8013 0x3c34a81130816))) (q (q (w 0xcc00486a3003e 0x1a9c32a8001001a 0x140838003000e 0x21c01d40038052) (w 0xcc35487450eda 0x41400b87e6800b 0x1e001800100ca 0x7c00784f70009)) (q (w 0x18a2002c0010302 0x291c1bc8a290822 0x1c0828033144e 0x4001801f001e) (w 0xc0828a45000a 0x16001810510a2 0x9c15d81a50109 0x42433c8217043e)))))) (q (q (q (w 0x1bbc37689fd0c8e 0x2ac437486f30036 0xcc08280050d32 0x4001801f001e) (w 0xbc0018105146a 0x1613380038006 0x60401b80210015 0x28d40008003029e)) (q (w 0x263f38007800a 0x1c74391850114fd 0x2e2d085e90566 0x2c3cd80390149) (w 0x9403380570512 0x24006801f00ba 0x289a003c001000e 0x3c01985170232))) (q (q (w 0x27f403040098002 0x1b943748ab10de6 0x40078a290012 0x1c0088a450066) (w 0x19c004c7e70046 0x3a400e400b8002 0x11cc0318057009a 0x16842f4805508da)) (q (w 0x1401a80390f36 0x2c00280a50002 0x1600f80070012 0x5403440078062) (w 0x141a280070002 0x1f9c00182690003 0x1020a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h86 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2569983 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,Z2324,Z3826⟩,⟨Z317,(R (R Z1495 u95 95) u125 125),(R (R Z2776 u22 22) u53 53),(R Z3949 u103 103)⟩,⟨(R Z560 u79 79),(R Z1877 u53 53),(R u59 Z3079 59),(R Z4053 u103 103)⟩,⟨Z779,(R u34 Z2137 34),Z3521,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1200,Z2354,Z3874⟩,⟨Z378,(R u86 Z1534 86),(R (R Z2881 u55 55) u64 64),(R (R Z3969 u79 79) u103 103)⟩,⟨Z618,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),(R Z4073 u115 115)⟩,⟨Z814,(R u59 Z2190 59),Z3614,Z814⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R Z2456 u47 47) u64 64),Z3907⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),Z2947,Z4009⟩,⟨Z653,Z2021,Z3351,(R (R Z4105 u103 103) u112 112)⟩,⟨Z941,Z2229,Z3670,Z941⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z1393 u95 95) u123 123),Z2665,(R Z3928 u103 103)⟩,⟨Z513,(R u34 Z1810 34),(R (R Z3015 u90 90) u114 114),Z4033⟩,⟨Z701,Z2096,Z3456,Z4125⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2275 u112 112),Z3739,(R u117 (R u86 Z1059 86) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),(R Z2328 u125 125),Z3832⟩,⟨Z323,Z1500,(R u117 (R u86 Z2783 86) 117),Z3953⟩,⟨(R Z588 u28 28),(R (R Z1900 u97 97) u103 103),(R u92 Z3117 92),Z4057⟩,⟨Z783,(R u98 Z2152 98),Z3540,Z4162⟩⟩,⟨⟨Z139,(R u86 Z1212 86),Z2364,Z3879⟩,⟨Z401,(R u86 Z1541 86),Z2897,(R (R Z3975 u79 79) u115 115)⟩,⟨Z622,(R u98 Z1948 98),Z3317,Z4078⟩,⟨(R (R Z826 u79 79) u112 112),Z2203,Z3619,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u90 90),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R Z3912 u115 115)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨(R Z665 u79 79),Z2034,Z3382,(R Z4111 u103 103)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2236,Z3686,(R (R (R Z967 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u86 Z281 86),(R u92 Z1439 92),(R (R (R Z2696 u84 84) u114 114) u115 115),(R Z3934 u115 115)⟩,⟨Z524,(R u98 Z1828 98),(R u63 (R u59 Z3023 59) 63),(R Z4038 u103 103)⟩,⟨Z719,Z2109,Z3463,Z4131⟩,⟨(R u117 Z1069 117),(R (R Z2299 u47 47) u61 61),Z3758,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1179 u95 95),Z2332,Z3854⟩,⟨(R (R Z350 u79 79) u103 103),Z1510,(R u86 Z2794 86),Z3959⟩,⟨(R u92 Z597 92),(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),Z4063⟩,⟨Z787,(R u98 Z2161 98),Z3561,Z4166⟩⟩,⟨⟨(R Z164 u2 2),(R u86 Z1222 86),(R Z2376 u112 112),(R Z3897 u79 79)⟩,⟨Z405,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2910 u128 128),(R Z3980 u79 79)⟩,⟨Z631,(R (R Z1982 u47 47) u55 55),Z3323,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2217 u123 123),Z3635,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),(R u59 Z2602 59),Z3917⟩,⟨Z455,Z1746,Z2978,(R Z4022 u103 103)⟩,⟨(R Z670 u79 79),(R (R Z2059 u103 103) u112 112),Z3405,(R Z4115 u112 112)⟩,⟨Z1023,Z2247,Z3703,Z1023⟩⟩,⟨⟨Z300,Z1447,(R u117 Z2738 117),Z3939⟩,⟨Z531,(R u98 Z1838 98),(R u63 (R u59 Z3030 59) 63),Z4042⟩,⟨Z723,Z2117,Z3488,(R Z4138 u112 112)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2304,Z3762,(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1187,Z2342,Z3861⟩,⟨Z357,(R Z1525 u22 22),(R u127 Z2841 127),(R Z3964 u79 79)⟩,⟨(R u92 Z608 92),(R u34 Z1924 34),Z3223,Z4068⟩,⟨Z793,(R u59 Z2178 59),Z3596,Z793⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1235,(R Z2381 u112 112),Z3902⟩,⟨(R u1 Z417 1),(R u92 Z1649 92),(R u59 Z2916 59),(R Z3993 u103 103)⟩,⟨Z643,Z2013,Z3335,Z4099⟩,⟨Z917,(R Z2222 u123 123),Z3642,Z917⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z1361 59),Z2652,Z3923⟩,⟨Z486,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2994,(R Z4028 u115 115)⟩,⟨Z693,Z2088,Z3434,Z4121⟩,⟨(R u86 Z1052 86),Z2258,Z3729,(R u86 Z1052 86)⟩⟩,⟨⟨Z310,(R (R Z1471 u31 31) u61 61),(R (R u117 Z2750 117) u125 125),Z3944⟩,⟨Z548,Z1850,(R u63 (R u59 Z3037 59) 63),Z4048⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z2128 34),Z3496,Z4145⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2315,Z3794,(R u86 (R u82 Z1119 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1132,(R Z2325 u125 125),Z3829⟩,⟨Z318,(R (R Z1496 u95 95) u125 125),(R (R Z2778 u22 22) u53 53),Z3950⟩,⟨Z565,(R u117 Z1886 117),(R (R Z3097 u28 28) u64 64),Z4054⟩,⟨Z780,(R u98 Z2145 98),Z3524,(R Z4155 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1202,Z2361,Z3875⟩,⟨Z388,(R u86 Z1535 86),(R (R Z2883 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨Z619,(R u98 Z1942 98),(R Z3229 u128 128),Z4075⟩,⟨Z815,Z2197,Z3615,Z815⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R (R Z2458 u47 47) u64 64),Z3908⟩,⟨(R u65 Z440 65),(R u34 Z1719 34),Z2948,Z4011⟩,⟨Z654,Z2025,Z3372,(R Z4106 u103 103)⟩,⟨Z960,Z2230,Z3680,Z960⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u92 Z1426 92),Z2671,Z3929⟩,⟨Z517,(R u34 Z1813 34),(R (R Z3016 u90 90) u114 114),Z4034⟩,⟨Z707,Z2102,Z3458,(R Z4127 u115 115)⟩,⟨Z1063,Z2276,Z3741,Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1155 u31 31) u55 55),Z2329,Z3842⟩,⟨Z329,Z1501,(R u117 Z2787 117),(R Z3955 u115 115)⟩,⟨(R Z590 u28 28),(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128),(R Z4059 u115 115)⟩,⟨Z784,(R u98 Z2154 98),Z3542,Z4163⟩⟩,⟨⟨Z141,Z1216,Z2365,Z3881⟩,⟨Z402,Z1542,(R Z2906 u128 128),(R Z3977 u79 79)⟩,⟨Z625,(R u98 Z1949 98),Z3318,(R Z4079 u103 103)⟩,⟨(R (R Z827 u79 79) u112 112),Z2209,Z3620,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨(R Z666 u79 79),Z2053,Z3395,(R Z4112 u103 103)⟩,⟨(R u18 Z971 18),Z2240,Z3688,(R u18 Z971 18)⟩⟩,⟨⟨(R u86 Z287 86),(R u92 (R (R Z1441 u84 84) u90 90) 92),(R (R (R Z2697 u84 84) u114 114) u115 115),Z3936⟩,⟨Z525,(R u98 Z1829 98),(R u63 (R u59 Z3024 59) 63),Z4039⟩,⟨Z720,(R Z2111 u97 97),Z3464,Z4132⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2300 u47 47) u61 61),Z3759,(R u86 (R u82 Z1103 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1180 u95 95),Z2333,Z3855⟩,⟨(R (R Z351 u79 79) u103 103),Z1512,(R u86 Z2795 86),Z3960⟩,⟨(R u92 Z603 92),(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),Z4064⟩,⟨Z789,(R u98 Z2163 98),Z3589,Z4167⟩⟩,⟨⟨Z172,(R u86 Z1223 86),(R Z2377 u112 112),Z3898⟩,⟨Z406,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2911 u128 128),Z3983⟩,⟨Z632,(R (R Z1983 u47 47) u55 55),Z3325,(R Z4091 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2219 u123 123),Z3637,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1308 18),(R u59 Z2603 59),Z3918⟩,⟨Z459,Z1763,Z2989,Z4023⟩,⟨Z671,Z2064,Z3422,Z4116⟩,⟨(R (R Z1046 u22 22) u53 53),Z2252,Z3706,(R (R Z1046 u22 22) u53 53)⟩⟩,⟨⟨Z302,Z1455,(R u117 Z2739 117),(R Z3940 u79 79)⟩,⟨Z536,(R u98 Z1839 98),(R u63 (R u59 Z3031 59) 63),(R Z4044 u115 115)⟩,⟨Z735,(R u34 Z2119 34),Z3491,(R Z4139 u112 112)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2306,Z3763,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1190,Z2343,Z3866⟩,⟨Z369,(R u86 Z1528 86),(R u127 (R u117 Z2847 117) 127),(R Z3965 u79 79)⟩,⟨(R u92 Z610 92),(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z4069⟩,⟨Z795,Z2179,Z3602,Z795⟩⟩,⟨⟨Z194,Z1245,(R u127 Z2420 127),Z3903⟩,⟨(R u1 Z421 1),(R (R Z1656 u95 95) u128 128),Z2922,Z3995⟩,⟨Z650,Z2016,Z3337,Z4101⟩,⟨Z924,Z2223,Z3644,Z924⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1369 92),Z2653,Z3924⟩,⟨Z498,Z1799,Z2997,Z4030⟩,⟨Z694,Z2091,Z3439,Z4122⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2259,Z3733,(R u117 (R u86 Z1053 86) 117)⟩⟩,⟨⟨Z314,(R (R Z1473 u31 31) u61 61),(R (R u117 Z2751 117) u125 125),Z3945⟩,⟨Z554,Z1852,(R u59 Z3042 59),Z4049⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z2131 34),Z3498,Z4147⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2317,Z3813,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),(R Z2326 u125 125),Z3830⟩,⟨Z319,(R (R Z1497 u95 95) u125 125),(R u117 Z2781 117),Z3951⟩,⟨Z569,(R u117 Z1888 117),(R u92 Z3112 92),Z4055⟩,⟨Z781,(R u98 Z2148 98),Z3536,(R Z4156 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u86 Z1210 86),Z2362,Z3877⟩,⟨Z394,Z1536,(R (R Z2884 u55 55) u64 64),(R Z3971 u79 79)⟩,⟨Z620,(R u98 Z1943 98),(R u127 Z3260 127),Z4076⟩,⟨Z817,Z2200,Z3617,Z817⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R (R Z2459 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨(R u65 Z443 65),(R u34 Z1723 34),Z2958,Z4013⟩,⟨Z663,Z2028,Z3375,(R (R Z4108 u103 103) u115 115)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z2233,Z3682,(R (R (R Z965 u81 81) u84 84) u115 115)⟩⟩,⟨⟨Z275,(R u92 Z1427 92),Z2690,Z3930⟩,⟨Z518,(R u98 Z1826 98),(R (R Z3017 u90 90) u114 114),Z4035⟩,⟨Z713,Z2103,Z3460,Z4129⟩,⟨(R u117 Z1064 117),Z2285,Z3745,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨Z88,(R Z1176 u95 95),Z2330,Z3848⟩,⟨Z332,Z1503,(R u117 (R u86 Z2788 86) 117),Z3957⟩,⟨(R Z591 u28 28),(R u34 Z1910 34),Z3177,Z4061⟩,⟨Z785,(R u98 Z2157 98),Z3543,Z4164⟩⟩,⟨⟨Z146,Z1217,Z2374,Z3895⟩,⟨Z403,(R u86 Z1546 86),(R Z2907 u128 128),(R Z3978 u79 79)⟩,⟨Z628,Z1962,Z3319,Z4081⟩,⟨(R (R Z828 u79 79) u112 112),Z2211,Z3632,(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4019⟩,⟨(R Z667 u79 79),Z2056,Z3397,(R Z4113 u103 103)⟩,⟨(R u18 Z974 18),Z2241,Z3690,(R u18 Z974 18)⟩⟩,⟨⟨Z288,(R u92 (R (R Z1444 u84 84) u90 90) 92),(R u117 Z2727 117),Z3937⟩,⟨Z529,(R u98 Z1836 98),(R u63 (R u59 Z3025 59) 63),Z4040⟩,⟨Z721,(R Z2112 u97 97),Z3465,(R (R Z4135 u112 112) u115 115)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2302 u47 47) u61 61),Z3760,(R u86 (R u82 Z1107 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1181 u95 95),Z2339,Z3857⟩,⟨(R (R Z352 u79 79) u103 103),Z1513,(R u86 Z2799 86),(R Z3961 u79 79)⟩,⟨(R u92 Z605 92),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4065⟩,⟨Z790,Z2170,Z3591,Z790⟩⟩,⟨⟨Z185,(R u86 Z1224 86),(R Z2378 u112 112),Z3900⟩,⟨(R u1 Z408 1),(R (R Z1630 u31 31) u64 64),Z2912,Z3985⟩,⟨Z633,(R (R Z1984 u47 47) u55 55),Z3327,Z4095⟩,⟨(R u18 Z887 18),(R Z2220 u123 123),Z3639,(R u18 Z887 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R u59 Z2614 59),(R Z3919 u79 79)⟩,⟨Z462,Z1770,Z2990,Z4024⟩,⟨Z681,Z2070,Z3424,(R Z4118 u115 115)⟩,⟨(R (R Z1048 u22 22) u53 53),Z2253,Z3725,(R (R Z1048 u22 22) u53 53)⟩⟩,⟨⟨Z308,(R (R Z1469 u31 31) u61 61),(R (R u117 Z2747 117) u125 125),Z3941⟩,⟨Z542,(R u98 Z1840 98),(R u63 (R u59 Z3035 59) 63),Z4046⟩,⟨(R Z746 u47 47),(R u34 Z2125 34),Z3493,(R Z4140 u112 112)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2311,Z3764,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,Z2344,Z3868⟩,⟨Z375,Z1529,Z2859,(R Z3966 u79 79)⟩,⟨(R u92 Z611 92),(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z796,(R u59 Z2180 59),Z3604,Z796⟩⟩,⟨⟨(R u1 Z195 1),Z1259,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3904⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),(R u59 Z2928 59),Z3997⟩,⟨Z651,Z2019,Z3339,(R Z4103 u103 103)⟩,⟨Z935,Z2224,Z3651,Z935⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1370 92),Z2654,Z3925⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1801 34),Z3003,Z4031⟩,⟨Z695,Z2093,Z3445,Z4123⟩,⟨(R u86 Z1057 86),Z2265,Z3735,(R u86 Z1057 86)⟩⟩,⟨⟨Z315,Z1481,(R (R u117 Z2752 117) u125 125),Z3946⟩,⟨Z558,Z1854,Z3071,Z4050⟩,⟨Z777,(R u34 Z2132 34),Z3500,Z4149⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2320,Z3816,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),(R Z2327 u125 125),Z3831⟩,⟨Z320,(R (R Z1499 u95 95) u125 125),(R u117 Z2782 117),(R Z3952 u112 112)⟩,⟨Z574,(R u117 Z1898 117),(R u92 Z3113 92),(R Z4056 u112 112)⟩,⟨Z782,(R u98 Z2151 98),Z3538,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),(R u86 Z1211 86),Z2363,Z3878⟩,⟨Z400,(R u86 Z1540 86),Z2886,(R (R Z3972 u79 79) u112 112)⟩,⟨Z621,(R u98 Z1944 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4077⟩,⟨Z820,Z2201,Z3618,Z820⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u81 81) u90 90),(R (R Z2460 u47 47) u64 64),Z3910⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨Z664,Z2031,Z3380,(R Z4110 u103 103)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z2235,Z3684,(R (R (R Z966 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u86 Z276 86),(R u92 Z1430 92),(R (R (R Z2695 u84 84) u114 114) u115 115),(R Z3931 u112 112)⟩,⟨Z519,(R u98 Z1827 98),(R u63 (R u59 Z3019 59) 63),Z4036⟩,⟨Z718,Z2106,Z3462,Z4130⟩,⟨(R u117 Z1065 117),(R (R Z2297 u47 47) u61 61),Z3756,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1177 u95 95),Z2331,Z3849⟩,⟨(R (R Z348 u79 79) u103 103),Z1504,(R u117 (R u86 Z2789 86) 117),Z3958⟩,⟨(R u92 Z594 92),(R u34 Z1916 34),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨Z786,(R u98 Z2160 98),Z3560,Z4165⟩⟩,⟨⟨Z159,Z1218,Z2375,Z3896⟩,⟨Z404,Z1606,(R Z2909 u128 128),(R Z3979 u79 79)⟩,⟨Z630,(R (R Z1979 u47 47) u55 55),Z3321,Z4083⟩,⟨(R u18 (R u1 Z833 1) 18),Z2214,Z3633,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,Z4020⟩,⟨(R Z668 u79 79),(R (R Z2058 u103 103) u112 112),Z3399,Z4114⟩,⟨(R u18 Z982 18),Z2242,Z3697,(R u18 Z982 18)⟩⟩,⟨⟨(R u86 Z293 86),(R u92 (R (R Z1446 u84 84) u90 90) 92),(R u117 Z2732 117),Z3938⟩,⟨Z530,(R u98 Z1837 98),(R u63 (R u59 Z3029 59) 63),(R Z4041 u112 112)⟩,⟨Z722,(R Z2115 u97 97),Z3467,(R Z4137 u112 112)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2303,Z3761,(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1182,Z2341,Z3860⟩,⟨Z353,Z1516,(R u127 (R u117 Z2834 117) 127),(R Z3963 u79 79)⟩,⟨(R u92 Z607 92),(R u34 Z1923 34),(R Z3203 u64 64),(R Z4067 u103 103)⟩,⟨Z792,(R u59 Z2173 59),Z3595,Z792⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1228,(R Z2379 u112 112),Z3901⟩,⟨(R u1 Z411 1),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u59 Z2915 59),Z3987⟩,⟨Z634,Z2011,Z3328,Z4097⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R Z2221 u123 123),Z3641,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1357 59),Z2647,Z3922⟩,⟨Z471,Z1781,Z2992,(R Z4025 u112 112)⟩,⟨Z690,Z2083,Z3427,Z4120⟩,⟨(R u86 Z1051 86),Z2257,Z3726,(R u86 Z1051 86)⟩⟩,⟨⟨Z309,(R (R Z1470 u31 31) u61 61),(R (R u117 Z2748 117) u125 125),Z3943⟩,⟨Z547,(R u98 Z1841 98),(R u63 (R u59 Z3036 59) 63),Z4047⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2126 34),Z3495,(R Z4141 u115 115)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2313,Z3793,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1192,Z2345,Z3873⟩,⟨Z377,Z1530,(R (R Z2880 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z613,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z4071⟩,⟨Z797,(R u59 Z2186 59),Z3613,Z797⟩⟩,⟨⟨(R u1 Z200 1),Z1273,Z2446,(R Z3906 u103 103)⟩,⟨Z429,(R u34 (R u1 Z1666 1) 34),Z2946,(R Z4005 u115 115)⟩,⟨Z652,Z2020,Z3341,(R Z4104 u103 103)⟩,⟨Z936,Z2228,Z3661,Z936⟩⟩,⟨⟨Z244,(R u92 Z1375 92),Z2664,Z3926⟩,⟨Z512,(R u34 Z1803 34),(R (R Z3013 u90 90) u114 114),Z4032⟩,⟨Z697,Z2094,Z3452,(R Z4124 u112 112)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2269,Z3738,(R u117 (R u86 Z1058 86) 117)⟩⟩,⟨⟨Z316,(R Z1494 u95 95),Z2753,Z3947⟩,⟨(R Z559 u79 79),Z1867,(R u59 Z3074 59),Z4051⟩,⟨Z778,(R u34 Z2135 34),Z3517,Z4151⟩,⟨(R u86 Z1126 86),(R Z2323 u125 125),Z3823,(R u86 Z1126 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
