import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657945423896) (lf 90119) (lf 90119)) (lf 1360121175547961386) (lf 15906480269) (lf 1666395641519816786)) (node (node (lf 47830433718279) (lf 131953878499386) (lf 47830433718279) (lf 47830433718279)) (lf 31339772796951) (lf 16443416787) (lf 2072801)) (node (lf 103914386186381) (lf 103366643826842) (lf 120960977617098) (lf 3359035)) (node (lf 160532187676712) (lf 1745097) (lf 15101304993) (lf 3211625))) (node (node (node (lf 5033385995) (lf 119857237147676) (lf 5033385995) (lf 5033385995)) (lf 62126769446953) (lf 62127843434569) (lf 68727597867093)) (node (node (lf 118209782210711) (lf 123159127523406) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 119311441748167) (lf 3293443)) (node (lf 10551960982613844549658) (lf 68723570810909) (lf 53332555702301) (lf 3260741)) (node (lf 127005875364007) (lf 117661570236615) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 26939175837705) (lf 1294366) (lf 26939175837705) (lf 26939175837705)) (lf 63225878454323) (lf 123709085556881) (lf 66528306077753)) (node (node (lf 7969822186296669536392) (lf 126458467762266) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94300641436780481642561560) (lf 66526963769417) (lf 3490077)) (node (lf 53328528793617) (lf 9298023808194401697964) (lf 139103322218701) (lf 3277139)) (node (lf 15637815465) (lf 13490512009) (lf 13282196222757367775272) (lf 3506557))) (node (node (node (lf 1466523) (lf 113261912113206) (lf 1466523) (lf 1466523)) (lf 4094074931) (lf 133605361361107) (lf 68727329366077)) (node (node (lf 12550643867) (lf 138553901154406) (lf 12550643867) (lf 12550643867)) (lf 9150449853405433594008) (lf 136904298930329) (lf 3162411)) (node (lf 88521357598865) (lf 35738222010401) (lf 6376054863) (lf 3318163)) (node (lf 3288702989) (lf 14631403723) (lf 138554573168812) (lf 117657408552976)))) (node (node (node (node (lf 4764917767) (lf 1245208) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 12322848423588720623686) (lf 134706483585203)) (node (node (lf 47832447049751) (lf 113262583201856) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835849238) (lf 14564368533) (lf 2040001)) (node (lf 103914386137229) (lf 1548349) (lf 120410617757850) (lf 3277117)) (node (lf 12081004712) (lf 47834058006599) (lf 23757373539) (lf 3309933))) (node (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783081) (lf 62128917192781) (lf 13724936101522781667380)) (node (node (lf 84628054252200188107210772) (lf 133054732320846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 118761685827734) (lf 3482023)) (node (lf 10805829787) (lf 106115557187757) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 1384489) (lf 1646665) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 10805715081) (lf 100067235512366) (lf 10805715081) (lf 10805715081)) (lf 1378164162030895155) (lf 8855446076609906966672) (lf 1693419988130267192)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 123709622509781) (lf 3440927)) (node (lf 53328528777241) (lf 4362592311) (lf 139103053652125) (lf 3408215)) (node (lf 1400875) (lf 15638143177) (lf 136904835915945) (lf 3441023))) (node (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 7852236853) (lf 16309215443) (lf 1711436585663037500)) (node (node (lf 14698143899) (lf 2064508) (lf 14698143899) (lf 14698143899)) (lf 33539064487979) (lf 9150593986187843141784) (lf 3506479)) (node (lf 123705863954577) (lf 11806208975238779568160) (lf 53332555800657) (lf 3473761)) (node (lf 12684992683) (lf 6241755211) (lf 62129722695761) (lf 1179664)))) (node (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 14027448523) (lf 134156727763122)) (node (node (lf 12282175639) (lf 126456722931776) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 9003002018649834406036) (lf 1135043461647171776)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 68725987057755) (lf 3440961)) (node (lf 56628540153895) (lf 47834057990151) (lf 1892455) (lf 3457393))) (node (node (node (lf 13892837521) (lf 95668115193886) (lf 13892837521) (lf 13892837521)) (lf 132503030849681) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 101715094446217) (lf 123159664394326) (lf 101715094446217) (lf 101715094446217)) (lf 35737953542169) (lf 66526426882133) (lf 3293449)) (node (lf 18144022470681) (lf 103916399599773) (lf 123709890977949) (lf 3359055)) (node (lf 7046832169) (lf 5973352521) (lf 66528037642343) (lf 3506553))) (node (node (node (lf 7674638256168252833928) (lf 119858445107246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 63227757764691) (lf 16712114361)) (node (node (lf 32437673615371) (lf 131956428636256) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297257) (lf 136904298930391) (lf 3178789)) (node (lf 35736342700049) (lf 4228341807) (lf 9298154428528259072156) (lf 3539287)) (node (lf 11678351531) (lf 1663051) (lf 1117024664621220008) (lf 83572547584016))) (node (node (node (lf 14295474325) (lf 138550679928886) (lf 14295474325) (lf 14295474325)) (lf 12685090997) (lf 6241820755) (lf 16980549821)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 51133398278171) (lf 3359031)) (node (lf 123705863938201) (lf 12953559225) (lf 12986944728738600517712) (lf 3162467)) (node (lf 11879686285) (lf 7315628109) (lf 1657386792527921232) (lf 138548129792016)))) (node (node (node (node (lf 92369178460297) (lf 102265050841116) (lf 92369178460297) (lf 92369178460297)) (lf 62125695688721) (lf 1712209) (lf 68727597867123)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 12617996333166656897094) (lf 3219847)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 68725718605853) (lf 3547567)) (node (lf 10847144912192706764806) (lf 118211393167559) (lf 1612345848116297766) (lf 3359091))) (node (node (node (lf 13825720464) (lf 113260301500446) (lf 13825720464) (lf 13825720464)) (lf 8855234388183685070992) (lf 132505178595529) (lf 1135041812513849524)) (node (node (lf 119309428007049) (lf 133055269191766) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023577) (lf 66526426882121) (lf 3522841)) (node (lf 18144022437905) (lf 106115557073053) (lf 121510733389981) (lf 3490127)) (node (lf 11342766217) (lf 7047028745) (lf 66527500754985) (lf 3375485))) (node (node (node (lf 1728661) (lf 133052584837166) (lf 1728661) (lf 1728661)) (lf 133603213631667) (lf 1522279352254496851) (lf 136904835801273)) (node (node (lf 10404369013426366930954) (lf 1884262) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 106115288604825) (lf 136903762043033) (lf 3309861)) (node (lf 88521357631641) (lf 4228243487) (lf 6510338079) (lf 3440987)) (node (lf 4094009387) (lf 1486230763086635018) (lf 68726792233005) (lf 100065222246416))) (node (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 16443220149) (lf 5973385237) (lf 778303)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 12765570287955625000986) (lf 3211577)) (node (lf 123705863905425) (lf 869298094524989600) (lf 12986944727638820388896) (lf 3359079)) (node (lf 8707709976289488486540) (lf 13758980237) (lf 1085497268139327664) (lf 100065759117336))))) (node (node (node (node (node (lf 17314168838) (lf 119856968712216) (lf 17314168838) (lf 17314168838)) (lf 1360121175547961382) (lf 8707854109071898132620) (lf 1666395641519816754)) (node (node (lf 47832447000599) (lf 133053390143546) (lf 47832447000599) (lf 47832447000599)) (lf 31339772698647) (lf 14295916693) (lf 2072769)) (node (lf 121508719730843) (lf 103366643761306) (lf 990912328639266970) (lf 3391803)) (node (lf 1417385) (lf 1745101) (lf 15101272225) (lf 3309929))) (node (node (node (lf 5033517067) (lf 123155772080156) (lf 5033517067) (lf 5033517067)) (lf 62125695639569) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 1253401) (lf 126457662455886) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 118211661586583) (lf 3326211)) (node (lf 10551960982613844549654) (lf 68723570745373) (lf 68725987057693) (lf 3293509)) (node (lf 100067236446375) (lf 126457663258823) (lf 127008828350631) (lf 3309941))) (node (node (node (lf 10035389090458612408332) (lf 131951999451166) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 63225878470707) (lf 123709085524113) (lf 66528305946681)) (node (node (lf 7969822190145161576584) (lf 1785946) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 66526963769369) (lf 3522845)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 123709890863261) (lf 3293523)) (node (lf 12416524425) (lf 14564335817) (lf 132506789404873) (lf 3359103))) (node (node (node (lf 1728667) (lf 117659958689846) (lf 1728667) (lf 1728667)) (lf 4094107701) (lf 14698586323) (lf 68727329235005)) (node (node (lf 14698127515) (lf 1966192) (lf 14698127515) (lf 14698127515)) (lf 9150449853405433495704) (lf 136903761928345) (lf 3309867)) (node (lf 106113677910169) (lf 35738221944865) (lf 6376054815) (lf 3375457)) (node (lf 7315267629) (lf 14631420107) (lf 131957301805228) (lf 119856431841296)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 11745452199) (lf 1504253957957607498) (lf 133605898215603)) (node (node (lf 47832446984199) (lf 117660629778496) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 16443482325) (lf 1974497)) (node (lf 121508719730837) (lf 35738222026805) (lf 1810525) (lf 3350935)) (node (lf 1368103) (lf 56630151028807) (lf 23757471843) (lf 3342701))) (node (node (node (lf 112160656195725) (lf 133051376877596) (lf 112160656195725) (lf 112160656195725)) (lf 97318524493969) (lf 62128917192777) (lf 13724936103172250435636)) (node (node (lf 84628054252200188107210760) (lf 136353267253326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023607) (lf 118211594469526) (lf 3514795)) (node (lf 10805829783) (lf 106115557187741) (lf 105181121531399715324264476) (lf 3162443)) (node (lf 3288670247) (lf 5436416071) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 11879456905) (lf 102266258800686) (lf 11879456905) (lf 11879456905)) (lf 102816619602099) (lf 8855446076609906933904) (lf 1693419988130136120)) (node (node (lf 50029859676187) (lf 138553095848026) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 136903762043093) (lf 3473695)) (node (lf 35736342732817) (lf 4362592303) (lf 9298167940976811344076) (lf 3424599)) (node (lf 1342097980676988938) (lf 14564270217) (lf 1117024664621465768) (lf 3473791))) (node (node (node (lf 46731190542357) (lf 1490998) (lf 46731190542357) (lf 46731190542357)) (lf 12416622771) (lf 16309248211) (lf 1711436585662906428)) (node (node (lf 120409073901723) (lf 133057014022256) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 9150593986187708924056) (lf 3522863)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 53332555800609) (lf 3490145)) (node (lf 11611234445) (lf 6241787981) (lf 62129722695729) (lf 131951059927056)))) (node (node (node (node (lf 9740205152083657170950) (lf 86871887822876) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622121) (lf 14027448519) (lf 1099011914909499570)) (node (node (lf 14429659287) (lf 1572928) (lf 14429659287) (lf 14429659287)) (lf 100617327796375) (lf 1761367) (lf 3162371)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 53332555816989) (lf 3473729)) (node (lf 56628540203047) (lf 56630151012359) (lf 57731273482279) (lf 3482023))) (node (node (node (lf 13892968593) (lf 100066161770526) (lf 13892968593) (lf 13892968593)) (lf 106114751766673) (lf 132505178595533) (lf 1135043461982863572)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023605) (lf 53332287348809) (lf 3490065)) (node (lf 18144022470673) (lf 139100906021037) (lf 139103053766869) (lf 3408207)) (node (lf 7046897705) (lf 7047094345) (lf 62129454243913) (lf 3539321))) (node (node (node (lf 1237141) (lf 123156980039726) (lf 1237141) (lf 1237141)) (lf 133603213615283) (lf 63228026216531) (lf 16712016089)) (node (node (lf 50029859659787) (lf 133055940280416) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297241) (lf 123709622509721) (lf 3195173)) (node (lf 53328528744465) (lf 4228341791) (lf 6510338139) (lf 3211609)) (node (lf 12483657899) (lf 50033081294923) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 7852433491) (lf 16980353213)) (node (node (lf 33537319477275) (lf 138554706460786) (lf 33537319477275) (lf 33537319477275)) (lf 11584834534455804051482) (lf 51133398212635) (lf 3408183)) (node (lf 106113677893777) (lf 12953559201) (lf 12986944728738600517664) (lf 3260771)) (node (lf 15906250925) (lf 14027432139) (lf 1657386792527921200) (lf 85772107743256)))) (node (node (node (node (lf 109962438246537) (lf 105563585773596) (lf 109962438246537) (lf 109962438246537)) (lf 35737416605713) (lf 53331750412365) (lf 66528306159701)) (node (node (lf 12282224791) (lf 138551351017536) (lf 12282224791) (lf 12282224791)) (lf 101167352037526) (lf 12617996333166656897046) (lf 3227907)) (node (lf 1302559) (lf 68723839311925) (lf 68725987057749) (lf 3178821)) (node (lf 100617059377319) (lf 127007486189767) (lf 1612345848116068390) (lf 3391859))) (node (node (node (lf 13825851536) (lf 119857371365406) (lf 13825851536) (lf 13825851536)) (lf 1466419) (lf 114912858284177) (lf 1135043461982617780)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 66526426882073) (lf 3244315)) (node (lf 35736342749209) (lf 139101174472861) (lf 139103053766813) (lf 3539279)) (node (lf 15637749927) (lf 14027399367) (lf 66528037642313) (lf 3391869))) (node (node (node (lf 1269911) (lf 136351119769646) (lf 1269911) (lf 1269911)) (lf 16308953267) (lf 120410953392339) (lf 1121530463204868280)) (node (node (lf 10671595675) (lf 131956831289446) (lf 10671595675) (lf 10671595675)) (lf 136902151184537) (lf 123709622493337) (lf 3326245)) (node (lf 88521357631633) (lf 1581121) (lf 6376087639) (lf 3473755)) (node (lf 3020251149) (lf 1486237360156401674) (lf 1639371844329504812) (lf 102264245534736))) (node (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 7852499029) (lf 25636356158)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 12765570287955624935450) (lf 3277113)) (node (lf 8265006124671624773776) (lf 696397) (lf 15101305049) (lf 3424615)) (node (lf 1433647) (lf 14832771277) (lf 1990771) (lf 102264782405656))))) (node (node (node (node (node (lf 2617319431) (lf 123155503644696) (lf 2617319431) (lf 2617319431)) (lf 1360121175480811558) (lf 1695823) (lf 1666395641519685682)) (node (node (lf 30238650327047) (lf 136351925076026) (lf 30238650327047) (lf 30238650327047)) (lf 11437260579666835947558) (lf 14832836821) (lf 2040049)) (node (lf 103914654638229) (lf 846779546229620890) (lf 120960977617050) (lf 3506491)) (node (lf 1482921) (lf 14228750536) (lf 1013430876934635680) (lf 3342697))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 53331750412305) (lf 68727329169461)) (node (node (lf 48932092911641) (lf 1687630) (lf 48932092911641) (lf 48932092911641)) (lf 66524279136309) (lf 118761685926086) (lf 3350935)) (node (lf 10551960982613777399830) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3342661)) (node (lf 126455515512999) (lf 126458200129735) (lf 127558852821190) (lf 3342709))) (node (node (node (lf 10035389090458612408328) (lf 136350046027806) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 1378133375436881971) (lf 132506252353681) (lf 66527500640313)) (node (node (lf 7969822190145161560200) (lf 131956025983066) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 66526426767385) (lf 3359007)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 139103322218653) (lf 3342675)) (node (lf 15637881001) (lf 15638077641) (lf 132506789404841) (lf 3383707))) (node (node (node (lf 1728691) (lf 119858981978166) (lf 1728691) (lf 1728691)) (lf 3825639445) (lf 133605361377491) (lf 68726792364093)) (node (node (lf 120409073885339) (lf 1982578) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405299277976) (lf 9150593986187843240136) (lf 3359023)) (node (lf 123705863954585) (lf 35737953509409) (lf 6375989279) (lf 3408225)) (node (lf 7315365933) (lf 1679437) (lf 138554371571884) (lf 123154966773776)))) (node (node (node (node (lf 13745036271623) (lf 133051108442136) (lf 13745036271623) (lf 13745036271623)) (lf 96768768688294) (lf 1504253957957607494) (lf 134156727894226)) (node (node (lf 10256632915856673923078) (lf 119859653066816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 101717107957927) (lf 14832803989) (lf 1974465)) (node (lf 121508719730829) (lf 35738222026797) (lf 53332555817045) (lf 3375425)) (node (lf 30239724216359) (lf 56630687899719) (lf 1884387) (lf 3285391))) (node (node (node (lf 112161729937549) (lf 136349911810076) (lf 112161729937549) (lf 112161729937549)) (lf 132503030849705) (lf 62128917192721) (lf 136905641320661)) (node (node (lf 84628054252200188107194376) (lf 138552290541646) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 1777753) (lf 3547567)) (node (lf 87971601793174) (lf 103916399665309) (lf 123709890978005) (lf 3293515)) (node (lf 3825541159) (lf 5973286983) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 14026940553) (lf 105564793733166) (lf 14026940553) (lf 14026940553)) (lf 12282405043) (lf 1728595) (lf 1693419987324829752)) (node (node (lf 50029725442059) (lf 126458870415456) (lf 50029725442059) (lf 50029725442059)) (lf 136902151184567) (lf 119311441764505) (lf 3490079)) (node (lf 53328528777233) (lf 4362592287) (lf 9298167940976811344028) (lf 3473751)) (node (lf 1342104577746755594) (lf 15638012041) (lf 1080992019110232232) (lf 3506559))) (node (node (node (lf 10537345173) (lf 131953610063926) (lf 10537345173) (lf 10537345173)) (lf 12685058227) (lf 1089990970954121427) (lf 1711436585126035516)) (node (node (lf 14698373275) (lf 136355548954736) (lf 14698373275) (lf 14698373275)) (lf 33539064422427) (lf 1794139) (lf 3162419)) (node (lf 88521223381137) (lf 11806208975238511067168) (lf 53332555735073) (lf 3514795)) (node (lf 15906218155) (lf 7315529805) (lf 62129722499121) (lf 133050571571216)))) (node (node (node (node (lf 92919001391241) (lf 95667980976156) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 13893198023) (lf 133605831098546)) (node (node (lf 100615985504407) (lf 131954281152576) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 48934106587159) (lf 3187075)) (node (lf 8117414157133615939724) (lf 68723570860077) (lf 68725718605909) (lf 3506497)) (node (lf 56628003266567) (lf 12027664488512367419398) (lf 56631493189671) (lf 3506545))) (node (node (node (lf 13892968607) (lf 102265185058846) (lf 13892968607) (lf 13892968607)) (lf 106114751733905) (lf 114912858316945) (lf 1135043461982863540)) (node (node (lf 119309428007061) (lf 1753174) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119897) (lf 66526963769431) (lf 3522833)) (node (lf 35736342749213) (lf 139100906021021) (lf 121510733455517) (lf 3440975)) (node (lf 11879653543) (lf 7047159881) (lf 62129454243881) (lf 3187075))) (node (node (node (lf 1269909) (lf 1425454) (lf 1269909) (lf 1269909)) (lf 16308936883) (lf 1522266157846528083) (lf 16712016057)) (node (node (lf 50031738740763) (lf 136354475212896) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703129) (lf 136903762043081) (lf 3227941)) (node (lf 53330676293657) (lf 4228309039) (lf 6510338135) (lf 3359067)) (node (lf 1417261) (lf 43435877294091) (lf 68727060930637) (lf 86871082516496))) (node (node (node (lf 117108525703317) (lf 113262180548666) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 6241853525) (lf 139104664395965)) (node (node (lf 51129505521691) (lf 138555109113976) (lf 51129505521691) (lf 51129505521691)) (lf 11584834534455803985946) (lf 50033349713947) (lf 3424567)) (node (lf 123705863938193) (lf 12953526449) (lf 12986944728738600452128) (lf 3309923)) (node (lf 12684992653) (lf 14832738507) (lf 1657386792527724592) (lf 86871619387416)))) (node (node (node (node (lf 109962438312073) (lf 113260167282716) (lf 109962438312073) (lf 109962438312073)) (lf 62126769446957) (lf 62127843434573) (lf 66528306159669)) (node (node (lf 14429708439) (lf 117661569302606) (lf 14429708439) (lf 14429708439)) (lf 100617260679318) (lf 12617996333166656798742) (lf 3260675)) (node (lf 18144022454295) (lf 68723839311917) (lf 53332555767837) (lf 3195205)) (node (lf 127005338443943) (lf 127008023060679) (lf 1612345298024710182) (lf 3424627))) (node (node (node (lf 13825851550) (lf 123155906297886) (lf 13825851550) (lf 13825851550)) (lf 32439284441139) (lf 123709085573265) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94298575369917379513745432) (lf 66526963769429) (lf 3375389)) (node (lf 53328528793625) (lf 139100905971869) (lf 139103322218709) (lf 3244369)) (node (lf 12416589993) (lf 14564270279) (lf 66528037642281) (lf 3416479))) (node (node (node (lf 1466519) (lf 102266795671606) (lf 1466519) (lf 1466519)) (lf 16308986035) (lf 133605092925651) (lf 2072701)) (node (node (lf 102815008792731) (lf 133056342933606) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 136903762026649) (lf 3162407)) (node (lf 106113677910173) (lf 35738356260921) (lf 6376087631) (lf 3490139)) (node (lf 7315234859) (lf 120410416455883) (lf 1639378441399271468) (lf 105562780467216))) (node (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 14564368595) (lf 2072825)) (node (lf 85837127663781805736230924) (lf 846779546229620890) (lf 12765570287405265141786) (lf 3309881)) (node (lf 8265006124671490523280) (lf 178126521466952) (lf 123709890961569) (lf 3457383)) (node (lf 26941189349415) (lf 15906611405) (lf 64329148555315) (lf 105563317338136))))) (node (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 11879702699) (lf 44535523139655) (lf 1666395090623021106)) (node (node (lf 47830836371463) (lf 138550948364346) (lf 47830836371463) (lf 47830836371463)) (lf 11437260579666835947542) (lf 16443449557) (lf 2040033)) (node (lf 121508719763613) (lf 102816283967642) (lf 120960977551514) (lf 3522875)) (node (lf 1482925) (lf 1630279) (lf 1859683) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 62127843434513) (lf 13724918087124272185396)) (node (node (lf 84628054144109948558278664) (lf 131955220676686) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35737953558569) (lf 118761685926038) (lf 3449251)) (node (lf 88521357615255) (lf 106115557187765) (lf 105180088500219139439820828) (lf 3162439)) (node (lf 126456052383911) (lf 126458200178887) (lf 127558852821158) (lf 3252619))) (node (node (node (lf 11879456909) (lf 138549069316126) (lf 11879456909) (lf 11879456909)) (lf 1378164161762459699) (lf 8265082710607389065360) (lf 1693419988130267224)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 103972048106303450790821912) (lf 3408159)) (node (lf 35736342732825) (lf 4362592315) (lf 139103053717661) (lf 3359063)) (node (lf 8560118009301034123400) (lf 14027399305) (lf 136904835915977) (lf 3408255))) (node (node (node (lf 945853788618670228) (lf 123157516910646) (lf 945853788618670228) (lf 945853788618670228)) (lf 7852204085) (lf 14698602707) (lf 1711436585663037532)) (node (node (lf 12550660251) (lf 2031736) (lf 12550660251) (lf 12550660251)) (lf 1531963) (lf 9150593986187843240088) (lf 3457327)) (node (lf 106113677910161) (lf 11806208975238779568176) (lf 1843297) (lf 3440993)) (node (lf 11879686315) (lf 5436448843) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 22541666230281) (lf 136349643374616) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 1504253957890457670) (lf 134156727894194)) (node (node (lf 10671562903) (lf 123158187999296) (lf 10671562903) (lf 10671562903)) (lf 101717107957911) (lf 16443416725) (lf 1843393)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 53332555817037) (lf 3408193)) (node (lf 56628003282983) (lf 56630687948871) (lf 1982691) (lf 3375473))) (node (node (node (lf 11745353873) (lf 138548935098396) (lf 11745353873) (lf 11745353873)) (lf 106114751783057) (lf 101553310987325458780586000) (lf 136905641320629)) (node (node (lf 119307817394325) (lf 119861129461846) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136281) (lf 53332287348821) (lf 3383707)) (node (lf 1318945) (lf 139100906021045) (lf 123709890977997) (lf 3342667)) (node (lf 3825606697) (lf 7047028807) (lf 1908841) (lf 3449251))) (node (node (node (lf 97316510998665) (lf 113261375242286) (lf 97316510998665) (lf 97316510998665)) (lf 133602945179827) (lf 50033618231379) (lf 16712114393)) (node (node (lf 50031738724379) (lf 1835104) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 123709622509769) (lf 3522847)) (node (lf 53330676293661) (lf 4228341815) (lf 9298167940976811278492) (lf 3490135)) (node (lf 102816082665643) (lf 8560262142083443769480) (lf 1117020816129196200) (lf 3539327))) (node (node (node (lf 12147957909) (lf 136351656640566) (lf 12147957909) (lf 12147957909)) (lf 16443154611) (lf 5973385299) (lf 16980549853)) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (lf 32439015923739) (lf 51133398278219) (lf 3277107)) (node (lf 106113677893785) (lf 106115557171361) (lf 53332287299617) (lf 3539297)) (node (lf 12685025453) (lf 5436448781) (lf 62129454063665) (lf 136349106503696)))) (node (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 114363102478534) (lf 2007157)) (node (node (lf 118208171548823) (lf 133053792796736) (lf 118208171548823) (lf 118208171548823)) (lf 101167352135846) (lf 48934106488855) (lf 3195139)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 68725718605901) (lf 3522881)) (node (lf 10847144907794660253702) (lf 12027736546106405347334) (lf 1612345848116297798) (lf 3539313))) (node (node (node (lf 11678236816) (lf 105563719991326) (lf 11678236816) (lf 11678236816)) (lf 8855301943827497320616) (lf 123709085573321) (lf 1117027414004367540)) (node (node (lf 119309428072601) (lf 131955757547606) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023593) (lf 53332287348761) (lf 3211543)) (node (lf 53328528793629) (lf 106115557138589) (lf 139103053766861) (lf 3457359)) (node (lf 12416524455) (lf 5973286921) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 1466517) (lf 131953073193006) (lf 1466517) (lf 1466517)) (lf 12550856883) (lf 1522279351986061395) (lf 16711884985)) (node (node (lf 10404224882845128286218) (lf 138553498501216) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 136901614280857) (lf 119311441666201) (lf 3260709)) (node (lf 53330676293649) (lf 4228309023) (lf 6510338127) (lf 3391835)) (node (lf 3288703019) (lf 50033081278475) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 954862087519273109) (lf 117660227125306) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685058197) (lf 7852466261) (lf 1139544861982818492)) (node (lf 33537051025429) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 3522871)) (node (lf 106113677861009) (lf 12953526433) (lf 12986944728738332016672) (lf 3342691)) (node (lf 15906349229) (lf 15906480331) (lf 1657386792259289136) (lf 95667712540696)))) (node (node (node (node (lf 2885902347) (lf 117658213859356) (lf 2885902347) (lf 2885902347)) (lf 35737416572945) (lf 53331750412361) (lf 68727329415253)) (node (node (lf 14429905047) (lf 119860592590926) (lf 14429905047) (lf 14429905047)) (lf 1515577) (lf 12617996332616565440534) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 68723839311901) (lf 68725987057741) (lf 3227973)) (node (lf 127005875314855) (lf 127008023109831) (lf 128108608643271) (lf 3539315))) (node (node (node (lf 1187857) (lf 126454441230366) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 7969822190145161576596) (lf 123159932829786) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94300641405253634983526424) (lf 66526426865689) (lf 3391773)) (node (lf 35736342749201) (lf 139100905906333) (lf 123709890928797) (lf 3162451)) (node (lf 11879653513) (lf 15638012103) (lf 13282160193960348811304) (lf 3441021))) (node (node (node (lf 1728663) (lf 105565330604086) (lf 1728663) (lf 1728663)) (lf 3825639475) (lf 14430150867) (lf 68727329366109)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594024) (lf 123709622395033) (lf 3211559)) (node (lf 123705863954589) (lf 35738222010417) (lf 6376087583) (lf 3244381)) (node (lf 4094042157) (lf 13826097355) (lf 138554573168844) (lf 113259361976336))) (node (node (node (lf 30238247673863) (lf 1523770) (lf 30238247673863) (lf 30238247673863)) (lf 34638441930803) (lf 14832804051) (lf 2072817)) (node (lf 121506840682651) (lf 103366643826858) (lf 121510733439179) (lf 3326265)) (node (lf 434221) (lf 1679561) (lf 15101305041) (lf 3506535)) (node (lf 11142112670088899674150) (lf 14832738445) (lf 64329148424243) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de10c82251099 0x23dc3eb82170fb9 0x23de1e183848faf 0x1b123bcc7c50ef1) (w 0x23e638686c58f8a 0x16c446a48fb823e 0x130c40348fd919a 0x24063e2870c91ff)) (q (w 0x23b446884c31015 0x1c5e35687169207 0x23fe46f88ff1199 0x1c44482c7af0f59) (w 0x2426112836c920f 0x1b92485c4d70709 0x1ebc3b346e58f8a 0x15dc487c7ad121b))) (q (q (w 0x244e2d886469223 0x245646080d510f9 0x48c48bc6c50ec5 0x1abc3e1867a9233) (w 0x24763e287a89237 0x1eb635387ad0c95 0x1f0a48fc7c50ec5 0x248e3b189218f8a)) (q (w 0x249e2bb89258cf6 0x1c02494c7790f51 0x10b43f347018f8a 0x1aa43be492b91b6) (w 0x248649087a88efb 0xa6248ec91d0de1 0x6ec2e8492d853e 0x24c648d87a8925f)))) (q (q (q (w 0x1e3a499c4650a01 0x19ec2fb87c30f8a 0x10ec1c249358b62 0x96c14c443b886a) (w 0x168c14e49378122 0x24ee12d86151273 0x1b3a49ec6ab0f61 0x1e9c3c3493f8d5a)) (q (w 0x250e2ee86d51283 0xdf42ee89410e3d 0x1ace3b686b29283 0xdb24a2c19303fd) (w 0x144c4144947842e 0x1f3433d4949918a 0x19ec35687ce9297 0x1e4c36546cf8d9e))) (q (q (w 0xc3c41446cb8dce 0x9740738300929b 0x254603c8298929f 0x254e21681530aed) (w 0x20da4aac3511099 0x21724abc85f06ae 0x14124acc3470692 0x354090495b81d2)) (q (w 0x16ac0e2829692bb 0x4fc3f2495f833e 0xd1c42549618286 0x19142fb484b8696) (w 0x1e3c1b6857712c7 0x1bb24b2c70d0ec6 0x91c36886ed8f6a 0xaac14249678302))))) (q (q (q (q (w 0x129c243860c92d3 0x16842e7496b88ba 0xc441b345a1877e 0x25b613a863a8b9f) (w 0x25be1dd83c30951 0xeec1d184330709 0x1a7c36b818092e3 0x25d63d3871e92e7)) (q (w 0x149c4bbc37d0ebe 0x25e60d085a68a4f 0x72e34a86e10395 0x1c8634f872106f9) (w 0x1d924bdc2570601 0xc024bec7bb0f7a 0xd4430497f866a 0x1abc3dc49819092))) (q (q (w 0x260e1a3836a8d5f 0x1c544c2c76d0ed5 0x1cde3c98736930f 0x1bd239cc76d0e71) (w 0x245c2ba46a78d4e 0x1eec3de870e8deb 0x26261a78834922f 0x1d8c3aac7c50ea9)) (q (w 0x1c0e3de87029317 0x263607080e310f1 0x1b424c7c7550f71 0x1c920e5c1810396) (w 0x264636d837d0d4a 0x105a4c9c4370709 0x14bc4c94995873e 0x1f263e4867a9327)))) (q (q (q (w 0x14f62a0853d0709 0x150629b83dd0a0d 0xf62485c4cd1215 0xdf438d86950e56) (w 0x265e23284a48e57 0x26664288035113d 0x266e2ae8561115d 0x80c4cec6a90dcd)) (q (w 0xd442947138e26 0x10c41c2499f9142 0x268e3e286f09343 0x192a49ec93d0c95) (w 0x268c38649a5920e 0x26a63d7874a934f 0x1f143a349ab8d92 0x1b224d6c7a90e8f))) (q (q (w 0x1e4c3e549af8d4e 0x80c373c67b0dce 0x1bae35686ea8f27 0xa7249ec93d0e9d) (w 0x14dc1c249b18342 0x218c25a886e8a6f 0x1d1c3b149b390ce 0x26de3de87ba936b)) (q (w 0x2352366c6ab0d99 0x26e6433888f0556 0x60437c87b70da5 0x1aac3b585748df3) (w 0x92434f86ee8d57 0x1c6c1be42498dae 0x60435286da8d3f 0xdf413287250d4b)))))) (q (q (q (q (q (w 0x1b5e1a4883284cb 0x39c36dc08f0259 0x26f619381889377 0x1a6634c86d30301) (w 0xdaa369c6f90581 0x119c25346f9930e 0x27061fa83de937f 0x217c01a83551099)) (q (w 0xd244c049c39112 0x219a4c0c9c30696 0x6024e1c88f0692 0x3a409649439286) (w 0x271e2aa8574938b 0x1d8c398c7c50e61 0x1d5a4e5c40d1393 0x17142d549cd8f7a))) (q (q (w 0x1df43a649cf833a 0x16823a6c49d0b36 0x1ebc39a45a18376 0x274e0d085aa93a3) (w 0x2756188830f105d 0x19ec1b589010f85 0x21f418788249203 0x22642d8889493af)) (q (w 0x23a24ecc6870d16 0x20c24edc827063e 0x21324eec8370696 0x27764ee834d06b2) (w 0x233a4efc5b10b35 0x22fa4f0c8410ab2 0x48a4f1c8230196 0x1b2e1ac82030d96)))) (q (q (q (w 0x13344f2c45f094d 0x1f363b687cc93cf 0xbfa4f4c6cf0245 0xa624f5c3270496) (w 0x27be04889ed84ae 0x22fa354c6a90f21 0x1e4641188d70a32 0xb86171818505c1)) (q (w 0xdb2171c21506d9 0x27c633c82150e26 0xc0a4f9c555119d 0x1e724fac2ff00c2) (w 0x1f143cc479d8f5e 0x4b24fbc70d0f8b 0x27ee04b89f982b2 0x27f60c1818705bd))) (q (q (w 0x270628289c10a11 0x27cc45a49ff806a 0x245e48b836893e7 0x280643281931181) (w 0x1bca4f8c19313e1 0x1abc3cc4a038f7a 0x1e6648785788d5f 0x2292502c7a90c99)) (q (w 0x9c41804a078aae 0x7a40e84a0984d6 0x1a4a505c301060e 0xc3688a0d8f6a) (w 0x16bc3244a0f8302 0x284e30d864a9423 0x20d450ac0310fb5 0x130c3254a1790ea))))) (q (q (q (q (w 0x1e6e3de879a9433 0x6a50dc03510a9 0xaac4494a1d8796 0x8ec14a4a1f91ce) (w 0x1a4c0014a218316 0x1eb43df46938d2a 0x1eb630c86048d2b 0x1efe15482ab101d)) (q (w 0x230a503ca07119d 0xe12511c8cf0aa6 0x1ab438344398872 0x1c1e1578a188d5b) (w 0x199a3ccc4c30f32 0xaac1b64a198a46 0x15e4487864c944b 0x289e2d8864c8af3))) (q (q (w 0x14da514c2ab106d 0x119c28445338a66 0x17c096453781da 0x28b624386369457) (w 0x28be1b489a7050d 0x18da518c0ed0a09 0x90c1794a3384de 0x28de35682f0946b)) (q (w 0x1cfa51cc5330a0d 0x28ee38d873f8f6a 0x15e621685b10af1 0x22b251ec16b0259) (w 0x3a44644a3f8c32 0x264e29689929483 0x1faa484c6791211 0x1932521c857042a)))) (q (q (q (w 0x85c5214a458976 0x1f5c5214a4783f6 0x292615788989487 0x19c139848900ed) (w 0xe64264838480ef 0xe8a244c4ab094e 0x292e25584a7077a 0x133c526c3990951)) (q (w 0x29462328508949f 0xe123d7c7af0ef5 0x14bc1c24a538732 0x295e242838494ab) (w 0x169252cc3dd0709 0x16c2824a5b8b1e 0x297e1f983de94bb 0x298626484cf0709))) (q (q (w 0x4b23abca030ead 0x60c1724a038b06 0x29962968a5494c7 0x2682533c4bb0c95) (w 0x6dc0d249a1886e 0xa74535c29914d3 0x22942ae88c294db 0xc506871a94df)) (q (w 0x440068a0d86fa 0x51405480ab00d6 0x1ae13c863a8023 0x157446440a98cea) (w 0x96414e40ab9156 0x227c2ad889c828b 0x156c46146759336 0x29c612c83069337))))))) (q (q (q (q (q (q (w 0x602539c5611149 0x29cc45a49919322 0x1be637c857294e7 0x15362a683830a9d) (w 0x1e522a7c42d0aed 0x119425347958eda 0x29de245860c94eb 0xdb253cc1651375)) (q (w 0x60253dc287134e 0xfd428242498492 0x96430a4a7d8a12 0x2a06126829894ff) (w 0x248633d89210c95 0x24942b94a838c32 0x2a1e4e687c6950b 0x154c288867b09ee))) (q (q (w 0x13e43ab82869513 0x1d5e1a784530486 0x2a2e1e983d71419 0xf161e283bb0b55) (w 0x48a546c3df0a01 0xda24d7c287135e 0x182431b4a8f863e 0x26941b4460984de)) (q (w 0xff61fe85e4934b 0x15c2548c0eb0601 0x2a4e211840b1392 0x2a560e183c10039) (w 0x2a5e06a8353023d 0x10bc1be89750e79 0x1cf62278a0c885f 0x25d626f84db0709)))) (q (q (q (w 0x2a661a980c9023d 0x16c426189110c99 0x7600e80509223 0x13ea54dc39f0955) (w 0x1a041a24a9d8a22 0x262c2b94a9f8d1e 0x70c00d4aa189f2 0x1a8c385872e9547)) (q (w 0x1daa1ecc00307b2 0x964307472f8f2a 0x1d2c48685728ed7 0x67c2e285a68e97) (w 0x243620f85768f2b 0x1f3633d87cd0e9d 0x1f1c33d4aa5893a 0x2aa62918a84954f))) (q (q (w 0x1f1a555c5111509 0x1eee33d87bb0f7a 0x1c941be47c78cce 0x2ab61ab88488e4b) (w 0x4b2378c91f0de1 0x247c2b84aaf825e 0x1db43a747c38f86 0x2241ab8aa48e9f)) (q (w 0x2a9635687ce923f 0x2a3a17bc67b05ee 0x1bda558c76f0e2e 0xa1c3e786f78e32) (w 0x20c1578ab38cf6 0x2ade0aa8a84956b 0x129255cc31705e5 0xe9420b4abb8746))))) (q (q (q (q (w 0x2afe0d28296957b 0x47a560c98b0ae9 0x1ed438d4ac38112 0x165a38dc37d0ee2) (w 0x26a424d4ac58b62 0xb2414b4ac78ece 0x2b2e02f82989593 0xdf2566c19f0b4d)) (q (w 0x24bc2d6471f8e3e 0x35427d492f8b4a 0x12744da8570959f 0x1c8e391837c95a3) (w 0x18ea569c55f0cf5 0x2b56306861504de 0x191a56bc1e31281 0x1f0c33d4ad9921e))) (q (q (w 0x28ee51d837c8f87 0x1d7256dc9cb0aed 0x2a9433d475d8eda 0x2b760448286954b) (w 0x15ca56fc0750921 0x2a941794ab19562 0x20c65568830954b 0x1dea556c90706d1)) (q (w 0x248c2ba477b93a2 0x13e2491c51115a6 0xc024e8c67b150e 0x1740964a878656) (w 0x2b861cf84a495a7 0x1032571c2b91349 0xaa41b64ae5870e 0x276634789d895cf)))) (q (q (q (w 0x2a2521c35b1485 0x24c4f340a98916 0x2a5e2af8a9693cf 0x173a54ec5531539) (w 0xd244b445cf868e 0x2b0e1ab8ac292d3 0x2aaa4d7c357135d 0x15545684aab8aa6)) (q (w 0x2a862a98aa095a3 0xa491c5591245 0x1a8c00146a18d42 0x1a5e34b80028d47) (w 0xa34dc69b0005 0x1b440c040038d3a 0x1b4636a81808d3b 0xdf20c0c6d90301))) (q (q (w 0x1f3c33d437d8e3a 0x19ee3e5867a8dab 0x1b0235fc7bd0d7d 0x1c6435a46c18eda) (w 0x1ae638c86b88d6b 0x1dc2361c7190d85 0x1ed439346d98f6a 0x1b763da86dc8e33)) (q (w 0x1a5a370c7b50dc1 0x1edc1be46978f6e 0x1a6e3d3869a86fb 0x1c7a368c7a70da1) (w 0x1e343b9471d8f4e 0xe3c680028e3f 0x1cb2358c7610d61 0x1d843a147278ec2)))))) (q (q (q (q (q (w 0x1a863b086a08e5b 0x1bfa391c7610e45 0x1c2c35146ff8e16 0x182624086088d47) (w 0x2a4a385c5631585 0x158c48f47438aae 0x1d5e2ad87568ec3 0x1db625c84b10e45)) (q (w 0x1cca3b8c387082d 0x33c55c4773939a 0x19a41af86488f1b 0x1aa44db87a90be6) (w 0x1e9e33d8aa71236 0x26423dac30f06d1 0x16e44c847b78762 0x17c53645b98b6e))) (q (q (w 0x1f2e0318a0a8f7b 0x126a3e7c91b0e19 0x2af248fc64b135a 0x11fc53b49ad87ba) (w 0x183c240861494ef 0x2ae61f084169527 0x2b0e09180870d45 0x2832574c31d0d49)) (q (w 0x1dda575c3910712 0x1f3c1b64aed8d46 0xdb4483864c95df 0x2bc62268610920f) (w 0x2bce12d809b0531 0x141257ac23b1259 0x2bde24d80c7089a 0x12aa1f9c3f30a01)))) (q (q (q (w 0x1b3408f4af988d2 0xe4c2064afb9296 0x2bf638b83688727 0x19aa4c7c98f09f1) (w 0x20c48f4aff8f72 0x2c063e78368923f 0xc5c067898f0cd5 0x1e342ff84f8931f)) (q (w 0x17fc335478d8cd6 0x2c16041849a9607 0x247a4a8c23b12a1 0xe24545491f855e) (w 0x1e22584c391160f 0x7943c4c5db0e46 0x1a643c085be9617 0x2bb65768588961b))) (q (q (w 0x6224c7c519131d 0x17544c84b0f866e 0x11342534b118bae 0x1464067878c9627) (w 0x32c28c84f88f1b 0x1ef603287bc962b 0x4523acc79d0eb1 0x12aa58bc11900aa)) (q (w 0x28ec22b4b19870e 0x1f0e21187c29477 0x129a58dc1b30b7d 0x15241c24b1d812e) (w 0x5541b44b1f8a8e 0x2c8e02f84a49643 0x1e1c2ed4b258952 0xe742e185a48bb7))))) (q (q (q (q (w 0x1e1e2c486028b87 0x18a2593c0970951 0x18a6323864d04ce 0x1022594c0990951) (w 0x1262595c3eb07d2 0xfdc1ef4b2d88b2 0x191c58d864a87ef 0x1c743af85289637)) (q (w 0x1c7622a86008a53 0x17c42fb83f115ad 0xe1c254475f8b62 0x2cbe352878495af) (w 0x15ca598c39d0949 0x2cd63358b3392fa 0x169a59bc0570181 0x74259cc5ad077e))) (q (q (w 0x15ca59dc3070666 0x163453f4ac7958e 0x2cfe0728300967b 0xdb25a0c1b70311) (w 0x1b40334b438e1a 0x2d1e0318506968b 0x16925a4c0610531 0xadc2e74b4b870e)) (q (w 0x1f3c4c14b4d8442 0x21c5454b4f8622 0x2d4e1c7849896a3 0x1f2a5aac6430cd5) (w 0xc2433547cb80ca 0xadc110836696af 0x19ac31186211622 0x17542f84b598cda)))) (q (q (q (w 0x2c925aec41d16b7 0x1e45894b5f873a 0x2d8e1ef850696c3 0x2d025b2ca8d00c6) (w 0x96414b4b6784e2 0x30c02980c496d3 0x14e429a838496d7 0x1aae355894a8a73)) (q (w 0x12a25b6c97d0cd9 0x132c1c24ae595ca 0x171c2d244cb89aa 0x138c26e838489ab) (w 0x12141fd88f689bb 0x23de5a3850089c7 0x14125a3c31106d1 0xc444c14b6f81c6))) (q (q (w 0x2dce2f6866c96e3 0x18025bac38f0819 0xa725bbc7c90f3a 0x540614b7984ae) (w 0x1f342298b5296f7 0x2d4e48b866a8f9b 0xc025bec46b0c29 0x94c3084b7f84b2)) (q (w 0x1c6c2c54b818c5e 0x1834032860e8e37 0x1dc61e887709707 0x16923c6c3170f19) (w 0xef455e4b85873e 0xf7447b4b87882e 0x5b4012810e9713 0x2c1625b8b049717)))))))) (q (q (q (q (q (q (q (w 0x2e36216814d0ae9 0xc025c7c05d0601 0x1cbc2fa4b9184f2 0x126400483969727) (w 0x182433b43978936 0x2e5e3a38498972b 0x15ca5ccc6190cd5 0xdf4394490f921e)) (q (w 0x87411086a48e53 0x2e7604481229737 0x2e7e39187a30c4d 0x16aa5d0c3f514ad) (w 0x1842824ba38b5e 0x11de23b8b9e974b 0x2e7e234809f094d 0x10e25abc61716ad))) (q (q (w 0x11a425344338866 0xdfc1c184e48873 0x19b42e985f889cb 0x2ea61cc8ab8974f) (w 0x18425d5c25d060d 0x1e8a5abc30116ae 0x1cbc2bb47a38e46 0x12d42bb4bad8be2)) (q (w 0x12ac20a8502975f 0x118e23185049763 0x2b825d9c46b16dd 0x2b861cf84a900be) (w 0x2ed6031805b1535 0x2ede2d283c9125d 0x29a56ccad90aed 0xe6c26a40a7801a)))) (q (q (q (w 0x6d60da81a289ab 0xdb25dcc2b30d49 0x1c342bb864d0bde 0x1f2448d8985120a) (w 0x1cbc2fb4bbb9296 0x2ef6216854f0e5f 0x126a5dfc3390311 0x242c5934bc188a6)) (q (w 0x2f0e2298498964f 0xc025e2c6191349 0x26c0964bc784ba 0x2f2e1cc84a49793) (w 0x1ab417a4bcd88ca 0x148c5b68572979f 0x10b45c9854e97a3 0x2f4e2918b349727))) (q (q (w 0x2f56291814d1669 0x1624301827f0489 0x1a9434e87770dda 0x186434a866a84ff) (w 0xf240e085d08d2b 0x188c3108b1097af 0xc5c2de827e97b3 0x191c48983230642)) (q (w 0x1f1430c866b0c96 0x24143b289b70ec6 0x79c0e8427f8ece 0x16f415d864c83cf) (w 0x2f7606784f897b7 0x205a5efc9b90c91 0x14442898871066a 0xfbc23c826497c3))))) (q (q (q (q (w 0x3ec07c81af03c2 0x3ee0e4820081f3 0x2ac20f0c4d30951 0x1a044d942658a46) (w 0x105428443ef8cfa 0x21ba23cc4670956 0x272c2b84ab18572 0x2f8e2dd8bd89397)) (q (w 0x2f962dd85bd1621 0x6225f3c4bd1321 0x2fae1988be9865a 0xda25f6c0d10d45) (w 0x19aa5f7c2b30636 0xc6c1b4826784ce 0x844109869c97e3 0x2fd606986a097e7))) (q (q (w 0x2fde2a1853f0709 0xac618582b106d1 0x2fe610882130301 0xc1a5fdc0eb0a11) (w 0x6d25fec30304da 0x144c55041b58412 0x121c23e860c97ff 0x29562428a549803)) (q (w 0x2702601c19d0b4d 0x262c27b4c0580be 0xe04274498b8ae6 0x1e8c31444e789ce) (w 0x1e8e5c7812c89d3 0x252a587c339161d 0x16c44834c07869a 0x166a604c217120f)))) (q (q (q (w 0x302e32689299252 0x832606c1bb034d 0xca44de4c0f833a 0x44c0fa802c937b) (w 0x157c0904c118222 0x13644024c138196 0x204a60ac2a91372 0x14cc2824c17829a)) (q (w 0x306602d84a68a67 0x80260dc58d0c29 0xaa45174c1d8dd6 0x29ea517c30f0cf2) (w 0x2744e24a7b8552 0x307e2338a4a938b 0x283a610c4650c29 0x19e453d4c2383b2))) (q (q (w 0x30960d0829a94f7 0x16942d681bb0345 0x30a62d888c8984f 0x30ae187814b1305) (w 0x242260acc1510cd 0x274096490982a2 0x30be1e485aa985b 0xe12618c39f0b59)) (q (w 0xe7c6134c33873a 0x288c4e289f2986b 0x63c50749f393c2 0x90c302418f832a) (w 0xe563948394832b 0x7fa394c79b0c09 0x90c1424c378dd6 0x2b9e10b8ae69873)))))) (q (q (q (q (q (w 0xe1261dc39f0b55 0xefc2544a4d949a 0x12b456b4c3d8792 0x30fe30c864895af) (w 0xe12620c23b0f59 0x11e45114c438a82 0x281c4f9812b0252 0x1a34449447993c2)) (q (w 0xdfc4b78ba893c3 0x155423c88b492df 0x27ce59d830088f3 0x8ec37280fb060d) (w 0x19e45738a7b0e1a 0x11e446740fb842e 0x281e0c988cc88f3 0x30ba511c05f0c21))) (q (q (w 0x18644654a7b8736 0x28ba59dc8c715cf 0xfd41f04a2f8486 0x31162fd858e87c3) (w 0x241a623c6171349 0x241e33c82b90976 0x17da624c4230fbd 0x108c5d64c4b884e)) (q (w 0xd641aa8832975b 0x281e5038866989b 0x208a627c0890935 0x5043ee4c51863e) (w 0x4b2629c88f106e 0x32440e4c5581ba 0x20a262bc8751072 0x316644088430192)))) (q (q (q (w 0x26ba62dc5230ae5 0x108c20549af8112 0x236c1c7840e98bb 0x85c4444c5f914e) (w 0xc4451b86d498c3 0x144c56084fa946f 0x3ac1834ac18cf2 0x26264c4883298c7)) (q (w 0x102a632c0e90db5 0x1dce33c84fb0ee6 0x2172633c4531541 0x20c2634c35706a6) (w 0xd544354831989a 0x73c0c44c4d90aa 0xd3c4dd887e98d7 0x31a44c44c6d90d6))) (q (q (w 0x31a60e789f49313 0x20c44c48c6f8312 0xb641b8837718da 0x1b5a418c2cb05aa) (w 0x224a36bc957069a 0x20c44abc841069a 0x20c641888929313 0x31b63078a9312d9)) (q (w 0x192a4c7c619131d 0xd40d2490f921e 0xc1c0f4830098e3 0x39c1a8887298e7) (w 0x21ca426c1a1109a 0x213442f834f01ce 0x31d60328508909b 0xe824aac95510e5))))) (q (q (q (q (w 0x9c417f4c779672 0x6f40db820c98f3 0x31f619989f498f7 0x21f263fc0610539) (w 0xe1c1c785af13a6 0x1cc4482840d0c9a 0x12d42bb87630ece 0x2c7443a842510ee)) (q (w 0x2dc01a87db10f6 0x4b4097816102ca 0x22144c4829f0cf2 0x20c4425834705a6) (w 0xc1a640c25700ca 0x320414e4c8398d6 0x212c63981889903 0xa3416782c51062))) (q (q (w 0xe3c5cb4c739902 0x20c41a3887e972f 0x32041468c731906 0x16a2639c2cf058a) (w 0xd2443545a98b1e 0x26240478c731062 0x31e61358c7898e7 0x3206212842d114d)) (q (w 0x320e2888513105d 0x21ea642c0e710fd 0x16dc38d4c8781ce 0x166c2ce8453089e) (w 0x1cd44e687af09f2 0x1dcc20683d30e66 0x31ca2cec38f0cf2 0x26244188347190a)))) (q (q (q (w 0x1c6e1a588548b6f 0x15da399c1cf10a9 0x1dce33c854f1892 0x20c64298351190d) (w 0x214e52581a10075 0x22024c4ca9b18e1 0x1cc420684230d1a 0x285c28985730ec6)) (q (w 0x312633c881910f2 0x1034211868d10ad 0x144c2b987630e62 0xd444288815109e) (w 0x1fda427c6791892 0x206240ac8150292 0xd44428c7fb0292 0xfc256884f102a))) (q (q (w 0x11040148050902b 0x213e0c48a610466 0x20c2624c35110a9 0x46c1618815109e) (w 0xe1c25380e901b6 0x214c09485b7152a 0x6dc4c48a4b0342 0x18c2558061053a)) (q (w 0x212c42641298142 0x262452581a10252 0x184031829d036e 0x16c45d641298142) (w 0x2094414881d102b 0x20544604831905a 0x2ffc464889f118a 0x22aa40ac6791062))))))) (q (q (q (q (q (q (w 0x166c2ba85b10846 0x1d6c3aa877d0ec6 0x1fca3aac67909f2 0x1d523adc82d0986) (w 0x130c40147558a26 0x212c4aa477d9192 0x213621389109097 0x213e33c842515b5)) (q (w 0x166a4aac15d1125 0x23fc48185131852 0x5f4166868d0eb6 0x1ebc3b1857512aa) (w 0x213c57287350e62 0x4bc2db8679084a 0x12a41c38467025a 0x129c032829d0316))) (q (q (w 0x1dec57247358142 0x23442d884270b36 0x223c166868d11aa 0xe1c33c8735119a) (w 0x19414e818b0952 0x229a39ac0a1094e 0x1a3464088ab1222 0x1ffc451899f059a)) (q (w 0xa7c33c87351112 0x284096812f0b6e 0x1fac06787548e6b 0x574166868d0fa6) (w 0x1f743f287e30fce 0xa740c581a10e6a 0x11342338065070e 0x4b409784a70952)))) (q (q (q (w 0x28401a802f03f6 0xddc3ee4735868e 0xd1c050802f025a 0x22223aac12910fe) (w 0x12ac1c3884f06ee 0x4bc0d0829d00ca 0x2134401477b895a 0x23244cc88c51182)) (q (w 0x174c40a8831019e 0x1a34015818903f2 0x19e40ae82c306de 0xae09785b7053e) (w 0x225408b867f0a95 0x61c138884d005a 0x222444882e51132 0xdfc015817d0ffa))) (q (q (w 0x16dc14f867909d6 0x12b41a3812d025e 0x16422f8467089a 0x292c032829d036e) (w 0x82c10486570142 0x1dec5258065053a 0xbc0fd80a1025a 0x223a015c347006a)) (q (w 0x1cd43aa802b06ee 0xd1c0508129025a 0x284501402b90fe 0x1a044c7889a805b) (w 0x22620fcc3470cf2 0x225c44681f90d0e 0x129c5cf844d08ce 0x57c0b5881b005a))))) (q (q (q (q (w 0x4b443f83470056 0x21fa015c0a10252 0x217a015c02b1892 0xb64ac8873069e) (w 0x21fc094c34f10d5 0x144c40c41f98056 0xe1c427420990f6 0x1cd625384ab095a)) (q (w 0x30b2008c07f0021 0x11a4525475581b6 0x20560738c2c8ef7 0xd24449483183f2) (w 0x129a4aac86b109b 0xbc3f4407780ee 0x3ac23389fe92b3 0xddc32b82e09313))) (q (q (w 0x16dc03b8257094e 0x243a03bc1f9013a 0x18643cc46578c32 0xdbc54f817c8f33) (w 0xfc2db8a090602 0x1dc03281cf12b2 0x1de0fc80e703f2 0x4ac1058b7912a9)) (q (w 0x20540fc807702ba 0xdbc4fa407783f2 0xdbe0fc80771062 0x1cd64c087351385) (w 0x1cd2429c85316f1 0x129c42982e109a2 0x20c40978959007e 0xdbc04e81f9006a)))) (q (q (q (w 0x194183403f8b6e 0x7e403b80e7007e 0x1de22f8384807f 0xfc1b7c71b1125) (w 0x1cd61a588928e37 0xfc38d82cd1899 0x214e1aa88549063 0x62238dc3770e35)) (q (w 0x232a4acc2c90586 0x260664188210a46 0x23824c7ca3f1151 0x186447249998b72) (w 0x1fb24ffc8e91387 0x243a54ac7f10c32 0x130c4044adb8cf2 0x7e438d88149853))) (q (q (w 0x1c6e3a58bc083f3 0x1a523a5c38d17b1 0x2b1a34ac2af0976 0xf4c39e4ac78cf2) (w 0xd5c420473d87ae 0x2022624c86b185b 0x2d02639cc491376 0xe3c4274b419412)) (q (w 0x2bc630b8af09907 0x1542643ca2b1381 0x1e8a2a8c37f0702 0x26043c84c8981ce) (w 0x26dc5ab88e48f23 0x22d447387650d2a 0x54c4748c810aea 0x1e4446787e90cf2)))))) (q (q (q (q (q (w 0x1a24347812d00be 0x2054639886b0d1a 0xcac1848683005e 0x321c4aa8c8905f2) (w 0x1a560738c4d006a 0x39c34a8ad3060d 0x110c1c246959892 0x89c0c44ad38882)) (q (w 0x1eda639c22d16af 0x77c0d7826307d6 0x17cc33486670be2 0xedc00280128f6f) (w 0x143588180800b 0x16021804503b6 0x4e224837f0895 0x15d2021c383088d))) (q (q (w 0x16c42f941db8846 0x2f2223c217076f 0xe8c5924449802e 0x7141e485d08747) (w 0x144441d444b8cb2 0x32262e485a68d63 0xa5a48fc4bb123d 0x323614d8c8b80ba)) (q (w 0x2bba1fac3f51571 0x2fa647c1550552 0x12ec4024c918b6e 0x12dc46a4c93896a) (w 0x200264acc93101e 0x2f2264bc8b10986 0x224a63fc09b18fe 0x325c45d4c99868e)))) (q (q (q (w 0x326e1668c95992a 0x32763ff84b71139 0x327e25380650531 0x2022650c3531081) (w 0x328e45a88cf096e 0x327a01fc03f1935 0x130c41e4c9b8142 0x1fd4344868f108a)) (q (w 0x326c64a4c9f906e 0xfe2568689007e 0x226444588311935 0x1ff444784c3096e) (w 0x326a01fc4ad007e 0x226425d888b0056 0xfc34786870ffa 0xd1c17384ad193e))) (q (q (w 0xd4442a812906a6 0x324402a812c8057 0x21240b1803f812a 0x3242418c4ad1096) (w 0x25f44e3484980ae 0x148c18b842d0cd6 0x196c44d88950c2e 0x12d444c867d0d0a)) (q (w 0xf341e08b271116 0x15c060801b06fe 0x56444787dd1036 0x2124097816302c2) (w 0x25414d82990336 0x16dc1a384ad10d6 0xd441a7802b1062 0xfc01640c185ce))))) (q (q (q (q (w 0x12b4060868f02ca 0xd4c420802b05ce 0xb604d89ec8057 0xfe2c6819d0311) (w 0x30628585050f21 0x20f21a7c3c10035 0xf364b087d502ae 0x2952418c9311225)) (q (w 0xf346294849899e 0x24c66498c96879b 0x313a4b0c55f159d 0x156c5e049c78ac6) (w 0x2b3e2af8b1494ab 0x257258ac5650241 0xd1c158495d8abe 0x2e762b18b9c8563))) (q (q (w 0x301a5e0c35b1829 0x155c5d64c078ab2 0x1f362ae87cc975b 0x321a517c147145d) (w 0xdfc4d64c1581d2 0x2d3e1a38b4e935b 0x323a51bc347146d 0x158c5614c4f8692)) (q (w 0x30261a58c089587 0x2dd2629ca9b1381 0x15545824c878aca 0x25761a9895c960b) (w 0x2e725e1c55b1785 0x155c62e4b9d86ae 0x76e2ab81da98bb 0x24023e1c5570f85)))) (q (q (q (w 0x7b42f14c8f861e 0x2a4c31d860e83db 0x324e18f8b529923 0x24f65e186191279) (w 0x141264bc45317fd 0x7944c84c9f8a16 0xac0678c669323 0x2f4633c8bd098cf)) (q (w 0x329645684250fe1 0x329e3e984251039 0x292a654c7770b15 0x7e4655c29900ca) (w 0x22b41c788e0995b 0x32c63468c98995f 0x2f4a659c26d0531 0x36c5e44cb58cf2))) (q (q (w 0x32e63448892996f 0x96c14e4347868e 0x144c6334cbb8136 0x32f60a4881a98cf) (w 0x17423a6c6790e99 0x163a65fc5a71672 0xa741648cbf04b6 0x32641a38cb10536)) (q (w 0x26c4204cc18252 0x330609483531982 0x109c206838f1161 0x4bc3b987e5133e) (w 0xa3c0308a3d025a 0x4a401583510cf2 0xa723b9c1f91932 0x1cc44c287730136))))))))) (q (q (q (q (q (q (q (q (w 0x16c432687a90f62 0x236414f81290056 0x1d8c4a988d48ee7 0x10340308731147a) (w 0x26c213838f053a 0x22ac46f88bb0fde 0xac33c8773101e 0x16dc64c83470252)) (q (w 0x4bc427477383f2 0x18451e812d11a2 0x236c04d838f053a 0x1dcc3f588a7116e) (w 0x3284017803503f2 0x326465881290056 0x1dce0948c8d1982 0x22ec3d8cc830fdd))) (q (q (w 0x16c447a49539156 0x2d245e44c8391c2 0x32840948b498136 0x22fc3c8859c9983) (w 0x233446a88b11142 0x3a406d868f0d06 0x31c40c5812d018e 0x3284660829103f2)) (q (w 0x1dcc094819b0342 0x22da2cec3471932 0x330e33c88a716ea 0x2f6c18b8be30cd9) (w 0x2094470864d0c96 0xac46d88df100e 0x254a5f1c3471962 0x254e33c81491222)))) (q (q (q (w 0x1f44407814d0af1 0x289c416457992a6 0x24145f18cc30af2 0x1d943b38731136e) (w 0x1a0c3c885710ec6 0x4b407480db005e 0x7e4638859d0ace 0x330414f85b70522)) (q (w 0xd1c658802b0cf2 0x1dcc0d0819b1932 0x1fba148cca10252 0x23b44558427005e) (w 0x109401787ea8af3 0x1676453868f11a2 0x22c24a9c68f1141 0x254e4a9838f0d1e))) (q (q (w 0x108c216802f0fbd 0x16742d88c0b12a6 0x7e414f818b0056 0x6840cd8c710af2) (w 0xa4409487731692 0x32c41a38c991942 0x1a3c21188cc8af3 0x31c42bc859d1146)) (q (w 0x32646588ca10522 0x4a43b981a10336 0x1f94213899e8523 0x32640b3816b06a2) (w 0xd43ef45798522 0x15e4211842d0b3b 0x15e61488c9902ce 0x23443f580351901))))) (q (q (q (q (w 0x59c0b58cb10af2 0x330a2bcc2911932 0x236c04d8035195a 0x1cc409487730342) (w 0x5ac46885770ec6 0x4bc0158cb11932 0x254e2bc86790522 0x10324cfc09b1959)) (q (w 0xe3c2cd877f0e72 0x23f446688a11162 0x213c451477f8cf2 0x1d8c3bc89df0fce) (w 0x2f52513c6790aee 0xac33c83170c32 0x2f5451c88e097ab 0x2304074840b07a2))) (q (q (w 0x228c3f388dd18ce 0xac2bb87630e62 0xe3c4524a398cf2 0x289e0158a271472) (w 0x289c46f87b11155 0x172c00983a7079e 0x66c0b380191962 0xd44cf877f09ce)) (q (w 0x32640b5816312a6 0x1dcc0c581290342 0xa44097802b068e 0xddc57940138af2) (w 0xa440948c990026 0x102c1ea85dc8027 0x2f6450786a50f16 0x17dc2f882b503c6)))) (q (q (q (w 0x277c488838b0726 0x22ec5ed89130b62 0x4c40088b3113a 0x1cc43bc86a9120a) (w 0x15dc3b187690ece 0xac33c899f0efe 0x1dcc0d0818b068e 0x58c0b5812f0252)) (q (w 0x254c2bc82911932 0x1a0c4174013806a 0x1de44ef838b17b2 0x2b645d682bb0ec6) (w 0x208c2d889110aee 0x20b43f98825103a 0x15e44a980350026 0x19e40b5815d02c6))) (q (q (w 0x62c64c83470056 0x4bc09487730342 0x4e1a988410522 0x215200cc74b0be1) (w 0x4b2009c3510026 0x10407e402b812a 0x2cbc2e04041815a 0x1f9421388a081fb)) (q (w 0x23742d888f08253 0x23642d888e68523 0xd1e63b85ac8577 0xd4645f8a551161) (w 0xd4e45c86191179 0x129a1c9c1f90531 0x66c14a43d58902 0x15e6009887e89cf)))))) (q (q (q (q (q (w 0x1d2e0c381d113d5 0x31b23b9c0990531 0x67c2c6477984b2 0xd64420477f9922) (w 0x130c2918ada8f63 0x24462a18a609173 0x18e24a9c24b0311 0x186447544818902)) (q (w 0x25cc384463991de 0x267e2d886488e13 0x27ae0768c750601 0x2e32507c0e50a0d) (w 0x1adc0464a278cf2 0x9fc2b9408d8d2e 0x28e612c82fe8d6f 0x295a597cb9b0e49))) (q (q (w 0x2e3625384ab077a 0xa625eac25705fd 0x68414b4bdb813e 0x302e2268c9e97c7) (w 0x2e62357c6af1731 0x2bc433547bb8f76 0x1d743dc8af189f2 0x303a633c94b1236)) (q (w 0x246c57f42298452 0x2f9425c864695ff 0x2846124c759622 0x3266121828698ef) (w 0x31e663c8c7b0311 0x1daa197c32f0601 0x1a2c23c4b919722 0x252c39c840e993f)))) (q (q (q (w 0x129427f84169943 0x32c63898366995b 0x2082126c24d052d 0x4844ae8cc18192) (w 0x330606a8cc09987 0x3316044807b1001 0x1f42663c513104d 0x3326413814d0292)) (q (w 0x204a61cc0131871 0x218a665c0cf01aa 0x210466287f900fa 0x64c03d880690c7) (w 0x33362618570998b 0x237a61bcc370da9 0x1412667c86f0326 0x1194668ca7d171a))) (q (q (w 0xefc1e4899699a7 0xeec1e18996877f 0x122c02e86108787 0x29f466983bf070a) (w 0x76a1dfc4650a0a 0x2241444cd59232 0x2a960098aa499af 0x1dae3bc86510ed5)) (q (w 0xda266cc21706d5 0xa6266dc2a90276 0x288a66ec25b1446 0x114c0ca4a2380ba) (w 0x337e1a68840832b 0xf1e1e3804d0035 0x3386206838f11b1 0x291e52387d71129))))) (q (q (q (q (w 0x80c435819311b1 0x23a42e7889299c7 0x339e0de823699cb 0x33a6403813b107d) (w 0x1842577c2ab15dd 0x1742534ceb84b2 0x298a677c06519db 0x78c3344a63830e)) (q (w 0x33ce28d872299e3 0x2ba2590c2b91641 0x10a45ad4ae98636 0x147c28d872496b7) (w 0x2436260890c99eb 0x3f2679c51f19e5 0x171460141b38366 0x384128830099ef))) (q (q (w 0x322e6458c2499f3 0x25e40d08cbf038a 0x33f6003819699f7 0x33fe15682a50d49) (w 0x34062f986410cd1 0x198632486610be5 0x28c2681c0db0db5 0xfc44a04d0588d6)) (q (w 0x12f42608b109283 0x34260f187889a0f 0x3222685c0d10d25 0x1b442ed4c89833a) (w 0x1b465e786d48bb7 0x2f3e2ac81431601 0x2bc2625c2251895 0x2e22578c9b7139a)))) (q (q (q (w 0x148c3554d0d8a5e 0x22c623c88b1085a 0x2fda687c0850d25 0x1b340904d11802e) (w 0xc5c06482f30e0a 0x2cba2acc5590026 0x62c10647058852 0x344e2898bdc965f)) (q (w 0x1a72315c4730c55 0x75c0e54d158dba 0x28d60098a348397 0x345e00985130d55) (w 0x15c2508c9051421 0x18ac3034d198982 0x1b643d285890c06 0x180a315c69d0d4a))) (q (q (w 0x1dd40c085890c3a 0x3476687869c9a37 0x131a68fcc6d0531 0x322a1bec37d0ea6) (w 0x71456644c78342 0x9b413882968ea7 0x2b3610b8b4e84db 0x20ba645c19b1919)) (q (w 0x2232415c82b0c32 0x205a690c89b1556 0x12d44734d238556 0x23d428888c89a4b) (w 0xda4331864a9a4f 0x8545124d298f52 0x12d421288aa9a57 0x21aa696c5730aea))))))) (q (q (q (q (q (q (w 0x7a41a24d2f8556 0x362698c301060e 0x21aa06cc69b0d76 0x83442a4d338112) (w 0x87e10f836c9a6b 0x1c241924d37854e 0x1c26288866a864b 0x209a69cc747138d)) (q (w 0x1b8c0e64d3b863e 0x12d43f746e38d42 0x2eba696cd2d0ae6 0x2eba69ec82d194e) (w 0x34f429188f5194a 0x32043f44baf9a5a 0x209c29188e89903 0x34f621686aa9a5b))) (q (q (w 0x15cc21684b511d9 0x9fc5134d3f8aea 0x2e744354d418a46 0x16aa6a2c6cd1a87) (w 0xaac4734d478b92 0x1dbc49f8d429a93 0x352e212889e9a87 0x35362b985770a22)) (q (w 0x1fe257fc51115fd 0x1ff2558c7bf1562 0x2402524c7bf1492 0x125427c4d4f842e) (w 0x64c3c94d518eba 0x1b5449f8c128f27 0x252c6a88afa9aa7 0xaac3ec4d51950a)))) (q (q (q (w 0xda410a8d558fde 0x1cbc0ed4d5786d6 0x14443f1472f8846 0x1ac44234d598fe2) (w 0x20a418f88ee8d63 0x20a406588c49ab7 0x76c4c389469abb 0x148428e87249abf)) (q (w 0x148625e869e8a3b 0x23a26b0c31111d1 0x3546a84d638a22 0x359606a8afa9aa3) (w 0x2a926b3c2150fd1 0xcf40c44d698476 0x35ae0cf8c8c867b 0x35b64a586cd12b9))) (q (q (w 0x6026b7cd0b17e5 0x1c8c15982b7061a 0x14745dc83689ae3 0x62c14f829a9773) (w 0x35d6101836d1ae7 0x35de457808910c9 0x2c2a6bcc6cd1825 0x2c2e333866b07da)) (q (w 0x13ea6bdc0cb104d 0x2a9c35589cd07ce 0x9408a4d7d8a1e 0x35fe5748cf4822b) (w 0x4526c0c0270221 0x13740624115867e 0x23d42888d50867f 0xb3c5bd44dd9192))))) (q (q (q (q (w 0x360e10b8aee96f7 0x2a926c2c34d1ad9 0x1aec06b4d878486 0x55c3e940d78d36) (w 0x107c68c469b829e 0x346610b88e28d77 0x238a6c4c2530601 0x36364528d8b8846)) (q (w 0x20b26c7cbe91039 0xaac4554d239a46 0xaac47a4d9190c2 0x36560a7881c9b27) (w 0x365e12184530c0d 0x692647c14f191d 0x14444614d998372 0x7d40884d9b91d2))) (q (q (w 0x114450641f58682 0x367609b881a88a3 0x4826cfc5131035 0x19fc4714da18192) (w 0x208409b8cc29b47 0x239a6d2c8791076 0x369e46c88e3133e 0x21f4440899f1109)) (q (w 0x144c37a8c129b53 0x4dc0a087d29b57 0x238c10c87e89b5b 0x36c66098da49b5f) (w 0x36ce443895d108d 0xa6a692cd251169 0x2cdc3b94db5812a 0x305c3ea4b378132)))) (q (q (q (w 0x4dc54c4c179b5a 0x36c66d888189b5b 0x4cc4114cc39986 0x36de09b88268267) (w 0x36e640581551129 0x36ee0a1813d0ff9 0x36f60a181550fe9 0x200c3fd895d0fe9)) (q (w 0x370621689269b7f 0x370e09e81370fe5 0x370c3fa81491025 0x37161c788da9b87) (w 0x371e3ff84c31155 0x1f8a661c7b11985 0x23126e4c7db12ba 0x22126e5c88112ba))) (q (q (w 0x22126e6c8c901aa 0x36fc4ae8dcf8986 0x130c3e84dbf8efa 0x15d46e384250fde) (w 0x130c47a4dd18ae6 0x36c441a4dd39022 0x373e6e787fa9b63 0x22b26eac5231059)) (q (w 0x32926ebc81d0a46 0x37662bb85730a22 0x20a26edc07d13d1 0x374a6eec8ef0a46) (w 0x23d26efcdd10a22 0x377c6ec4dd59baa 0x371c21189029bb3 0x371e2b385730aea)))))) (q (q (q (q (q (w 0x377e0a081530fe9 0x377c3ea813d0fa1 0x378625b88069bbf 0x378e3ff81491039) (w 0x379640581491051 0x232c462827f118d 0xde213fc8c91042 0x2bda463c1730466)) (q (w 0x1f43e48afb1352 0x21043d88dda95ef 0x37a609e88409bcf 0x1a244734de79bce) (w 0x1f1c2f486469bd7 0x23a22f4c7c9120a 0x1ec44f44ded8d06 0x2a142858af69bdf))) (q (q (w 0x13a257bc4b7027a 0x96c5ed44e988f6 0xe042438aba9be3 0x300660084ea9be7) (w 0x2a326f9cdf312d9 0x37d64b683830916 0x37de6f38df11169 0x32546fcc423124d)) (q (w 0x37ee2b3889d116e 0x11946fa825b0c21 0x37dc166868d1bf6 0x379c09e80a30f62) (w 0x37de02e86149beb 0x30826fdc09f1535 0x163456a896b00ba 0x22d423286891bf6)))) (q (q (q (w 0x36924b5cde71bea 0x1dbc49f8db1152e 0x1ec42b387911b8e 0x372410c8dca9b4b) (w 0x1dbc375893f0406 0x36c63d88c810aee 0x371c3b7893f1985 0x3532661c5670f22)) (q (w 0x37646ac88cb0efa 0x36cc4654d4d9ba2 0x1ec448c8d4c9b67 0x83c58783789233) (w 0x62c48c81730d96 0x1b2e14c829700f2 0x37266f384691169 0xa6403c86cb1b49))) (q (q (w 0x231e19c88c68d97 0x376614d85a30955 0x1a346d288c71231 0xe7460049198d12) (w 0x1e425584a71bb2 0x1b2c12781891232 0x1b2e344868d0ace 0x18444b68487173d)) (q (w 0x28c6e486cb04b6 0x4f46f3896b116a 0x36fc6d846cb8d12 0x1dbc14d893f0316) (w 0x231c48c8d4d00f2 0x4f40518cc30312 0x2afc127868d0d12 0x93e365896b03f6))))) (q (q (q (q (w 0x292a48cc58d18d9 0x37246f98611051e 0x22d434486cb049e 0x121c309424f9bce) (w 0x93c1648df0851f 0x232a127cde7116a 0x1d6a365c88701aa 0x22d24b5cdcf1b5a)) (q (w 0x12a255fcde7013e 0xe7c3058c01976e 0x1a240d28c6d9536 0x2afc14c829b0d1a) (w 0x93c6f381fb116a 0x330e1fd854a957f 0x347c2c684691535 0xb3445a809f04b6))) (q (q (w 0x93e1278de7157e 0x2b2255fc38309d5 0x1a2412d81850efe 0x168c57c424f849e) (w 0x32442c6809f028a 0x9643a588b50d12 0x93e6f381fb049e 0x221447a85591059)) (q (w 0x35642168dca8e97 0x1b3c49285730aee 0x23bc54188ea8d9f 0x15dc2118dd68eff) (w 0x2a0c45648eb8ae6 0xe7c60049259152 0x20ac48988249593 0x2edc5af892e9803)))) (q (q (q (w 0x1e46f74da5873e 0x7ec01e4dad827a 0x1a34127858f1592 0x36b43448de7116a) (w 0xa6c1b88112849f 0x29b40d2806100ae 0x159c367879102e6 0x7ec3468a850a16)) (q (w 0x1ef45d28a6c8d9f 0x4f4542850b0d9e 0x7ec1278dad0f62 0x2e963de84a68d9f) (w 0x36b412786cf095a 0x1b3e6f381fb116a 0x4f43d880790245 0x1ef42828d9a9b5b))) (q (q (w 0x142c6d6829900c2 0x1ec44a58a850d9a 0x1b3c1648d6b027a 0x130c6f546cf83f6) (w 0x22aa367c6cf1b5b 0x1dfc4764925924a 0x1fac54a89128eff 0x29b26d8c7ef1256)) (q (w 0x372604f8dbf84ae 0x379c0fd824f116a 0x108c3bf424f8d9e 0x5cc1bc46cf924a) (w 0xe7c2544dcb8656 0x281648d8a049bb3 0x129c25583bd09d5 0x37be2d88a049bcf)))))))) (q (q (q (q (q (q (q (w 0x18da104c20910f1 0x93a1eaca2d07aa 0x15c2127c8410d06 0x17a64a589850bd2) (w 0x1ea4214842b09d1 0x246c4938a851062 0x93c40444e98b62 0x62419b8dc28c6f)) (q (w 0x22042ac8828945b 0x1a344714df391de 0x37f649b86369beb 0xaf40bf82411a35) (w 0x16ec2de8cf30dfa 0x17a43d4879b0c8e 0x1864541891b154e 0x2044405880d101e))) (q (q (w 0x1e457d417f8ff6 0x44c02780c70176 0x244540404f8232 0x7c42858b168233) (w 0x7ec3d88239150a 0x13c039818883e3 0x7c44638a850a16 0x5fc0b78d6b06f2)) (q (w 0x16446fe868d0d12 0x9f41ad87b1049e 0x622027cd6b161e 0x1fa446381f18232) (w 0x5fc02781411ad6 0x93c2c88dfd0d12 0x1a3413e835b0f62 0x13c6968a84809f)))) (q (q (q (w 0x13e0278db70f62 0x1dca0bfc4b51169 0x34f43f7423999de 0x2fa15ec8ed1baa) (w 0x17a604c877300ae 0x67c1ce801b166d 0x22d404c829b0952 0x12b447384b51012)) (q (w 0x5dc2f48d248dfb 0x12b412786fd0c6e 0x22d2027c689009e 0x17da11cc4b50472) (w 0x1bf62d8842d0432 0x1d2e41681370e95 0x2092540c1a51919 0x156643e88e10ab2))) (q (q (w 0x244a11cc4ad0471 0x236411c88e313fe 0x246c3d4868d11ce 0x18dc02787b10d12) (w 0x2022027c8411bfa 0x1a0c127804f0596 0x2a6454b8820809f 0x23ac6ee8a848473)) (q (w 0x27ba127c91b0ec6 0x13e02786370596 0x377231bc0c70241 0x2a144938db1085a) (w 0x22f2475c91b0f52 0x1f8445b881f1162 0x18f42b388eb096a 0x1e4464a8a849163))))) (q (q (q (q (w 0x148c65349ff8ace 0x2a144938b37994a 0x374c291875a9a5b 0x1d8c6648d2d1ba2) (w 0x12dc45b4d2d9236 0x10b44144d3d9016 0x36de4938aa90fa6 0x37063f88dc111dd)) (q (w 0x1bf43e84dd19b6e 0x33246db46fd8986 0x13a6e0ccc91b82 0x57465b4ddd95e6) (w 0x2b246964dfd809e 0x163c6e08c950142 0x1a3402785671bfa 0x240a564cddd0d12))) (q (q (w 0x23ac15e88ff0dfa 0x19ec3548dfd1992 0x1a2434685671592 0x1f0a15ec5791bba) (w 0x378a37ec5670f22 0x27fc6f286fd0062 0x1bf62bc8567192a 0x378a475c167196d)) (q (w 0x27fe5428de50f86 0xaf402781671691 0xaf40b18b48857b 0x168c14742bd809e) (w 0xaf2147c4ab1bce 0x4c6e84ac986ee 0xb342b38c9510fe 0xaf41658dfd1992)))) (q (q (q (w 0x2ed401d4d2d8d1a 0x7ec69680a1025a 0x31fa696cac9009e 0x2b2469681a5834a) (w 0xaf4164804f03f6 0x34b60748bc89593 0x2b2447586fd02ce 0xb34165868d009e)) (q (w 0xa3c63f46fd857a 0x28412d8469173e 0xb3416585670dfa 0x13c5648167057a) (w 0x7ec5648167034a 0xa3e15e82c9009e 0x221440c86191171 0x4c3fd88871106))) (q (q (w 0x23c43c688c89173 0x370644288f5105a 0x214600988511171 0x12b449286cf1395) (w 0x2ed425584a7070e 0x27143c881a500c6 0x214437e80a1025a 0x2b240b3868d11d6)) (q (w 0xb2c16682c9051e 0x159c0fd82bd053e 0x2841c941a5809e 0xaf60fd8a46851f) (w 0x340a166c32d19f1 0x4c179439382b2 0xbd600982f485e7 0x2dd2178c01305e1)))))) (q (q (q (q (q (w 0x154c68945618ac2 0x1bf61258b908d9f 0x2432428c34919b5 0xd2c17148b98aae) (w 0x23ae1a48d3685c7 0x26ba486c2711965 0xd2c69549258ac6 0x1e4e1aa8792935f)) (q (w 0xbda4e5c3551b05 0x4c67142f78026 0x2b261a58cb0948f 0x2bba2adc55b19c1) (w 0x15944f44aef8692 0x1b4600986d096eb 0x1c6a5c8c5551a7d 0x154c6d5471b8aa6))) (q (q (w 0x1e36009878c9963 0x3282642c0131909 0x15545d74ca18aba 0x2ebe2a98d528aab) (w 0x3262659c35719ad 0xd2c4a34c998026 0x155e2ab86ba928f 0x2f3a1abc35715b9)) (q (w 0x154c57f46bb869a 0x2b761a58d5e8aa7 0x2dd2132c14f04c9 0x4dc6584aff86b2) (w 0x2ebe09b8bae96eb 0xc02021c3810085 0x96414c812706e6 0xdcc4bd4bcf86ee)))) (q (q (q (w 0x10b46d84cb1834a 0x2a8422988e499af 0x32546e8857304fe 0x59c0978689116a) (w 0x1a345e780c702c6 0x69465880eb0f22 0x9fe2b3804f02ba 0x2f3e2fb842d0fd1)) (q (w 0x69402780e71791 0x2844f6427f84fe 0x9fc0d2804f06ee 0x13c13f81a5102a) (w 0x1f8c28987d2809f 0x9fe2d88bbc834b 0x13e4678683009d 0x14943238be50cd1))) (q (q (w 0x1eec15a8905136e 0xc5c54187c9154e 0x202215ac6190026 0x1f454c45258976) (w 0x32c611d82f2977b 0x320a66dc0cf105d 0x1eea670ca051506 0x235446988d70f22)) (q (w 0x33e634788ce99c7 0x127452a838f1181 0x34ae21385609a27 0xa42292c5251169) (w 0x32fa641cc830c32 0x9fc43d4d378342 0x4c440887d0fb6 0x21dc25a887a84ff))))) (q (q (q (q (w 0x354e009827f1a7f 0xa465028ce10521 0x21ec3ed8d411031 0x4c44388831102) (w 0x12d430c8cb499c3 0x221c441887b1032 0xc2400989bd10ee 0x234c15a880490ef)) (q (w 0x2ef440842b59552 0x1b3460082b5108e 0xad648d894b0f52 0x202c4218bbd1051) (w 0x3006263885491a7 0x305c3f281331079 0xa46148877e8267 0x201c4128bbd107d))) (q (q (w 0x22023bfc8b310fa 0x211245bc8b711a6 0x203c442882d177a 0x2aa440c48d39176) (w 0x1f6a5dec88710f6 0x233a60bc87b0a9e 0x12d445e4cb5896a 0x16c45e74d4191ae)) (q (w 0x357e4e18648979f 0xe562cc800b0729 0xa3a6c1c1311045 0x2c642cd428f84ae) (w 0x62c1498b1980ca 0xce44134dab991a 0x36c643f81891532 0x36c454c8337104d)))) (q (q (q (w 0x2840cd884110fe 0x36ac14c829700f2 0x1ebc36a893f0b62 0x236447185790f92) (w 0x36ae3ad88229533 0x16c4261842d15b1 0x1fec43d87db0c32 0x1eda6d8c88310fa)) (q (w 0x13c42a47b79622 0x273427c88c2809f 0x2cc659883849bbb 0x322a6f1c4ad1625) (w 0x354c4424de58592 0x305c4404d538026 0x1f546ed87d0982f 0x252c4c2854f0fc2))) (q (q (w 0x20b46d088448fc3 0x34fc4424da1910a 0x37f628988c89bb7 0x277a6ffc1631011) (w 0xa6c700c3870316 0x202404c82cb0952 0x1f243d784c3095a 0x95c5ed4e038026)) (q (w 0x13e347804e9c0b 0xc0235bc5230d6d 0x4dc35b4e0780b6 0xb241618c6e8d6f) (w 0x381c14c42c386e2 0x322c4de4c6f84ae 0xb0e02782c318de 0x238c4738bcf11b1))))))) (q (q (q (q (q (q (w 0x1a342bc867b0d52 0x13c117820f0586 0x36c40b78ce0845f 0x221444388811bb6) (w 0x238a5e7c12f0026 0x4bc25a892719ae 0x3752637c7c9120a 0x2e44670cc9502de)) (q (w 0x31bc47687ef0a9e 0x2f3c097894b130a 0x1a0c347868d116a 0x241466b89269723) (w 0x380c46c4bcf8f92 0x4bc34688e3179e 0xb0c34180131722 0xb0c117837910fe))) (q (q (w 0x1adc40c4b9191ce 0x1ade00988871106 0x325435b82b51779 0x373c35b42b5916a) (w 0x1ebc58c46b78026 0x62c14986b70f92 0x37cc2d882b5191a 0x5dc420874b0ab2)) (q (w 0x8ec5c8817302ce 0xde4097868f0d1a 0xa4e1618683045e 0x234a2accce10d55) (w 0x1dbc49f88b7056a 0x17c02d80c10ae6 0x5dc4208bdb192a 0xa645c8817302ce)))) (q (q (q (w 0x1a3c34686830526 0x8bc1bc812f0586 0x10b42ac89268527 0x23b444287ef0026) (w 0x156612d8292856b 0x1d3456c86a90031 0x88c2d8842d0ed2 0x220443e87db182e)) (q (w 0x12d40098d53110e 0x1f542a788428033 0x37444f4898502ba 0x6425a812f1296) (w 0x22d409782970316 0xde42ac829900f2 0x1a0c346868f045e 0x1a3434182b50586))) (q (q (w 0xde409782c30d1e 0x662ac8bdb045e 0x1dfc4698913116d 0x1dbc3b3893f120a) (w 0x16c30b80c10ae6 0x1a3464a8cdd00be 0x96c14c81770d1e 0xa4c00c817302ce)) (q (w 0xb0c1178379025e 0xa4c12d8bdb0d06 0x5ce58788768033 0x1a340b98b0f1161) (w 0x8be6f286830d1e 0x252c3668b0f1b41 0x8bc4428b490026 0x4ca117cde506e6))))) (q (q (q (q (w 0x37941178b49161e 0x641b982c30d1e 0x24dc3f0422f809e 0x142c5d988c48527) (w 0x23bc6db8a851556 0x12d416185790526 0x8bc1b98b49116a 0xad6341868d0032)) (q (w 0x4c14989371929 0x1a3415a88ed110a 0x8bc5a482c30d1e 0x2c3a149c01906e6) (w 0x24dc6ef42b58336 0xdcc1178b490526 0x1a3454c422f8032 0xb0c00c822f0527))) (q (q (w 0x2c3c6ea4559809e 0x23b43f7842d0d56 0x379443f80130ab2 0xb0c027868d0d06) (w 0xad414d45598032 0x15640998ddf0132 0x13c347822f1692 0x93a099c01906e6)) (q (w 0x12d40b98033161e 0x1a343418de511ce 0x4cc02780190d1e 0x2efc1274173916a) (w 0x1a0c66e803304f2 0x12d4646819b0d1a 0x4cc0b98579116a 0x8be02782c30032)))) (q (q (q (w 0x137457b8937101d 0x8bc44288450026 0x1a0c45a81731692 0x5ce00c83730586) (w 0x5cc1618293009d 0x2efa0b9c8e70032 0x8be3fd88190232 0x20a20f8c1f11459)) (q (w 0xce441588251062 0x4dc117801303e2 0x1a345a48841027a 0x1a0c0b9801906e6) (w 0x12d402782c31bca 0x370a0f8c8e7116a 0x337449b8279177e 0x7c45a48c8d0336))) (q (q (w 0x5cc027801906e6 0x27c0198caa8033 0x33e402781330032 0xa4200cc04f098e) (w 0xb0c34686830af2 0xb2c3478c95053e 0x96c48c41338032 0x4ce00c86830266)) (q (w 0x1ea440685b1187d 0x130c47f8dd31206 0x1a0c2bc82911236 0xb2c14f82c30d1a) (w 0x379a0b9c68f0032 0x96c04f8611090e 0x5cc0f8c469173e 0x64165868f0266)))))) (q (q (q (q (q (w 0x5ce04f89be8267 0x1582099c13311cd 0x304487422f8846 0x288c08786171b86) (w 0x325402f805b00a6 0x96c0f88c7f053a 0xddc14f868f0d06 0x163c0f583710596)) (q (w 0xdd40d0820d12b2 0xb2402781331a6e 0x33e4473868d0032 0x36ec6de88368033) (w 0x3060a987dc809f 0x2032099c09b16f1 0xae41ae88111732 0x93e15c880883e3))) (q (q (w 0x1fea149c15b196d 0x324215ac87302aa 0xb0e12c858d0dfa 0xb2612c8a6b0289) (w 0xb2e00c85670d21 0x31fa1b8c15b1791 0xb21bbcb4914d2 0xb442044dd8b6e)) (q (w 0x15662db8895069a 0x2444f78a6916f1 0x1bf60b089ba8d6f 0x1d2e2888b330e11) (w 0x9fa3a6c0650539 0x20fa13fc7db044a 0x15bc0a1893506ee 0x36fa3b3c217025e)))) (q (q (q (w 0x1da600c89dd0136 0x31aa3bfc0191125 0x21023f0c307065e 0xbc0be482b826e) (w 0x39c180812d066a 0x159c43bc2570136 0x22c61a6884109ba 0xa3c2b384dd1929)) (q (w 0x1da4458877e916f 0x9fa458c2cb0032 0x21044258567005e 0x4c4588873069a) (w 0x16dc64d427f8032 0x159c2568dcf1bb6 0x234e1a688410026 0x53c01580db1031))) (q (q (w 0x234c13f812f056a 0x22c4439834d1082 0x21da13fc0130032 0xd3442b88410ab2) (w 0x9fc44a88810696 0xb2c2b380190026 0x111c2e9867684ff 0x23641278c08856b)) (q (w 0x310a127c77f10aa 0x30a412745598732 0x215e06e87a2849f 0x13c3f98877866a) (w 0x93c097814f02aa 0x1adc3bf82cb0032 0x185c28582b4849f 0x246c4188a850f1e))))) (q (q (q (q (w 0x93c47142b58612 0xad615a8d4e849f 0x264235bc91b12c9 0x111c21482b70566) (w 0x1c343c78965128e 0x130410b891b1a9e 0x45215ac2b5097a 0xad446c48b1963e)) (q (w 0xad615a885491a7 0x142c29d89d70df1 0x30606087fc8df3 0x2c7c08a833d0225) (w 0x2ea19ec015002e 0x1ada481c06d02da 0x1ade10b83711256 0x21f435b8d6d107d))) (q (q (w 0x275c6a746b79182 0x5b440346b78d6e 0x24ac4a381130572 0x249c386830913ae) (w 0x141402c891b1a9e 0x26fa37cc2170df2 0x12d447f88b50122 0x159c35b86f9095a)) (q (w 0x1dfc12782cb056a 0xcf215ac27f10aa 0x204c048890300da 0xa7c5e4804f079a) (w 0x16c40978567140a 0x2f2441f89350ade 0xad4097814f0286 0xb2c00c877f042e)))) (q (q (q (w 0x22d215ac27f10aa 0x15be25684b5094e 0x215235bcd9d106d 0xb2c13f889311a6) (w 0x18c2b746f98032 0x1d9c42a48d380b6 0x80c51082f28ecf 0x108c37586ad142e)) (q (w 0x24d436a829f06c2 0x50c0ab82171bde 0x246406d88249233 0x210402d814f018e) (w 0x1be40a188550ece 0x9fc12782b51126 0xeda127c8e30032 0x2e6c352890103ca))) (q (q (w 0xadc159847b0e4a 0x246c3c78def1062 0x2644b587f4856b 0x2a5c3be46f980f2) (w 0x1e404c87f51b9e 0x10a421582b48ecf 0x2de215ac927150a 0x12d44458919813e)) (q (w 0x222401987dc92b3 0x25644b5cdf90a9e 0x1d8c12b87e10336 0xa7c27347e19236) (w 0xc2419983690312 0x95c4bd8091065e 0xa7c70244e79002 0x139c4bd830906d2)))))))))) (q (q (q (q (q (w 0x1f8415a84b50986 0x139e00c891b0e1a 0x1c3410e842b1771 0x246c4808927150a) (w 0x22cc16787728fc3 0x6a43f084b511fe 0xcd41998189104a 0x95c4bd832f0612)) (q (w 0x159c00c84e71122 0x246c3b1896a8667 0x12a4700874c89cf 0x12d445a809f0ade) (w 0x1ebc27387e1895a 0x1f8415a44e78f92 0xad63e487af09ce 0x37e449580331145))) (q (q (w 0x5b408744e7924e 0xc245c587e68fc3 0xda40c48825044a 0xa7c16286cf06da) (w 0x2f6c460870d0eba 0x119c48d894b0336 0x1d34226805900ca 0x23fc45a80990ade)) (q (w 0x224443e84e7096a 0x159c00c8333056a 0xcce127827f0596 0x139a400cd9f1119) (w 0xccc031805b0ade 0x6413f824f056a 0x53c0a18812856b 0x50c44943338d6e)))) (q (q (q (w 0x20e235bc84109cf 0x1412495c8890286 0x22c40c449598a76 0x166c1c384a909ae) (w 0xf34097818b0336 0x13c04c83330ace 0x22440a1883e8b37 0x25ae19a897a9163)) (q (w 0x37bc14f833d1205 0xcf603688b5096a 0x24408c859b0535 0x26460978bc9009e) (w 0x37bc2cd874d0add 0xcf44c8829f058a 0xf342d887c90f5e 0x13c04883330ace))) (q (q (w 0x22c400c812f1792 0x9fc16580191792 0xb2e15a812f049e 0xcf605f8a1d0175) (w 0xa540cd802f1992 0x18402d8055196e 0x4bc25a8def053e 0x9fc12782b50596)) (q (w 0x18c01a8a4a84ff 0x20922cdc8b50136 0x9fc448814f196e 0xad4165812f0b36) (w 0xcca127c019049e 0x93c35b427f81c2 0x2102127c2b50032 0x93c47142b58286))))) (q (q (q (q (w 0xb2e4e48560849f 0xac4502830d0b71 0x246c38682b91642 0x93e12788e68563) (w 0x13e22cdc25b16f9 0x252c3ae8a851bc6 0x9cc05a82e49323 0x2e7c14e80670336)) (q (w 0x27c12d84691be2 0x26fe0ac802a84e7 0xb8e1a587cf05c5 0x206c25a80cb192d) (w 0x1f3e1a688971116 0x2a124ebc67f0585 0x27cc2b3879102fe 0x366c54249f384ae))) (q (q (w 0x25ac50ec17f142f 0x1da63b48dc913e6 0x4b401784dd02f9 0x1f3c42084dd8136) (w 0x156a4f9c5670032 0xd4c4c78a95084a 0x26dc01781f115b6 0x1d8c3b280350e62)) (q (w 0x7c61a688410ae6 0x35644568caf109d 0x144445e8371006a 0x21044f989bf03e2) (w 0x22dc00c8893069a 0x64449834d1082 0x25ac2b384dc83e3 0x64449834d1082)))) (q (q (q (w 0x6220f8c76903e2 0x66c2db8a631412 0x7c404f8b791c0a 0x2320f8c7690032) (w 0x244bd83091642 0x2a845e180cd0196 0x1c6c22987170e8e 0x2394413876f0ec6)) (q (w 0x331c13e8573116a 0x25ac00c81f11126 0x2360bf81f1143a 0x23a447285110cad) (w 0xda4184897a82ff 0x1864585857486a7 0x261447488e50a22 0xd4c3878715136e))) (q (q (w 0x5fc25e84c11126 0x19fc702829f0bce 0x93c00c81f1011a 0x236461824f13ae) (w 0x20220f8c0a10ecd 0x23a21a9c841137e 0xadc10f43718cfe 0x2aac3668db2843f)) (q (w 0x26fc6d944dd9296 0x221c3c882b11022 0x143425a85671136 0x2aac366867f0a1e) (w 0x12d4425894b150a 0x195e00c88d9116a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910736390),(2,370242004494155684002153376734995881852945),(8,46524764892700989860755427303318700039),(9,516155),(12,136352395354206),(14,515043509127709532471063355532),(21,824246703410593945),(22,102816686727327),(31,1022416083205062823),(32,3167086949730206889318536343312767618132377617),(33,1008923428546789520),(39,864778000075071521),(53,1135043461982617789),(59,118211661627592),(70,41210733363339613106910262353696899104),(83,693273019548548698589418889223),(84,136355885326525),(85,1117012568180719711),(96,7084234350619175419937),(107,2139957435934103912454),(108,3320675157441081589766),(124,386576056749472643801173466243810168381466),(125,31073828172354534151408020883270475798),(126,36271648864101102147436584),(138,76472675437228434505547921),(140,101167352160409),(148,8265069165717538734161),(153,102816619479199),(162,1094477526070509718),(185,120411020517559),(191,5111766419672820205968989346005024),(192,222104838832168),(199,3800263492206267260938),(202,111829918476942290041921591),(210,8043483056850581823504),(217,36271648864101102483046444),(218,12215263399),(229,1918682085339187970058),(237,12987016787981905813536),(240,1013428126947156118),(243,11879694507),(246,131957301805227),(248,389324238247520598628920235367629267927064),(250,41875144472763757057525538908229812372),(252,118209916428351),(260,8265123232005697019962),(271,96718529974004235079254033),(276,1040437628540108969),(279,12322934004627232448591),(284,708167594684214036332414230550),(292,4206118886174890491944),(294,101167352160422),(295,9150666050926625431646),(306,309514329740854961845161099293),(307,14020088496554242416693),(310,103916131229862),(313,74962366902106316957147290),(319,7084391984306607366177),(327,968376736504078399),(328,41875712504042078660083253263066447928),(329,100615985537169),(344,1349335296965070340007543242448702270500765721),(346,86867928686625),(349,136354877808745),(350,1080969473349263407),(353,76171477315283363783172250),(356,8966153550553756844182),(357,1589827299149742159),(358,12550840477),(368,1116998273120780440),(369,3468280650622654742545),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,423370803921633306),(402,37478951172067865624117276),(407,1139513522210095258),(409,864778000343506977),(414,55616786528941771532173456),(415,75263159371343042257780872),(419,1040455773099507878),(423,109412682432649),(424,846818694760842776950768074774),(425,824245053806592024),(427,11437373169657520209951),(439,12886327359),(440,1974396),(443,1035928531287408799),(446,36271058496239748084465688),(457,10671595673),(458,59485062437019035034756677438475403335),(459,6937391252185562137352696987500616),(465,1035946675981107400),(475,13577348635934797389872),(479,1094502817254269082),(481,1094495120404390089),(482,127007620407462),(483,14027128969),(486,1008911880251637793),(490,9150688575523980214422),(492,351322557410000902),(496,14832845003),(503,1139528365683449910),(505,990912328639324365),(506,8154442779661491069126),(507,15906488523),(510,138554371711148),(535,29017319088589939268976656),(537,132505379938511),(540,133605160050838),(541,116562259992721),(547,111225640025577860217970735),(548,65289410570967669760229521),(549,131957033476281),(552,34759827421229969580310534),(561,120960977641626),(571,36272091640011414164799540),(572,1835103),(576,1135041812513841332),(580,8302003222551797006486),(611,127005942538415),(613,136903762043084),(618,1121523315976560841),(622,41875103893079896823750321712797302816),(625,14832836817),(626,1117015867454570701),(627,105559626096671),(628,20605488388512722794067303033911885856),(654,1837521980522823709),(656,14315218390085811142728),(658,117657945710681),(659,29017651170518961222123548),(660,37480131907821365445066780),(665,1139531116342476954),(667,120410953302203),(668,121510733349021),(670,139103322218696),(672,1139531116141191322),(678,1135030266232520860),(679,106389641527148872540094481),(680,1135028616763613340),(681,4612208489316584243260),(682,7140032177226189398194071995605024),(683,12987052816778924777545),(684,76472638732920062094139546),(685,12323460919185893883983),(688,1504258906229702735),(695,945838393240854617),(700,1523775),(717,133605831172279),(718,788217355628560400),(720,136355079839911),(724,1089998668676251814),(731,12416393279),(732,36573880323514957748928556),(737,1085494518957662409),(743,11806479192865622130736),(749,4132561606655254822952),(756,7969961814929762943129),(772,136355885244595),(788,931043344219167655751412547668),(789,7504798598752878630140239046606888),(795,10552235719785313468447),(796,9298249016208954138736),(811,185597648335023485282635116509950350349330956623241248),(816,7627097172625338603273428251639856),(826,119861130412127),(829,28454928446),(841,26105430022),(842,102816552321087),(843,26373865478),(844,216057524879400),(845,702640713217089569),(846,213308745809960),(847,213310893555784),(848,27179171846),(849,27447607302),(850,224853617901608),(851,3449143),(852,3481969),(853,3579091739247529934880),(854,3547451),(855,13688047119174080364604),(856,9298140884736309698590),(857,3514641),(858,3547409),(859,105563720261665),(860,3547417),(861,436884902009831455),(863,3416349),(864,3514653),(865,3547421),(866,3383583),(869,9298140900131283918875),(870,3514655),(871,12765583798204147130397),(872,423371354281426970),(873,36270136028414079079350296),(874,28991799358),(875,105565331374143),(876,3187043),(877,87971601793177),(878,3186983),(880,3186987),(881,261232970529062918),(882,3383599),(883,20334755902),(885,3547439),(886,3186995),(888,2892087),(890,10588867999156358742048),(891,3547447),(892,3189344159224640048235069379976163282410741784),(894,102815008759953),(895,3350841),(896,3383611),(897,3416379),(898,279803768429039432424491483185),(899,13872496542762679066649),(900,14020088509750865256508),(901,10551929453568162258970),(905,1445689568468000806),(907,3547457),(908,3187015),(909,284755528881373903497283764246),(910,916177787583101432530488442964),(911,3285347),(912,220457719136328),(913,222656742391880),(914,224306009833544),(915,3318091),(916,1878064824006098994),(917,3099404326940615180298),(918,3318099),(919,34155991763780352463994912),(920,3383631),(921,102815948431406),(922,12885418031),(923,3481935),(924,3514703),(926,27506272503543844001349638),(927,3187027),(929,4169401060405654708298),(931,3383639),(933,309520072249205631669158510624),(934,116010759012502),(935,3514711),(937,1040455771153162409),(938,118208238706845),(939,2332704912893443004169322554933270),(940,3039579),(941,9150287705671201398812),(942,3514715),(943,7464233779847732961745848897241160),(944,396364600662482975),(949,9298253512116429856951),(950,1824024375511933004),(952,114363101438023),(953,968375087236792473),(956,76171477315281164759933111),(957,1094501167718318230),(958,9150566928848098377817),(959,136351723536448),(963,13652184952592550117426),(964,4132561611054912176172),(966,7708172398800109287982643586490397),(968,1135030266030686301),(969,463922442357047343),(970,1085494518957400233),(972,2535600816706162261665970299076633),(973,3416435),(974,3449203),(977,846779545021571226),(979,2535600817008984084450777093382206),(982,13651153631026661179442),(983,3449191),(984,10603716655),(986,96716463925155532466552861),(987,4237642504136466491769222900821201007961079848),(989,37783396492988639789695036),(990,126457998663854),(991,1116976274834137143),(993,4169401060405654708286),(994,3383667),(995,4612208495364099768382),(996,28186492990),(997,14161502382),(998,34760417753075723381891134),(999,40213487783565014269910849417906487327),(1003,864786795631353905),(1008,56825306493165181198278796),(1024,8043645193034236928064),(1034,118210050654367),(1045,86867928424477),(1048,36574286196931022201487422),(1060,1013431426891849943),(1061,105565599940671),(1062,12885418039),(1063,29319698108434588065071121),(1064,11806208974138932191257),(1065,11677458487),(1067,846779545021571229),(1073,963870386419859479),(1083,1139513520800653469),(1112,8486367051903113371681),(1116,12987052816778052313120),(1123,869295894763380881),(1129,85220272119897),(1141,11806208971389213605905),(1147,14765744330),(1148,2629919),(1149,97019765291200619829477398),(1150,9150621011627119288416),(1151,9150621011629736509529),(1152,3468280653922062172192),(1153,6789108968389319205000),(1154,3449209),(1155,2454451367624075745539355601797145),(1156,96718234961208694821560337),(1157,119311441690777),(1158,103916131229846),(1159,299616551934922590019721297952),(1160,1013431426757615773),(1161,13872496542763753201752),(1162,8486484160886587252763),(1163,14056711752231344865312),(1164,118210050842790),(1165,27716730942),(1166,3088695),(1167,36574286111353832382849049),(1168,4464634535077439062072),(1169,37782510941179012079419423),(1170,3209985700644520198175),(1171,3579091737048506679328),(1172,1697914241036107814),(1173,7600923336364719194145),(1174,100617260548153),(1175,9150666051479267770566),(1176,1008923974476701785),(1177,1094495670428688586),(1178,36574175471425634928410672),(1179,133603012305049),(1180,8523418188582915293334),(1181,8966158066798841749654),(1182,309521584070549424160954171448),(1183,3547423),(1184,4575283473772280610860),(1185,4575283464424284061736),(1186,91277699689437103546294314),(1187,11806425149669892284448),(1188,8855419025868775497821),(1189,28723363902),(1190,8855139778499468304443),(1191,133603280773279),(1192,101167351095319),(1193,842273747646120104),(1194,12886392895),(1195,12886196287),(1196,1139531116342124698),(1197,120960977617055),(1198,1288079525166710815),(1199,1040440377856114857),(1200,12765561280205473407007),(1201,111225640025567413313937456),(1202,68457696234288978104637167672406442016),(1203,4206100871776381009960),(1204,11437526296992653131814),(1205,1139513522344140954),(1206,1135043461982617785),(1207,981902930159935638),(1208,1085493968262275271),(1209,220455571390504),(1210,123709622419609),(1211,191870416814152),(1212,1044962122311065775),(1213,103366643867802),(1214,3121505),(1215,1139513522008596634),(1216,1135026963334570077),(1217,11806208974139200765984),(1218,3514721),(1219,2892097),(1220,986406528444915871),(1221,240188780772735502628699062304),(1222,86322065391674),(1223,9298248997517256466510),(1224,4361089476116814283152941304250394),(1225,1013431426891784399),(1226,1040449725382910154),(1227,1094495120471548102),(1228,5111736710019457214804648511569964),(1229,14630510679),(1230,3481903),(1231,13872496542763753201720),(1232,123709286916303),(1233,3383607),(1234,299616551602750575809202159648),(1235,2629943),(1236,3449175),(1237,2810143),(1238,8486488679886492393677),(1239,96718529974000387191210001),(1240,1040432131183337622),(1241,9150593984536427307062),(1242,2892119),(1243,3416445),(1244,9150593972441799458873),(1245,102815075917977),(1246,106115557187752),(1247,824246153520562329),(1248,120410617790618),(1249,133049296560245),(1250,120410952958111),(1251,12617969311018801094687),(1252,2892111),(1253,36574175430877293685628960),(1254,3416411),(1255,1085494517078286505),(1256,3468402267056396288026),(1257,1044962120432017583),(1258,1134992872366907451),(1260,123702105399360),(1261,138548934615101),(1262,105564794503231),(1263,13208413754460270542886),(1264,1974336),(1265,8265123215508995563547),(1266,118761685950614),(1267,14430150809),(1268,423372451981025302),(1269,120410080772283),(1270,102816686727318),(1271,102816686727321),(1272,255044362479333145473217462289),(1274,12617998506),(1275,3039553),(1276,716158662750707862),(1277,968361341596418201),(1278,1116998273120780461),(1279,4868288383326301690490391341236286),(1280,8486484158686758821927),(1281,1013429223841546390),(1282,4464580491881910616120),(1283,8486511180284925698087),(1284,102816753819802),(1285,102816284000410),(1286,378344154972897286),(1287,990912328102273181),(1288,1896143544348737592),(1289,13872496542212319518776),(1290,932347388117860368),(1291,76170369853038622178525216),(1292,14020088509751603503133),(1293,13892837422),(1294,623987674152752108274402705440),(1295,136352327213111),(1296,828762946816860199),(1297,16376553623),(1298,96718529974004236018909216),(1299,106389641527147771350720529),(1300,7084261359569871495198),(1301,116009215451290),(1303,284754923422195782868470538262),(1304,120960977617083),(1305,1117027414004367539),(1306,11585073225236054728730),(1307,4612109392530448465962),(1308,1094478076094898346),(1309,4206245004558790656072),(1310,1013416029702013078),(1311,9298086821201158496334),(1312,1116980129165148250),(1313,1080959577744744497),(1314,13872496536164938219545),(1315,11142869348494382333999),(1316,1116998270905163831),(1317,1035946125889749142),(1318,7969961830324536705174),(1319,1013428127551529110),(1320,1094495120404332698),(1321,968390482010407111),(1322,12618090910408166268950),(1323,121510599164104),(1324,986404880519880904),(1325,133056478109894),(1326,120960977617047),(1327,14027440331),(1328,123709622509772),(1329,1116998273120706712),(1330,123709890977992),(1331,13872496542762007986201),(1334,1035928531555958934),(1335,14631419999),(1336,1094477526070542490),(1337,14362984543),(1338,1094495120471548054),(1339,133605831188693),(1340,123707608785049),(1341,1040450824827379878),(1342,120410617782426),(1343,1094498968359362743),(1344,1035929081647317160),(1345,37783396492988639521259576),(1346,3579091739248066805792),(1347,869297544366366874),(1348,4612122917624525439038),(1349,3357685767219580567558),(1350,990912328639299788),(1351,96718677547956825762299933),(1352,986391685037965471),(1353,133605831123122),(1354,9298248963432396005392),(1357,1040449725517127830),(1358,12765709902292852490266),(1359,1013413832088191132),(1360,29319845736440270149648410),(1361,109963579097225),(1362,423371354281492506),(1363,27918057534),(1364,37782510954694209008042013),(1365,4612122917624927993888),(1366,13909137799641668452384),(1367,87421510402081),(1368,1116992773347090489),(1369,3468267139824309649430),(1370,36573474423075646063656985),(1371,29319919527920163474620441),(1372,981899081869263046),(1373,8486475169637500305608),(1374,8486466158589753508040),(1375,9150593986187239162008),(1376,240187873635572358946872336410),(1377,123623216985053249566662666),(1378,13208413754460270772294),(1379,240188176162233725026115518486),(1380,2398346976349431128102),(1381,116010826260658),(1382,37783101250491923128770592),(1383,12765709898993713274909),(1384,29319845722928921377816598),(1385,123709286916241),(1386,9298276039463033012434),(1387,118207567044679),(1388,299616552193190518950048956448),(1389,299616551934913580619765579808),(1390,279803768724178326555694850080),(1391,73752592536779443454320793),(1392,127008090284239),(1393,299616551602750575809201963033),(1394,100953275899617768179892303),(1395,9298140864396686942298),(1396,1842040971433844776),(1397,3210111814629971255306),(1398,56081736876038),(1399,4464535439940503601184),(1400,8458366497383650343857979038072858),(1401,133603012305055),(1402,100615380738099),(1404,133605092802710),(1405,3468267126628559306774),(1406,15975173135897138233376),(1407,355810211233259542),(1408,3468280653922062237728),(1409,114852565067372739238002739),(1410,12618009843415447429145),(1411,27506272508047443628711942),(1412,3357699280767510208583),(1413,940872213068901044927098134600),(1414,33853797224871843798024232),(1415,106115557032093),(1416,37783101318056363772248104),(1417,118761685434451),(1418,10551893428619433992218),(1419,990895282853224588),(1421,931039717331005828323848421448),(1422,972895731106177177),(1423,139103053611165),(1425,118761685827735),(1426,14497276102),(1427,968386083359547545),(1428,972895730301067417),(1429,12322848430735546228806),(1430,6937420966373282454330931436748870),(1431,96768768688167),(1432,8523368657785053659340),(1434,309520072249205632218914324512),(1435,76169927396920719559073873),(1436,127008761258150),(1437,9298249004114326233178),(1438,1094501167382618295),(1439,986391685037965469),(1440,842274846687944858),(1441,15200409884801068564512),(1442,7748434238013682426006),(1443,96718677547956825963823136),(1444,101167351988383),(1445,127558852821063),(1446,96718677800186443045756969),(1447,4612109392530448449568),(1448,225331384385924658206475542551),(1449,309520072064607570598071566368),(1450,114852565094394337404878905),(1451,1085466478122492072),(1452,63144820480378256494233441151901745212),(1453,13577366650333038387277),(1454,13577366650333038239821),(1455,127008090284233),(1456,118761684885527),(1457,990912328370847898),(1458,120960977584332),(1459,103916265373863),(1460,1094477526137757862),(1461,972878685320454280),(1462,1589839395187032124),(1463,120960977617053),(1464,11806479192865622065184),(1465,114852565058365539849044017),(1466,3579078221850369843229),(1467,4280162592940142247998),(1468,102816619479190),(1469,65288746528717261354746001),(1471,1094478076094898330),(1472,1121529911972421813),(1473,16376553698),(1474,1044962122311327951),(1475,8486479672687237652682),(1476,120960977592525),(1478,995413729243398294),(1479,103366643630231),(1481,279807093454717274161278091281),(1482,76473708738656327737770163),(1483,124825391327876395779637327),(1484,14020088512500852293692),(1485,1842034374364004401),(1486,1288077325875019807),(1487,133605160050871),(1488,121510599155912),(1489,127006881923177),(1490,8486475169635688104086),(1491,940907276197746886020248076348),(1492,8043748804420351656137),(1493,133603213525146),(1494,34156139369260888915304480),(1495,436899195795005469),(1496,66499000721098271890817174),(1497,133605428519069),(1498,127008023109787),(1499,9150666051479267909830),(1501,2454451365810650127132864987725856),(1504,67707852753721205614714937),(1505,12618090910408166268998),(1506,2535600816705830098665558319235104),(1507,133603280773274),(1508,100616052662426),(1509,972895731106570441),(1510,8966104026902922125513),(1512,309517654397539365418002808861),(1513,309520072249205630018011791389),(1514,103366643867818),(1515,1117024664621359281),(1516,37783396502006285545832488),(1517,118209849516210),(1518,104575551798932480008347677),(1519,7626800096939443895885715120914528),(1520,57128644878783260614418486),(1521,1040432681274720431),(1522,37783396483989687744757812),(1523,299610809242050439560963653672),(1524,851283145454321821),(1525,103916399558813),(1526,1842004685268148230),(1527,96718677800160054565314592),(1528,940931148534558564588705980448),(1529,1747432393037717551),(1530,1824007878944710662),(1531,123709890822301),(1532,1819489987075645487),(1533,986403780672577695),(1534,102816485294234),(1535,29319808829438021958082586),(1536,127005942538286),(1537,1044962122311000233),(1538,120410348929175),(1539,235301998436383),(1541,120406858768467),(1542,128108541165735),(1543,1040428282691272873),(1544,66498447071048940483936400),(1545,10551947471814962438173),(1546,120410348978335),(1548,118761685926043),(1549,133606099534002),(1550,1950092726733496362),(1551,1035948325248549014),(1552,1094498968963571890),(1553,2250736987815372996614),(1554,1040432681274695830),(1555,1040455772025569454),(1557,11806208973588706598929),(1558,10603716663),(1559,1040450824424702118),(1560,1040455773166624934),(1561,1040449725651321031),(1562,8523413693780991590574),(1563,3468267135425726201894),(1564,11437499272096421175334),(1565,1044962121573064870),(1566,128107534688406),(1567,13872514559911175979064),(1568,13651396827605965365330),(1570,1859699),(1571,606627192502799402270653349920),(1572,12215107647),(1573,13577312602188029632529),(1574,12215238719),(1575,3579091724402445123609),(1576,8264843975289668640829),(1577,8523382168583801094294),(1578,842261101920100502),(1579,7600896314770914394139),(1580,8855274911783164182555),(1581,106390084249006641569333277),(1582,1504264404458922058),(1583,827016490278240978391689519178),(1584,7600923311624432263215),(1585,986391134678106271),(1586,120407261962393),(1587,4929066278123741773621262914387994),(1588,103366643802285),(1589,842272098110234792),(1590,614091710584567810178229362838),(1592,1035941725024346271),(1593,132503232192687),(1594,62476251402708055010567876863376916520),(1595,8523364137141049614495),(1596,842274846889312426),(1597,101716571013289),(1598,139100771688618),(1599,100616455323807),(1600,1080977169931051089),(1601,623996742129907791676014731369),(1602,10671579199),(1603,12322888959833724805151),(1604,1121523315976298665),(1605,101167352111273),(1606,12349530278),(1607,29319919406308679481688093),(1609,309520072064607570597802934301),(1610,1117015867252736089),(1612,11437499272096421175318),(1614,7896134288640320413774),(1615,1974367),(1616,409871001766641726),(1617,123159664853081),(1618,9298086833846011830353),(1619,7600761199081552486428),(1620,27381350499),(1622,66801232180508277658476742),(1623,9298194954321929101383),(1624,1414228693312036890),(1625,11437373169657520111647),(1626,123153423212631),(1627,100616052662429),(1628,2039872),(1629,133602945056927),(1630,7084252339176946802713),(1631,9150666051479267508390),(1632,981870484633411611),(1633,9298167940976811344081),(1634,69518842685763405895426071),(1636,702645114417979425),(1637,711654509138894875),(1638,106389936675054052161749017),(1639,9150620988537844391975),(1640,986406529988247702),(1641,1094495120403939478),(1642,2292152473993411439351175558979606),(1644,96718234826099057001619488),(1645,9297861642867312123931),(1646,134156727550135),(1647,10603733055),(1649,41875712504037242514240564064210632764),(1650,11807051219837286547504),(1651,8855301948225745174700),(1652,8486213926217247629345),(1653,1099011913835569335),(1654,118761685926067),(1655,14497276083),(1656,14020088509748381884461),(1657,1824026575072108616),(1658,1837537373954220104),(1659,1085494518957334697),(1660,1581152),(1661,9150666051479267631279),(1662,10847144907794660253719),(1663,1842038771873669164),(1664,7708226811039945284971416212938800),(1665,87971601817753),(1666,133605428519099),(1667,309521583996843517607345029160),(1668,4132561611054912176177),(1669,1751932692720738310),(1670,123709756661965),(1671,1751930493697449994),(1672,8302030215008878731401),(1673,6937153602757642903437406078885910),(1674,162181455118376),(1675,29319919523412165397839901),(1676,131945757810735),(1677,1000367381845531651190460612648),(1678,16624648679265192862998538),(1679,76171477315281164491440278),(1680,623987673340987277690309951520),(1681,9150404801458388541468),(1682,136353803935833),(1683,9298276025712023183453),(1684,68461732463517919247960888197639503904),(1685,12322934004626561294353),(1686,120408805474463),(1687,100063678832697),(1688,76169411027718040785748122),(1689,100061396852759),(1690,96768433111086),(1692,15237406969485557424159),(1693,85770296107069),(1694,8855401009271242760281),(1695,8265105217604838694970),(1696,9298167937122211668057),(1697,1589870729858646047),(1698,1932144301538803743),(1699,1121523314097201318),(1700,136343804387383),(1701,8043708210992957235217),(1702,58491143595840572172175143682689450016),(1703,34155622684767196247613472),(1704,1967626492090249233019706968113183),(1706,9150404794861318774800),(1707,6490985146439457831806390843596832),(1708,9298140877039728304144),(1709,9298239962829606625341),(1710,8855419025868774957083),(1711,13873041483267004235832),(1712,138542827675707),(1713,138544975421531),(1714,28413114347620815381717014),(1715,79169199677487),(1716,806196014372839450),(1717,127005942538409),(1719,160950038681620837405351436294),(1720,299606879753503327853501440057),(1721,100615380738087),(1722,6491118844266153468708620952002592),(1723,8043744286519219970071),(1724,15827716276895894200349),(1725,85768014127131),(1726,29319919523410516331724826),(1727,37782510950181813489213480),(1728,66498483964537087903039633),(1729,8264843959342521901081),(1730,3468397749161574006815),(1731,4243174508307478405146),(1732,1094478076094881946),(1733,131947905556559),(1734,131955220553809),(1735,62266653421680964301078556),(1736,9150512902143969075257),(1737,9298275974031285362743),(1738,7600761173241754034209),(1739,111829881506892948957519927),(1740,126455515504777),(1741,138553095626845),(1745,2072688),(1746,9150666051479267893455),(1747,13873068568094002020408),(1748,931005871798895159290219675704),(1749,9150593952648576835612),(1750,106109382369305),(1751,131951059410991),(1754,828762947891486873),(1756,8855301930079440609313),(1757,864774697848676383),(1758,711652310518341665),(1760,4237612590693947591594695555934608929720090686),(1761,711654513232846881),(1762,8855473044873370263623),(1763,7140022271288023457882377219178528),(1764,1035946124346056878),(1765,7121285486749087408273),(1766,9150566947541339070491),(1767,9150422813660022513722),(1769,9298275989428407902297),(1770,9298275991627162722397),(1771,9298086840441269624910),(1772,1040450275608486038),(1773,9150593984536695742522),(1774,15385566393875754008602),(1776,8486186877131357364311),(1780,86867928424473),(1781,1581176),(1782,1581180),(1783,36574175471425635465281592),(1786,1581168),(1787,133605831098519),(1788,34155733495850322625019936),(1789,1040449725517127863),(1790,9150566911255912357917),(1791,106113677910040),(1794,118210050850999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c1278aab06e1 0x209a3b3c019011a 0x1b3c4c880d506a6 0x19fc6b1894b0eba) (w 0x7c42b7844d10fe 0x1b3412786570986 0x64046884b1296 0x35442041f18ece)) (q (w 0x190c5fc836c86a7 0x1aac1f38b0b0e46 0x1c342888bef1512 0x130425e891b0f72) (w 0x1864188874a8caf 0x1d2c1ae8ada8d9f 0x220c44386190a22 0x23a21aec01310e6))) (q (q (w 0xd7450b46cf8d9e 0x93c33f88b5096a 0x221a3b3c08d0032 0x1b3c44947699556) (w 0x239400c835d0ed2 0x1b3e046824f0cfe 0x144430c831116a5 0x6400988e91126)) (q (w 0x26dc5d34769853e 0xda40c4870f044e 0x25c42888311058a 0x1da444b88f3101a) (w 0x12a4261824f0032 0x4c14f809f095a 0x66c2d0887f0cfe 0x117c032874d17b6)))) (q (q (q (w 0x1b3c256856f0952 0x7c40468767013e 0x26fc26e45a1849e 0x143c3c882b11022) (w 0x2a14470889b0a1a 0x21fc00985671556 0x64127867f011a 0x168413988b5096a)) (q (w 0x832046c01903e2 0x230a0f8c22d0336 0x6dc172408d811a 0xb414e8a090b6e) (w 0xd34420809b04ae 0x2f12016c77f0032 0x239412b805f125a 0x25ec184877f0a0a))) (q (q (w 0x270c59a4273811a 0x25ec18482730a16 0x2cd2016c02d11d2 0x5cc45a42738c32) (w 0xb425a84ad011a 0x2402016c24f0cfe 0x33d457486a519e2 0xacc15b86470766)) (q (w 0x249c54187a90f72 0xac630c891b150a 0xac226ec0651595 0x224c47488e50af2) (w 0x5ca016c019005a 0xac625a88b5095a 0x93c33f808d005a 0x1d8c5cb8874805b))))) (q (q (q (q (w 0x21f42858573006a 0x11ac28245a1889a 0x2b52367c08d005a 0x28437c858d0a6a) (w 0x1b3445a8465094e 0x252c25684b50986 0x23401682c3150a 0x212c37cc6cf0a16)) (q (w 0x1d9e01682c30032 0x2bcc308848b12d9 0x21cc66f876984b6 0x22d23bfc2c30026) (w 0x1dfc2328ddb0b42 0x159c009887319be 0x1be400c808d0586 0x19fc01686cf0ece))) (q (q (w 0x19fc127402d849e 0xb0e2198416811b 0x337c42087cf1119 0x10ce50e80e701c2) (w 0x381414f817f1185 0x5fe01680190866 0xb400c8c190865 0xb4031817f095a)) (q (w 0xd7455588e882ff 0x234c0bf80191186 0x337c439417f805a 0x148c40d435d8026) (w 0x27545e944339136 0x21fc44988270c32 0x3b407188e511d2 0xb400c817f0562)))) (q (q (q (w 0xac60eb896682ff 0x1f8a046c08d02fd 0x16c68f417f9a96 0xb4127867f00c2) (w 0x1852016c58d011a 0x1f42046c06100c6 0x2f222d0c15702aa 0x18453646cf825e)) (q (w 0x6435b46f98136 0x1b3e01686cf0ecf 0x1b3c37c87670059 0x1d9e0978d2c8df3) (w 0x1a6c40d814d0fb9 0x1dfe06d802f0d37 0x15c454e83e70b71 0x1d8c4e686230c42))) (q (q (w 0x246c5538921140a 0x211c0c481d50a22 0xb1444981431076 0xa7414c819b053e) (w 0x16c031856f0cfe 0x22c413f835d00c2 0x1b3c063877f009e 0x93c37c802d0032)) (q (w 0x643b386b683ab 0x239c016c02d03aa 0x21042b188b483ab 0xd764cd88b484ff) (w 0x11e21f3c68708f1 0x241c47145638d1e 0x16e647388d91012 0x1b3e47a89071021)))))) (q (q (q (q (q (w 0x229237cca6108f1 0x4fc3f445658aca 0x21023bfc8410ecf 0x1a0423c45658aca) (w 0x203618f8bc48f9f 0x157e420855f1185 0x220e460855d1145 0x225e462855d114d)) (q (w 0x15764c7855d1675 0x166a45bc9f70f59 0x1a1c56a459b8b1a 0x96c234861491e7) (w 0x16342cd835d125b 0x293c03b84888b37 0x1be2244c3dd00ef 0x292c24488f70a5e))) (q (q (w 0x11e404f846702e6 0x118a244c55f04fe 0x28460f446381d2 0x1f5c2dc88b48df3) (w 0x5940b4889311c6 0x34b401a8a3d025e 0x122423c809b01d2 0x5cc2be8bb08b73)) (q (w 0x3a401a812d0f7a 0x122423c85b90142 0x15f437c8a730afb 0x15f623c86870912) (w 0x280c5d245b986ba 0x31c23dec0a1006a 0x184536829d0336 0x122405084790f7a)))) (q (q (q (w 0x24a432445b98b72 0x12a42ae85b1070e 0x1a0434385830156 0x2f240c5867508f2) (w 0x1374031829d053e 0x225c0508a4b00ca 0x15f42dc86751106 0x2ae64f859b0912)) (q (w 0x1c4a244c09f183d 0x1fda2aec947042e 0x1b944828203148a 0xdb42d7870d0e22) (w 0xa7c2d288e70316 0x137420a858f053a 0x5a4521846b00ca 0x23dc4ad812f02ca))) (q (q (w 0x224c04d8d2d006a 0x19e4343868f116a 0x1a2c055827f08f2 0x1604696457d88f2) (w 0xd7413f857d08f2 0x27c57c435d94e6 0x24ba2cdc58f0afb 0x1344267859b0d16)) (q (w 0x2ac23c839f15c2 0x119c51840ab86ba 0x16e605585648b37 0x28423c8a0302e5) (w 0x29bc2dc835d01d2 0x18c09640ab8156 0x16e63a98d6a86bb 0x19d633c89170cd1))))) (q (q (q (q (w 0x173a1f9c3f31519 0x1b961558243116e 0x2022389c3dd14c1 0x128420b475380f6) (w 0x89437244a18a02 0x119c52e80768dcb 0x1ef647b83dd08f2 0x1f5e2af827f0aca)) (q (w 0x14bc2bd8a531959 0x15943fbc4790a5a 0x264c23c48838fae 0x220c3eb8565112f) (w 0x238213fc55f04fe 0x157e46e8825101a 0x19e431c8d5b1349 0x5ac449815f025e))) (q (q (w 0x422b2c47904fe 0x52c3e840118002 0x29bc60a827e8faf 0x34ba406c4790b06) (w 0x220e2b188930156 0x19e418f89c31349 0x239245bc8e9025e 0x1b6439f85890e3a)) (q (w 0x175431f85b10d3e 0x238c6af863f0cea 0x1c3438887c5120a 0x124c33c8a8f063e) (w 0x12fc26288e909da 0x594404812f116e 0x141225fc47904fe 0x119453a8127824e)))) (q (q (q (w 0x1a2c0af8827097e 0x224c13f84790b0a 0x299440688830ac6 0x12fe47387cf08f2) (w 0x49e13f8127094d 0x2c7225fc4bf14dd 0x2a32262c09706ba 0x241a33ac38308c2)) (q (w 0x12fc53947c5844a 0x51c0a887d2897f 0x220e2348ad4901b 0x19e44e18d3b16a5) (w 0x241e01a827e916f 0x9fc21cc09d0871 0x24a623c8583122f 0x23a44618519116d))) (q (q (w 0x1a3c4498681104e 0x24a4473897188f2 0x4bc0af81651492 0x1a3c055827f10d6) (w 0x2ed4501492988f2 0x264623c827f013a 0x26442c6846911e5 0x1a0425f89170992)) (q (w 0x131413f48f388f2 0xaac4068970898b 0x21ac23c868f1126 0x202401888e70156) (w 0x9fc2c28bf7098a 0x23cc23c84bf1252 0x1f5e3eb87f2898b 0x192c3268c830c71))))))) (q (q (q (q (q (q (w 0x245e23c868b0d02 0x24a63f581511015 0x24a440489090fd1 0x1a2c33c8a4306da) (w 0x1c5c23c868f1126 0x1a2c6d289170f66 0x2ac4358a490b1e 0x27c2494c4790d1e)) (q (w 0x1fbc46f885b02a2 0x29240188929101e 0x131425684d3120e 0x12fc479858f1b4a) (w 0x2ac13f886b0d16 0x131623c868f1126 0x2a543f88c930fa5 0x27403b48f38cf2))) (q (q (w 0x23da03bc27f08f2 0x1614093845b14b2 0x12fc23c84c514ca 0x49c38984a0824f) (w 0x12fc23c84c514ca 0x12862318384824f 0x1282262c46b12b5 0x11e413f8a651a1a)) (q (w 0x49c45a899b097e 0x29bc1bf8ba8824f 0x12864cd88b5024e 0x23bc6ad86390cd5) (w 0xc7c30c8b52897f 0xdfc0748b628c73 0x128423c858104fe 0x271413f4907824e)))) (q (q (q (w 0x241e53984a1120e 0x11e413f812b149d 0x1612095c127120e 0x11e4267812b0fee) (w 0x4ae48384a1024e 0x356c40f87c51049 0x224c0af812f063e 0x1f4c23c827f02d6)) (q (w 0x224c0b4815f063e 0x1fde23c827f02d6 0x238447782250d9d 0x160426246cf8fe2) (w 0x207e13f84790942 0x5a40b2812f0d9d 0x11e413f816b1126 0xe6c01a8c268d9f))) (q (q (w 0x241c093827f0156 0x15943e28a94824f 0x12ec3fb89a50abe 0x5a40af812f0cf2) (w 0x11e413f816b1126 0x11e413f81651012 0x163c09386cf11ce 0x1a0434588b5103e)) (q (w 0x5ac4498ab10256 0x2ac23c827f02ca 0x299c30b8a228abf 0x1c4448288b5025a) (w 0x2ac4404880d06da 0x157c09580ab0cf2 0x14143458a430a62 0xd423c80e908d6))))) (q (q (q (q (w 0xc425085631126 0x9fa2b2c90704fe 0x19e62af84a118ca 0x159633c856511cd) (w 0x49a367c68f1125 0x23ca093c5650b1e 0xc425f880d1212 0x1ecc3d58717136e)) (q (w 0x22d425d8127122e 0x327c095890704fe 0x11e4298850b0aca 0x3ec42d41278942) (w 0x51c44280eb006a 0x23b44168083145e 0x49c45d886f11e2 0x241c13f80ab1562))) (q (q (w 0x14c42b28c9f0256 0x1b3c40484a108f2 0x28ac4ad40fb88f2 0x128413f80fb01d2) (w 0x3ee3e786790abe 0x21aa093cc33132d 0xf9c07d412b8552 0x3ec2bf847881f7)) (q (w 0x128645b88e687cf 0x1da25fc5631125 0x3ec23c8a6f0862 0xfca03bc99b116a) (w 0x11e41e1846514ca 0x238a1e1c07701f6 0x20342504431993e 0xeec59388091562)))) (q (q (q (w 0x14b42988a6515a6 0x2ac23c850b07f6 0xf0c03b80fb04fe 0x1fa4372887e8777) (w 0x141a055c0ab10d6 0xfee03b80fb14be 0xfec07580ab11cd 0x113422d8ad311ca)) (q (w 0x9fc23c83bb07e6 0x10c41e1807701f6 0x11e434088e9097e 0x1ef444b80fa8157) (w 0x11e434380770156 0x118c4d040ab94e6 0x9fc055847901f6 0x1f5a03bc3e700ee))) (q (q (w 0x51c40c40ab901a 0x292442f40fb8ff6 0xeee66d88ca84ff 0x25ca1e1c0771bb9) (w 0x2fc40eb8741035e 0x19ac239845716e2 0xf9e17a83c306d2 0xfce09f81350fa5)) (q (w 0xfee03b80d509f1 0x2282021c0431985 0x139c46744319256 0x118e0a1888c88af) (w 0x2d1a23cc4571081 0x2c4c1e144a18026 0x118c41d43c380f2 0x20240a3882688c7)))))) (q (q (q (q (q (w 0x20ec09a8820897f 0x1ff4098883689cf 0x4d441341319036 0x4c42b1c8410abf) (w 0x159609d87f28263 0x19e644981551011 0x1dc0098d6918cd 0x214403d88fa8d9f)) (q (w 0x32c457846e580ee 0x1d0603b8b4e8e23 0x152e1bf83810a95 0x168440281510fc9) (w 0x1aec4db8b548b43 0x1eae03b8aa7150a 0x1dc0c986e70409 0x1ef623188be8f67))) (q (q (w 0x1c3438787010e21 0x109437a8b148e03 0x1eac47346f580ee 0xc440098841119e) (w 0x1a14449850b08f2 0x23a4346868b0872 0x1f1618888928e23 0xea45ac46cf8d9e)) (q (w 0x238c473831117ee 0x26dc06788271126 0x1b5455386cf0e2e 0x1c4403b80130a16) (w 0x155c5ac43a99186 0xc4446788e311ce 0x26dc4c288a51126 0x1b54553894b0e2e)))) (q (q (q (w 0xea428580770026 0xfec42043a98e22 0xea634783a88f9f 0x3334404809715c9) (w 0x233c47188e70846 0x4c4a589850e72 0xf4c51d47d780ee 0x155c4b083fb097a)) (q (w 0x238c47388410f86 0x261445287d7119e 0x124c553894b139a 0xea403b80130bf6) (w 0xea646187110a16 0xa221fdc0770e01 0xea20c8c2ad0322 0x1ab41f345578d0e))) (q (q (w 0x4c0ed876f0eca 0x50c1fd81db12fa 0x238c449884101aa 0x10e446788a50bf6) (w 0x142c24985570f8a 0x230c1d486890e22 0x4d42b243a991d2 0xfee2bd83a887cf)) (q (w 0x25c09680c70d9d 0xd4c367455782b2 0x13ac2a6850b0aae 0xea41fd854b090a) (w 0x1f0c40543539186 0x142c03b88cf156e 0x224c26c84ad0026 0xfec1a988a50d0a))))) (q (q (q (q (w 0x238a1a9c68d0752 0x22941a980130f86 0xea425683fb119e 0x108c46243538a16) (w 0xd4c47443a9913e 0x1dc5ee882686a7 0x1dc0098aa7139a 0x12162d88c4a87f7)) (q (w 0x210425380790471 0x252c36683fb089a 0x1f7a11cc0770026 0xfee4448839027e) (w 0x1ffa2a5c68106a5 0x19e44674557956e 0x19e633f83528acb 0x2314367c4230d55))) (q (q (w 0xccc4674701917e 0x227a11cc2390e23 0x19e438882390e02 0x10e42a580130a16) (w 0x37dc253423980ee 0x1f3c2268b310b1a 0x1dc0098aa7139a 0xd4c2a385490a16)) (q (w 0x1b3a11cc2390872 0x227c45f88c508c6 0x152c21c86790472 0x8e603b80130a16) (w 0x118e03680930179 0x151e41c84231085 0x1f8a2a5c2b30d39 0x85c1b346cf8296)))) (q (q (q (w 0x1684060888e8e03 0xd4c34182388183 0x133e267853c8473 0x233a29ecd951111) (w 0x133c46745458a8a 0x20a2267c3530472 0x14f43e18895029e 0x12b40098077150a)) (q (w 0x16864a688948a7b 0x19e4285853d099d 0xd4c2a284cf8472 0x1f0c2ab88888a7b) (w 0x12b4542890b1b72 0x8e4009850b00ee 0xd4c26785490cf2 0x8e61a986830a7a))) (q (q (w 0x224c03b8ab11601 0x1fd40a3881286a7 0xf9e44983e7102a 0x2a9c4e68d7b09f1) (w 0x133e03b86d71082 0x1a5444989db06a5 0x160411c887f173e 0x16041f3854d0af6)) (q (w 0xd4e11c887f0a9a 0x59404b80e70259 0x14f62c0854c87cf 0x1dc55383c315f5) (w 0x142c34a88411af6 0x12a42d18d1e8787 0xf0c12c8099053a 0xf0e2a683e709a6)))))))) (q (q (q (q (q (q (q (w 0x113426787790bd1 0x14f41e1858d1576 0xd4c1f384d30aa2 0x142c2a6823910fe) (w 0x133e2b188928787 0x21fc1a983e70786 0x226a1a9c54d0472 0x33621e1c82f026a)) (q (w 0xd4c46143e78696 0x14f611c887e86a7 0xd4a2a2cacf104d 0x20e21a9c54d0d1e) (w 0xd4a2a4c81d159e 0x1f621a9c54d0d0e 0x217a2a6c7e70326 0x155e3d888910f66))) (q (q (w 0x21fa129c25318d5 0x3fc0838239178e 0x1dc37340ff86a6 0xc0c12983008b03) (w 0x94c1988d8e84a7 0x19e607885c501c2 0xff40c4822d0bf1 0x3845e3832d0662)) (q (w 0xd4c34580430cf2 0x48c10d8d1c8087 0x26dc5f888eb06da 0x1dbc3b28717127e) (w 0x109437a857501a6 0x239c3f4886b0556 0x2104467804300ee 0x205428586d71126)))) (q (q (q (w 0x10e34580ff0a7a 0x68410dc09f0539 0x10c47443fd84b2 0x10e342853d07fa) (w 0x303c17c84690c21 0xcc419680a90312 0x8c434280e1178e 0xd4c29e804307fb)) (q (w 0x10c1fe83cc8087 0x1a2c07f853d102a 0x282a021c8c306a6 0xff606e80ff84ba) (w 0x239c32b84bd1475 0x2a1435583b10836 0x229403b85fb0926 0x277442a88cf0bce))) (q (q (w 0x10c29e868b07fa 0x23a4449850b06a6 0x19e60708b7e8caf 0x195e46186850cad) (w 0xff2373c68b119d 0x1b9c35b83530086 0x10e32b823910fe 0x37440a8107178d)) (q (w 0x163453b888287fb 0x10e34280430caf 0x10a35bc0dd13f5 0x2d7c5fb40438d1a) (w 0x72418246f58af6 0x1f160708bc68ef3 0xd4c02186f50d21 0x210466a88e28f9f))))) (q (q (q (q (w 0x5406247d780ee 0x1f5c1e6804f05ba 0xcc40838189119e 0x129c03c87c50216) (w 0x10e4343850b1702 0x11a421c88a50dae 0x974308410b90fe 0x21fc234810b0c9e)) (q (w 0x6843288b688217 0x21fc234810b19d6 0x10e60ce8d468217 0x1f3c02182390215) (w 0x1f1443f410b86a6 0x10323ebc23906a6 0x282a3fbc0771b16 0x8e443f846919da))) (q (q (w 0x224c1f388e2901b 0x13c2b9876f0e2e 0x233c03b8309102a 0x40c40684ad09b2) (w 0x21fc3eb8855020e 0x8e402183530d0e 0x40e08587cf0a16 0x8e443f832b0f89)) (q (w 0x215a081c3530206 0x40c32b410782be 0x248a32bc6870217 0x210447184570846) (w 0xff436b88e9119e 0x8e443f8657114a 0x24b2021c3530086 0x1a2408180430b1a)))) (q (q (q (w 0x27d2021c8c30216 0x20fa081c3690612 0x21b2085c193198a 0x10a11cc8db0326) (w 0x19fc02143538d02 0x10c339894e87fb 0x108c5ba46578a7a 0x233c413884111c6)) (q (w 0xc2431b8bc68daf 0x1dbc38b893f06d2 0x231445f82ab03b6 0x1c44464888d1076) (w 0x195c45286d700ee 0xd4c29e850b07fa 0x53c449435390d6 0x25541a943fd904e))) (q (q (w 0x23540a1884486a7 0x195e19a87c48c6f 0xd4e1a9853d0086 0xd4a36bc07713a1) (w 0x10c33e80430d06 0x19bc2348cea86a7 0x10e1a980430a7a 0x243a1a9c98f1155)) (q (w 0x1dc08f453d80ee 0x48e03b8122823f 0x15da24cc0770931 0x1dc2b9457780ee) (w 0x48603b81208ae7 0x13ea092c0770249 0x1dc27c44fb80ee 0x13de03b84f689f3)))))) (q (q (q (q (q (w 0x15c22bac0770ae9 0x1dc24e457180ee 0x127e03b849e893b 0x13f224dc0770935) (w 0x1dc4b244fd80ee 0x102e03b840a8cdf 0x1022206c0770819 0x1dc207440980ee)) (q (w 0x1f3e03b89e8881f 0x153a3ebc0771509 0x1dc541454f80ee 0x207e03b8ab2901b) (w 0x246a428c0771569 0x1dc490485b80ee 0x1e9e03b87a69107 0x1f2236ac0770da9))) (q (q (w 0x1dc55347c980ee 0x22de03b894a912f 0x247a33dc0770cf5 0x1dc17b48bb80ee) (w 0x23ae03b8b2c85ef 0x1e32478c07715f5 0x1dc595478d80ee 0x23ee03b8ae491e7)) (q (w 0xe5a483c0771725 0x1dc62f439780ee 0x243e03b89269213 0x2dda48bc077146d) (w 0x1dc56c491b80ee 0x248603b8c4e923f 0x20c2355c0770d55 0x1dc3e3483180ee)))) (q (q (q (w 0x1eee03b87ba8f8f 0x319a491c0771549 0x1dc577492780ee 0x24ae03b8acc9253) (w 0x2bc2480c0771201 0x1dc68b492d80ee 0x253603b8c369297 0x1e4a4adc0771aa1)) (q (w 0x1dc132479380ee 0x258603b8d7c84cb 0x371a368c0770da1 0x1dc647496580ee) (w 0x25ce03b8d8492e3 0x353a4bec0771395 0x1dc6c3498f80ee 0x13a603b84e89323))) (q (q (w 0x37ba148c0770521 0x1dc671499380ee 0x270e03b8d129337 0x316a4e5c0771b81) (w 0x1dc6a649d180ee 0x277603b8a0493af 0x27fa4f4c0771551 0x1dc00c49f180ee)) (q (w 0x9ce03b82728033 0xb8a016c0770059 0x1dc3a542e380ee 0x93e03b824e8e97) (w 0x2eea4f9c0771bf1 0x1dc49a49f780ee 0x27ee03b8d64926b 0x7524c5c0771315))))) (q (q (q (q (w 0x35e445b407780ee 0x27fe3a7849c83ab 0x21024d5c9ab093d 0x273427c4a058246) (w 0x30341064a178d8e 0x156e2ad88b4943b 0x156c4608561115d 0x17d40f280fc915f)) (q (w 0xbc42a40fd8bee 0x28b64c385769457 0xf9c1b4829f1801 0x28de04f89e4945f) (w 0x1e3c2ba83f10be9 0x15d251dc4290ec6 0x120251ec41b0a1e 0x19f414c84a704de))) (q (q (w 0x120661e85cc84df 0x28322e6c0c90241 0x6b46114a0d88e2 0x80c100801f000e) (w 0x24fc37581230242 0x119c54d4a4584c6 0x294e4e485749493 0x4b252cc29f04c9)) (q (w 0x177252ec0dd02b6 0x29141b545dd96e2 0x35d2522c71706da 0x196a52fc7170dd6) (w 0x26142b8426f84de 0x29a625a88b70cb7 0x29ae08884e30189 0x29be05e84e300a1)))) (q (q (q (w 0x1b52539c10d00a1 0x2f253bc125127e 0x1ee45ac43c7878e 0xc4436a885b0e2e) (w 0x26dc44b4a838026 0x2a5e0fb85e0950b 0x28ce33b867d1465 0x48a516c4231459)) (q (w 0xd2c4c74a99927e 0x27264e4840c931f 0x4b254ec4230aee 0x8641004aa582c6) (w 0x315210cc11b0f62 0x295444647b182be 0x95c02d8306954f 0x2ace0768c049553))) (q (q (w 0x2da40d0805f1679 0x2ade0168898956b 0x16b255dc6510c21 0x7a45b34acb8342) (w 0x5145388b7f0532 0x114c36b4acd84b2 0x2b663a78bc2959f 0x215256dc45309f9)) (q (w 0x24fc0904ae5845a 0x25dc2954aef8e76 0x203c041886e8a57 0x7940ee82f492ef) (w 0x9fe558827e85eb 0x2152578c97910a9 0x1d6427c4af798e6 0x2bbe577840a8eb3))))))) (q (q (q (q (q (q (w 0x217257cc85b1685 0x291e523887d0f26 0x127a27cc45309f1 0x278c3724afb88a6) (w 0x1b964478867100a 0xd5a580c50b0ae9 0x269c6594b138476 0x2c66354867a962b)) (q (w 0x126a590cd911111 0x17d203ec4bb00fa 0x1aa44b14b27844a 0x24b24b1c67b15f2) (w 0x1d3c24f4b2b8a32 0x1ca63948896965b 0x2bf436a4b3188a6 0x2cce2a18d8095fb))) (q (q (w 0x47a59ac5110ae5 0xcac1814b3b91f2 0x6140c38236967b 0x73c19489f49687) (w 0x69e0d3820c8653 0x9225a3c42d0ae9 0x108c2bb426184c2 0x2c360d88b0c969f)) (q (w 0x4925aac739116d 0x291a5acc83b1aee 0x2a143364a478dd6 0x2d7e6d78202950b) (w 0x2d9e25784b30e49 0x1aaa5b8c1df1619 0xc3c4804b758a46 0x27fc45b4b778296)))) (q (q (q (w 0x4c42d49ff871e 0x2a161888a8496fb 0x1a725c0c6190f8d 0x1ed25c5c3210646) (w 0x2e4608d8cdf026a 0x225a59dcb3b06d1 0x139c4464b9392ae 0x95612a88e489cf)) (q (w 0x23a45cbc519104d 0x209c09a8892974b 0x12746bb883a974f 0xaac4394ba99786) (w 0x291c36a4bb1910a 0x24451181b50b52 0xa444e545a9841e 0x24bc3ae87b90d5a))) (q (q (w 0x163c45b885b0daa 0x62c2c082029397 0x272c12d8581853a 0x2ec14f81bd05be) (w 0x137c256820f0b52 0x136c31d895717ae 0x16b452341bd89c2 0x18440da858f0daa)) (q (w 0x15c05a80590532 0x2c5c4fa85a9037a 0x18ec4ab8bd7041e 0x2cca05ac4e109b6) (w 0xd041a2806d01c2 0x12c4ba80b503de 0x2d0c42a841503ce 0x2e84345868f07f2))))) (q (q (q (q (w 0xcc34084df12ea 0x2444fe40b58062 0x6d606280bd19ce 0x10f405a83e10b09) (w 0x6d402b8580816b 0x339c4fe88550122 0x299400b8b6b0b6e 0x1a2c2c286870d1e)) (q (w 0x10f405a83dd12ea 0x27f205ac033041e 0x15c0618ce70b02 0x83c2bd81b500a6) (w 0x6d642a868b0d0e 0x25d420181f30bc1 0x11c4ab81b50b0a 0x10f434580310096))) (q (q (w 0x2d605a80330d02 0x6d644c81351059 0x6205ac68f0169 0x36ec44740198d12) (w 0x641b98694837b 0x7ce1f885da83cf 0x7fa17bc24305ed 0x8b460741ff842e)) (q (w 0x127c237845887c3 0x11ec3134459893a 0x1ee41888a850cd2 0x1f2c4e0446f90b6) (w 0x16c5c7457b81da 0x5b60b684488b03 0x2ec05f83cb14ad 0x1126070810e8797)))) (q (q (q (w 0xa622d4c7970bed 0x14f22dbc2c50496 0x5dc02845e18a16 0x2244d58b9c8c4f) (w 0x7c45ab820c8f2f 0x4ec0de41f18496 0x13e0278805107a 0x26a43eb8c0b0935)) (q (w 0xe3c57d41bd8f92 0x26ae553888a8497 0x23424e5c735116d 0x144c35549fd9a7a) (w 0x23bc10b889a948f 0x2a9e63088a694af 0x233a358c6b11079 0x31444474afb9162))) (q (q (w 0x320409488d09687 0x2d5e18f87d28253 0x221c41785cd108d 0x256e288895a8b9b) (w 0xd1a5b5c4270819 0x30b453b4b8f8342 0x20c24e4a778236 0x2eee01a88409773)) (q (w 0x215462680190e69 0x2eee4528bbb177b 0x255a5dfc1a110a9 0x31245dd811b0032) (w 0x248a5ddcbbb0236 0x12624a8c8f112a2 0x2e7c6924bc9889a 0x239a5e7c685095a)))))) (q (q (q (q (q (w 0x33ac14f86170a7a 0x18c14c89810666 0x16c07680e101ce 0x36f4623433384b2) (w 0x244511829f0ffa 0x6844d8803516d2 0x282c5bf830904b2 0xe7c2be4bd384b2)) (q (w 0xccc5e988e68afb 0x1dc5e786850cfe 0xa725e7c8cf0d0a 0x2f4e5118cdd1682) (w 0x7a418489a50c2e 0xae41998a7116fe 0x26960aa82590986 0x29c40f4825917a5))) (q (q (w 0x34144644bd396fe 0x2f5e30b80a90e96 0xccc5bf830917a6 0x1a140aa89a511ea) (w 0x15f464a88930cfe 0x233c5e780a30d0a 0x26961848bd68667 0x2f4e675806317a5)) (q (w 0x16044168a590531 0x269612c89a50cf2 0x26942568b9f1929 0xb40aa88f517a6) (w 0x28c4678333156e 0x2294342867f179e 0xcce00c8bbb0d16 0x269655481e90b01)))) (q (q (q (w 0xfce42083f31125 0x2d024a4c9490ae9 0x1daa0f4ca7103d2 0x1dae12c860f0ce2) (w 0x26c401b843d1571 0x204c595884694b3 0x1c3c36281211076 0x2cac36348138e1a)) (q (w 0x206c446889b0242 0x204e4098369106e 0x204c09783c70b09 0x154348896d090e) (w 0xcc406380ed01ce 0xc240f486710152 0x62432882e5053e 0xa640db8bd304ea))) (q (q (w 0x29620f4c259053a 0x1944348896d0706 0x210c2ae8836878f 0xf1c34087110242) (w 0xa7c10286e90d9a 0x72442a82c90b46 0x31a44a780c701da 0x7a45bf8a390cf2)) (q (w 0x62c5e982750312 0x96414e8299036e 0x1dac0468b7e836f 0x6de12c8299036e) (w 0x26945548ab503a1 0x299c3fe41e9836e 0x241438683691132 0x4bc50286c90d8a))))) (q (q (q (q (w 0xe0c0e880331822 0xa7c32880a90c76 0x9e43388d3103d2 0x26c02989a50c2e) (w 0x2445e98aa900b6 0x1604184809f116a 0x2eec45281b700f2 0x6de19982590032)) (q (w 0x7a6473802d119d 0x178a12cc4b51225 0x15ca0f6c1ed18fa 0x95c14b4275896a) (w 0xcce34088ce8593 0xf1e1c0845b0a65 0x34e22aec68b11c5 0xb641bc45a3889a))) (q (q (w 0xcd459f45e3846a 0x19e609b88ce8ca3 0x4620bbc1770bc5 0xd640914119858a) (w 0x1ba61aa89448bc7 0x2eea3b5c1751665 0x5e405a4813909e 0x1ed600987b4816b)) (q (w 0x25c20ffc34b03fd 0x4c4fd484f8026 0x253e0098b76928b 0x177a4b8c0131509) (w 0xd2c6ab41ed83da 0x26962498ba88bbf 0x2eba0eec1dd0bb9 0xd34522435986b2)))) (q (q (q (w 0x27ee1a58a5e8bbb 0x1eca016c63d0059 0xd343d547b386aa 0xa4631e8290869b) (w 0x238a0fbc1f70bc9 0x37aa3d5c8e70d0a 0x28e64e88a05896a 0x27e2522c1c50b55)) (q (w 0x12d429e49f981be 0x20ce514883294b3 0x9d2514c2111619 0x20f41b48a5f930e) (w 0x273c42a4a85906e 0x2aa6340888e939f 0x25a255ac93f1739 0x3a46694969934e))) (q (q (w 0x2cae22987ac956f 0x21522a2c4530a89 0x2d54695419b8336 0x2cfe10a87e49667) (w 0x2cde4878b370fad 0x2dde6e18d831009 0x2e7e4ab80191891 0x22120fac1f50225)) (q (w 0x220a5d4c7fb0572 0x7046074baf855e 0x35443a41c19806 0x21fa41cc839113e) (w 0x2f4e4618bcf81aa 0x275643f89d51125 0x2f5e234825d0c29 0x2f6e6cd81db1149))))))))) (q (q (q (q (q (q (q (q (w 0x2f7a4aec95d1185 0x2f7646888d511fa 0x21125efc6371131 0x2ec442e4c019066) (w 0x225415588ec9763 0x1b340904c0590da 0x25944c288b69813 0x303620688a49817)) (q (w 0x1282608c4870c75 0x8943ea4c178556 0x240a60cc8371086 0x242c2314c1f8126) (w 0x30a611289009847 0x1ff2616c5111159 0x30b444f4c338986 0x30de1c78498985b))) (q (q (w 0x30f60ce822d038d 0x20fa621cdc5114d 0x201a623c8690112 0x30dc24d88690106) (w 0x223c0a587e49893 0x222234dc69b1046 0x2202625c8950846 0x26d461b4c4d8846)) (q (w 0x290c4804c4f969e 0x15dc20f8cf498a3 0x7c0e54c558ae6 0x21120e5c2f305e2) (w 0x1dcc05087f50572 0x3e262dc29f0532 0xfc429340f98762 0x112603684488763)))) (q (q (q (w 0x96c234857d1835 0x22ee22988ba8afb 0x224c4358a2511cd 0x7e60fc8956944b) (w 0x21e40658ccb1031 0x285c08f4c1b9982 0xe9e1d383ce823f 0x285e40e830f1111)) (q (w 0x223262fc05b0225 0x22ba630c8030552 0x4fc3f14b5596aa 0x2cc44544c67911a) (w 0x2da244ec89d113e 0x1162454c19f148a 0x109c3f444598722 0xe561ca8596884f))) (q (q (w 0xae440b80191035 0x3e42b94a45855e 0x260c1b485751663 0x1b1435f870d0ec6) (w 0x1afe18780130d8e 0x5fa4c1ca510085 0x1f5c4878ca70a26 0x1fce52287f282ff)) (q (w 0x291612d805b1361 0x294622e84cd094d 0x243a634c1471045 0x1ce42074c6b896a) (w 0xc9e1938d8898df 0x22543f5813f1085 0x137c21b858498e3 0x65630c819498e7))))) (q (q (q (q (w 0x2ede2d28653176d 0x32062128153121d 0x17da641c0191125 0x11f405e4b199632) (w 0xb2632a82c8991f 0x181c301845315cd 0x1fbc59587f08c0f 0x319c41d4ae78fc6)) (q (w 0xa740e289529077 0x290c57c49538536 0x203c09d88449487 0x319e3a788b69657) (w 0x2c6449a88b111f9 0x234247ec637042e 0x23f647e88430286 0x21ec468892b11ad))) (q (q (w 0x325e3a7849a9923 0x223c3ee854f1129 0x323e2418c8e9937 0x29fc031805f1599) (w 0x24c64988ae294ff 0x1ce43ae840d0a91 0x139c42083c3116e 0x110c220838508b6)) (q (w 0xe1c4ab8419087a 0x129c22683f303c2 0x1c4426980990d02 0x1b5a22dc0190262) (w 0x18c0328d311836 0xb14226850b12ae 0x299427384a70bd2 0x116c34085850132)))) (q (q (q (w 0x1c44097813109a6 0xe7424442c58032 0x1a0416283990aa2 0x2640f084d30b0a) (w 0x4c4388812f08b6 0x172c1d342c58032 0x1f221d3c03d0342 0xe9c20a83cf1422)) (q (w 0x142430888e50c32 0xa7c4b68059053a 0x6d42a8805700aa 0x161405e80c30786) (w 0x5c340868716f6 0x255c1c0868b09be 0xfcc0988711025e 0x105a00bc2c50032))) (q (q (w 0x161453283a787ea 0x64388812f002e 0x1eb460d8758879f 0x2b3a1fac23b04ae) (w 0xfd422dc067018e 0x123449d88e508a6 0xf0c45a895708fe 0x1a1c0da850b0d02)) (q (w 0x1c442c28a6509ce 0xf3c1d28019025e 0x116a23fc2c5002e 0x114c1fa82990162) (w 0x22d44ab88e508da 0x1c4434083c3058a 0x64273850b0262 0x96c49c8b828163)))))) (q (q (q (q (q (w 0x18ec1ff80510162 0xf3c1d2847f070a 0x1a1c5328119036a 0x5c162812f0b0a) (w 0x1c441f980b50d02 0xa62058c0190262 0x25d41ff80510172 0x10f4097825b0162)) (q (w 0x1c441f980b50122 0x3ba1e7c0190262 0x2e41fa806713de 0x139c02884530166) (w 0x29941ff846d036a 0x5c4ba84db09c2 0xb1445a812f0162 0xf0c05a8091087a))) (q (q (w 0xfcc09887110d02 0xf3c472850b0032 0x1e6c62082988167 0x2f0c49e8749053e) (w 0x23945c484e708a6 0x347a077c8b50032 0xe94077825b1272 0x4c43408091070e)) (q (w 0x2a02077c0190e22 0x2e42e8893714b6 0xfe40198051002a 0x1a2c0da80ef082e) (w 0x2cc256897509c2 0x2d41e180b1002e 0x4c409780910d02 0xfcc388843d058a)))) (q (q (q (w 0x17b44b840178032 0x2be2058c7410d56 0x258c48740b3842e 0x2d610b835b0e6a) (w 0x2bf43eb86430aa5 0x169c0e28cbe81df 0x142c47b8790838b 0x11a449d84aa858b)) (q (w 0x1d1c38b8d28874b 0x282405f43cf8ea2 0xfd603180591a62 0xfd4033806f1a61) (w 0xd9c2f5866880df 0xadc32287b687eb 0x28b44a343f98566 0x116e04b8aa487ff))) (q (q (w 0x11b63f482251125 0x2a6a23fc4d91639 0x12aa244c469013a 0x1834308859f00ba) (w 0x187c2c4891a891b 0xf5c3508a8b0eea 0x137e6f088cc89b7 0x2e7c0d08cbb0b1d)) (q (w 0x138639a885512aa 0x1cd44258a7f10b1 0xd1c0fc8c768a93 0x13842a481f98342) (w 0x2eec2028b9f12aa 0x2eec20281f889c3 0x17ec2c78b9f06de 0x224c1a4886b09c2))))) (q (q (q (q (w 0x2041eb80d683f3 0x114c38d898b1542 0x55c16585748103 0x35e5dd8511084a) (w 0x2e7a165c15f196d 0x12dc04043498136 0x35c3f687d10103 0x2e7c08d8bbb0026)) (q (w 0xa3c07888b50a22 0x4bc52e8893137e 0x15e406e8acd025a 0x4b40af88cf173e) (w 0x26c5cf857901ba 0x2b3446e40d7973e 0xd2428881550102 0x46c5dd8013119a))) (q (q (w 0x7e44598893173e 0x35c4df88070596 0x15e406e8955051e 0x2060fc8b9f01e2) (w 0xa5206bc1650055 0xc1c6988a090416 0x2e7c04080e704ae 0x2064aa83490cba)) (q (w 0x16d439286250301 0x2042bc415f8b66 0x20c563408186de 0x1120fcc149096e) (w 0x36b4467400f801e 0x642bc869502d6 0x1a521b7c081173e 0x2e7c00c85791bfe)))) (q (q (q (w 0x1fc05344e18102 0x1d0c5dd407f8d26 0x1c941d787f6814f 0x1fa1d7c5e708e6) (w 0xf5c1d78bff01ee 0x1a7435280a707a6 0x199c19183210362 0x2eec0978bd1120e)) (q (w 0x1ae443584e106de 0x26dc3b187310ede 0x1fa44138a270eca 0x5743c888cf02ce) (w 0x642bc869502d6 0x13b4040865d173e 0x36006804480ff 0x57c31183b90b81))) (q (q (w 0xa8c034874b015a 0x1a8c3c0869d1716 0x11634b86930d42 0x2eec1eb80cd1581) (w 0x21ac1b78044814f 0x342ea85d70d72 0x1dbc35a807f0bd6 0x1fa42768791144e)) (q (w 0x209c46780a709c2 0x59c2f3812902ba 0x2e7c0b58bbb080a 0x15e434a812f0cba) (w 0x17ac00780810032 0x289c3b786b500fe 0x4bc41388cf0fd2 0x4a4276815d0f22))))))) (q (q (q (q (q (q (w 0x2eec20281670bce 0x642bc869502d6 0x1384040865d173e 0x2e2c0348040801b) (w 0x3e00886930d3a 0x1b0c00782af1bd5 0x175c2ea82230d72 0x2eb4053872f0ede)) (q (w 0x209c46787e9144e 0x13841b7800d10d6 0x2eec20285e70252 0x5743c88167025e) (w 0x642bc869502d6 0x13b4040865d173e 0x2392006c0811bea 0x1e94237400f8c26))) (q (q (w 0x247a008c0131736 0x4e2f585ed1a0e 0x2a1a020c4b513a1 0x14ec507404581ca) (w 0x142c529840a80d3 0x1fe284850507a2 0xf443b18b010a01 0x31c0908aef0d8a)) (q (w 0x1b0407c407f80fe 0x27a45ba8afd0103 0x250a053c523116e 0xabc14440ad87da) (w 0x3de15c84a0819b 0x2ee20afc42316e9 0xb5c13d42238976 0xb5e0f185da8547)))) (q (q (q (w 0x1032039c0730545 0x27cc21182a3892e 0x9ae13589b08647 0x2c321b7c14f148d) (w 0x6845bc43af8766 0x11be0d0802c8773 0x207a239c1ef18f1 0xbae4788afd05d6)) (q (w 0x8345f1847305fd 0x24453144738342 0x2e620e9c01903a6 0x200a079c0f501e6) (w 0x1eea07ac811001a 0xd942fb44e1862e 0x8943e845498c92 0x1434287869e8b1f))) (q (q (w 0x30e40fe82f08b67 0x308447241fd8486 0x172e39d840c8b83 0x15ca2f4c01910d5) (w 0x23920d2c54f034a 0x121c035460d8c2a 0x184e60488b6890f 0x18564e0806518c5)) (q (w 0x239230fcbab11c9 0x19c403546258ef6 0x183c5498bc70c87 0x2c0a307c25d011a) (w 0x216c49186d70f72 0x17dc1b289dc8c8b 0x216c3c785bb0842 0xadc5888d008d6b))))) (q (q (q (q (w 0x1c945cd83670566 0x1f9c09f88908d73 0x211c2e788348d87 0x4ec3e8471b906e) (w 0x4fc3fa472f8faa 0x238a397c72f02a2 0x186448d42bb8576 0xc44179473188a6)) (q (w 0x17543e3474381aa 0xf5c27e47478a2e 0x2c24205474981a6 0x90c15081ca8e97) (w 0x185c2f04751835e 0x119623288e48bc3 0x2392317c62f11c9 0x184447246318c62))) (q (q (w 0x18ce2fd86328c23 0x239212ec25d11c9 0x1174472460b8c16 0x118623088e488bb) (w 0x2392235c46b11c9 0x17ec31a446988d2 0x18b631688e48c6b 0x239212dc25b11c9)) (q (w 0x514472475995aa 0x1d9657988e4828b 0x23923bdc99711c9 0x2ecc4724781979a) (w 0x1ede5e388e48f4b 0x23923e3c5fb1529 0x249c47247d596d2 0xefe1df88e48fcf)))) (q (q (q (w 0x23923f6ccd311c9 0x24b447247f59446 0x216668288e49097 0xa42459c93711c9) (w 0x17ec1ea42918bf6 0x237663688e487ab 0x2392483c5fb1335 0x23447247698ed2)) (q (w 0x10e02188e4811b 0x23923e2c7c511c9 0x24cc47246758cea 0x94e12988e49237) (w 0x2392093c12711c9 0x17ec1a940ff81fe 0x131626288e486a7 0x9ba48fca7111c9))) (q (q (w 0x2aec472426f8bf6 0x24b62fd8a32924f 0x2392499cb7f11c9 0x2b3447241b7836e) (w 0x24e655b88e4926f 0x2392454c8a911c9 0x260c47246578cae 0x17ee2fd889c9277)) (q (w 0x23922bec57d11c9 0xc9c472489d97ae 0x123624688e4864f 0x23921d2c3a511c9) (w 0x29d447244898912 0x250e52888e4927b 0x23924a3ca4511c9 0x32ec472496394fe)))))) (q (q (q (q (q (w 0x183e30788e492db 0x2202472cd550fb9 0x3446b45a18b42 0x344744971917e) (w 0x265e60588ce9307 0x241a4cdcdfd11a9 0x374c46b490792e2 0x2194006887093a3)) (q (w 0xdce1b987b693df 0x3d4473879911d1 0x1e444cb897113de 0x6401a81291312) (w 0x57409786830d1a 0x20541b9816302ce 0xdcc0b5881486e7 0x1e664c188c286e7))) (q (q (w 0xdce073868906e5 0x20224b8c4651381 0xaac15488e708fe 0xc24032889315fa) (w 0xdcc42689f5060e 0x11fe40a812f01ce 0x33dc1c387f7119d 0x292c25584a70b06)) (q (w 0x213445b8739114a 0xdcc04e8815006a 0x73c1288189188a 0x2bc0be458388fe) (w 0x9dc0828a9f094e 0x160c180806780ce 0x2740e7802f102a 0x2be1b9847f01ce)))) (q (q (q (w 0x2404155846d0f55 0xc24449884d15fa 0xdcc05780650602 0x39c0178815025e) (w 0x11a40e78066815f 0x2bc30f825d0f6e 0x274017881506e6 0xaac31c406781ce)) (q (w 0x4161548afc815f 0x82c17e830915f9 0xa3c12b8b79053e 0x4bc4358e051906) (w 0x39c033809d102a 0x5f65588af880cf 0xa3e45f84b51191 0xbf603c89b11aed))) (q (q (w 0x1c121b9ccb511cd 0xc2c286847f8856 0x2be457e890f0fae 0x21ec10487d68b07) (w 0x21ec4f988748413 0x90c40f46399102 0x1eae41588268e0b 0x1382426c37f157d)) (q (w 0xec433449838a46 0x29521d8c6191732 0x34c090498998ce 0xeac2d98693132f) (w 0x2624043890f0fae 0x18424fac8b70d9a 0x9c416f4a1180c2 0xb7e11d861084e3))))) (q (q (q (q (w 0x288e03c8dd910c5 0x1aaa513c5110d55 0x10642b84a2d8cbe 0x28ce05588928ae3) (w 0x822522c22710a9 0x20d2523c8851a7e 0x69a525ccb31872 0x19220d3c183039e)) (q (w 0x19b2528c2ab155a 0x33f414245d98bb2 0x12d44c94a53850e 0xef61de8c2e94b7) (w 0x31a20fec36303f9 0x32f4447415582aa 0x20f20aac80902aa 0x4dc45f4a5d9b86))) (q (q (w 0x1a0c38841379042 0x1743f64a658d02 0xb7a2e0c5c1011a 0xe342cb42df8c2e) (w 0x114c1cb45978766 0x14a21cbc5b30e32 0x15c08947198766 0xd544f74a718602)) (q (w 0x2324157880c86ab 0x29d604189891196 0x186440682810e51 0x204440784531312) (w 0x21aa3fcc7f91006 0x32623fcc7f914ea 0x1abc0ca480f8106 0x365c0458aec832b)))) (q (q (q (w 0x18ae186862a8d5f 0xb8a4a7c215129d 0xaa41714a758572 0x223c40288670fca) (w 0x1e44fd4a7f8182 0x2a4e69388d49503 0xd66228035068d 0x2ff254ac2ab06d1)) (q (w 0x674105818901ce 0x1c5c1b34035806a 0xd442a4aa58daa 0x2ac628c84f8955b) (w 0x2a52204c3d10811 0x134c58e4a5f94be 0x2aee20c8584956f 0x2afe15584b513ed))) (q (q (w 0x2c9a23fc47f0d55 0x1a140f44ac1885a 0x2b3659688b6958f 0x5e621e81790b09) (w 0x23d256ac1431129 0x5044674ae39a82 0x15d2576c8410fd2 0x2ca577c7e51ab2)) (q (w 0x2bce42188371802 0x3a580c0d514ed 0x1ac308400f8b1a 0x2c2639c8c0c9607) (w 0x1924326861915c5 0x2cb660e86d4964f 0x3321aac3550ff1 0x2c4c18040cd8106)))))))) (q (q (q (q (q (q (q (w 0xd5a3fcc30906c2 0x22c24e4b139372 0x1b5c27d873d080e 0x1d743a7856d083e) (w 0x1d2c2064407916e 0xa0e1418af88e97 0x1f22054c0a90c21 0x2544fc4b698f5e)) (q (w 0x2dfe4da827496f7 0x2e0e0c285c90c75 0x8da5c4cbe904a5 0xd0200ec01d03de) (w 0x740c2818301c2 0x5d4013837f03f6 0x5d458b868b0d02 0x4ec4044175804e))) (q (q (w 0x161211bc89303df 0x1a3c44d4b8b8a62 0x13fe27f8b8c9757 0x20da5d6c4c30fad) (w 0x1cbc3fe87dd0272 0x1fac0ab89288273 0x55e476889510da 0x22d21b1c36308fd)) (q (w 0x11fe1c3839f0ec2 0xf2657083c91709 0xea397c09f1491 0x2eac46b4a498526) (w 0x2eae423813d0276 0x1f5c48785130751 0xf9c6028afc9767 0xf9e39a885b0e1a)))) (q (q (q (w 0x1cd64538b210165 0x21aa5dcc5dd0da9 0x26741018ccf1252 0xbfa5e3c2170cf6) (w 0x72417488810612 0x3014142823b040a 0x1a9c5e3886d0472 0xf9c33d899d0f92)) (q (w 0xd2c3e742ff86b6 0x214c2f4434b8112 0x17a40338b9e8bd3 0x313c46c48538af2) (w 0x204a5e3cbbb1946 0x10143f589fd1886 0x73c01a8bc71776 0x233c4e0844d0c2a))) (q (q (w 0x22d43468bbb080a 0x5ac0b18167025e 0x642bc80eb0d2a 0x1e642f48853173e) (w 0x321412941cf8d06 0x16b40dd8615937a 0x18520ddc1cf0b4a 0x2b422d2c1cf033a)) (q (w 0x3d44c08083096e 0x182c54840f593de 0x79e07589c103ce 0x169c2d5838701ea) (w 0x4a4341815d02c6 0x22d40b38bbb080a 0x1a340e788cf00ce 0x169400c869502d6))))) (q (q (q (q (w 0x10142cf83468c2b 0x79c0dd459f9776 0x10142d286150b3e 0x1e640e780671776) (w 0x3ac4e041bb8d06 0x148c0fc88c1089a 0x21a44128807001a 0x2eec202838f195e)) (q (w 0x1a0c34a815d02c6 0x6ec00c8067116a 0x15dc4da8c48801b 0x27042268ca31776) (w 0x4bc00680f501d6 0x4a4341815d02c6 0x1a345dd840502d6 0x19c45a869502ce))) (q (q (w 0x5ac46781bb0032 0x17a45cf80190d2a 0x2f8c42a400d8af2 0x576033885481eb) (w 0x59e1a489ed0af1 0x5ae0068c8512ad 0x15e4006813312ad 0xa3410583068267)) (q (w 0x5ac2bc81670266 0x344aa4133977a 0x2a2c650400d8266 0x4ce00684b90962) (w 0x59e0068b690b31 0x15da0b5c00d0da9 0xc5c13941bb896e 0x343c2d941cf8a46)))) (q (q (q (w 0x1f5c366841f132e 0x79e00688b7121e 0x8b42fc867f0bc9 0x13646d241f98306) (w 0x1ce44e5422d95c2 0x70c05f428d881a 0x1b4269817108c6 0x22542d08afc8387)) (q (w 0xa044914317801a 0x168444088f1062e 0x185c3354281801a 0x1e142df43178c22) (w 0x136620a8aca8693 0x7f2082c00d0209 0x1ce43a541fd86ca 0x25b22bcc00d116e))) (q (q (w 0x10642bc45998342 0xc243bc82048b3f 0x3436a8afd0dd6 0x2a5447c8b9c8b43) (w 0x3844b545a5801a 0x17962bf8a728b67 0x122e2458b1f0c75 0x80a2f4c093094d)) (q (w 0x341004203801a 0x81600682048403 0xdaa1b6c00d06d9 0x341b3436b801a) (w 0x48e006812286cf 0x492090c00d0241 0x341434125801a 0xa260068288850f)))))) (q (q (q (q (q (w 0x19ba1b4c00d06d1 0x341424615801a 0xa2e006828a850b 0x1f5a335c00d0f9d) (w 0x34544466f801a 0x1b560068a8e8d2b 0x2aaa3bcc00d1019 0x3440f4799801a)) (q (w 0x1f5e00688508f9f 0x220a3f5c00d10b5 0x343d34807801a 0x1f0e00687c28f4f) (w 0x225a3e4c00d0f91 0x3445b480d801a 0x19ee006867a9027 0x23c240fc00d1585))) (q (q (w 0x345a94851801a 0x1f3600687cc90a7 0x2fba42dc00d17e1 0x345e24883801a) (w 0x22de0068c12912f 0x1aaa478c00d121d 0x3441846ab801a 0x1eee00687ba9063)) (q (w 0x24023f3c00d0fcd 0x344a648f9801a 0x154e00685529203 0x2582132c00d04c9) (w 0x34274490f801a 0xa46006829089d3 0x27724a6c00d1325 0x344f44955801a)))) (q (q (q (w 0x258600689f092af 0x27da4b5c00d13e5 0x3449a496d801a 0x264e0068d20926b) (w 0x324a081c00d0205 0x3436b49b5801a 0x64600681908daf 0x28ba4dec00d159d)) (q (w 0x3453449dd801a 0x27b60068af893d3 0x2d7a372c00d0dc9 0x345ac49ef801a) (w 0x27ce0068b8093e3 0x27fa10fc00d043d 0x340ea49f7801a 0x27f60068b7483ab))) (q (q (w 0x256a0dec00d0379 0x342e6495b801a 0x27fe0068a848b9b 0x2cda4a8c00d12a1) (w 0x343944a2f801a 0x29a60068b328e53 0x5fa539c00d16a9 0x34628417f801a)) (q (w 0x2a260068c28950b 0x2eba547c00d15f9 0x3408f4aab801a 0x17ee00685fa823f) (w 0x23f2512c00d1449 0x3405948fd801a 0x290e0068a428167 0x3ba058c00d0161))))) (q (q (q (q (w 0x3458c40ef801a 0xfd600683f49587 0x24c226dc00d09b5 0x346404931801a) (w 0x29e00680a6959f 0x1fa1e7c00d079d 0x340af407f801a 0x184e006861282bf)) (q (w 0x19121b7c00d06dd 0x343a34645801a 0x1ae600686b88e8f 0x1cc2175c00d05d5) (w 0x341914731801a 0x2b460068c6a8647 0x1ad2380c00d0e01 0x3457946b5801a))) (q (q (w 0x5f6006817c95e7 0x297a57cc00d1659 0x344c14a5f801a 0x2afe0068abe9307) (w 0x2a52528c00d14a1 0x3452d4a95801a 0x2be00680ae94b7 0x2b32270c00d09c1)) (q (w 0x343824acd801a 0x82600682088e0b 0x289a31cc00d0c71 0x345524a27801a) (w 0x294e0068a52954b 0x27d2523c00d148d 0x3451649f5801a 0x160e0068582945b)))) (q (q (q (w 0x101a066c00d0199 0x341414407801a 0x2a660068a988507 0x2cea4cbc00d132d) (w 0x345d64afd801a 0xd8e00683629633 0x2eca4c4c00d1311 0x3439a4b1f801a)) (q (w 0x2cb60068bb88e6b 0x247a006c00d05fd 0x8ec14342ff81c2 0x201c16f87ce9667) (w 0x2cde07387b685bf 0x297459dc11b16ed 0xe9604f83a494bb 0x1b9200bc11b002d))) (q (q (w 0x19c01a46e59676 0x19e42d8bf8806b 0x80259dc2150e81 0x484176c36b05da) (w 0x5ac36687170dd6 0x23e44494b539396 0x2d662c685c096ab 0x23e41b482251aa9)) (q (w 0x2fa5afc16b0e2e 0x11f42418c8f1546 0x30044ff884488fb 0x27fe69988408907) (w 0x224c43f8c1711cd 0x1c5c551c8e910d6 0x2dd66a2881296d3 0x2dc2091c0790245))))))) (q (q (q (q (q (q (w 0x1aec4f6841f04d2 0x50c568880712aa 0x2dde232850496e3 0x80256bcad70819) (w 0x17fc64b4b81842a 0x20c55587cf1026 0x17fc1434aab855e 0x1fc22ffc2ab0c96)) (q (w 0x15f43124b9f968e 0x1984442457d8136 0x2a943c787a90622 0x306438d46258fd6) (w 0xbc400f82f28cc3 0xc5417a866c85e7 0x1676017859c85eb 0x20d238dcad51085))) (q (q (w 0x226a56ac8730286 0xcfa5d6c8470286 0xb4c05f42dd85ba 0x2ebe11d884a867f) (w 0x23e25d9c50b1379 0x204a053c31f014e 0x21525dcc38f18de 0xed40d94bbb987a)) (q (w 0xdac1b68b4f04c6 0x30920d9c70d0ec6 0x20447c426b84d6 0x301c33786ab0d76) (w 0x2d3e54a88928103 0x106c20583e90d55 0x6ca5dec8130e72 0x6ce2fb85f503ca)))) (q (q (q (w 0x16a610b85dd0b51 0x17d644680d510e5 0x79a279c4f30815 0x1b344cb8d0f0a42) (w 0x62c10141e79026 0x1d6c3c889608a43 0x4bc34687550ace 0x27123adcde90292)) (q (w 0x37a43ad8961825e 0xc4664475b8d06 0x1d6e3ad856714ba 0x37a44cbc12f0ea9) (w 0x18bc308475b8eb6 0x1a243ad4a5d84aa 0x1eea3adc8cf1012 0x1a3c3ad4b97972e))) (q (q (w 0x2c2658488128eb7 0x1d6c00a82d9183d 0x18c05c84a6978b 0x9458b87e114de) (w 0xb54049806d0312 0x2f14097875b06f2 0x307a537cbc5161e 0x1d6c0c482d50096)) (q (w 0x29be5378233178a 0x209a33cc68f0cf1 0x1eea33cc67914de 0x1eac41e43218642) (w 0x19e63478a6f0cf2 0x29be0c280930679 0x19e6347867915d9 0xb6405d81bf06f1))))) (q (q (q (q (w 0x28462348a1095db 0x250c22d86890c76 0x1d6c33c8683012e 0x9e402583788c77) (w 0x15450880bb14de 0x116c097863b05aa 0x12e3ad8679012e 0x221447a878d104d)) (q (w 0x1ab407380db1482 0x5ac14887b90eba 0x68c61d87eb1026 0x64344845b0076) (w 0xa7c33c86830096 0x112c256875b05b2 0x5342ce41a38d1a 0x1e4446788270f86))) (q (q (w 0x68c4e2839311c6 0x1a0c347868d095a 0x68e3ad812f0cf2 0x1e44467857100a1) (w 0x1d8c4e283930052 0x2e40d187eb0312 0x18c25384ad1216 0x1a3c22d82d906ea)) (q (w 0x1d6c33c8683012e 0x264443a4029825e 0x68e46783090f86 0xcf4119803106f2) (w 0x1540c488e30f22 0x31c04b89c50726 0x2054347868d08b6 0x1541a18aec8523)))) (q (q (q (w 0x25c0c188150726 0x18c58e434388b6 0xa41a18291095a 0x12c00c886b08b6) (w 0x4bc3ad86790d06 0xc40d1827a8053 0x2fc5378633095a 0x1844f388e30f22)) (q (w 0x20544e2839300aa 0x1a24347802905aa 0x31c09780970d1a 0x21ac3ad867908b6) (w 0xa6341804b0032 0x202444981510fd1 0x1562c687588097 0x11e20a8cad510f5))) (q (q (w 0xa4626981a38052 0x133a1a1cbad11ad 0x134c2f443758052 0x112e23380290262) (w 0x112c2b8c53116dd 0x112e4b081a308ce 0x26421fec02907f9 0xff4467459d93aa)) (q (w 0x18ee2568ae087fb 0x224a1fec99707f9 0xa451946798052 0x25c1ae8ab68eb7) (w 0x265c097875b0f1b 0x4bc3c6475b87fa 0xd761ae84a68f1b 0x224a4a1c12f013a)))))) (q (q (q (q (q (w 0x280c0ba8827028e 0x2024014804314c2 0x250c04e802f10aa 0x2e5c44d402f8f1a) (w 0x209c0a3888d1132 0x1a04014875513aa 0x138444d4147825e 0x5d6439881b1132)) (q (w 0x250c01784d1028d 0xbe018878d1012 0x2984569809d13c9 0xff4225802f0882) (w 0x51e1ba802f8eb6 0xc441bac68111d1 0x2b4c4f3880887fb 0xff4268c8350276))) (q (q (w 0x30e4597885487fb 0x13861078365042e 0x1d6e155868711cd 0xbc40e484e106ce) (w 0x1c3437b86ad07fa 0x134412187eb02d6 0x298451b42f1805e 0x7d21b3c44115a6)) (q (w 0x1844038805b0c62 0x1a0422e84a700ba 0x4bc0218ad314c2 0x51c220844b0052) (w 0xc2462f84a683eb 0x2fdc4c8845f00e2 0x21cc2fa8ad314c2 0xa409782f1106e)))) (q (q (q (w 0x238c22184410896 0x1114017836710d6 0x1d9c038c14703ea 0x7d638b816a828f) (w 0x1a1c3408c010cc2 0xbc038868b028e 0x7820a3c27d0052 0x1ce403c8b6b070e)) (q (w 0x17d43ee881314ee 0x31c42258147106e 0x1c41fd81390d16 0x320a0a3c029005e) (w 0x1c40a3886b0efe 0xa40178479005e 0x51e38d88d080e3 0x3e22e862d001d))) (q (q (w 0x26444358099067d 0xc443a1823b001e 0x1d4097867d0686 0x2e4c38180d50e22) (w 0x3e014804f15c2 0x23f403ac03310a9 0x19e415a883d001e 0x10fc21d890b15c2)) (q (w 0xf340a887bd086a 0xbc2258029009e 0x1d9a007c0710832 0x21040078071087a) (w 0x3e0148893005e 0x1c652783991645 0x134c15ac58517ee 0x4bc09c83cd07e6))))) (q (q (q (q (w 0x2fdc26742f18052 0xa4097858500e2 0x233a19fc02f001e 0xcfc23c43678286) (w 0xbc1488029005e 0x6140c18340867f 0x9c58b8033003a 0xad200ec37f0a86)) (q (w 0x1a04345801d14c2 0xbc419f804f0262 0x3c0178029025e 0xbc65958898856b) (w 0x191c15c89d91121 0x369a19fc6190ef2 0x1fac3d4833f014a 0x1d62052c68b0c32))) (q (q (w 0x10c2c284c908d2 0x2eac225858d014a 0x4bc00786811012 0xbc17882b5009e) (w 0xf0461140438052 0xe8c1bf8551164a 0x4bc26985850d02 0x10c15a800f0896)) (q (w 0x11e2021c02f0346 0x10c01480a58d0e 0x1bd42674043805e 0xbc014812f0b0a) (w 0x11e4021c043001e 0xbc1488029005e 0xf8c54b84028523 0x9c345801d162e)))) (w 0x1a040218a611222 0xa4402781310272 0x4bc225802f001e 0xf8052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,26910736390),(2,370242004494155684002153376734995881852945),(6,74962256289190363632361504),(7,14429929505),(8,2535598340524442603861469882122289),(9,20771641892937597656682705808196436000),(11,932345738648887327),(12,1581239),(20,14429986849),(21,824246703410593945),(22,126456119107681),(26,8523238031402942586995),(31,1022416083205062823),(32,106390084357094681826557981),(34,986394433817034909),(37,105563317993505),(39,1008911880251703329),(42,9298276032315267891314),(51,8195034411023809409839277353066528),(52,1139531115805499549),(53,1135043461982617789),(55,41875063343124737692696056433512489110),(56,1013428677844263113),(57,75264635128894884081279129),(58,13892722734),(59,136354878382177),(62,12618117929806504124441),(63,66196436693305054948753439),(64,240188175313561872955598938138),(70,15167873138),(82,136902083854369),(83,4612122903327518466074),(84,9150580471538992431218),(85,702645114417717281),(86,4575283467173063131176),(87,309521584070553915114050027549),(88,37783101264017565820608544),(89,508942495779250208),(90,36574175444396339576037408),(96,1008911879848984609),(102,11437526309087280939033),(107,1013410532143874201),(108,3320675157441081589766),(119,309521583406471142754828648480),(121,114852565094406978030247963),(122,1040432681274720302),(123,96718677800160054363815961),(124,47189460052425859396275059923991371802),(125,6862891440529069260833),(126,61146921975063847792725458119500890152),(127,102816015401074),(129,11806758473767282212896),(130,292766964819165209),(131,1013413282802032797),(133,69519064483545852848431127),(138,76472675437228434505547921),(140,12282405017),(143,27808651527870649867649046),(144,157232310509594),(145,157240296472607),(146,157232243359766),(147,69823546729544850863652978),(148,1080987069696835665),(149,100059920670745),(152,864778000343957537),(153,36573363751632148567212038),(155,8265123215508592926751),(156,864778000075456545),(162,842273746773524594),(163,8855446067260836151329),(168,8265006138415519318049),(170,1008911880117485601),(171,614090802119094952709451423792),(174,118210050646062),(175,4612194978516896579613),(179,57181517660198),(181,432),(182,65289410557456870878118033),(185,120411020517559),(186,623996740285035245162774364224),(187,869298093518168209),(188,8302025743848468324497),(190,9150404799259365212192),(191,65894057930196371574030368),(192,222104838832168),(199,3800263492206267260938),(200,11437526317883373985814),(202,2535600816705977789725482202652727),(205,100616656707630),(209,123159732011041),(210,871575679870109442291643645984),(211,8486344547104082747565),(217,4594454426482128090202614201080816715860148256),(218,9150449837458353037343),(219,102816619053134),(221,12986944724889504055321),(222,66194370657973198062354454),(224,1040455770481967273),(225,8302003200008452776086),(226,9150666051479267647654),(229,777444480735463047443700367400),(231,309521584070576445756839034909),(233,9150422831807736406167),(234,50029926801437),(237,12987016787981905813536),(238,7383589410300383460056998363881504),(240,1013428126947156118),(243,20106541055307373028807192243696033815),(244,136354878718135),(246,131957301805243),(247,83567246057503),(248,72844680538322124993282214),(249,4132561616001103659048),(250,321),(251,138554371571901),(252,8892375593004454764713),(254,6369444173129997105282663248683041),(255,11142342363015744405542),(256,166029477404714),(257,166029477404710),(258,166029410254886),(260,67707889516590669651984416),(268,11142342353119804121105),(269,118209782366374),(271,11806461178465904492561),(273,12618117929805699014681),(276,1040437628540108969),(278,8855477611153751400601),(279,12322934004627232448591),(283,105563317084191),(284,8855473083357954695207),(292,4206118886174890491944),(293,103367400792108542871592982),(294,101167352160422),(295,1117024664419754081),(297,6936818041063652671602),(298,12148170866),(300,113643491678320666228826199),(301,12282388594),(302,12550824050),(304,4206132400272307486760),(306,4612122915974116999197),(307,14020088496554242416693),(309,1040432131384664214),(310,103916131229862),(311,616564265231618840321659682931),(312,9150449855604658192552),(313,309521584070576447957808676896),(314,12987052816778924843040),(319,1116998272919207993),(320,4868253730072292988437552559284250),(321,2398324453952643661847),(322,1396146674501828646),(323,1396146674501828630),(324,1396146674501730326),(325,1396146124410372118),(326,864735114222420015),(327,9150593986729276547159),(329,100615985537169),(337,12322825909438941618199),(344,34456378341592113569161256),(349,136355549855849),(350,1080969473349263407),(353,1085484072322023622),(354,1135030264956944477),(356,1121524412870746278),(357,123707340349597),(358,12550840477),(363,4132561606655254863912),(366,75263159303789047847223432),(367,63473070155292609173970966),(368,1116998273120780440),(369,292764765259038737),(373,19647221536770239666315286),(374,792372901440366748789819834395),(376,9150449838560012861473),(377,1414163272303001611),(378,114859537981668596111482906),(379,517946396431958042),(382,571994192503022884788084400151),(383,842273747042017394),(395,114855701297610190408613948),(400,4612231017210392780829),(401,100949475338879192359239703),(402,37478951172067865624117276),(403,869297544567668850),(404,106115422871725),(407,1139513522210095258),(409,2072672),(414,55616786528941771532173456),(417,9298167925029865488417),(419,1040455773099507878),(420,15053047625036465766440),(421,3210026233040965206047),(422,309521583406471128460841713695),(423,109412682432649),(424,846818694760842776950768074774),(425,9298276019114752237646),(426,5111781304272878963901548773171247),(427,11437373169657520209951),(428,436899194788372509),(430,972895727750733974),(433,279803768724200844554167287857),(435,123149664657439),(436,1441187618913452064),(437,1441187618913386528),(438,1441187618644951072),(439,436899197003243549),(440,1974396),(441,136354474958935),(442,1843324),(443,1035928531287408799),(446,36271058496239748084465688),(457,10671595673),(458,7261360160768925175141195976376392),(459,56826829549478661405584010258208637000),(466,127008022913138),(467,995415378376646854),(468,8855419053355559501905),(471,33853797224876791600390188),(472,63140865400600210088290008187105935388),(475,13577348635934797389872),(476,1040434330542137494),(477,9298140883638609731611),(478,127008157278374),(479,1049459124130234482),(481,9298023790048297885727),(482,127007620407462),(483,1139531116678127770),(484,1040455773166624969),(485,66800678634040638034854036),(486,1008911880251637793),(487,849264650346164774728439889952),(490,9150688560678224183411),(492,351322557410000902),(496,1085494515534741673),(499,614090802119094909275252056096),(503,1139528365683449910),(505,864778000343892001),(506,7708107968795989421022639869624376),(507,15906488523),(508,517290344743233387603466977292448157933625),(509,7600923336367873310753),(511,279803768576604373966018437152),(515,1967619063240940100158586538434586),(516,1504313881341321286),(517,183623811194954),(518,183623811194950),(519,183623744045126),(531,79172421165135),(535,29017319088589939268976656),(536,8265069192108837552161),(537,9298023790046486437952),(540,1121523314097250473),(547,111225640025577860217970735),(548,6936818032816577257612),(552,34759827421229969580310534),(555,123158187483167),(556,846853145309220564802562342919),(557,968380033428308121),(558,118211795902578),(560,120410819158130),(561,7969961801733878521992),(562,120410953375858),(564,14430134386),(565,14698569842),(566,105562780868657),(567,824254950284402785),(569,8523238035801391882410),(571,36272091640011414164799540),(572,123158188507169),(574,64383085321286005657092240),(575,8523328116583991533599),(576,8855486620552029077654),(577,41210611604507597074156980532410581022),(578,111225640025575109828288529),(579,1135043461982658749),(580,1040449725315407986),(581,9150688563978101489821),(582,9003060573691461648498),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(592,11806479192865622130720),(607,85772108046369),(610,120960977199218),(611,127005942538415),(613,136903762043084),(615,105563720744993),(618,1121523315976560841),(620,8523413689382676652207),(621,2535585957496460517389697490157574),(622,14161477815),(623,8486511163792654278743),(625,14832836817),(626,1117015867454570701),(627,8043645194137707954209),(628,307045703955184262902547415072),(633,12322843926036474355739),(635,1558296054712647754),(636,12765664863547799822362),(637,1558296054712582170),(638,1558295504352788506),(639,8154447287109207810198),(654,1837521980522823709),(656,166037463367727),(658,117657945710681),(659,29017651170518961222123548),(660,37480131907821365445066780),(661,37480242601796606584487964),(665,1139531116342476954),(667,120410953302203),(668,121510733349021),(670,36574286124867380446691360),(672,1139531116141191322),(674,104577839343829602439716895),(675,8855364983771751915550),(676,7627097171416228316218063256559649),(677,14315218372491477352488),(678,8486322008206566809616),(679,12987016787981636993041),(681,563013731606028348),(682,7140032177226189398194071995605024),(683,69520318997307479908802602),(684,76472638732920062094139546),(685,12323460986806127427663),(686,1843312),(687,85766269313055),(688,1504258906229702735),(689,86871888109601),(690,123158188458017),(695,945838393240854617),(696,123709756686493),(697,1585320401323098144),(698,1585320401323032608),(699,1585320401054597152),(700,409875400484323407),(701,120410349199534),(702,1035946124077424754),(704,12617998487),(705,279803768687325370805123481632),(711,5608458778880814489624),(715,13208332681419567013961),(716,1040432130981879922),(717,120960977658043),(718,623979815102064580937245974554),(719,941302355738656847),(720,463043377573595013278347870240),(721,15237960912789815353375),(722,36573216069578322816008223),(724,34155991687204313244106783),(729,139100771770525),(731,842273747780182166),(732,127008761110697),(736,124259512541298),(737,1085494518957662409),(741,237499880955974),(742,86447494099215538185011232),(743,11806479192865622130736),(748,14020088496555383291949),(749,4132561606655254822952),(750,15975173128199684227103),(751,792356585258722879859044245536),(752,74054860457265503704383520),(753,1288055334098952214),(754,557139817803616813334603636872),(756,118761685926041),(762,8043645209524696244251),(765,65894353303266140340469810),(767,7626953570371634206016490975977494),(771,916151799441142539984130727986),(772,136355885244595),(773,124808731189362),(774,124258908258418),(775,136354609979506),(776,134154512908402),(777,2147737626),(778,1020099166546597742856454406176),(783,102815746965618),(786,614074479148355678970837401648),(787,62871263855890825760309384),(788,931043344219167655751412547668),(789,503638508511097501599067267999990800597032),(790,136905641074802),(791,136905640812658),(793,1135043461982617715),(794,1135043461982355571),(795,9150593953745940783137),(796,72543814246066556087255072),(797,127008023109721),(801,136355885252797),(802,37783175028475312430604314),(808,1139531114798792861),(811,139100771557490),(813,1932097572630626384),(821,2147737622),(823,53332488683552),(826,990912328840626290),(829,424),(841,26105430022),(842,563003285842837578),(843,26373865478),(844,216057524879400),(845,1008911880117420065),(846,213308745809960),(847,213310893555784),(848,27179171846),(849,27447607302),(850,224853617901608),(851,3449143),(852,3481969),(853,53332488618016),(854,3547451),(855,7504776310391119793763775733227530),(856,9298167939323516395550),(857,3514641),(858,36574175403863393710907425),(859,968376734893449369),(860,4237642536536581450522740695042061408007585844),(861,436884902009831455),(863,710606902395427608525661249562),(864,3514653),(865,8486367044206531452959),(866,3383583),(869,9298140900131283918875),(870,3514655),(871,8043428983966091452445),(872,32989308600346),(873,36270136028414079079350296),(874,11806479192865420607517),(875,50583642456090),(876,3187043),(877,87971601793177),(878,3186983),(880,3186987),(881,261232970529062918),(882,4543799551110257259754182165364767),(883,1974368),(884,11142297321521979711530),(885,3547439),(886,3186995),(888,2892087),(891,3547447),(892,8486488680436113793183),(894,102815008759953),(895,3350841),(896,11806425149670160793647),(897,3416379),(898,517946396499173398),(899,13872496542762679066649),(900,14020088509750865256508),(901,10551929453568162258970),(904,1008911880251736097),(905,8302021240799134081227),(907,3547457),(908,307040867477038960052183597084),(910,916177787583101432530488442964),(911,3285347),(912,220457719136328),(913,222656742391880),(914,224306009833544),(915,3318091),(916,63779392602162),(917,3099404326940615180298),(918,3318099),(919,1040451924875927735),(920,4612231017210795745367),(921,102815948431406),(922,5030631855191235327246594361122848),(923,3481935),(924,3514703),(926,27506272503543844001349638),(927,3187027),(928,562985691509030944),(929,94905288935630121780789279),(931,563013732679770189),(932,12765556771658379026443),(933,12322834916638464802895),(934,116010759012502),(935,3514711),(936,6368961361402918594352950725189678),(937,83566574952471),(938,118208238706845),(939,2332704912893443004169322554933270),(941,123699420667959),(942,3514715),(943,7464233779847732961745848897241160),(944,396364600662482975),(946,101167351980146),(948,76171477216193176596111474),(949,8301958157414907936913),(950,1824024375511933004),(952,114363101438023),(953,968375087236792473),(957,986407080079966322),(958,9150566928848098377817),(960,8080646800015688802418),(963,13652184952592550117426),(964,4132561611054912176172),(968,1135030266030686301),(969,56628540211247),(970,1085494518957400233),(971,3210102802481504583711),(972,563003285842886688),(973,3416435),(974,3449203),(977,846779545021571226),(978,120960977182834),(979,37783396497502685851615297),(981,86871888371745),(982,13651153631026661179442),(983,3449191),(984,1013412731167154326),(985,56628540203050),(986,11806208973589243494429),(987,103366643630194),(989,563016481593065532),(990,8265123235304366096417),(991,1116976274834137143),(993,508960090381549647),(994,103366643654770),(995,9297807598024261525520),(996,420),(997,14161502382),(998,4243215057748501389391),(999,30790016974870),(1002,842274297670320242),(1003,544983387359035417),(1008,56825306493165181198278796),(1011,53801811172330366824841242),(1013,413),(1014,986406526230118514),(1017,702645112874147868),(1018,16375799922),(1019,1504334223447285830),(1020,6288010013253564645046023434280991),(1024,8043645193034236928064),(1027,66528238829624),(1030,416),(1031,93695994163116321169399833),(1033,428),(1034,118210050654367),(1039,15090724729618744729610),(1045,86867928424477),(1048,544999334170386520),(1049,7084369466306188484638),(1052,8043708259925788049435),(1053,8043645194136902647841),(1060,1013431426891849943),(1061,1032495794575179479632694444058),(1062,1117015867454496920),(1063,436884901942657053),(1064,17594266632214),(1065,37783211921949166198521888),(1067,846779545021571229),(1068,120960977428594),(1069,114859759342597481028821024),(1073,963870386419859479),(1083,1139513520800653469),(1089,11806479223652350337056),(1099,309521584070535900715876286496),(1102,124259243876466),(1108,8523287577596651708530),(1111,12323460989013405073487),(1112,8486367051903113371681),(1113,101167351930994),(1115,1288079523354763293),(1116,12987052816778052313120),(1117,36574286205931623916429337),(1123,869295894763380881),(1129,85220272119897),(1134,614090803558089643885612679282),(1138,9150449851753615007760),(1141,846853145309220565352855535686),(1144,53332220182560),(1145,1504253408134668358),(1147,14765744330),(1148,35738154827808),(1149,12323397936965059477583),(1151,9150621011629736509529),(1152,26391433527334),(1153,6789108968389319205000),(1154,3449209),(1155,623996741465770981068261556284),(1156,100954161410918088182521930),(1157,119311441690777),(1158,103916131229846),(1159,436899196801646618),(1161,13872496542763753201752),(1162,8486484160886587252763),(1163,562985691509047338),(1164,118210050842790),(1165,990912328974811250),(1166,3088695),(1167,842273747041992818),(1168,436884901674221593),(1169,32989308665882),(1170,3209985700644520198175),(1171,1121511768352768114),(1172,544971292731113504),(1173,4612194960923368480800),(1174,76473265944736565080514675),(1175,9150666051479267770566),(1176,4543789635498434097596882393235481),(1177,846779546565034098),(1178,544997684231667760),(1179,842273745968218226),(1180,986406526565662834),(1181,8154429267762761384050),(1182,986407080079573106),(1183,3547423),(1184,4575283473772280610860),(1186,409860003831472150),(1187,1040432130981847154),(1188,871582331249567630537861496864),(1189,3579078221850168524829),(1190,544997684231733304),(1191,292766414526455825),(1192,55617339480852335115362330),(1193,8597025012095827361942),(1194,66527433523256),(1195,563003285641101341),(1196,1139531116342124698),(1197,37782510941182860168790047),(1198,1288149344155074591),(1199,1040440377856114857),(1201,124257364795506),(1202,871584749913088801011032358944),(1203,4206100871776381009960),(1204,11843354666614263267366),(1205,508960090113040416),(1206,36574175444400737622622240),(1207,981902930159935638),(1208,986406529719812210),(1209,409863304178303007),(1210,123709622419609),(1211,9150404799263056519191),(1212,1044962122311065775),(1213,103366643867802),(1214,4464621008333423632416),(1215,1139513522008596634),(1216,1135026963334570077),(1217,4612231017210728374301),(1218,3514721),(1219,2892097),(1220,517963990832963606),(1221,29319845736440270149992480),(1222,86322065391674),(1223,508942496047685664),(1224,517946946456313882),(1225,76170370280882236046180384),(1226,1040449725382910154),(1228,5111736710019457214804648511569964),(1229,9150593986731289845789),(1230,3481903),(1231,13872496542763753201720),(1232,123709286916303),(1233,3383607),(1234,846816880043695580120248672326),(1235,2629943),(1236,3449175),(1237,846816881224440323224990384150),(1238,8486488679886492393677),(1239,96718529974000387191210001),(1240,1040432131183337622),(1241,9150593984536427307062),(1242,37783211921949165929889821),(1243,3416445),(1244,9150593972441799458873),(1245,102815075917977),(1246,517964540790104090),(1247,824246153520562329),(1248,120410617790618),(1249,846820508149126327687409426454),(1251,12617969311018801094687),(1252,194069171658822),(1253,28724166703),(1254,3416411),(1255,1085494517078237230),(1256,9298276029012705771609),(1257,1044962120432017583),(1258,1135012671697158205),(1259,7140032177226632345236223594078240),(1261,138548934615101),(1262,96722588789153246367678496),(1263,13208413754460270542886),(1264,1974336),(1265,8265123215508995563547),(1267,14430150809),(1268,544988887400505424),(1269,120410080772283),(1270,35737886392352),(1271,1360219038525284390),(1272,86446239846732509775347738),(1273,563016481593196636),(1274,284755528844466904000152993823),(1275,463919145969901590),(1276,986375740105891990),(1277,130872972157190267312922656),(1278,563003285104230429),(1279,100066162040855),(1280,8486484158686758821927),(1282,106109382369367),(1283,8486511180284925698087),(1284,102816753819802),(1285,102816284000410),(1286,3431468238265322127366),(1287,990912328102273181),(1289,13872496542212319518776),(1290,932347388117860368),(1291,7600923335263932358715),(1292,14020088509751603503133),(1293,13892837422),(1294,8597218666330316988586),(1295,136352327213111),(1296,828762946816860199),(1297,69823436008529866393845783),(1298,11807033205447031390240),(1299,563003285842821152),(1300,277330306866150151540777033775),(1301,10671497262),(1302,4612212999513684181024),(1303,76169927396920719559032864),(1304,120960977617083),(1305,864776900563828769),(1306,11585073225236054728730),(1308,106392593132303104835059741),(1309,15200626076826045120544),(1310,12986944727088460570656),(1311,9298086821201158496334),(1313,8855220860884946976800),(1314,132503030833198),(1315,614085967375191324306421792800),(1316,927842140230508701),(1317,767579045237236939775961128998),(1318,7969961830324536705174),(1320,36574286156377732552253472),(1321,767611684168065468537604784168),(1322,12618090910408166268950),(1323,9298239982621621100591),(1324,36574286124867380379582496),(1325,4464621029226963460152),(1326,136903292002418),(1327,299610809352780439751368302624),(1328,123709622509772),(1329,1116998273120706712),(1330,139098825392161),(1331,13872496542762007986201),(1332,508963388580814865),(1333,4239479217460481894408915371786376),(1334,1035928531555958934),(1336,8117414171977224265882),(1337,1035947775424593999),(1338,4464404825654161514513),(1339,30238650351638),(1340,123707608785049),(1341,1040450824827379878),(1342,120410617782426),(1343,67706930267882242980970543),(1344,130872971774374953070362647),(1345,37783396483980339681173563),(1346,8855220860884947009568),(1347,869297544366366874),(1348,508942496047562769),(1349,3357685767219580567558),(1350,990912328639299788),(1351,35738154893344),(1352,986391685037965471),(1353,9298276029017134923869),(1354,11806461178467179749408),(1356,238046415151126),(1357,1040449725517127830),(1358,4169401058206027399200),(1359,1013413832088191132),(1360,29319845736440270149648410),(1361,96723363845181756778397728),(1362,35738154893360),(1363,8855365002462174257199),(1364,139101106602048),(1365,4464630028179209642009),(1366,69823362131476081516896302),(1367,87421510402081),(1368,104576695600647841765367834),(1369,120410349199511),(1370,1950106471098482719),(1372,981899081869263046),(1373,1013430876934242385),(1374,8486466158589753508040),(1375,36574175444400187866800160),(1376,13577312604388260847633),(1377,62129386946608),(1378,13208413754460270772294),(1379,132506588020919),(1380,2398346976349431128102),(1381,1040455772025577647),(1382,47834259308566),(1383,436897547668365329),(1384,544988887064903712),(1385,123709286916241),(1387,12323393397627210563663),(1388,15827824379233628250182),(1389,12765664862997775466522),(1390,279803768724178326555694850080),(1391,73752592536779443454320793),(1392,127008090284239),(1393,9298276029016866521177),(1394,132503030800430),(1395,7505115550092362133623752429551632),(1396,1842040971433844776),(1397,3210111814629971255306),(1399,871585958248666644077842006032),(1400,1044962122311065646),(1401,614090802119094960401670209566),(1402,100615380738099),(1403,132503232192558),(1404,3221610538),(1405,8486511185786645037089),(1406,19647258430245742634549270),(1407,355810211233259542),(1408,409860005374976022),(1409,76171477175660780352585842),(1410,12618009843415447429145),(1411,27506272508047443628711942),(1412,13825081414),(1413,940872213068901044927098134600),(1414,33853797224871843798065196),(1416,37783101318056363772248104),(1417,51512615428902368443526764086327394335),(1418,11843201539279130247199),(1419,990895282853224588),(1420,544988887400054809),(1421,931039717331005828323848421448),(1422,972895731106177177),(1423,72543592885088743304986653),(1424,9150512907648506642489),(1425,118761685827735),(1426,14497276102),(1427,7626810007714493832351594782195768),(1428,972895730301067417),(1430,292760367212527647),(1432,479164762186153258074321786725239284277274),(1433,1396214294534086678),(1434,12987070831177367224352),(1435,103366643671154),(1436,127008761258150),(1437,4611978784841914384401),(1438,869297543829495962),(1439,8264789916149141086255),(1440,842274846687944858),(1441,8265006121920630620221),(1442,7748434238013682426006),(1443,12987016787981905428497),(1444,101167351988383),(1445,127558852821063),(1446,96718677800186443045756969),(1447,11806780964827048632352),(1448,225331384385924658206475542551),(1449,58030837683970552075911199),(1450,105557143191584),(1451,5756032738067560767504),(1452,126458535796850),(1453,13577366650333038387277),(1454,13577366650333038239821),(1455,74960116079530312219459616),(1456,118761684885527),(1457,990912328370847898),(1458,120960977584332),(1459,1837521980254511180),(1460,130875518249295030963847200),(1462,1589839395187032124),(1464,20106845318691549277119608291326361631),(1465,114852565058365539849044017),(1466,100061396860959),(1467,990912328974418034),(1468,102816619479190),(1469,986388934379675801),(1470,3383355),(1471,12655011423452152913952),(1472,1360122824748253201),(1473,9298262523166928306345),(1474,1044962122311327951),(1475,8486479672687237652682),(1476,56523739202121217682391154),(1477,8302021240248908120221),(1478,995413729243398294),(1479,8523413693231168676015),(1480,11806208973589243486237),(1481,27918860446),(1482,76473708738656327737770163),(1483,5755947167478973161532),(1484,14020088512500852293692),(1485,1842034374364004401),(1486,1288077325875019807),(1487,871585955296764236878052032544),(1488,121510599155912),(1489,127006881923177),(1490,138548934844507),(1491,105563585519647),(1492,9150422813657874776121),(1493,1134993975837728793),(1495,1032479775902142136430881038362),(1496,9150449853955188408377),(1497,995358745675096090),(1498,127008023109787),(1499,1080990919330308294),(1500,56630687948874),(1501,72846340961464289342849070),(1502,53331616178208),(1503,127005875298350),(1504,67707852753721205614714937),(1505,12618090910408166268998),(1508,1540347076943732806),(1509,972895731106570441),(1511,102260688543771),(1513,119859249930267),(1514,103366643867818),(1516,37783396502006285545832488),(1517,106394770266998493036683296),(1518,7626800101776549316084055187292256),(1519,9150593972440189042721),(1520,57128644878783260614418486),(1522,37783396483989687744757812),(1523,299610809242050439560963653672),(1525,103916399558813),(1526,1842004685268148230),(1529,1747432393037717551),(1530,1824007878944710662),(1531,123709890822301),(1532,1819489987075645487),(1533,986403780672577695),(1534,102816485294234),(1536,9150449851754554531870),(1537,1044962122311000233),(1538,9150666030035837517881),(1539,235301998436383),(1543,1040428282691272873),(1544,1135043461982658740),(1546,120410348978335),(1547,96718677800160054364004384),(1554,1040432681274695830),(1555,1040455772025569454),(1557,11806208973588706598929),(1558,9298140911124588765262),(1560,1040455773166624934),(1561,7084234337974791905344),(1562,8523413693780991590574),(1563,12618036865563303231567),(1564,11437499272096421175334),(1565,1044962121573064870),(1567,13872514559911175979064),(1570,1859699),(1571,8486322015906839584791),(1572,846820506821127387566534443087),(1573,8855365002463449587776),(1574,8855274878243026100282),(1577,8523382168583801094294),(1578,123323420671523352985853984),(1579,7600896314770914394139),(1580,8855274911783164182555),(1581,74961333740315296645193758),(1582,1504264404458922058),(1584,8043645190834743615543),(1586,120407261962393),(1592,8855301933380123099169),(1593,8302025738900263403673),(1594,62476251402708055010567876863376916520),(1595,8523364137141049614495),(1596,842274846889312426),(1597,101716571013289),(1598,139100771688618),(1599,100616455323807),(1601,1499200),(1603,12322888959833724805151),(1604,1121523315976298665),(1605,101167352111273),(1606,12349530278),(1608,623994323613987603633131610144),(1610,1117015867252736089),(1612,11437499272096421175318),(1613,871582331471090706600543387680),(1614,7896134288640320413774),(1617,123159664853081),(1618,9298086833846011830353),(1620,27381350499),(1623,9298194954321929101383),(1625,11437373169657520111647),(1627,100616052662429),(1628,2039872),(1631,9150666051479267508390),(1640,986406529988247702),(1650,11807051219837286547504),(1652,8486213926217247629345),(1655,14497276083),(1657,1824026575072108616),(1658,1837537373954220104),(1659,1085494518957334697),(1660,1581152),(1661,9150666051479267631279),(1663,1842038771873669164),(1665,87971601817753),(1668,4132561611054912176177),(1669,1751932692720738310),(1670,123709756661965),(1672,8302030215008878731401),(1674,162181455118376),(1676,131945757810735),(1677,1000367381845531651190460612648),(1681,9150404801458388541468),(1687,100063678832697),(1688,76169411027718040785748122),(1690,96768433111086),(1697,1589870729858646047),(1700,136343804387383),(1710,8855419025868774957083),(1712,138542827675707),(1715,79169199677487),(1719,160950038681620837405351436294),(1720,299606879753503327853501440057),(1721,100615380738087),(1727,37782510950181813489213480),(1733,131947905556559),(1734,131955220553809),(1737,9298275974031285362743),(1740,126455515504777),(1741,138553095626845),(1745,2072688),(1746,9150666051479267893455),(1748,931005871798895159290219675704),(1749,9150593952648576835612),(1754,828762947891486873),(1764,1035946124346056878),(1765,7121285486749087408273),(1766,9150566947541339070491),(1767,9150422813660022513722),(1769,9298275989428407902297),(1770,9298275991627162722397),(1771,9298086840441269624910),(1773,9150593984536695742522),(1781,1581176),(1782,1581180),(1786,1581168),(1789,1040449725517127863),(1794,118210050850999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161405e8d1100dd 0x2b4c031806500b2 0x4bc04989e7094e 0x134c340800f0052) (w 0xd3c0f0401d8346 0xfcc04984630386 0xa409784d3003a 0x142c3dd401d8346)) (q (w 0x11a422f8ad30b0a 0x81c01e402f894e 0x2fdc03883c10bca 0x17c25283070b0a) (w 0x33bc1808309005e 0x1a045d5800f01c2 0x4bc34382f11012 0x7409881390346))) (q (q (w 0xfd4324403d8052 0x1c343d488930087 0x185c40687eb136e 0xf42bf8ad30922) (w 0x14c04f805f04fe 0x33bc1808309005e 0x1a2c00780e111c6 0x2eac097868705e2)) (q (w 0xa409881390d02 0xbe0d1801d1012 0x186425682b9100d 0xb3460880590c22) (w 0xbc530876b00ae 0x1a045d5800f01c2 0x4c434382f11012 0xa400e81390346)))) (q (q (q (w 0x205200ec0291126 0x3e007801d025e 0x11da00ec15b0ea9 0x1914077885b083e) (w 0x144451387990e12 0x20344db890f0622 0x25aa014c7eb0e1a 0x2224625802f95ae)) (q (w 0x204c39c800f111e 0x16610b8b2c807b 0x6042b681df0cd9 0x2f6439185f10be6) (w 0x17c2037c62116b6 0x1bc21589e90cbe 0x1ea415682a50c8e 0x1fac4aa89b70f1e))) (q (q (w 0x209a037c4b5101a 0x11e42b2814f1a06 0x1c609785671126 0x1b4481805b14d5) (w 0xb6411a801500a2 0x1c419c83370312 0x366c0ca4051825e 0x17c28286111186)) (q (w 0xb744738c1100ba 0x40401380c50176 0x54028810d0212 0x21fc474818905b2) (w 0xcac19d83370672 0x3c45a812f0612 0x56038801910d6 0x62416a804706f1))))) (q (q (q (q (w 0x540bb812f004a 0x2e4313402580e2 0x5b4245404789c6 0x62411980470c22) (w 0xa7c16d82d50eae 0x142c0bb801910d6 0x11e3f080c700c6 0x139413d89890c5d)) (q (w 0xf2c05f8189095a 0x230c0448047118e 0x38c030805b1082 0x2c5c3f0887f01b6) (w 0x5dc012806d0892 0x22d40978567002a 0x1c400c886b001e 0x444029812c802b))) (q (q (w 0x1a3447187c30a16 0x159c0078ca3025e 0x1c406d8031114a 0x54404813d1082) (w 0x11e01888a4804b 0x1f0c28585031b35 0xf7c341868d11c6 0x9c06d8031114a)) (q (w 0x1d3c582844d004a 0x328c09e88411026 0x22d42b380151012 0x3c038801910d6) (w 0x54c1c98808802b 0x543f481411082 0x204c203865a802b 0xc409688a5018e)))) (q (q (q (w 0x6443588b5011e 0x31944618513001e 0x5343f481491012 0x209c09787ab00e2) (w 0x22d40388a05002a 0x57c0234015801e 0x1a3434188e311d2 0x961c98827002a)) (q (w 0x238c33f8c651b35 0x54478866f085a 0x9601287e902c6 0x22d458e806308b5) (w 0x12b434488e7096a 0x175c67f8648808f 0x1d7c2f88a2d19ea 0x5447382bb0982))) (q (q (w 0x14623a88e311b2 0x1b5a012c0470049 0x37b2023c85116c2 0x17a422680618f5a) (w 0x21fc121880d0f36 0x1a24473801910d6 0x20343cd806080e3 0x76c3954061889a)) (q (w 0xfb40f287890042 0x1a5402384c1097a 0x1e6451385530cce 0x1a0c4748d9b0c32) (w 0x18411d80451186 0x210400a85e9089a 0x1d8c34488e7004a 0x11603887eb0f72)))))) (q (q (q (q (q (w 0x2c445f282ad0c91 0x148c26084bd1616 0x18644ab89fd1432 0x1fac3dc87a9002a) (w 0x1a0c47485230642 0x644358045104e 0x2292022c68911ce 0x238c116806192d6)) (q (w 0x12b43468c45002a 0x18646f64071808a 0x236434688e31062 0x12b434488e700e2) (w 0x17046cd4045808a 0x76a038c0150cde 0x162c1ca842300a2 0x130425e869f0db2))) (q (q (w 0x54474807116b6 0x1634473849310d6 0x1e3c3b182bb11c6 0x1f243d787eb0f52) (w 0x11400c868311b2 0x79a028c6890d1a 0x1fac3b18945147a 0x230c049893c80e3)) (q (w 0x130457088a500e2 0x644358015095a 0x1a2447380251082 0x1c643f8051008a) (w 0x265448583dd12b9 0x25ac20c88a515c2 0x210400a807111e2 0x1b3443f8051004a)))) (q (q (q (w 0x182038cdf51026 0x24c49e8a9b095a 0x1a34471801508ca 0x2142030c051008a) (w 0x1ce428784f303ce 0x108c40984c10d56 0x238c00a88a512d6 0x32c5438826811f)) (q (w 0x23742268aa1018e 0x12b434680151536 0x1dbc49f812315c2 0x1a0c2568d9b0ae6) (w 0x184461808f15c2 0x11402880710d1a 0x21ac00a868911ce 0x11601288410032))) (q (q (w 0x23a459a8ab50edd 0x22d446180150d06 0x210400c886b008a 0x11445a8a05004a) (w 0x18621186aa80a3 0x1bec18a85d90e41 0x99a038c2c10da6 0x12bc259807104c6)) (q (w 0xa2c13a8573035a 0x26dc35387631932 0x90c36386c90d8a 0x23a41ad80a3173a) (w 0x22d4044887f0d06 0x21ac0128841008a 0x2492038c0150032 0x21ac43f80150486))))) (q (q (q (q (w 0x22d401288410032 0xeac2bb408f808a 0x147c67a8b67093a 0x2c502849c813f) (w 0x21ac02288b50112 0x28e01288410032 0x28d418a83130d49 0x6b404f80a317da)) (q (w 0x1a9c4d487630516 0x1b1c36486c50e06 0x23a4038808f173a 0x5443f82430d06) (w 0x21ac02288b50112 0x1c601288410032 0x239c538850b04e9 0x5bc344832b01ca))) (q (q (w 0x1c402288b5002a 0x28e4413408f80a2 0x1c2c3628763011e 0x6443588b5002a) (w 0x1a0c47480251082 0x186452c408f808a 0x5425a866e813f 0x28e6f58045116a)) (q (w 0x209c0b7832b14e1 0x31c051850b0a46 0x1c434188e9011e 0x1b6036811280e3) (w 0x148c413850b0f49 0x1c66f6805100e2 0x1c2c047c0c70379 0x15cc028876f127e)))) (q (q (q (w 0x21ac0448071002a 0x22d401288410032 0x11445a8a05008a 0x119c04e84a6804b) (w 0x2ddc2f087f4808b 0x1bdc599861080a3 0x15cc52c876f0c2e 0x543cc8dec80e3)) (q (w 0x202434488e70986 0x18643d240a3804a 0x1ea42b987070a16 0x1a0c47487eb0ec6) (w 0x21ac00a80a31186 0x1a2447384c30032 0x28e41380251012 0x130c00a89571bd9))) (q (q (w 0x2024051868911ce 0x18641b84025804a 0x25042f88da28147 0x1e3c31f861911d2) (w 0x15a425e84c10fd6 0x30e42c985888173 0x147428783250e3a 0x1a9439687230eee)) (q (w 0x2d8430240bd8302 0x35fc05e823f050e 0x1ea405c86490362 0x1bdc406879b0fd6) (w 0x12f426084ad02d6 0x12d445a80251126 0x2c2c1b840b983be 0x2f632485ef11c6))))))) (q (q (q (q (q (q (w 0x18741b180a311c5 0x2a3c05c86ab017a 0x130425e8893144a 0x1ea4386827d004a) (w 0x28e31e87eb0f72 0x215205cc0890515 0xa7c54740bd8652 0x3be21c8854817f)) (q (w 0x225a080ca551191 0x198c54741098622 0x43615c866f100e 0x4f65c4833104a5) (w 0x1cf43518ca90b2d 0x26a42ff849a8293 0x2b620a6c9050d4e 0x1f3a0a7cc0713ea))) (q (q (w 0x35fc082415384fe 0x2f0c1d5839682bf 0x204c33788f10e9e 0x4840108bb882c7) (w 0x23cc20f8c3708a2 0x21c49f89a90e6e 0x1f2433d866f11e2 0x5b61c789f702d6)) (q (w 0x47a0b7c35f0ea1 0x534080411f8196 0x26a44d581019352 0x6566228cfa82ef) (w 0x30e20d1cabf1189 0x6b62d7864d123a 0x210a0d8c423190d 0x20dc4228c0112da)))) (q (q (q (w 0x69e11381a68387 0x786451896b11b5 0x224a0f3c42b11e1 0x5bc250420780b2) (w 0x1c0c3f5870d0e82 0x89e495816f901a 0x12b408e8bb30b09 0x1d3c0978bc3159a)) (q (w 0x80a116c4531026 0x2243354233842a 0x233c3c886aa846b 0x366c05842678252) (w 0x1c42d1876284f7 0xeac0058a0c80e3 0x12744e382890aee 0x147c06889a3130a))) (q (q (w 0x2bf43868715079e 0xaac1888c1714be 0x21a4274886e8017 0x1be2d8806e850f) (w 0x74e0e9825b1361 0x5aa148cabf11cd 0x22400542a596d2 0x224c473886b10fe)) (q (w 0x9d2005c84106e6 0x38c5a242ad96da 0x38e235825b0122 0xdac1b4822511c9) (w 0x76c13a88aa856b 0xb5668a8a528583 0x80a16cc23b0509 0x29440cc42db9a32))))) (q (q (q (q (w 0x1b7c2df861b0616 0x1a5c3c2872517e6 0x84c00386a30d26 0xf6c004840e85bb) (w 0xbbc68d87270d42 0x184a004c2dd040a 0x230c08d8479179e 0x6ac16a42dd8d16)) (q (w 0x131c0e9820c85df 0x1ef20e9c2310342 0x22d2106c11b0d16 0x62c0d642318c76) (w 0x2b846188b85095a 0x46c3458430835b 0x54634581508627 0x239a18ac0791361))) (q (q (w 0x16442a4321816a 0x89421686148653 0x12b45708dda866f 0x12d457088b48673) (w 0x65442a433b895a 0xcfe34088ee832b 0x22145d8896d10f5 0x106411643418672)) (q (w 0x5ac49f8124869f 0x26441b087ce86c7 0x25cc43f43618486 0x2afc46743799186) (w 0xde61bc8892872b 0x1d0c11d80911361 0x1ab409d880911d2 0x21fc22b868102d6)))) (q (q (q (w 0x35cc672439786f2 0x494340820300f2 0x115c1cb8855042e 0x1c5c375893f11c6) (w 0xb7443f80d502d6 0x21fa16ec8c306f2 0x22d443580891602 0x230c1bc82dd001e)) (q (w 0x12e4258842e85bb 0xe5e01987da86f3 0x2216ec2dd1125 0x19ac409873901a2) (w 0x844109816b0dd6 0x2645c8bbd0c26 0xe8e20d851f0ae9 0x20644ea85230f75))) (q (q (w 0x2445643c1910e 0x176a004c7eb0ec6 0x220c3dd86690a3e 0x84400483110c32) (w 0x1bac38b82ed0426 0x263f587b902d6 0x220c3dd81f30cd1 0x84446b83110c32)) (q (w 0x1c5c17680090426 0x1fac3dc816b0dd6 0x12b40b98dda8013 0x1d04494887082e7) (w 0x2e4c3cd800883e7 0x2d2004c11b0c26 0x88416a43cb8846 0x81216ac30d0616)))))) (q (q (q (q (q (w 0x152a0ccc199003e 0x84c1088b711a16 0x19ac3098b53010e 0xf3e25a896b096a) (w 0x1cfc67983ab11d5 0x1d3c28d8bf317f2 0x301c3a0834d0566 0x12d41888ad10d76)) (q (w 0x536044814c87b7 0x31d21f9c2ab05d5 0x1eec2e642418482 0x46c40986cd11ce) (w 0xfd6285867f13aa 0x21d443d80611101 0x31640ed882280c3 0xff608d86130192))) (q (q (w 0x207462b8a170101 0x2df43b183fd1142 0x142c1fa80610236 0xff603c866a87eb) (w 0x9d446744038952 0x22d43f5876311ce 0x2ca2203cc450b86 0x2154648896509ae)) (q (w 0x23b220dc39d1596 0x233c160c2750582 0x1fac3b1841b116a 0x14e420382a5188a) (w 0x142c16e83f50a76 0x221fac11b08f2 0x5cc33740098b22 0x5cc58d440790f6)))) (q (q (q (w 0x16442038cf30f06 0x1fac3d4861910f6 0x301c4c288b9110a 0x21d4442887b110e) (w 0x1d320b9c67f0bce 0x31c28284078946 0x31143098acb08de 0x140c1e8840e8837)) (q (w 0x31c1c384071142 0x184c56581a10836 0x13b4473800910aa 0xfd4622867f0bce) (w 0x106e409873905ba 0x207c20fcb6718a9 0x23d430983a301a2 0x1fac3b188ab11aa))) (q (q (w 0x2b2a215c8130d9a 0x10ac00488550742 0x179c276841b116a 0xb740b98c450cfe) (w 0x241bf8b648013 0x2a8a004c3f505ba 0x243f5870d0cfe 0x21ec1e588808013)) (q (w 0x34645a9417390ea 0x215447381730797 0x5ce0048c4519f6 0xc6628e83191735) (w 0x14a44c683e516c5 0x8846bf83191032 0x22e44948a9508ea 0x220442e863900c2))))) (q (q (q (q (w 0x1c34276887510f6 0x184a030c7eb0ec6 0x2140d5869d1a16 0xbac61c830d0616) (w 0x21b46028929152a 0x1f2435387eb0e1a 0x100c1c3840c8357 0x12b421188130e72)) (q (w 0x25ac25a88b512d6 0x90c16a43198356 0x218439a86bb06da 0x1fac38683191642) (w 0x16440d587c90d4e 0x90c16a8a948633 0x219c4dc897d1252 0x239c03081ab0632))) (q (q (w 0x1fac3e4870d0d4e 0xb742c8800902e6 0x224382400987ea 0x22030c86b1372) (w 0x26449811b08f2 0x191c33483b31a11 0xc4430c87410a36 0x1fac3dc87a911d2)) (q (w 0x2f24281417387d6 0x184c26c8387018e 0x6ae409874f1596 0x2b4413a867f02e5) (w 0x1fac3b185e7096a 0x1cbc45a88e710fe 0x5ce46782dd0012 0x25540ef861d075d)))) (q (q (q (w 0x23c44948a95100e 0x21ec19c885d1762 0xaac0d642d58b22 0x53443541ad90d6) (w 0x31140d688b5096a 0x6b445a80610f92 0x5ac38b817305aa 0x2462285e711ce)) (q (w 0x85c5a9887e80c3 0x33ec0b9c8e310aa 0x22020d6cc4500c2 0xcc19442d58682) (w 0x53443683370fb2 0xc663f587c9096a 0x219c4dc824306ad 0x6b416a88e70632))) (q (q (w 0x369445a87c90d4e 0x11e40048c4500c2 0x37ea004c8930236 0x31c5bb406188ca) (w 0x6b633788510a16 0x329216ac0090749 0xa7c35d8ad10622 0x74e26381d30cfe)) (q (w 0x19fc1e783db1159 0x13b42c881d310aa 0x22d443f800905ba 0x74e46788e705aa) (w 0x14140de860b0629 0x19bc309850b018e 0xe9445a84b505ab 0x362c03f431599f6)))))))) (q (q (q (q (q (q (q (w 0x1e9218cc8a500ff 0x119418c43298a76 0x22d41e788a48633 0x164418a88550632) (w 0x21fc473800905ba 0x46c23c88cf03a6 0x12b4586895483a7 0x261449e88ad1172)) (q (w 0x77c03c83110616 0x7cc17586bb180e 0x164433f886b0556 0x2241f941df8bce) (w 0xa920f9c8b510d6 0x2c474431583a6 0x21fc0ef88b50cfe 0x239c00482dd0236))) (q (q (w 0x1fb445a400b83a6 0x2e00588ce83bf 0x31c4b683290501 0x1e449e87ed095a) (w 0x7cc43582ab05d6 0x239c00482dd10fe 0x233c18a800b03a6 0x116438081968017)) (q (w 0x2e6c34e87450dba 0x1c34552821d0442 0x74e409874f0fd6 0x2e08d84790015) (w 0x23a2047c08f10a1 0xa7c263885507b6 0x128423d871883e7 0x7cc40389551722)))) (q (q (q (w 0x19bc38683eb0cfe 0x12d427687eb15a2 0xb7403088b510fe 0x24473800b119e) (w 0x30942ee885483e7 0x25b44ee829f06be 0x1fac386816b1102 0x22d425a808f00f2)) (q (w 0xb540d5408f80c2 0x21520d5c66f0a16 0x12d404781ab0796 0x2c16e8061116a) (w 0x233c0f988e70012 0x13c071871080c3 0xb74004811b00c2 0x2a6c03c82de80c3))) (q (q (w 0x21ac23284ad0556 0x2ed4028408f95c2 0x2b8423284ad1536 0x12d4038827480a3) (w 0x1e944ea40718112 0x1412071c08915fa 0xaac07180c708d6 0x14445a80710a16)) (q (w 0x2c33f886b0556 0xb7400488e700c2 0x1bc41444051919e 0x30ec285818b0ae6) (w 0x1e45da83bf16ee 0x119425682ab1536 0x21aa038cae110d6 0x2afc47140e380c2))))) (q (q (q (q (w 0x2c03888b501c6 0xb7400488e700c2 0x46c23c88cf00a2 0x12ac03c81ac8013) (w 0x2b841cf8465095a 0x2600488928017 0x16444040518d16 0x4846b782ec80c3)) (q (w 0x38e340800880e3 0x1840908d1905d9 0x1bac0288cfb10aa 0x204c0b5870d0d9a) (w 0x1464498c450fd6 0x14b42978849024d 0x277462c861280c3 0x1c3408d853113aa))) (q (q (w 0xff44d841278fd6 0x33ec06385050c16 0x1a2c09381730c26 0xb74028800901c6) (w 0x1bac16d40519126 0x16e465f412782d6 0x33ec42a81270316 0x243458893188a)) (q (w 0x133c29887a4824f 0x2416e81270236 0x24ac474405180a2 0x5ce21e87e8824f) (w 0x38e02880e30549 0x2b8403087131235 0x1c343d4804280c3 0x268c30c8311136e)))) (q (q (q (w 0x21fc64c88e90de6 0x2246a488e311ce 0x144435800f116a 0x2407186810d16) (w 0xc440e941ab9126 0x22d41fd8c710fe2 0x2e0c2e841ad801e 0xe1c22685ab0c22)) (q (w 0x12b41de8761138e 0x8f40d68ad31716 0x8ec659818b10fe 0x1f243e7874f0d4e) (w 0x13b42c886751026 0x1a046a4813f0112 0x46c26785310d16 0x3c45a886b0356))) (q (q (w 0xb7400480e3025e 0x5cc2c241ad80a2 0x4bc08d84cf0a62 0x6b4071813f0012) (w 0x614608417385ba 0x16ac22685d10c22 0x62c53d847f138e 0x1d3c353823b1966)) (q (w 0x22440987c90f9e 0x35240d68173095a 0x21ac0d5868b0d02 0x144071800f116a) (w 0x1d7a004c8930012 0x25ac0ed88b9097a 0x19fc12740518846 0x28c4b640e38012)))))) (q (q (q (q (q (w 0x239c471886b0556 0x28e467867f01c6 0x2c2a071c2d70cd1 0x289c3cc84bd0982) (w 0x5ce3f587b90a22 0x23a20d5c7731169 0xadc07141ad8146 0x2a3c3dc851f0566)) (q (w 0xc443f58741069a 0x6b447386190bce 0x4c47140e390fe 0x239c30c88830cd2) (w 0xc443a084a1035e 0x1fac38687b911d2 0x233c051887f01c6 0x2b2051c68b0027))) (q (q (w 0xd7c1db85f703ca 0x2b62d882b3056e 0x4e47486810025 0x11344ef8a210f59) (w 0x26459484a7070e 0x175c0c0876d116a 0x2ec45d482b70baa 0x19243d38883053e)) (q (w 0x1c343d487af0f3a 0x1fac3e485b1095a 0x186443e88811062 0x8ec3b681aa81c7) (w 0x17ac0c081cb0c8e 0x78c18888db1256 0x8ec63a81aa835b 0x24ac48981cb08ea)))) (q (q (q (w 0x1ea443581ad0bb6 0xa7c0d7816b0d5a 0xfc454782b30556 0x1ee433481e30f76) (w 0x239c30c83110fd6 0x2a3c15c88090e82 0x28c47380e30622 0x4e44980130012)) (q (w 0x2ca051c4f303b5 0x21d2056c98f015a 0xf1c285855903b6 0x12b46ed8b770ef6) (w 0x221c442856709d2 0x38c340887a81c7 0x1fac3b1867f1102 0x4c004888710fa))) (q (q (w 0x6ae34588cc81c7 0x2ddc0d6c53500a9 0xb443841cb88ca 0x22d457181bd0112) (w 0xb606385670396 0x20bc016868b11ad 0x38c47380c90cfe 0x240098bd3018e)) (q (w 0x12b43c0881c805b 0x142c414866f03b6 0x11945bb89590a66 0xa6a0e5c7eb0ec6) (w 0xa1c60241d388de 0xacc038885503a6 0x14a423d8807053e 0x141422684990756))))) (q (q (q (q (w 0xfac03c8089010e 0x2b4413a81bd0a16 0x13b40e588b5096a 0x1fac3b1870d0192) (w 0x1bac409874f0d9a 0x31c07188e702d6 0xb4004801317a6 0x24c3f640718666)) (q (w 0x159c2748ae313a2 0xe120dec8ef11c2 0x2ee445683dd18e6 0x22d403e881102e2) (w 0x2ddc226846107a2 0x235c29885050a0e 0x1c4470882f037a 0x239c409874f005a))) (q (q (w 0x245e980e30192 0x77a016c0c70026 0x2332038c0790112 0xa7c4a8407d8d02) (w 0xb6016861281c7 0x200a071c0e3151d 0x35446482b91166 0x1fac38684a1053e)) (q (w 0x4c43f831101c6 0x12b40234171805a 0xa920dec5110f32 0x5c6016865d02e2) (w 0x2a3a0d6c1ad1059 0x2640d688090572 0x31c23287ed16ee 0x245c0eb81808133)))) (q (q (q (w 0xc35086ef048e 0x1d040d7866b010e 0x9f41888a8f0566 0x26447388b501a2) (w 0x24188865d0192 0xb443f81710026 0x6bc12f82b08007 0x1d0454789230da2)) (q (w 0x9f443f83110006 0x2d62001c02d0026 0x26600981710012 0x1a9c18e819104c1) (w 0x2243e48a8f0f9e 0x4c0168099116a 0x2174004887d110a 0x21aa009c0031762))) (q (q (w 0x1fac38688e7182e 0xe01680030026 0x2932009c6bf0241 0xc449402d9216) (w 0x92c04381328007 0x204c3a787cd071e 0x3261b380028133 0x4ce46f824b1191)) (q (w 0x92c43c83110761 0x4cc25c84b1122a 0x20e44e186810d96 0x4d445a811b023a) (w 0x1d3c3f587b90286 0x167a0b8c00f1026 0x26f43e6822d08ea 0x237c46488ab071e))))))) (q (q (q (q (q (q (w 0x23620c0c00f116a 0x12c41fc41918012 0x267c0d7c4b9035b 0x232c30c81cb9062) (w 0x26434588c50d02 0x1ea43c788b50322 0x60400787eb0f72 0x2400180c902e2)) (q (w 0x1e9c5a6824083a7 0x22b43d685150b62 0x114c4de88a7147e 0x227c45183130d02) (w 0x5c40c081d310ea 0x1ea438680c9116a 0x3c3e4879d0fd6 0x1cc20b8c0090006))) (q (q (w 0x1b2c11682030b2a 0x2154340843d042e 0xe5c3ed88791102 0x4fc00788b502a2) (w 0x17541bc41d38236 0x186433488310a92 0x16c436581df8622 0x35434588c50d02)) (q (w 0x22d448a8dcd03a6 0x1e3c0648143027e 0x1bac3f587b90f52 0xc007800902d6) (w 0x2af20e9c171080a 0x10f428583d118e6 0x23243f789bd15b6 0x22d4097811b05e2)))) (q (q (q (w 0x78e00788130eba 0x10f456d87710459 0x3c45a86c31182 0x10f45c3817883cb) (w 0x16120f9c7db0ff6 0x46c09c843d170e 0x152211ec00f025e 0x10f463887c70b62)) (q (w 0x31cc3458abd0832 0x4bc08d8681047a 0x142c1e8813f001e 0x3c45a89bd15b6) (w 0x1d743f587a90f1e 0x77c465423d9026 0x1a2c46286810b62 0x78c0f2823d10f2))) (q (q (w 0x1d740b8840503a6 0x204c3c787a90f72 0x2400788b50fd6 0x3240018143027e) (w 0x3c5dc88b482e3 0x2b3425c8b5083a7 0x14540e984ef186e 0x22d41c788130e9e)) (q (w 0x1db431441df801e 0x1b5c27d844f07a6 0x204c3ae87eb0f52 0x78e38f87a10eea) (w 0x74c3b684ef186d 0x1ce43ba81e311e6 0x22d41c788130e9e 0x125409241d3801e))))) (q (q (q (q (w 0x197c1b283b683c7 0x1ad20f2c913129a 0x8f600788b50972 0x10e15986230085) (w 0x191c1b2865f0be5 0x1ae425c85bb12aa 0x1f9c28b85150086 0x1ab418887430476)) (q (w 0x1c343c787a90f72 0x1fac0b588e111b6 0x230403e868b122a 0x3c45a887d11be) (w 0xc0b881430012 0x13d424f42418192 0x63a123c38f1772 0x80c31285d70566))) (q (q (w 0xe5c42a8217088e 0x16c436582471072 0x34c0a888810d02 0x4fc45a811d01aa) (w 0x1e3c12080c90236 0x1bac409874f0fd6 0x239c001800f02d6 0x21c0a4856082a3)) (q (w 0x204c39c89f707ae 0x3c45a87c90f5e 0x2b140e9858a8293 0x16c434088ad195e) (w 0x1ebc00788b5067e 0x2ebc3a141d38f92 0x22040ef82478622 0x1ab408d8b93114e)))) (q (q (q (w 0x54434581d302d6 0x5c4064824111ce 0x52212fc0090006 0x1b3400788b503c6) (w 0x204c3ae84fb0dae 0x52412388748293 0x5ac356811b1726 0x239c0a8868b03a6)) (q (w 0xc0b880c90482 0x10c35c41498012 0x79443a84b90622 0x52428b851503be) (w 0x1ea43c7870d116a 0x1a2c0e987eb0f72 0x97c0b880c902a2 0xc007824111ce))) (q (q (w 0xdd406441498012 0x7cc29f805483a7 0x12e43b0896680ab 0x2a0c17a8043071a) (w 0x1541888b4d0e86 0x1b5c27d844d07a2 0x1fac3dc87a90e1a 0x5ac35688130eba)) (q (w 0x197c2a440558cba 0x79425c842f0be2 0x22d402a85170a2a 0x1e3c0a1813b027e) (w 0x101400787eb0f52 0x5240e988e30b62 0x133c47381510d16 0x904064811b02e2)))))) (q (q (q (q (q (w 0x149a02ac0090006 0x2d744fb8a830962 0x1e3c00788b5047a 0x63a0a4c5b10fd6) (w 0x85c22382030bae 0x52441c803310aa 0x4d408d811d01a2 0x5ac375878f0286)) (q (w 0x1ee443c83110086 0x232c3f5870d0f52 0x11d40f240d18d02 0x8f45ae8a830a4e) (w 0x16c43f587a90f1e 0x27c403c8a6c8293 0x52444f8033024a 0xc4406889230476))) (q (q (w 0x20ec46286811196 0x15443c88c90d16 0x2400788130d9a 0xc08d8143026a) (w 0x23da019c2410192 0x22ac2988bb907a2 0xcc45a88df036a 0x3240048003001e)) (q (w 0x8f40d6883080ab 0x1ea43c788811b52 0x3c45a87eb0f72 0x3440a488e281a3) (w 0x4d434584ed0286 0x2401980030192 0x64402a81d30c32 0x12e42588b1081a3)))) (q (q (q (w 0x267c41887a70566 0x229c43a8b4d0b62 0x22d430c819101a2 0x3c3f587a90e1a) (w 0x74c00180c90d16 0x12b45c540d180aa 0x1134230849b15a6 0x4bc063811d0a0a)) (q (w 0x526298800f116a 0x259c14f821d0b9d 0x1e462380890532 0x524491823b06c6) (w 0x236c1888b4d0086 0x1c3445a887d0d86 0x1d3c3f587b90f52 0x1a2c004800f1026))) (q (q (w 0x74c0018135104e 0x32401980d100aa 0x113461b40558236 0xf445c58501095a) (w 0x4bc2b08bb90832 0x1d3c39c800f116a 0x15445285311026 0xc0648135104e)) (q (w 0x26b44ba40558066 0x33a4068c43d02f2 0x209c298800f0d86 0x20420a4c11b026a) (w 0x3c34087f101a2 0x25d2068c8270a62 0xbc43f781791a1a 0x244c40541518a62))))) (q (q (q (q (w 0x2e2c4d684ad12ea 0x54430c87e9087a 0x1fac3d4812f01a2 0x5243d28827001e) (w 0x209c298868b00aa 0x4fc004811b0192 0xcc001813b026a 0xce34280039126)) (q (w 0x21d202ac22106d9 0xeb420640c9989a 0x4ee0fa89dc81a3 0x354211802911dd) (w 0xa61d480c9114a 0x23a202ac2a700a9 0x230c33e8029144e 0xa646780030066))) (q (q (w 0x20a206ac1bd11d1 0x142c29d8c590026 0x24fc09140138236 0x1034256873b094e) (w 0x101c4718423153a 0x31140d08acb070e 0x52620385ac8247 0x16a20a8c03311c5)) (q (w 0x48c42a81510846 0x1032091c0330b5e 0x85c2ee873b1696 0x25e442a88e30846) (w 0x48e0198123188a 0xe8c0438bed083d 0x27720a8c8ef0cd6 0x1c3433e81511ac2)))) (q (q (q (w 0x22d430987eb0ec6 0xcc43f80030246 0x1a1403f4123914a 0x5c6001807f88ca) (w 0x274a0bcc655098d 0x238a0bcc1790742 0x5e40c8c85500b2 0x48c0b880030d0a)) (q (w 0x27240ed41718052 0x5e628588e30846 0xe1c0bc846b1519 0x6442e3837f13a6) (w 0x48c001868502e2 0x5b2091c8a50052 0xb44645416d96ce 0x238c211802e82e3))) (q (q (w 0x204c39c866b00f2 0xc8c335402f8066 0x236c0bcc8130e72 0x21c5f6816c8323) (w 0x1b345de866b0242 0xbc45a81911026 0x2294091803310fe 0xbc03f8028805f)) (q (w 0xa8c4b5402f8006 0x1ce444080c90cd6 0x4c28340339026 0x2424063815107a2) (w 0x1fac3b181790242 0xcc40987390d9a 0x1a14091802f116a 0x233c45280030052))))))))) (q (q (q (q (q (q (q (q (w 0xa60b788e88027 0x1fac3c781b311f1 0x11d40af837c805f 0x15dc59a83a88067) (w 0x9601288ce80ff 0x2e8c4aa40c98d1e 0x5446741238316 0x54629d8a64802b)) (q (w 0x22d20afc4c103cd 0x1b8a037c00f00de 0x1ecc3c9801f03ae 0x2c8c016416d810a) (w 0xb61c283991216 0x261433782750461 0x18640b9416f9026 0x5e628584c482e7))) (q (q (w 0x1aaa0c8c4b512d5 0x23ba0d0c5470d62 0x2a4c25a807f12d6 0x82203fc2c1185a) (w 0xabc40741ad9b9e 0x23fa0d9c8c91006 0x255a0dac4ad15c2 0x74e44388191b9e)) (q (w 0x1f6c43a8dcf159d 0x31243ff41d78ff6 0x6d464a41df960a 0x78e25d8aaa836b) (w 0x74201dc1fb0075 0x82c42a41d183f6 0x6760ce885483cb 0xda0f3c22b10a9)))) (q (q (q (w 0x7ec3e5403783f6 0x7d60fd8c2683e7 0x2152105c1fb1869 0x31ec42a4221981e) (w 0xfe01f88548457 0x2152118cc7710a9 0x33dc42a424198f2 0x97e0fd8dc8848f)) (q (w 0x3662140c1fb06ed 0x94c42a428783f6 0xa8e644885484a7 0x3fa152c1fb1415) (w 0x287442a40ff83f6 0xac60fd8a6c854f 0x2152160c1fb0af5 0x300c42a42d187c2))) (q (q (w 0x7c60f8885485ab 0x215216bc1fb1509 0x7ec52141c18382 0xb7e5c7885485bb) (w 0x2152175c94710a9 0x11cc42a42ed8772 0xbd617e885485e3 0x21520d3c1a710a9)) (q (w 0x4f442a4035806a 0x7ee0fd8a48827b 0x21520fcc1f910a9 0x8a442a42fd8b32) (w 0x9ae13588548453 0x22d20b8c17110a9 0x142c3e14315801e 0x48e1c381228633))))) (q (q (q (q (w 0x185c24d844d0c21 0x1f5c53380830476 0x1fac3d488b50a4a 0x20e40488130e9e) (w 0x1e4a191cd030d35 0x1e45574329842e 0x6860d0883c8667 0x226c6258a271119)) (q (w 0x223c1178894866f 0xd064098739062a 0xd361b489a706ad 0x211441e84b50385) (w 0x223425a81628387 0x23221b2c899111e 0x64444441a38346 0x64644c888f112a))) (q (q (w 0x30e4186830b05dd 0x5ac37b8a8f13da 0xc3417942ef8486 0x65c36f86970d32) (w 0x22c2de861d1496 0x255440387030dee 0x3245c9816b0f9e 0x1a04423408b8486)) (q (w 0x22c3cd84950f5a 0x20cc18a8b930f9e 0x90c064883704fa 0x1b3c410408b906a) (w 0x252c0b78c4a832f 0x32440d888d1002 0xd9e10b85f285e7 0x223a1b6c4530f2d)))) (q (q (q (w 0xa843154337866e 0xdd6059898f00aa 0x224a068c0d10e49 0xc42043778192) (w 0x19f41bec0c906f3 0xe340148892871b 0xdda1c6c0c910fe 0x11e41c640298052)) (q (w 0x14446c438d8192 0x233c47188e7114a 0x1463f5878f0ec6 0xe3450d83978cba) (w 0x37c2ce43998cfa 0xa206fc0c9018e 0x30521ccc87f0732 0x4a445743a5825e))) (q (q (w 0x204c39c88a51456 0xe6450d83a5001e 0xe66340838d871a 0x239a1d2c87f0052) (w 0xeae3f5870d152a 0x210451584270ab5 0x1ce406480031186 0xde21d7c00f1026)) (q (w 0x286c1bcc0c90d0e 0x326406f83328767 0xc6a4884101bf 0x21fc449816b0dee) (w 0xe6606483a50732 0x229446c8a690fd1 0xe621dcc8e3076f 0xeba1ccc38d0d0e)))))) (q (q (q (q (q (w 0xe341d988a50d0e 0xe361d2839911c6 0xe34471832911b1 0xe4c416438d86ee) (w 0xeac3df8c01061e 0xaac13e80c90012 0x21fc33e859105de 0x54177c377071a)) (q (w 0x2404588448733 0x3241cc867d067e 0xbbc32e838d0b22 0x4bc19180c0867f) (w 0x65a191ca2b0183 0xc5409781b31a06 0x6ce09786da832f 0xd8456d80230d5d))) (q (q (w 0xc54409875d05ee 0x54a011c7c90f3a 0x8c06383330366 0x5ac37b827d032e) (w 0x1a0419140238486 0x54e17780c9067e 0xa60a9802910fd 0x22c4214197802a)) (q (w 0x16440648009108a 0x1a1c0cb8029071a 0x3241914009832e 0x352406f80228117) (w 0x1bdc1c685910192 0x241bb8a2b02d6 0x1a1c0a9887f0052 0x2601480090116)))) (q (q (q (w 0x8e47182171449 0xa63f5870d04fa 0x1fac386837511c5 0x18f43e4879d0486) (w 0xddc32e85910052 0x21fc004838d0192 0x238c11388e88053 0xa643f802906ee)) (q (w 0x52036c53b00d9 0xa2045c0290d02 0x1d6c67240df802a 0x22c3f5870d0192) (w 0x7f406f887f06ee 0x1ab4014837710fe 0x26004816b0dee 0x20fc5ef8c0114b5))) (q (q (w 0x2f72014c315107a 0xa4421408b84b2 0x1f44261896c8053 0x37e1c9801d0fca) (w 0x22d455f8a2b0fc9 0x1ed4112882701be 0x1fac38682ab1252 0xdf443f837711ce)) (q (w 0x1c34011837681bf 0x32413e80df0fd6 0x19f406fc01511c6 0x22920cbc8e902a7) (w 0x1fa4478807501a2 0x2e6c28d851f0bda 0x18f40588a890022 0xc4440987390e82))))) (q (q (q (q (w 0x2454782a111c6 0x21fc0cb831101be 0x238a004c8cf06ee 0x54c43f8011824e) (w 0x21fa004c00906ee 0x5400440d1824e 0x37e09182228013 0x22091c6810011)) (q (w 0x1a1c004412786f2 0x46008837682a7 0x52e3f4814b104d 0x1c346728a2b08d9) (w 0x3246a481270fd6 0x238c091837710fe 0x3392004c0090d0e 0x1c3443f80c9042e))) (q (q (w 0xddc00481230fd6 0x54c1bb8d4911c6 0x2a8a091c67f0013 0x1fac386827d0192) (w 0x84c12441238246 0xda44f682850636 0x5ac37b87eb0e1a 0x243428122824f)) (q (w 0x2634580088247 0x2600480150245 0x1bdc15780df0199 0x336409874f02d6) (w 0x1e9206fcae90691 0x2443541238a72 0x65e12788ce82a7 0x22d20d9ca1b06f9)))) (q (q (q (w 0x22342fa81bd12b6 0x7f606488731136 0x23a2111c67d0365 0x7f60fe88e304f6) (w 0xa7c06384dd0a09 0x2c425080e30a16 0x23a43f5870d0622 0x7f406488e31126)) (q (w 0x54c111887f119e 0x23a423687408163 0x286c058884081c7 0x2c650d8379002a) (w 0x2c605886850365 0x238c46c892b0159 0x239c3f5878f10fe 0x52a056c0b106ee))) (q (q (w 0x6ce0978031196e 0xc0a980ad1082 0xdba001c3770192 0x1ed428980cf1662) (w 0x2614360830f109e 0x2b63f5870d1026 0x1b9c00141fd905a 0x772001c15300ee)) (q (w 0x19041b38ac307da 0x1ddc3c585890c06 0x1e7410086a505d2 0xadc386878f0dd6) (w 0x5ac3e4830b061a 0x85c4c780b30fd6 0x776188827280ef 0x21ec478842d1429))))))) (q (q (q (q (q (q (w 0xdf400188810672 0x1bac01889ee8403 0x2c465f816b0316 0xc1be8c450b72) (w 0x209c4fc88088447 0x26c08481cf0572 0x19fc1bb887f11d2 0xdf4001833b0446)) (q (w 0x230a084c8e702a6 0x10146d288b502c6 0xcec0848c450b22 0x77447441638006) (w 0xcec43f867f1b36 0xc084837702c6 0x5ba084c8cf11ce 0xc1be810902f2))) (q (q (w 0x11ac3b484c48213 0x233c08488e682c7 0x326c14982f28213 0x73e40989850192) (w 0x160c4c7850d1ae1 0xfac47188c302be 0x8040b781cf11e2 0x4241be81530162)) (q (w 0x5ba0afc0030676 0xc0af867f1b36 0xe46788e70212 0x1bac06482db10e5) (w 0x36d45d4410982d6 0x424059818b053e 0x4406488731102 0x54c00186810162)))) (q (q (q (w 0xe001868b06fa 0xdf4008c1b306ed 0xe004800310d6 0x34405841098cfa) (w 0x2c647183770212 0x1a1c05880c908f1 0x34600186850006 0x5aa084c46914b9)) (q (w 0x359c4fd415f93f6 0xc34280b082df 0x24008886a8007 0x14a2001c0d10006) (w 0x4c449401188ea 0x21040a980030192 0x54c0ca824e8027 0xa4c37c8aee8163))) (q (q (w 0x2a3c4f689d5044a 0x1d8c256826f053e 0xc06487eb11e2 0x2dec6eb40d18142) (w 0x137a0d9cc9d185a 0x27f411788250726 0x23c435581b311d2 0x4a20d9c8130e72)) (q (w 0x73e00980031456 0x28ac094867d01a1 0x2c40b883770902 0x54c00980a10006) (w 0x52432c84a681a3 0x3445df823115e2 0x2c40a980130142 0xc45240d1988a))))) (q (q (q (q (w 0x108c33e81b28293 0x34445a82df0292 0x2c40098003188a 0x2c646788e302a6) (w 0x28400180c90079 0x57a01ec1530026 0x85c00981530142 0xf6058803d01a3)) (q (w 0x10ca0afc9fb0b95 0x25433e833713f2 0x64435584b70ffa 0x3244448c4b12d6) (w 0x22d400981530006 0x93c0a941dd807a 0x21d403b88aa8403 0x2d401740778006))) (q (q (w 0x1dc111c423042e 0x77405882010b22 0x16d437f82be80ef 0x2b0c0dd802f16ce) (w 0x98c51d842312d6 0x85c3f580b3131e 0x272c4c28149005f 0x22d40ee80770c7a)) (q (w 0x2c400480c9007a 0x54a01ec8cf11c6 0xbf4009803d0afa 0x1de009803d02a6) (w 0x8040a982fd0025 0x73c0d940b1807a 0x2c433e8003116a 0xbf4009807702a6)))) (q (q (q (w 0x4e01e801302a6 0xf600980d106ed 0x3244e58985005d 0x108c190402f8012) (w 0x1de00983770292 0x1dc0a4863d005d 0x4c01e88b506ee 0xaa009c8cf11c6)) (q (w 0x1f6a015c16101d2 0x221443a887d090a 0x1a1c009402f8006 0x1ed457a8922807b) (w 0x1f8c3e9830f019e 0x2c61bc801280ef 0x38a017ca2b005d 0xbc3408a2b0192))) (q (q (w 0x2c41bb867b0d52 0xbe01e88e30026 0x54c05881690501 0xea058c013005e) (w 0xbe058802f0006 0x32434089d50275 0x54c01782cb1906 0xf4471801306fa)) (q (w 0xbe0b28b488027 0xf606484790025 0xdf2058c0150025 0xae467240cf9456) (w 0x33a068c8e71012 0x21ac1be812f0502 0xc1db80130012 0x31fa067c013062a)))))) (q (q (q (q (q (w 0x275410b8ac90316 0xbc340829f1126 0x28ac09782930192 0x4c435837d0162) (w 0x1c3406840e38012 0x3ec34080d18fd6 0x28ac0718377042e 0xdf406482930162)) (q (w 0x38e004801310d6 0x3ee0978bbf18fd 0x1a045528d6110fd 0xaf4017829f06ee) (w 0xdf406780b101f6 0x38c009800910d6 0x34443f402f8192 0xbc1bb86810192))) (q (q (w 0x38c05880fb057a 0x21ac064837d019e 0xbe47180090026 0xf601786870079) (w 0x2c606486870799 0x552067c2d31691 0x33e09780cf0526 0x3240678cb70d35)) (q (w 0x1a1c004886b025e 0x4e009802f007a 0x4a017c37d0d0a 0x324052403d8d16) (w 0x34633f8012819f 0x24c206dc0db137d 0x235c40283110c32 0x32443d888f11aa)))) (q (q (q (w 0x235c07b880481c7 0x275c43d888f11aa 0xc064870d0ec6 0x3ee0f4815281ef) (w 0x80c47882b30009 0x1094171821f1702 0xc43a87db042a 0x1c3406489cb0d66)) (q (w 0x160b586eb0fd6 0x4ee3ef894f1039 0x3241e08b7b03ad 0x29d43ef41498006) (w 0x2dc17241658ffe 0x101c253826b18fe 0x16b416f80a10462 0x54c5df8c450f2a))) (q (q (w 0x3ec01780030192 0x10cc0ba40b78026 0x2d2207dc0c9111e 0xa7c15c881102c2) (w 0x2a3a0baca8f1306 0x140a0bac1750fe6 0x119c4268b8d07be 0xc05080e9008a)) (q (w 0x3752022c02f0056 0x38c0e9866f02ea 0x3ec0158045192a 0x54c33f829313aa) (w 0xae009802f0192 0x23c435588b90021 0x1d8c5de87411856 0x2df410a84250e1a))))) (q (q (q (q (w 0x219c430886f0fb2 0x24064885f10ba 0x30cc47840098006 0x3a407d8425137e) (w 0x32444488990fba 0x4627680090006 0x113411d87ad1949 0x15bc5478c5b11f6)) (q (w 0x275409d88b5095a 0x2544fc8555145e 0x1d8c08d80030192 0x19ec39b814916fa) (w 0x5ba022c7c90f3a 0x4343e840e38142 0x32545688425194a 0x1140b280e3116a))) (q (q (w 0x13b4004800302d6 0x4c33f88e70022 0x2605b802b005e 0x223c3f28b3b11ad) (w 0xac33f800910f6 0x2605b80130192 0x2840b084ad06b9 0x4652381ad0412)) (q (w 0xae3be80ad1b55 0x19bc35583bb01f1 0x275442789830f6a 0x32433f88271302) (w 0x1af438683770026 0x54c14980110fd6 0x2322022c02f0012 0x4402280ad83fa)))) (q (q (q (w 0x54c017829306ee 0x7ea008c8cf0012 0xbc0a980b70006 0x22142618004808b) (w 0x854212815e800b 0x2545948077070e 0x1c3425a802b116a 0x1409d84ad0fd6)) (q (w 0x14056800302fe 0xbc001804502fe 0x440a98009016e 0x5401e88cf06ee) (w 0xe0098685007a 0xbc001816302a5 0x36c07b400581a2 0xa4c01740098fd6))) (q (q (w 0x14009867f0012 0x1d92002c153005e 0x3244ea8a8f053e 0x4c001867f000a) (w 0x1a2c1bb802f02a6 0x4c34580150026 0xb9c001c0130d0a 0x18240f68676800b)) (q (w 0x194429d89590a82 0x2600180e5066a 0x142c33784ad1649 0x2a3c1848301125a) (w 0xf1c2ac802d04fe 0x2d7a008c0030a82 0x239a009c30900ea 0x194518850b04ea)))))))) (q (q (q (q (q (q (w 0xc0445a802b8006 0x7b400880130006 0xc3f587630a82 0xc341889301da) (w 0x2e52008c8e3119e 0x194429d895907ee 0xc072833500d2 0x197400880508027)) (q (w 0x1c4400480128023 0x40a004c6830022 0x1fac38688931a5e 0xc47386830e22) (w 0xaec50f8c3e8023 0x1ea443588e711d2 0xb601280138fd6 0x1944e040098012))) (q (q (w 0x22017c003060e 0x132c5e5403d8cfa 0x166c23383dd0a72 0x2b02022c0030a6e) (w 0x1fa447c8b470cca 0x1fac3c7876308da 0x2e7445a40519126 0x21ac0b5893f008a)) (q (w 0x148c5b940459082 0x276c41388f913fa 0x224c47188e9008a 0x9400487eb0f72) (w 0xf64678015007a 0xa022c2510005 0x9740014069865a 0x2b6076800280ef)))) (q (q (q (w 0xa05bc0e50005 0xbec00140d181d6 0x37606e800281b7 0xa071c0e70005) (w 0x38400140e58656 0x39e181800281c3 0xa074c3050005 0xcd400140eb8602)) (q (w 0x3de183800281db 0x91207cc0050399 0x1ccc00140fb800a 0x43612b80028207) (w 0xa08dc2f90005 0x26ec001413b8662 0x54e002898c8293 0xa0afca790005))) (q (q (w 0x7cc0014145828a 0x5965f0800282c7 0xa0b7ca310005 0x2de400141758c3e) (w 0x6b63d1800282ff 0xa0d9ca090005 0x27ac00141bb8faa 0x73e1978002839b)) (q (w 0xa0e9cbd50005 0xb3400141d78482 0x7ce42c800283bb 0x3620fdc0050649) (w 0x2fac00140d9800a 0x8066e5800283fb 0xa104c25f0005 0x25ec001421f9c0a))))) (q (q (q (q (w 0x89e37e8002844b 0xa117c7c50005 0x94c0014107820e 0x90669880028463) (w 0xa121c8570005 0xa9400142458d6e 0x3fe07f8002849f 0xa128ca0f0005)) (q (w 0x247c00142539232 0x976559800284af 0xa12fcb3d0005 0x24cc0014263950e) (w 0x9be160800284d7 0xa13dc5810005 0x7b400140bd817a 0xa062cd800283db))) (q (q (w 0xa152cbfb0005 0x7c400141b7836e 0xabe5a0800283e3 0x922159c9370005) (w 0x16dc0014249800a 0xaee5488002856f 0xa15fcc7d0005 0x227400142c19152)) (q (w 0xb6e1938002859b 0xa16fc9530005 0x258c00142c98592 0xba6176800285cf) (w 0xa176c60f0005 0x2ff400142ef85e2 0xbce43b800285e3 0xa17bc6570005)))) (q (q (q (w 0x1edc00141a7834e 0x5760ae800285f3 0xa01ac0350005 0x1ec400142fb955a) (w 0xc0e3fc80028603 0xa09ec13d0005 0x14dc00142ff85fe 0xc1e2d08002860b)) (q (w 0xa185c5b30005 0x25fc001430d966e 0x5b6002816c8007 0x49a130c00504c1) (w 0xe2c2044005800a 0xe8c413803304a2 0x142c33e88e913fa 0x6c44b581db0846))) (q (q (w 0x210445288d900aa 0x224c43588cf11c6 0x1cdc3f587630e1a 0x94004863d0cf6) (w 0x1832004c015007a 0xf603b803388d6 0x21bc4388041102d 0x242c6803c824f)) (q (w 0x21ac11a88408013 0x29c40b403d916a 0x220d8c87110be 0x2b407b4197832e) (w 0xc460cd8c8c861f 0x62416381e50499 0x65c0b8c1710206 0x24086830f0012)))))) (q (q (q (q (w 0x142c14088b48013 0x186444b8853096a 0x224c47388e90556 0x24346867f10d6) (w 0x21aa0cbc0eb0612 0x233a126c8e7169e 0x29c41b4197832e 0x29e3858827108e)) (q (w 0x186429182ab1369 0x239c47488271126 0x233c004868d10d6 0x2102163c0090cfe) (w 0x2dc163431b8242 0x16340198197058f 0x1fac3b1802a8067 0x23a4155809e8057))) (q (q (w 0x5bc285886b11ce 0x224c46788b500ca 0x29f427f867f0d1a 0x17403281cd02de) (w 0xcc08d80db0012 0x7e2019c03300ee 0x142453e82a70822 0x3dc0328af70312)) (q (w 0xb1c0d3802f05e2 0xc3a04fc0330012 0x54019809f00ee 0x24fc05381b08067) (w 0x1a14019409f82d6 0xabc10f40338012 0x2b1c00440a784a6 0x1d415a40098066)))) (q (w 0x1c5c075830911c6 0x694471403382d6 0x7b42008075022e 0x1d8c337850b0cee) (w 0xdb8fd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139100167577754),(2,2535583470432526721493883951562784),(4,1035951074295660590),(5,571994494771501847447356047391),(6,74962256289190363632361504),(7,1761313),(8,76473708684592238736687260),(9,76171477301772565236596851),(10,1835041),(11,932345738648887327),(12,1581239),(14,118208171581585),(17,792356587398761429513231786016),(18,1835201),(20,5030631862445970881648263940022302),(21,9150571447291132698656),(22,76171477301772567384080499),(23,120410349060250),(25,41210936160202479879825270448329179168),(26,1040426082593824814),(27,10604380207),(29,13825605679),(30,117659959279648),(31,1022416083003695150),(32,106390084357094681826557981),(33,7708246677015855167253122675867701),(34,1482931),(35,65289926773522866186215450),(37,105563317993505),(39,1008911880251703329),(40,7084198311377870004256),(42,11806425149669825126432),(44,508942495175147551),(48,8523409192380924551282),(51,8195034411023809409839277353066528),(52,12685058205),(53,1135043461982617789),(54,76472638611294281497002137),(55,37783396483986388672765985),(56,8080367521303252688919),(57,75264635128894884081279129),(58,13892722734),(59,1466482),(62,139103656788064),(63,58491143595847221928563082456961048608),(64,240188175313561872955598938138),(65,7895891077219152756791),(69,4192877697313248103975959528531891473036927063),(70,15167873138),(71,571994494771501884832362676289),(76,36574249258400280969076767),(79,5111642644107261199068062277697562),(81,7140235158587364105588190763810843),(82,136902083854369),(83,118209782317210),(84,9150580471538992431218),(85,702645114417717281),(86,1794203),(87,309521584070553915114050027549),(88,136899802038305),(89,508942495779250208),(90,36574175444396339576037408),(91,14698127515),(92,11437373169107428753439),(94,12953428014),(95,101709188136992),(96,1008911880318746657),(100,193),(102,8522940745993075220505),(103,16711401505),(104,14698143899),(106,76170259172572526895423514),(107,1013410532143874201),(108,405339361438154758),(109,2821376423085500614749682326306585604532846624),(110,10671595675),(111,309518863618569940569451634728),(112,1286299),(113,1302683),(114,12953559197),(115,12617859226),(116,103366039781530),(117,12617924762),(118,16980091037),(119,1121523314097201198),(121,114852565094406978030247963),(122,1040432681274720302),(123,11946770586),(124,163830185680906),(125,168228903354419),(126,61146921975063847792725458119500890152),(127,10335698991),(128,8539508527287539113596986302324758),(129,11611234350),(130,292766964819165209),(131,123707675893917),(132,136903627546738),(133,69519064483545852848431127),(134,1499315),(138,76472675437228434505547921),(140,12282405017),(141,12685041835),(143,27808651527870649867673622),(144,157232310509594),(145,120409946300530),(146,157232243359766),(147,7140032177225303954452694742515744),(148,1080987069696835665),(149,100059920670745),(152,864778000343957537),(153,6937198172229634782358807857717270),(155,8265123215508592926751),(156,864778000075456545),(157,12684992669),(158,756691059396722734),(162,100616455241842),(163,8855446067260836151329),(164,10738720921),(165,85771571175457),(166,1042382087327481035551121268767),(167,284755528844466903999750340639),(168,1139532216457740321),(169,10537361498),(170,1008911880117485601),(171,614090802119094952709451423792),(174,14429708334),(175,15100797081),(177,1728559),(178,6973688968326947758134),(179,57181517660198),(181,432),(182,3800277003004276858903),(183,14765744338),(184,136901479981102),(185,37783396492998535730126880),(186,11409768562),(187,69955653855569445169670854628402978838),(188,120407194484829),(190,9150404799259365212192),(191,12282282134),(192,41210733380680143680404701278867021850),(199,3800263492206267260938),(200,614090803299794686204520693792),(202,9150666051476381392942),(204,6126015639875505131857889691000838),(205,100616656707630),(206,127004935774254),(208,623994323614131779300587995166),(209,5030631858814507490390259154739232),(213,132506587021408),(214,103364831731866),(215,63145794036039231885188840001720819769),(217,12416622746),(218,9150593980686123450457),(219,12281856078),(221,101167352037490),(222,64984374927203939310100506),(224,1040455770146414638),(225,5030631860631401515556407588683806),(226,9150666051479267647654),(229,63145956896956129301547624541071269953),(230,14698496188),(231,139100369076378),(232,11544125487),(233,12617965738),(234,50029926801437),(235,101716369686574),(237,12987016787981905813536),(238,1482909),(239,56829162284100301369451494536578220087),(240,72544035606949261717733408),(241,544998782669348889),(242,11476983854),(243,97318121644078),(244,136354878718135),(247,83567246057503),(248,8892154900677513232430),(249,14765744242),(250,1040455772025569327),(251,138554371571901),(252,8892375593004454715438),(253,4575067278447493840924),(254,12684951709),(255,11142342363015744405542),(256,869295894964707473),(257,166029477404710),(258,166029410254886),(259,864753254016483359),(260,126458267099183),(261,8523413693780991590447),(262,8892312533805926981663),(268,11142342353119804121105),(269,118209782366374),(271,14429913271),(272,1040428282355720238),(273,34155917976796909860675616),(274,12617965722),(275,10671562897),(276,1040437628204556334),(277,101716235460654),(278,557135886064202096774431907871),(279,12617752690),(280,846769099258085422),(281,1360122824748220433),(282,47832447057951),(283,105563317084191),(284,8855473083357954695207),(286,4464621016031213133857),(288,9298023803246062305434),(289,103364831731869),(290,118208171581593),(291,1085494518957285422),(292,513438948245471272),(293,103367400792108542871592982),(294,11807033205447031488544),(295,11946639407),(296,120960977551517),(298,12148170866),(299,100616723710066),(300,113643491678320666228826199),(301,12282388594),(302,14698528919),(303,106114281873562),(304,513443896047796264),(305,106114818744474),(306,4612122915974116999197),(307,623994323614131779300454694944),(309,103366375194738),(310,103916131229862),(311,14698528815),(312,9150449855604658192552),(313,309521584070576447957808676896),(314,12987052816778924843040),(317,1540247),(319,1116998272919207993),(320,14765744343),(321,2398324453952643661847),(322,1396146674501828646),(323,126455045496879),(324,1396146674501730326),(325,1396146124410372118),(326,864735114222420015),(327,9150593986729276547159),(328,74957570217164664163721248),(329,100615985537169),(337,1121523315976249390),(338,120410617757855),(342,309521583812322030925807845408),(343,101716369662106),(344,1035928531555762223),(345,100615649935474),(346,6490985149463174689204974150713376),(347,100617461899414),(349,120409141166239),(350,1080969473349263407),(351,16979959978),(352,1040440377856041074),(353,1085484072322023622),(354,1135030264956944477),(356,136904835522726),(357,123707340349597),(358,15168364658),(360,1085494515199189038),(362,1044962122310950958),(363,8855085709465080946720),(364,1396214294534086694),(365,106115020046450),(366,8855085709464812511264),(367,1049439330035351702),(368,1116998273120780440),(369,292764765259038737),(371,15168102514),(372,127005875159086),(373,1040432129639333934),(374,16644849778),(375,1040432131183296558),(376,12148097178),(377,139098959634589),(378,571994192503022838055887429655),(379,16979828850),(380,12617728114),(381,8523359626942741372974),(382,1040432129907769390),(383,100616723734642),(384,123705729720470),(385,767569371211017170000720175135),(386,14698602698),(387,53802880862790466075410464),(389,16980041885),(390,12617769074),(392,101167352061998),(393,8892258490609593229343),(394,704545),(395,114855701297610190408613948),(396,995357646566129743),(397,157240766234650),(401,1008911880317943841),(404,508963387104223279),(414,55616786528941771532173456),(416,72543814182970530967584801),(417,9298167925029865488417),(419,1040455773099507878),(421,3210026233040965206047),(422,215421214094086426220741001247),(423,557107777653434323411017146399),(424,846818694760842776950768074774),(425,9298276019114752237646),(426,5111781304272878963901548773171247),(427,11437373169657520209951),(428,436899194788372509),(433,2080587798),(434,41210611668883499845170837058562293792),(437,1441187618913386528),(438,34759975013193658090651679),(440,1974396),(441,136354474958935),(443,64),(457,10671595673),(458,67704310519439662506237984),(459,76473708756676224677953568),(467,995415378376646854),(468,8855419053355559501905),(469,1116928445742768160),(472,63140865400600210088290008187105935388),(476,1080990368231718999),(481,9298023790048297885727),(482,127007620407462),(484,1040455773166624969),(486,1008911880251637793),(490,9150688560678224183411),(492,351322557410000902),(499,614090802119094909275252056096),(503,1139528365683449910),(511,279803768576604373966018437152),(517,183623811194954),(519,183623744045126),(536,8265069192108837552161),(537,9298023790046486437952),(555,123158187483167),(558,118211795902578),(564,14430134386),(565,14698569842),(566,105562780868657),(572,123158188507169),(574,64383085321286005657092240),(577,41210611604507597074156980532410581022),(579,1135043461982658749),(580,1040449725315407986),(582,9003060573691461648498),(588,1540279456911474758),(589,1540279456911474710),(607,85772108046369),(615,105563720744993),(618,1121523315976560841),(621,2535585957496460517389697490157574),(622,14161477815),(627,8043645194137707954209),(635,1558296054712647754),(636,12765664863547799822362),(638,1558295504352788506),(639,8154447287109207810198),(656,166037463367727),(661,37480242601796606584487964),(665,1139531116342476954),(670,36574286124867380446691360),(674,104577839343829602439716895),(678,8486322008206566809616),(679,12987016787981636993041),(682,7140032177226189398194071995605024),(683,69520318997307479908802602),(686,1843312),(687,85766269313055),(689,86871888109601),(696,123709756686493),(698,1585320401323032608),(700,409875400484323407),(711,5608458778880814489624),(722,36573216069578322816008223),(749,4132561606655254822952),(750,15975173128199684227103),(751,792356585258722879859044245536),(753,1288055334098952214),(765,65894353303266140340469810),(771,916151799441142539984130727986),(776,134154512908402),(777,2147737626),(790,136905641074802),(791,136905640812658),(793,1135043461982617715),(794,1135043461982355571),(795,9150593953745940783137),(801,136355885252797),(821,2147737622),(823,53332488683552),(829,424),(842,563003285842837578),(845,1008911880117420065),(848,27179171846),(851,3449143),(853,53332488618016),(856,9298167939323516395550),(866,3383583),(870,3514655),(874,11806479192865420607517),(875,50583642456090),(878,3186983),(880,3186987),(882,4543799551110257259754182165364767),(884,11142297321521979711530),(885,3547439),(886,3186995),(891,3547447),(896,11806425149670160793647),(901,10551929453568162258970),(904,1008911880251736097),(907,3547457),(916,63779392602162),(918,3318099),(919,1040451924875927735),(922,5030631855191235327246594361122848),(924,3514703),(931,563013732679770189),(932,12765556771658379026443),(933,12322834916638464802895),(935,3514711),(937,83566574952471),(942,3514715),(963,13652184952592550117426),(968,1135030266030686301),(969,56628540211247),(970,1085494518957400233),(971,3210102802481504583711),(972,563003285842886688),(974,3449203),(982,13651153631026661179442),(989,563016481593065532),(990,8265123235304366096417),(996,420),(998,4243215057748501389391),(999,30790016974870),(1013,413),(1018,16375799922),(1019,1504334223447285830),(1024,8043645193034236928064),(1027,66528238829624),(1033,428),(1045,86867928424477),(1048,544999334170386520),(1061,1032495794575179479632694444058),(1064,17594266632214),(1065,37783211921949166198521888),(1073,963870386419859479),(1089,11806479223652350337056),(1112,8486367051903113371681),(1115,1288079523354763293),(1116,12987052816778052313120),(1117,36574286205931623916429337),(1129,85220272119897),(1138,9150449851753615007760),(1148,35738154827808),(1152,26391433527334),(1155,623996741465770981068261556284),(1158,103916131229846),(1168,436884901674221593),(1171,1121511768352768114),(1172,544971292731113504),(1175,9150666051479267770566),(1178,544997684231667760),(1180,986406526565662834),(1181,8154429267762761384050),(1183,3547423),(1188,871582331249567630537861496864),(1190,544997684231733304),(1194,66527433523256),(1199,1040440377856114857),(1204,11843354666614263267366),(1205,508960090113040416),(1206,36574175444400737622622240),(1207,981902930159935638),(1208,986406529719812210),(1211,9150404799263056519191),(1214,4464621008333423632416),(1216,1135026963334570077),(1218,3514721),(1219,2892097),(1220,517963990832963606),(1221,29319845736440270149992480),(1223,508942496047685664),(1225,76170370280882236046180384),(1228,5111736710019457214804648511569964),(1229,9150593986731289845789),(1230,3481903),(1232,123709286916303),(1234,846816880043695580120248672326),(1236,3449175),(1239,96718529974000387191210001),(1241,9150593984536427307062),(1243,3416445),(1244,9150593972441799458873),(1246,517964540790104090),(1247,824246153520562329),(1248,120410617790618),(1251,12617969311018801094687),(1253,28724166703),(1254,3416411),(1255,1085494517078237230),(1256,9298276029012705771609),(1259,7140032177226632345236223594078240),(1261,138548934615101),(1264,1974336),(1265,8265123215508995563547),(1267,14430150809),(1270,35737886392352),(1273,563016481593196636),(1279,100066162040855),(1280,8486484158686758821927),(1283,8486511180284925698087),(1289,13872496542212319518776),(1293,13892837422),(1295,136352327213111),(1297,69823436008529866393845783),(1298,11807033205447031390240),(1299,563003285842821152),(1300,277330306866150151540777033775),(1301,10671497262),(1305,864776900563828769),(1314,132503030833198),(1322,12618090910408166268950),(1323,9298239982621621100591),(1324,36574286124867380379582496),(1326,136903292002418),(1327,299610809352780439751368302624),(1329,1116998273120706712),(1337,1035947775424593999),(1339,30238650351638),(1342,120410617782426),(1343,67706930267882242980970543),(1344,130872971774374953070362647),(1349,3357685767219580567558),(1351,35738154893344),(1354,11806461178467179749408),(1356,238046415151126),(1357,1040449725517127830),(1359,1013413832088191132),(1362,35738154893360),(1363,8855365002462174257199),(1364,139101106602048),(1368,104576695600647841765367834),(1372,981899081869263046),(1373,1013430876934242385),(1375,36574175444400187866800160),(1382,47834259308566),(1384,544988887064903712),(1389,12765664862997775466522),(1390,279803768724178326555694850080),(1391,73752592536779443454320793),(1392,127008090284239),(1393,9298276029016866521177),(1394,132503030800430),(1395,7505115550092362133623752429551632),(1396,1842040971433844776),(1397,3210111814629971255306),(1400,1044962122311065646),(1401,614090802119094960401670209566),(1403,132503232192558),(1404,3221610538),(1405,8486511185786645037089),(1406,19647258430245742634549270),(1407,355810211233259542),(1409,76171477175660780352585842),(1411,27506272508047443628711942),(1412,13825081414),(1417,51512615428902368443526764086327394335),(1418,11843201539279130247199),(1420,544988887400054809),(1423,72543592885088743304986653),(1424,9150512907648506642489),(1427,7626810007714493832351594782195768),(1430,292760367212527647),(1434,12987070831177367224352),(1436,127008761258150),(1439,8264789916149141086255),(1441,8265006121920630620221),(1450,105557143191584),(1451,5756032738067560767504),(1455,74960116079530312219459616),(1466,100061396860959),(1471,12655011423452152913952),(1474,1044962122311327951),(1481,27918860446),(1483,5755947167478973161532),(1484,14020088512500852293692),(1486,1288077325875019807),(1487,871585955296764236878052032544),(1488,121510599155912),(1490,138548934844507),(1491,105563585519647),(1498,127008023109787),(1499,1080990919330308294),(1501,72846340961464289342849070),(1502,53331616178208),(1503,127005875298350),(1504,67707852753721205614714937),(1517,106394770266998493036683296),(1519,9150593972440189042721),(1523,299610809242050439560963653672),(1529,1747432393037717551),(1530,1824007878944710662),(1531,123709890822301),(1532,1819489987075645487),(1536,9150449851754554531870),(1538,9150666030035837517881),(1544,1135043461982658740),(1546,120410348978335),(1558,9298140911124588765262),(1560,1040455773166624934),(1561,7084234337974791905344),(1565,1044962121573064870),(1570,1859699),(1573,8855365002463449587776),(1577,8523382168583801094294),(1582,1504264404458922058),(1584,8043645190834743615543),(1601,1499200),(1606,12349530278),(1610,1117015867252736089),(1613,871582331471090706600543387680),(1625,11437373169657520111647),(1628,2039872),(1640,986406529988247702),(1655,14497276083),(1660,1581152),(1676,131945757810735),(1681,9150404801458388541468),(1690,96768433111086),(1697,1589870729858646047),(1710,8855419025868774957083),(1715,79169199677487),(1734,131955220553809),(1737,9298275974031285362743),(1741,138553095626845),(1746,9150666051479267893455),(1749,9150593952648576835612),(1769,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234446a894d1199 0xf5425680db1782 0x11402e805719de 0x1a0c44980330236) (w 0x153c3ec40338012 0x2e74436886707de 0xcc45a81c300ea 0x24fc34187eb0ec6)) (q (w 0x1d41e6403382d6 0xce341803301b7 0xcc07380ed0021 0x460168015072e) (w 0x223441b88b71035 0x202016c16b127e 0x219440b81650196 0x3b40168a951082))) (q (q (w 0xbe40b587170612 0x1c42016c8e70d06 0x233a019c68305ee 0x440198009005a) (w 0x22d45ce8126805b 0xbe40728841059a 0x24fc00886910b1a 0xb43f5876302d6)) (q (w 0x22d2008c8cf002a 0x97c413402d859a 0xaac469896c8103 0x224c47388e310d6) (w 0x1a42072c0110d06 0x492072c0e5004a 0x1bc42141178112 0x24fc08b883f108e)))) (q (q (q (w 0x1a0c473831502d6 0x45c014406f818e 0x39418a886b00de 0x44063816b127e) (w 0x108c0514011919e 0x204c39c87eb0ec6 0x1be33e80108053 0x129c22683d90d29)) (q (w 0x289c3cc8429095a 0x19ac03c808511d2 0x28e46180d3080a 0x21aa072ccef01d5) (w 0x230c06a88e30146 0x28c5ba88b48147 0x28e03780091082 0x23a44618d8d144d))) (q (q (w 0x1be004806f0146 0xf341a080750861 0x2104344814315f6 0x46467801100de) (w 0x384072406f8cfe 0x209c45a8309095a 0x2bc52c88530a7a 0x186428888930556)) (q (w 0x239c46188e90d1a 0x21ac004806f0022 0x163425a802c8147 0xc24117402d91ce) (w 0x1dbc4138717152a 0xaac4618b3504ca 0x23a43468893005a 0x1bc008800911ce))))) (q (q (q (q (w 0x44342886b0146 0x7a4008c015119e 0x1be25a814e805b 0x238c474807500a1) (w 0x36a028c0190cfa 0x1a1402840a38032 0x233c008802d0146 0x1fac3b18bda8023)) (q (w 0x4400488e30cfa 0x233c0168685005a 0x4650d8009802a 0x21ac0c8829111c5) (w 0x22d4341867f0022 0x77a016c00902ba 0x21ac2aa84b50726 0x26a43b18a2b11ce))) (q (q (w 0x27043e487eb089a 0x34445a802d0022 0x146467800902ba 0x1440978a1b1829) (w 0x144c4de40518012 0x7843e688a68147 0x64425a8abf0346 0x1a0c33f88e710d6)) (q (w 0x23a206ac15d116a 0x179c46188e702e6 0x1d8c45a80d500fe 0x44467815d0fd6) (w 0x35600a800900a2 0x264a016c02d119d 0xc2447384b5152a 0x1a3438680d505f2)))) (q (q (q (w 0x1fac3b188b500fe 0x144008815d005a 0x3254337402d8012 0x21ac071802c80a3) (w 0x7a400a88cf0012 0xb434283b8805b 0x57445a80091456 0x4a004c0110012)) (q (w 0x24347868b0d02 0xb623389c08023 0x2203fc6810011 0xbc40c440d58d16) (w 0x3963668b9c81b7 0xc6a08bc2351169 0x6e469a41278d9a 0x49c409414f837e))) (q (q (w 0x31c3094127818e 0x442c682ec82cb 0x5ce50f83568023 0x23620cbc08914ed) (w 0x68e46188a50496 0x4600486870021 0xa520d2c6870011 0x66c02f8893017e)) (q (w 0x6400481fd0ae2 0x4408682250612 0x46608c8010817f 0x239c3dd82b91021) (w 0x46426e85050a16 0x90444981b3151e 0x89418480190d02 0x10140db810d0012)))))) (q (q (q (q (q (w 0x5fa05fc0bf0022 0x7f42b8819b00be 0x1a1c05f8841002e 0x2fe0088009044a) (w 0x2a3c14f83110311 0xc24034813b1126 0x46600882250032 0x209c46181d51081)) (q (w 0x4e205fc119017e 0x66c03a8297059e 0x46600c811b0312 0x46408dc10d01ed) (w 0x5c11280690276 0x5e00880bf1082 0x97426e82af0539 0x27040818011021a))) (q (q (w 0x2fe008811b002e 0x466547829f052d 0x29e0088103014d 0x66c0fe81d5104d) (w 0x230c00c88930232 0x26426d41198612 0x13f40c0842111d2 0x114c08e808714e6)) (q (w 0x1d743a783150346 0x46446188a51026 0x3ac2c682e711c6 0x29c42080110012) (w 0x43400b80bf00fe 0xc2407340178022 0x4400b811a814f 0x2434580090d0e)))) (q (q (q (w 0x2e5a05fc0ad002f 0x23a40708827063e 0x2fc46188e71126 0x1fc00880170032) (w 0x69400b858d011a 0x26c0f2817e802f 0x163a03fc0170022 0x2ac547836b0572)) (q (w 0x3a418482cb1126 0x28ac06b88e30032 0x5c0b587170012 0x43403f88e70022) (w 0x35400b80e30022 0x944494009834a 0x22d443588e7072a 0x5462280091b4a))) (q (q (w 0x224566401191c6 0x269414789b308a6 0x5e409874f116a 0x233c4158263104d) (w 0x236347801080ff 0xc2444983ab10d5 0x2bf205fc0eb0157 0x3ac41383090196)) (q (w 0x23405f40d58006 0x4fc03a87e8811b 0x1a3c05fc8931082 0x2a2008c011011a) (w 0x1232046c1f308d6 0x2b8461d84691822 0x22d46a182748153 0x239c04687910152))))) (q (q (q (q (w 0xb6c1318841007e 0xbb40758683119e 0x224c15580d4807f 0x21ac47389ff1186) (w 0x7cc23488b50386 0x1a4433886730c22 0x1a4201fc0eb007e 0x2401f803300fe)) (q (w 0x11a42648b028067 0x1694449403f95c2 0xc24435884111ce 0x1a0401f88b50d1e) (w 0xcc34780bf01d6 0x4608180090022 0xce07580c90155 0xaac659818b068d))) (q (q (w 0x24449884111ce 0x3c0b586f7188a 0x324019886b062a 0x2a5447640118022) (w 0x270201fc86d112a 0x10c124407f88d6 0x874420835711d2 0x224c47382ab154a)) (q (w 0x1c5c43583150612 0x1ee43d4816b0dee 0x6240d480030fd6 0x40c07584cf00d2) (w 0x44064803311c6 0xdb4435400381ee 0x70c1c385331186 0x32434085ad1672)))) (q (q (q (w 0x1946228da5116a 0xc0228189033a 0x219a008c0090206 0x1ddc3c340339626) (w 0xd3454c8ae90f3e 0x224c47482ab0c32 0x21ac473884113fe 0x1140c481a90022)) (q (w 0x242c88da5116a 0x32400181030476 0x1a044dc4011988a 0x12b44aa8b210fee) (w 0x33bc2d788e7070e 0x6741a382d50b5a 0x40c00480450312 0x10e4098739188a))) (q (q (w 0x1d4c45a84d319dd 0x21ac15587cf06ae 0x1a4444988e71082 0x440b586f70086) (w 0x4606480030476 0x2102021c0bb0271 0x5ac37b831502e6 0xc11d801110d6)) (q (w 0x4600180770192 0x8a417880bd0311 0x36a054c0110012 0xc2412640ab857e) (w 0x4405480bb81ce 0x158a05ec16b0e2e 0xbc40c488930276 0x2f4054801101ce))))))) (q (q (q (q (q (q (w 0x15c02e8042817f 0x884115814f03ce 0x2a405e812f017e 0xe00880030012) (w 0x2e8414040118d1a 0x10e57083c9060a 0x206c44787630081 0x2e742d286c51136)) (q (w 0x10416284828083 0x2a62d688e7082a 0x223c21984b504e5 0xaac58a40bd9136) (w 0x239c05ec0bd152a 0x211c25a8264817f 0x20f441b8c01108a 0x209c054818b017e))) (q (q (w 0x3114123818903ba 0x9ca054c3090206 0x205c4d988670a46 0x2a405fc86f10e2) (w 0x3114123818903ba 0x2a645a83090206 0x311405481e51861 0x73c00880eb0d16)) (q (w 0x311400482470312 0x62402281030006 0x40c0018009048e 0x62c05e40a9988a) (w 0x2fc622834711ce 0x62403483091082 0x22d40818c45048e 0x270433f84670d16)))) (q (q (q (w 0x4405480030012 0x224c05788e88153 0x209c3c888e710d6 0x2e945cc40af8d16) (w 0x1c3c4db88c311d2 0x21ac4738893152a 0x3ac18480a900d2 0x19fc12381890022)) (q (w 0x40c0048003188a 0x232c03788d68153 0x91c022818880df 0x40c0048003188a) (w 0x1a2c00a40a98152 0x2a600180a9017b 0x10424140d581ee 0x22d4285868b017e))) (q (q (w 0x62402185050276 0xbc4473830900ca 0xb44055802f01ce 0x4ec0574041988a) (w 0x2ac07382f10312 0x2a4008804105a2 0x2f400180d50012 0x121c30840118006)) (q (w 0x126a020c46915c2 0x218c0da86e516fe 0x18443fa844d067a 0x9e413b879102f6) (w 0x40c0c48271027a 0xab2021c8b50612 0x21c443288670a22 0x1ac308844d0f2e))))) (q (q (q (q (w 0x7e42fc83830ba6 0x2b944e783870826 0x1a342c880430b8a 0x22d418480750d16) (w 0x239c046867f0082 0x10c35884828087 0xc2402088b5011a 0x1a2c34682f900ee)) (q (w 0xc00480110cfe 0x10e008807f0083 0x23613c84690c21 0xb842fc804d1775) (w 0x1ac1c189e703ee 0x2b9401c84690c22 0x1a3404681890b8a 0x40c00180090cfe))) (q (q (w 0x233a026c01101d6 0x224c43588e714be 0x7dc2fc406b8f22 0xe841bf83c5011b) (w 0x6742e28ae5139e 0x22d403580690312 0x3ac1848043009a 0x2433f868b0d1a)) (q (w 0x5402081030006 0xc008868b00ee 0x21ac4b48a948023 0x34d4267818b1126) (w 0x2bdc11d88e70276 0xbc407b83090312 0x1a3400882d101ce 0x2ac2001c0090006)))) (q (q (q (w 0x1b1c47488c3139a 0x210443580118e16 0x224a021c8270083 0x20ac420813519f2) (w 0x1a04388404d904e 0x205c051886680d7 0x22d4428808905ea 0x2a609380028147)) (q (w 0x233c1b982ab04c9 0x21ac473889311d2 0x31c0cb83148157 0x2a4001886b1082) (w 0x2a600481950007 0xe841c086430fe9 0x9ac0d981890582 0x6dc20281bb028a))) (q (q (w 0x2efc12d821b0206 0x2be12d82ef05d6 0x2a600480030152 0x62416f826d04f5) (w 0x40c62287950b4e 0x2400180a9177e 0x29140eb80f4817b 0x2efc05e8d3503e2)) (q (w 0x2bc00480030152 0x19aa001c0090006 0x210432980c51446 0x1d42d3801b02f6) (w 0x774343868903ca 0x11407582770366 0x135408182a30312 0x6e62280090006)))))) (q (q (q (q (q (w 0xb600d802d0079 0xea425680cb008d 0x210446786ab163e 0x1aac06583a8808f) (w 0x233c02380a30153 0x6c01687911082 0x73c34381dd104e 0x31141518189008a)) (q (w 0x6e08180090006 0x209c42080cb0021 0x6a008c86b1186 0x2b400dc003019e) (w 0x10602088b4805b 0x1e440208bb5008d 0x19f401680e1104e 0x2400d8687018e))) (q (q (w 0x384388402d8006 0x6c3448687005a 0x314c01e401b8006 0x2407b805d00ca) (w 0x4ec073402d8036 0x1060fe80e6807b 0x6c0048c450382 0x2b841cf8bb6808b)) (q (w 0x22d2023cc450012 0xc33e80470022 0x21aa008c02d008a 0x3572023c8410172) (w 0x48446189e30052 0x68440986cd114a 0x4402280030cfa 0x1a1c0014011805a)))) (q (q (q (w 0x8ec02340118022 0xb607080108053 0xb45da80431169 0x24001867d015a) (w 0xea2016c011018e 0x23a446786ab037a 0x22d406386870f22 0x204c36688410e16)) (q (w 0x2b407080c710d6 0xc33e8011005a 0xc03a80b08023 0x7f401480e8805b) (w 0xc540b586f70316 0x1a1c34487108053 0xb41a380290087 0x440078c450382))) (q (q (w 0x6e00480030036 0x4400d80e10085 0x13c418b40118006 0x3943e08797089a) (w 0x233c6cd884a8037 0x230c00d870b0d8e 0x1a1c420886b11d2 0x48c00dc8b50612)) (q (w 0xe1c33e839b073e 0x24008800301de 0x71c02481108053 0x14c01c81e7004e) (w 0x193c31684a7070a 0x11a41ce8611124e 0x17240ce80ef1276 0xf8c00d80090006))))) (q (q (q (q (w 0x1dc1a2802900fe 0x44344867d05f2 0x40c0c480ef070e 0x440ba80090006) (w 0x9e431866a8037 0x1a1c00a81270035 0x47c461401b8006 0x5ec19e884110c6)) (q (w 0x2a404f40298f22 0xa44208075119e 0x11ac02f88b50f22 0x1a24343867d0212) (w 0x9dc0d98a5d089a 0x61409e88270462 0x18c00880030036 0x44001801b14ba))) (q (q (w 0x13c03480728053 0x9543178029009a 0x4434386890036 0x4600186850006) (w 0x95c62282c915e1 0x240018bbf02e2 0x16c17440038022 0xe00480110006)) (q (w 0xe4c13f808311cd 0xd443580c902ba 0x4600480030206 0x1a6c50d8b5f0321) (w 0x238c1848011153e 0x40c01a8a2b05f2 0xc0ae88b50012 0x2d0c48340118192)))) (q (q (q (w 0x1c3405d401b91ae 0xa600880c90fd6 0x1a6c016c15f1465 0xbec01e80291456) (w 0x2400880c902ba 0x4600881750006 0xa601f82b51125 0xa409787f50259)) (q (w 0x9e451587eb0e1a 0x61c01a82310612 0x240648011030a 0x38c00140118006) (w 0xc07180108053 0x99a01ac6890023 0x286c343802f0082 0xa451580110cfa))) (q (q (w 0x57417d81830206 0xb201cc0090006 0xe407383230276 0x40c01480351456) (w 0xc0ae800905f6 0xd650d8002805b 0xe1c01a81291611 0x1a1c0c480ef1456)) (q (w 0x40c00180090022 0xe65158002806b 0xe601c846d11c5 0xe45aa8a2b0d35) (w 0x614118813d0612 0x443448687006a 0xb40ba8003005a 0x1a34008c00301c6)))))))) (q (q (q (q (q (q (q (w 0x2ac0ac8826805b 0x22ec404815f0292 0x21ac47488c30c32 0x286c15f88b5005e) (w 0x57417d810311ce 0x240148685005a 0xc32014c0110006 0xe841bf83c5011a)) (q (w 0x171457289cf1436 0x5740818189033a 0xc00480290cfe 0x38c0ba402d8022) (w 0xb60148003005a 0xbe413868b0155 0x22d40c2823100d2 0x1a14346802d02ba))) (q (q (w 0x4400180290cfe 0xa406e802e8053 0x4433f86850d1a 0x46001815d116a) (w 0x57450d8c45068d 0x240088bbf0006 0x24001801105fa 0xa1408587ce8007)) (q (w 0x2aa2004c7c90d4e 0xf9c446881b06b2 0xc24076806b15e6 0x2240bb40118006) (w 0x22d444c885f096a 0x8e46028cb28053 0xf9c2ab402d9086 0x22d2017c1c90612)))) (q (q (q (w 0x5bc53e84ff0056 0x19402e88cf039a 0xae017868101d6 0x1a040e881150e21) (w 0xae015812f02a2 0xbe097810f0e21 0x7ac017800d1125 0x1a04075805703a2)) (q (w 0x324001802b0022 0x2bcc34083cc8023 0x267411c854d0432 0xc15e867b1202) (w 0x460e480c90022 0x44009c0c90025 0x19ac0b681208023 0x224c05383e68057))) (q (q (w 0x4600880c90006 0x59c2fe86810115 0x2240c985b10516 0x1ea441b88911132) (w 0xc3e486a70fd6 0x50c194807c805f 0x20fa01ac86b0006 0xc01780350652)) (q (w 0x1a9c016886b062a 0x4418a886b0f92 0x4600980c90006 0x26740e486e911b1) (w 0x39c00182170cf6 0xc1bb898f0612 0x32405288e310d6 0x3b403640118022))))) (q (q (q (q (w 0x204c366802a8027 0x2104435800311b2 0x192c1da80de8057 0x1c343d48a950c92) (w 0x22c40d5402d8556 0x1a343428a1e805f 0x21ac04481930512 0xc3e486a7062a)) (q (w 0xd4346802e806b 0x46420802b0022 0x42015c6190059 0x238a016c84102ca) (w 0x1a0c01ac003040e 0xf614182028073 0xe6420867f0071 0x19ac1bb8d190079))) (q (q (w 0xfe001816b0dd6 0xf4109802b11cd 0xc33587eb0b22 0x23a44f0816b0dd6) (w 0xb401f86850bce 0x2952015c8410072 0x21aa016c8cb15c6 0x2a0457f402b8056)) (q (w 0xf610b803982d6 0x320c015403f914a 0xc015803f0083 0x1a1401fc84111c6) (w 0x1a8436e81988087 0x1161098bf917e6 0x1c023c0f90409 0x2fcc02286e10002)))) (q (q (q (w 0x10c47340018422 0x1261b8803e800f 0x1c02488830001 0x184c01c87170dd6) (w 0x164413e816b15fe 0x2294020802b0006 0x11c42ed89f28003 0x3ec3d6845506f6)) (q (w 0x2fe45f9872d0dda 0x220c2ee82110426 0x1b8402340078e2e 0x17741088bf3031e) (w 0x164c32340398dd6 0x3ec3d68603092a 0x7c3768007040a 0x177401c8bf301a6))) (q (q (w 0x1bac40986cd0242 0x1f243ce87eb0f52 0x19ac0b587171106 0x12447388d90c32) (w 0xc02180010082 0xfc2f3802b04fa 0x7240e940019082 0xc24646818b03fe)) (q (w 0xc059898f053e 0x1a140b586eb11c6 0x93a003c02b0082 0x2b400fc003021a) (w 0x238c02c80028073 0x2cd447a403f8082 0x23d2020c8d51192 0x114596404380de)))))) (q (q (q (q (q (w 0x1b3433580870242 0x1c5c44186eb1026 0xa7c10f404582d6 0x11e57084ad12aa) (w 0x16bc023868b0081 0x2b843978b85095a 0x204c4c28c450cfe 0xe43458364808f)) (q (w 0x164420280191116 0x10c45e4049808e 0x10c02288b48087 0x12401c88e70d16) (w 0x164413e8003008e 0xfc003802b0cfe 0x1a2c0f440018002 0x1c015803f0002))) (q (q (w 0xe4406c40019082 0x108c62e828d0042 0xc54388888f01e2 0x2dc009400789da) (w 0x225400381248027 0x204c39c86cd1112 0x3c014888e800f 0xc542a281368043)) (q (w 0x83c14f82008053 0x8ec57c87cf15ce 0x31c04082630392 0x204c3668089024a) (w 0x1a0c18a87c90f3a 0x2baa015c14101e2 0xd8c06984b10e8e 0x228445f83510c32)))) (q (q (q (w 0xa401588d111aa 0x5c0108683005a 0x1d743a7886b0112 0x3c18a87c91026) (w 0x2b3420e8aea802f 0x12c422980d30af2 0x22540bb888d024a 0x1b3404488891132)) (q (w 0x15e2010c7c91026 0x1d242588aeb083a 0x22b42298989159a 0x1d7446588ef11ea) (w 0x4c02740299026 0x409786810e22 0xae1818aa48027 0x7ea016c35b0d21))) (q (q (w 0x8fc0c68af903b2 0xcc65982170e02 0x197434089b911a2 0x4d40a1835b10d6) (w 0xc540b586f70e2e 0xaac015402d805a 0xc46288c9042e 0xae0b586f7062a)) (q (w 0x13dc205850b1575 0x2b341d6839109b6 0x494063802b08a6 0x1d7439c86cd025e) (w 0x1f2408084ad1026 0xa015c3150112 0x1a3c00b403384de 0x3c0198cb90042))))) (q (q (q (q (w 0xc000831510d6 0x860b18570802f 0xe6000835b0149 0x1a04014802b1149) (w 0x5c0198039005a 0xc5443580890006 0x278400bc5910002 0x63406f83b08057)) (q (w 0x2c9c65984b10972 0x1a1431b89b9029a 0x179c2c8800f0686 0xc5443581350286) (w 0x1ea43dc868b06b6 0x5ac3f587c90dee 0xac1ad84ed0026 0xb600180170002))) (q (q (w 0x2c1c3a583eb09ed 0x18da01cc39115d6 0x1a1401c84b10d16 0x1ce43ae80d3159a) (w 0x204c53b84531312 0xd6c189802d041a 0x21ac04480170056 0x21aa00bc001062a)) (q (w 0x418a802b832e 0x5e00b8011018e 0x141a016c0b7104d 0xa341e884970632) (w 0x223c05b8c4b18ba 0x225444480070e22 0x1e18a88130e72 0x2b400c810d0481)))) (q (q (q (w 0x3cc0928079056e 0x4c441386871132 0x1fac3dc88130d9a 0x400c80131136) (w 0xe1c4af81fc807f 0xf4411d840f01d6 0x226422682510f5a 0x1a1c05b85710a62)) (q (w 0x1ce43ce8007007e 0x222444d88130f92 0x6400980030002 0x6422b4007802e) (w 0x16146228bb6807f 0x103c20583870832 0x3da021c3d1025e 0x2be439481c90476))) (q (q (w 0x1ce40218aa706a6 0x14c422682511026 0xfc41386870ae2 0x4c0038135005a) (w 0xc00b80190002 0x4e6418016800f 0x292016c2d31919 0x10e00080170032)) (q (w 0x284a022c55f0001 0x13f4545829f0962 0x474043818b0536 0x114c11e820300f2) (w 0x23bc47a8a570052 0x1ea4409875d1196 0x640b586eb0fd6 0x161c3034029862a))))))) (q (q (q (q (q (q (w 0x3c07b823b068e 0x7240c58153062a 0x232410b8af90406 0x1e740b586eb118a) (w 0x11d427b40478f92 0xeb41c8803909b6 0x1d7439c8989159a 0x1d2a01cc4531026)) (q (w 0x136c28a8389069e 0x47404384fd0dae 0x11c22987490072 0x1d7439c85910052) (w 0x11434083151026 0x1c009803f0086 0x4e00080170006 0x8ec2c381c5052d))) (q (q (w 0x114c2fd86010316 0x2a9c44f83530406 0x5ac375800f0026 0x1a0418a87c90f3a) (w 0x1c01f80190086 0x1e00080170006 0x4003868b007d 0xa1c0614007802e)) (q (w 0x1e425682d3005a 0x26412587cd17be 0x2bec218804f0f7a 0x204c3a78019025e) (w 0x26444c4013862a 0x4740c0402d9122 0xc54409874f0266 0x21c26d84fc807f)))) (q (q (q (w 0x236c01c823d023a 0xb4014803f0132 0x1a1c46184530e92 0x4c409875d0d02) (w 0x1c0198019062a 0xa60018001002e 0xd4c45581cb1159 0x229c45186870d02)) (q (w 0x1ee400980291112 0xcc3f5878f0f52 0x5c00c8001062a 0x4a014c003000e) (w 0x8341468419045a 0xbc189838f0066 0x5c00c80070052 0x1e00083150006))) (q (q (w 0x2009c4570001 0x4c0018021174e 0x5e00a80008027 0x4e00980218d1e) (w 0x114c06585190dad 0xc5427383c3104e 0xa600086810026 0x268409c847d15bd)) (q (w 0x2fdc03c84ad087a 0xe6c5668499045a 0x1d3c003812f070e 0x418a84531026) (w 0x123c0348112805b 0xb45fb86330c6a 0x1a1c340812f0736 0x2ae2016c001000e))))) (q (q (q (q (w 0xbe497837f086e 0x230c01780e10059 0xa43438013188a 0x860108007002e) (w 0x15ac23a83e90a55 0x2b3427c8adb075a 0x4404489c7018e 0x204c3ae874f10d6)) (q (w 0x418a84530042 0xb605280008053 0x1ef432e830b0051 0x438880f10026) (w 0x20c40d7888e8053 0xd0c593861904b2 0xb45ef85b10052 0x1ea43c78afb028e))) (q (q (w 0x8400787eb0f72 0x1612014c001062a 0xf4420b402d874e 0x12b44c4811d15b6) (w 0x10f41168387005a 0xc54409875d025e 0x1c01488c3006e 0x1e00980010006)) (q (w 0x31c18a80190055 0x8400380190022 0x1a2c00b40018002 0x76a000c8410002) (w 0x1e444888f1002 0x2be2008c15b05e5 0xec00140138392 0x4e00980e6802f)))) (q (q (q (w 0x1c44a40198612 0x85c00c898e800f 0xa62908c8c8043 0x224a00cc01911f1) (w 0x38c47180030042 0x30ca010c0150002 0x1c44c896b048a 0x1e4448895111e)) (q (w 0x1cd405982231371 0xea006c00d0b22 0xaf40ab402b844e 0x15d405a899a805b) (w 0x261405989b91a46 0x2524468402f9026 0xbe4098985005e 0x1ff201bc6850041))) (q (q (w 0x36ac36a88991632 0x743c8866f13a2 0x204c4c2827f13ae 0x2d0a01cc16b0e2e) (w 0x9bc01c403f803a 0x1b5441140398cfe 0x1c5c01c888f11ae 0x7413f867f02d6)) (q (w 0xd5201cc02b0076 0x325445a826f0cfe 0xac01b80210072 0x155201cc0030002) (w 0x82021c9d7137e 0x243407440458cfe 0x1e540e88189008f 0xac104821f14c6)))))) (q (q (q (q (q (w 0xc0508037021a 0x8401c8c450002 0x12604d80008057 0x223a021c0431169) (w 0x62c1018043167e 0x204c4c28c45068e 0x10e0f4816b0dd6 0x5843c880510035)) (q (w 0x12409680430526 0x4001802b006e 0x8401c80330cfe 0x8ec2a682848037) (w 0x4c075821506be 0x1bdc38b85df0612 0xc4000401382d6 0x58c04e8cd08057))) (q (q (w 0x2382019c0030002 0x12b443587990f26 0x72450080e919de 0x23e457c82030612) (w 0xe66b3816b0dd6 0xe43f28a070465 0x82c0b586eb1126 0xb641834039988a)) (q (w 0x8541af87d90a9a 0xe2021c16b0dee 0xc33f802b0066 0xa015c0210036) (w 0x4c435403383ea 0x105434280331126 0x840018163054a 0x400d8031188a)))) (q (q (q (w 0x8ec10a8ae68027 0x1f243ce824f0032 0xc4202859106ca 0x177c0218a248043) (w 0x4c01b80211126 0x5ac38b80450062 0x4001802b116a 0x4071801f0036)) (q (w 0xc40604013802a 0x4e01280128037 0x1fc2010c1e31131 0x4a015ca8f16ae) (w 0xb8c01540338d0e 0xde13f88930057 0x5a4096805d049d 0xe600180010026))) (q (q (w 0xa7c0144017802e 0x224c0b589ed0dd6 0x224a014c685057a 0xc433f82bd0032) (w 0x6434380368033 0xc4001809d0602 0x660008013002e 0x8642f80210ff9)) (q (w 0x840be868b0579 0x5c01880030066 0x6445a80010026 0xc01880288033) (w 0x74402340218002 0xac40cf8a6305ca 0x43404d817f0532 0xc00b80190042))))) (q (q (q (q (w 0x57c00940178002 0x4a00bc0170002 0xe402540198d1e 0x40af8019002e) (w 0x600080e30026 0x4e0b587170045 0x48403c80c70565 0x5e00080030bc6)) (q (w 0x16082831d0009 0x21ac452875315fd 0x6642082370006 0x40db803d0005) (w 0x31c0f786128043 0x21044498019003e 0x55406e80fe8033 0x2b7200fc0010006))) (q (q (w 0x25c2011c00f1b36 0x289c408402981a2 0x108c01182a918c2 0xaa40594023801e) (w 0x24843ff4031900a 0x21ac01480310046 0x3c47182170cfa 0x400188930032)) (q (w 0x12dc09583fe8047 0x238c46788a51012 0xc4498019003e 0x27b2011c023116a) (w 0xc60018217001e 0x7c019c0b311c5 0x64001802304fe 0xaa400240239126)))) (q (q (q (w 0x20144338a0711ae 0x8a002c0010006 0xc7c6e940378d0a 0x744c088270cde) (w 0x1fac3b1800f13ae 0x29fc01f88d6803b 0x19fc5478029003a 0xdc13f800f0002)) (q (w 0xc00c88930046 0x198c1348998801f 0x9d410883eb08f6 0x14568880712aa) (w 0x1d8c0208a8f13da 0x25da002c0030fd6 0xaec11d87cf0106 0x22d40008a8f0612))) (q (q (w 0x7c01b827f1126 0x764358019001e 0x1ffc40888b901bd 0x1040668955100a) (w 0x143b182130b22 0x19fc3f58a8f13da 0x7443580030bce 0x3c45a8c95003e)) (q (w 0x64011803704fe 0x3e34380059126 0x224c00ec0130005 0xbcc25f401f801e) (w 0x7c09788930032 0xc2408389da803f 0xc3f5870d0e02 0x224c00c801f11c6))))))))) (q (q (q (q (q (q (w 0x1a2c007827f000a 0x38c1274005800a 0x1412d80190006 0x1ec33540058002) (w 0x6dc41b87fd10be 0x9fc4718031080a 0x40028405036e 0x2c04788d4801f)) (q (w 0x43428405036e 0xc15480328017 0x10140db886b1012 0x1a1400288930002) (w 0x184005800e8033 0x224c00080050032 0x21ac1a580028017 0x10140db800b116a))) (q (q (w 0x2e4498001000a 0x25bc22e868b09d5 0x238c33580791536 0x40018ae10166) (w 0x6413f800b004e 0x40028405036e 0x22005c8411126 0x21ac000800304c2)) (q (w 0x27b454782110426 0x2c449827f0006 0x1420281b70032 0x2642082370002) (w 0x454783090619 0x10140db827f1126 0x1400480190002 0x2c343801a8017)))) (q (q (q (w 0x6b2007c0050012 0x2c097801981c6 0x1c042ae401f8012 0x1fac386801f0612) (w 0x224c00d800f04fe 0x10140db80090016 0x160008003000a 0x1a3c0024009804a)) (q (w 0x2604880058012 0x2e42086850069 0x3e468897d11a9 0x1c200fc67f0069) (w 0x21ac000866b02ca 0x28a45f389548047 0x2ef445c88e91106 0xaac3f587630e1a))) (q (q (w 0x9649482130422 0x30b44568bf500cd 0x1c340908025113e 0x233c49480850fd6) (w 0x1b34449866b11ce 0xc5c989cb136e 0xd42f385910016 0x262a005c01f0046)) (q (w 0x113446788c31b36 0xb0c1e880931536 0x2b841cf84ad099a 0x8c01a80050016) (w 0x2e4358117003e 0x2c2c680010599 0x2e420886b022e 0x2c00b86cd1395))))) (q (q (q (q (w 0x2e23c88410006 0x8140c580090289 0x26740e480010006 0x1a1c00540098cf6) (w 0x2c345801c802f 0x1c0200fc0171126 0x224c38688e3143e 0x5c001868b0fd6)) (q (w 0x31c181800b10d6 0x2243e486a714ee 0x224c00f886b062a 0x8444940179082) (w 0x5a00fc01711c6 0x7c26782ff0012 0x400b800b0d16 0x25c49c40099082))) (q (q (w 0x26ba005c0050002 0x2e7c46b4017930e 0x263c3f5831f0ec6 0xc06880fe803f) (w 0x8e00480218002 0x12012c0e30259 0x209a013c0090292 0x5840ac8791003e)) (q (w 0x224c0028003004e 0x7e004867d0046 0x238a011c1590485 0x5e413a401f803e) (w 0x1fac3b1888f1132 0x400588b50026 0x2e001801f0012 0x240008489000d)))) (q (q (q (w 0x1e00f87eb0ec6 0x9d464d80111001 0x1d8c00388b5096a 0x2444788990fd6) (w 0x32003c00b003e 0x400188e30912 0x62005c01f0012 0x36004800502c2)) (q (w 0x10b42a784b301f9 0x25f402a82a111ca 0x1d8c38682170166 0x3401687eb0f1e) (w 0xf9c184886b001e 0x1644003800b116a 0x7c3488003003e 0x2e0b08024800f))) (q (q (w 0x177c015831f1b25 0xc3f5870d0016 0x25c1228827000a 0x12005c86b000a) (w 0x5c13a400d844e 0x233c4738d9b0fd2 0x2c45a800d0042 0x19fc43586851126)) (q (w 0x540048003000e 0x140ac82f2800f 0x3e00680088017 0x22543ee842d1269) (w 0xaf444788911132 0x239421681568023 0x4416e802f1372 0x2c00782bd0042)))))) (q (q (q (w 0x1c00180090cfa 0xc4ed82d6800f 0x4601180048017 0x224c16b83090016) (w 0xc00780070012 0x1c0978148800f 0xaa003c009000a 0x19fc003400b91ca)) (q (w 0x21c44d788f48027 0x2c0158d23063e 0x224c2ef83090022 0x4c342816b0e2e) (w 0x3c00380090006 0x1c00d803a800f 0x1e0048003001e 0x1a2c449801d0d0e))) (q (q (w 0x287c552400b800e 0x1a1c0a581070612 0x2c435800d057a 0x2400388930006) (w 0xaca001c0070d16 0x24001809501c6 0x6480050002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h71 h73 h95 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3929,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1153 u7 7) u55 55),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z521,Z4061,Z521,Z521⟩,Z1344,(R u98 Z2151 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z705,(R (R Z1496 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),(R u128 Z2477 128),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3951,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1200,Z2017,Z2977⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,Z1395,Z2198,Z3325⟩,⟨(R Z748 u7 7),Z1519,Z2344,Z3637⟩,⟨Z961,(R (R Z1794 u67 67) u97 97),Z2630,Z3847⟩⟩,⟨⟨⟨Z365,(R (R Z3976 u53 53) u117 117),Z365,Z365⟩,Z1242,Z2052,Z3086⟩,⟨⟨Z615,Z4127,Z615,Z615⟩,Z1420,Z2240,Z3456⟩,⟨Z786,Z1548,Z2369,Z3703⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),(R Z2671 u50 50),Z3878⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4038,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u18 Z1293 18),Z2096,Z3195⟩,⟨⟨(R u73 Z650 73),Z4157,(R u73 Z650 73),(R u73 Z650 73)⟩,Z1443,Z2268,Z3517⟩,⟨Z808,Z1618,(R u63 Z2399 63),Z3756⟩,⟨(R u18 Z1088 18),(R (R (R Z1903 u69 69) u97 97) u117 117),(R (R Z2801 u114 114) u117 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3935 u53 53) u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u71 Z1161 71),(R Z1979 u55 55),Z2948⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,(R Z1366 u59 59),(R u98 Z2158 98),(R u128 (R u127 Z3297 127) 128)⟩,⟨Z714,Z1500,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1751,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3816⟩⟩,⟨⟨⟨Z289,Z3957,Z289,Z289⟩,Z1213,Z2025,(R Z2990 u50 50)⟩,⟨⟨Z588,Z4111,Z588,Z588⟩,Z1400,(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨(R u71 Z752 71),Z1528,Z2354,Z3644⟩,⟨Z970,Z1799,(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨(R u71 Z384 71),Z4017,(R u71 Z384 71),(R u71 Z384 71)⟩,(R (R Z1260 u9 9) u17 17),Z2061,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1425,Z2250,Z3463⟩,⟨Z790,(R u63 Z1560 63),Z2375,Z3718⟩,⟨Z1023,(R u98 Z1839 98),Z2682,Z3883⟩⟩,⟨⟨⟨Z471,Z4044,Z471,Z471⟩,(R u18 Z1306 18),(R u73 Z2106 73),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u73 Z657 73),(R (R Z4161 u53 53) u117 117),(R u73 Z657 73),(R u73 Z657 73)⟩,Z1452,Z2274,Z3542⟩,⟨Z812,(R Z1629 u64 64),Z2446,Z3761⟩,⟨(R u82 Z1107 82),(R u34 Z1910 34),Z2871,(R (R Z3913 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z159,Z3939,Z159,Z159⟩,Z1184,(R u71 Z1988 71),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u73 Z541 73),Z4073,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1375,Z2166,(R u128 Z3316 128)⟩,⟨Z719,Z1504,Z2332,Z3616⟩,⟨Z926,Z1764,Z2594,Z3829⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3963,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1218,Z2039,Z3001⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,Z1406,Z2226,Z3357⟩,⟨Z778,Z1534,Z2359,Z3680⟩,⟨(R u18 Z983 18),(R u34 Z1810 34),Z2652,Z3863⟩⟩,⟨⟨⟨Z405,Z4024,Z405,Z405⟩,(R u73 Z1267 73),Z2067,(R u128 Z3110 128)⟩,⟨⟨Z632,Z4137,Z632,Z632⟩,Z1429,Z2255,Z3488⟩,⟨Z794,(R u63 Z1568 63),Z2380,Z3724⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),Z1852,(R Z2699 u114 114),Z3895⟩⟩,⟨⟨⟨(R u73 Z492 73),Z4049,(R u73 Z492 73),(R u73 Z492 73)⟩,(R u82 Z1325 82),(R u34 Z2122 34),(R u128 Z3216 128)⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,(R Z1469 u61 61),Z2283,Z3572⟩,⟨Z816,(R u128 Z1645 128),(R Z2456 u64 64),Z3765⟩,⟨(R u82 Z1114 82),(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3945,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1192,Z2011,Z2966⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),(R Z2191 u59 59),Z3320⟩,⟨Z723,Z1512,Z2339,Z3620⟩,⟨(R Z941 u17 17),Z1777,(R (R Z2616 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z3969,(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,Z1231,Z2043,(R Z3016 u114 114)⟩,⟨⟨Z611,Z4121,Z611,Z611⟩,Z1413,Z2231,Z3439⟩,⟨Z782,Z1540,Z2364,Z3686⟩,⟨(R u82 Z999 82),(R u34 Z1815 34),Z2656,Z3873⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4031,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1274,(R (R Z2089 u9 9) u33 33),Z3117⟩,⟨⟨(R Z643 u9 9),(R (R Z4153 u53 53) u117 117),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1437,Z2259,Z3495⟩,⟨Z804,(R u63 Z1573 63),(R u63 Z2392 63),Z3737⟩,⟨(R u18 Z1081 18),(R (R Z1875 u33 33) u53 53),Z2773,Z3901⟩⟩,⟨⟨⟨Z512,Z4055,Z512,Z512⟩,(R u82 Z1332 82),(R u34 Z2132 34),(R u63 Z3246 63)⟩,⟨Z694,Z1478,(R Z2299 u61 61),Z3582⟩,⟨Z821,(R Z1653 u95 95),(R Z2461 u64 64),Z3784⟩,⟨Z1126,(R u98 Z1938 98),(R Z2908 u119 119),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3930,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,(R (R Z1154 u7 7) u55 55),Z1955,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z522,Z4062,Z522,Z522⟩,Z1349,(R u98 Z2152 98),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z707,(R (R Z1497 u95 95) u125 125),(R Z2324 u111 111),Z3591⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R u128 Z2480 128),Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3952,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1201,Z2019,Z2978⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,Z1397,Z2211,Z3327⟩,⟨(R Z749 u7 7),Z1520,Z2345,Z3639⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1795 u67 67) u97 97),Z2636,Z3848⟩⟩,⟨⟨⟨(R Z377 u7 7),Z3977,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1248,Z2055,Z3087⟩,⟨⟨Z616,(R (R Z4128 u53 53) u117 117),Z616,Z616⟩,Z1421,Z2242,Z3458⟩,⟨Z787,Z1551,Z2370,Z3704⟩,⟨(R u82 Z1010 82),(R u98 Z1836 98),Z2679,Z3880⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4039,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u18 Z1299 18),(R u73 Z2097 73),Z3196⟩,⟨⟨(R u73 Z651 73),(R (R Z4158 u53 53) u117 117),(R u73 Z651 73),(R u73 Z651 73)⟩,Z1445,Z2269,Z3524⟩,⟨Z809,Z1620,(R u63 Z2401 63),Z3758⟩,⟨(R u18 Z1089 18),(R (R (R Z1904 u69 69) u97 97) u117 117),(R (R Z2802 u114 114) u117 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u71 Z1167 71),(R (R Z1982 u7 7) u55 55),Z2958⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,(R Z1367 u59 59),(R u98 Z2160 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z716,Z1501,Z2329,Z3613⟩,⟨Z917,Z1752,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3817⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3958,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1214,Z2028,(R Z2991 u50 50)⟩,⟨⟨Z590,Z4112,Z590,Z590⟩,Z1401,(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨(R u71 Z755 71),Z1529,Z2355,Z3661⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4018,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1262,Z2062,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1426,Z2252,Z3464⟩,⟨Z791,(R u63 Z1562 63),Z2376,Z3719⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1840 98),(R Z2695 u114 114),Z3884⟩⟩,⟨⟨⟨Z472,(R (R Z4045 u53 53) u117 117),Z472,Z472⟩,(R u82 Z1316 82),(R u73 Z2109 73),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,Z1453,Z2275,Z3543⟩,⟨Z813,(R Z1630 u64 64),Z2448,Z3762⟩,⟨(R u82 Z1108 82),(R u34 Z1916 34),Z2872,Z3914⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3940,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1187,(R u71 Z1991 71),(R Z2962 u123 123)⟩,⟨⟨(R u73 Z542 73),(R (R Z4074 u53 53) u117 117),(R u73 Z542 73),(R u73 Z542 73)⟩,Z1381,Z2170,Z3317⟩,⟨Z720,Z1507,Z2333,Z3617⟩,⟨Z935,Z1765,Z2598,Z3830⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3964,(R u71 Z336 71),(R u71 Z336 71)⟩,Z1222,Z2040,(R Z3012 u114 114)⟩,⟨⟨Z606,Z4118,Z606,Z606⟩,Z1407,Z2228,Z3397⟩,⟨Z779,Z1535,Z2361,Z3682⟩,⟨(R u18 Z985 18),(R u34 Z1811 34),Z2653,Z3864⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4025,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1268,Z2076,(R u128 Z3114 128)⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,Z1430,Z2256,Z3489⟩,⟨Z795,(R u63 Z1569 63),(R u63 Z2385 63),Z3726⟩,⟨(R (R (R Z1074 u69 69) u81 81) u117 117),Z1854,Z2753,Z3896⟩⟩,⟨⟨⟨Z497,Z4050,Z497,Z497⟩,(R u82 Z1328 82),(R u34 Z2125 34),(R u128 Z3219 128)⟩,⟨⟨Z674,Z4166,Z674,Z674⟩,(R Z1470 u61 61),Z2285,Z3574⟩,⟨Z817,(R u128 Z1648 128),(R Z2458 u64 64),Z3771⟩,⟨(R u82 Z1115 82),(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3946,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1196,Z2013,Z2968⟩,⟨⟨(R u73 Z550 73),Z4078,(R u73 Z550 73),(R u73 Z550 73)⟩,(R (R Z1392 u95 95) u123 123),(R Z2193 u59 59),Z3321⟩,⟨Z724,Z1513,Z2341,Z3632⟩,⟨Z948,Z1778,(R (R Z2619 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z3971,(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,Z1235,Z2044,(R Z3017 u114 114)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,Z1414,Z2233,Z3445⟩,⟨Z783,Z1542,Z2365,Z3688⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),Z2664,Z3874⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4032,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u73 Z1277 73),Z2091,(R Z3121 u123 123)⟩,⟨⟨(R u73 Z645 73),Z4154,(R u73 Z645 73),(R u73 Z645 73)⟩,Z1439,Z2262,Z3496⟩,⟨Z805,Z1606,(R u63 Z2394 63),Z3738⟩,⟨(R u18 Z1082 18),(R (R Z1877 u33 33) u53 53),(R (R Z2776 u50 50) u53 53),Z3902⟩⟩,⟨⟨⟨Z518,Z4056,Z518,Z518⟩,Z1337,(R u34 Z2134 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z695,Z1490,(R Z2300 u61 61),Z3585⟩,⟨Z827,(R u34 Z1723 34),(R u128 Z2473 128),Z3787⟩,⟨Z1129,(R u98 Z1942 98),Z2912,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3931,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1155 u7 7) u55 55),Z1958,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R Z1363 u59 59),(R u98 Z2154 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z709,(R Z1498 u125 125),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2483 u111 111),Z3800⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,Z1202,Z2020,Z2984⟩,⟨⟨Z584,(R (R Z4109 u53 53) u117 117),Z584,Z584⟩,Z1398,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨(R Z750 u7 7),Z1525,Z2348,Z3641⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z1796 u67 67) u97 97),(R (R Z2641 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3979,(R Z378 u7 7),(R Z378 u7 7)⟩,(R (R Z1256 u9 9) u17 17),Z2057,Z3091⟩,⟨⟨Z617,Z4129,Z617,Z617⟩,Z1423,Z2243,Z3460⟩,⟨Z788,Z1552,Z2371,Z3706⟩,⟨(R u82 Z1011 82),(R u98 Z1837 98),Z2680,Z3881⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4040,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u18 Z1302 18),Z2102,Z3197⟩,⟨⟨Z654,(R (R Z4159 u53 53) u117 117),Z654,Z654⟩,Z1446,Z2270,Z3536⟩,⟨Z810,Z1623,(R u63 Z2402 63),Z3759⟩,⟨(R u18 Z1094 18),Z1905,(R (R Z2804 u114 114) u117 117),Z3909⟩⟩⟩,⟨⟨⟨⟨Z146,Z3937,Z146,Z146⟩,(R (R Z1177 u95 95) u119 119),(R (R Z1983 u7 7) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z533 u9 9),Z4069,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1369,(R u98 Z2161 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z717,Z1502,Z2330,Z3614⟩,⟨Z922,Z1754,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3823⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3959,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1215,Z2031,Z2994⟩,⟨⟨Z591,Z4113,Z591,Z591⟩,Z1403,Z2223,Z3339⟩,⟨(R (R Z773 u95 95) u111 111),Z1532,Z2356,Z3668⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u71 Z386 71),Z4019,(R u71 Z386 71),(R u71 Z386 71)⟩,(R u73 Z1264 73),Z2064,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z627,Z4135,Z627,Z627⟩,Z1427,Z2253,Z3465⟩,⟨Z792,(R u63 Z1563 63),Z2378,Z3721⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1841 98),(R Z2696 u114 114),Z3885⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4046,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u82 Z1319 82),(R Z2111 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u73 Z663 73),Z4163,(R u73 Z663 73),(R u73 Z663 73)⟩,Z1455,Z2276,Z3553⟩,⟨Z814,(R Z1631 u64 64),Z2450,Z3763⟩,⟨(R u82 Z1109 82),(R u34 Z1917 34),Z2875,Z3915⟩⟩⟩,⟨⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z1190,(R u71 Z1997 71),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z544,Z4075,Z544,Z544⟩,(R Z1388 u95 95),Z2174,Z3318⟩,⟨Z721,Z1509,Z2335,Z3618⟩,⟨Z936,(R Z1768 u33 33),Z2610,Z3831⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3965,(R u71 Z346 71),(R u71 Z346 71)⟩,Z1225,Z2041,(R Z3013 u114 114)⟩,⟨⟨Z607,(R (R Z4119 u53 53) u117 117),Z607,Z607⟩,Z1410,Z2229,Z3399⟩,⟨Z780,Z1536,Z2362,Z3683⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),Z2654,Z3866⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z4029 u53 53) u117 117),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u73 Z1271 73),(R (R Z2086 u9 9) u33 33),(R u128 Z3115 128)⟩,⟨⟨Z634,Z4139,Z634,Z634⟩,Z1432,Z2257,Z3491⟩,⟨Z796,(R u63 Z1571 63),(R u63 Z2388 63),Z3733⟩,⟨Z1076,Z1856,Z2767,Z3897⟩⟩,⟨⟨⟨Z498,Z4053,Z498,Z498⟩,(R u82 Z1329 82),(R u34 Z2128 34),Z3222⟩,⟨⟨Z675,Z4167,Z675,Z675⟩,(R Z1471 u61 61),Z2294,Z3575⟩,⟨Z818,(R u128 Z1650 128),(R Z2459 u64 64),Z3773⟩,⟨(R u82 Z1119 82),(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3949,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1197,Z2014,Z2969⟩,⟨⟨(R u73 Z551 73),Z4103,(R u73 Z551 73),(R u73 Z551 73)⟩,(R (R Z1393 u95 95) u123 123),(R Z2195 u59 59),Z3323⟩,⟨Z725,Z1515,Z2342,Z3633⟩,⟨Z950,Z1780,(R (R Z2620 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z3972,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,Z1236,Z2046,Z3071⟩,⟨⟨Z613,Z4123,Z613,Z613⟩,Z1415,Z2235,Z3451⟩,⟨Z784,Z1545,Z2367,Z3691⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),Z2665,Z3875⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4034,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u73 Z1280 73),Z2093,Z3177⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,Z1440,Z2265,Z3498⟩,⟨Z806,Z1607,(R u63 Z2396 63),Z3739⟩,⟨(R u18 Z1083 18),Z1880,(R (R Z2778 u50 50) u53 53),Z3903⟩⟩,⟨⟨⟨Z519,Z4059,Z519,Z519⟩,Z1341,(R u98 Z2145 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z697,(R Z1494 u95 95),(R Z2302 u61 61),Z3586⟩,⟨Z829,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2474,Z3789⟩,⟨Z1130,(R u98 Z1948 98),Z2921,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u71 Z1158 71),Z1959,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z530,Z4064,Z530,Z530⟩,(R Z1364 u59 59),(R u98 Z2157 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z713,(R (R Z1499 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u82 Z910 82),Z1746,Z2488,Z3813⟩⟩,⟨⟨⟨Z288,(R (R Z3956 u53 53) u117 117),Z288,Z288⟩,Z1212,Z2021,(R Z2989 u50 50)⟩,⟨⟨Z587,Z4110,Z587,Z587⟩,Z1399,(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨Z751,Z1527,Z2351,Z3642⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1798 u67 67) u97 97),(R (R Z2642 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u71 Z382 71),Z3980,(R u71 Z382 71),(R u71 Z382 71)⟩,(R (R Z1259 u9 9) u17 17),Z2059,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,Z1424,Z2247,Z3462⟩,⟨Z789,(R u63 Z1557 63),Z2374,Z3716⟩,⟨Z1021,(R u98 Z1838 98),Z2681,Z3882⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4041,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u18 Z1303 18),(R u73 Z2103 73),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u73 Z656 73),(R (R Z4160 u53 53) u117 117),(R u73 Z656 73),(R u73 Z656 73)⟩,Z1447,Z2272,Z3540⟩,⟨Z811,(R Z1628 u64 64),Z2435,Z3760⟩,⟨(R u82 Z1103 82),(R u34 Z1906 34),Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨Z158,Z3938,Z158,Z158⟩,Z1182,(R (R Z1984 u7 7) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u73 Z539 73),Z4070,(R u73 Z539 73),(R u73 Z539 73)⟩,Z1370,(R u98 Z2163 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z718,Z1503,Z2331,Z3615⟩,⟨Z924,Z1763,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3826⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3960,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1216,Z2033,Z2995⟩,⟨⟨Z604,Z4114,Z604,Z604⟩,Z1404,Z2224,Z3341⟩,⟨Z777,Z1533,Z2357,Z3670⟩,⟨(R u18 Z981 18),(R u34 Z1802 34),Z2647,Z3861⟩⟩,⟨⟨⟨Z391,Z4022,Z391,Z391⟩,Z1265,Z2065,(R u128 Z3109 128)⟩,⟨⟨Z628,(R (R Z4136 u53 53) u117 117),Z628,Z628⟩,Z1428,Z2254,Z3467⟩,⟨Z793,(R u63 Z1566 63),Z2379,Z3722⟩,⟨Z1051,Z1850,(R Z2697 u114 114),Z3886⟩⟩,⟨⟨⟨(R u73 Z488 73),Z4048,(R u73 Z488 73),(R u73 Z488 73)⟩,(R u82 Z1323 82),(R u34 Z2119 34),(R u128 Z3215 128)⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1464,Z2281,Z3559⟩,⟨Z815,Z1644,Z2453,Z3764⟩,⟨(R u82 Z1113 82),(R u34 Z1918 34),Z2878,Z3916⟩⟩⟩,⟨⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z1191,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z545,Z4076,Z545,Z545⟩,(R (R Z1389 u95 95) u123 123),Z2179,Z3319⟩,⟨Z722,Z1510,Z2337,Z3619⟩,⟨(R Z940 u17 17),(R Z1769 u33 33),(R (R Z2615 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z3966,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,Z1230,Z2042,(R Z3015 u114 114)⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,Z1412,Z2230,Z3424⟩,⟨Z781,Z1538,Z2363,Z3684⟩,⟨(R u82 Z998 82),(R u34 Z1814 34),Z2655,Z3868⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4030,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u73 Z1273 73),(R (R Z2088 u9 9) u33 33),(R u128 Z3116 128)⟩,⟨⟨(R Z639 u9 9),Z4140,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1436,Z2258,Z3493⟩,⟨Z797,(R u63 Z1572 63),(R u63 Z2390 63),Z3735⟩,⟨(R u18 Z1077 18),Z1867,Z2768,Z3900⟩⟩,⟨⟨⟨(R Z511 u66 66),Z4054,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1331 82),(R u34 Z2131 34),(R Z3228 u125 125)⟩,⟨Z677,(R Z1473 u61 61),(R Z2297 u61 61),Z3579⟩,⟨Z820,(R u128 Z1651 128),(R Z2460 u64 64),Z3774⟩,⟨(R u82 Z1120 82),(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z3950,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1199,Z2016,Z2971⟩,⟨⟨(R u73 Z554 73),Z4104,(R u73 Z554 73),(R u73 Z554 73)⟩,Z1394,(R Z2196 u59 59),Z3324⟩,⟨Z747,Z1516,Z2343,Z3635⟩,⟨Z952,Z1789,Z2623,Z3841⟩⟩,⟨⟨⟨Z353,Z3975,Z353,Z353⟩,Z1239,Z2047,Z3085⟩,⟨⟨Z614,Z4124,Z614,Z614⟩,Z1418,Z2239,Z3452⟩,⟨Z785,Z1546,Z2368,Z3697⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),(R Z2670 u50 50),Z3876⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4035,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u18 Z1290 18),(R u73 Z2094 73),Z3194⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,Z1442,Z2267,Z3500⟩,⟨Z807,Z1617,(R u63 Z2398 63),Z3745⟩,⟨(R u18 Z1087 18),(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z2800 u114 114) u117 117),Z3906⟩⟩,⟨⟨⟨Z520,(R (R Z4060 u53 53) u117 117),Z520,Z520⟩,Z1342,(R u98 Z2148 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2307,Z3587⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),(R u128 Z2475 128),Z3791⟩,⟨(R Z1151 u55 55),(R u98 Z1949 98),Z2922,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
