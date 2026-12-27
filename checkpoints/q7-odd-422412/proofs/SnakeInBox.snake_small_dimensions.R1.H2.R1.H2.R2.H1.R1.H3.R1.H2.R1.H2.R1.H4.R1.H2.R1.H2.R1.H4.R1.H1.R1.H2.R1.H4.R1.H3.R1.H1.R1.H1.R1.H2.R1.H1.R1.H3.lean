import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1425243 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 112434528969722038816768052) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 417827) (lf 3416479) (lf 417827) (lf 417827)) (node (lf 106115557187757) (lf 119859250413626) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769369)) (node (node (lf 9731956871) (lf 16846315755) (lf 9731956871) (lf 9731956871)) (node (lf 129204361732267) (lf 12886147096) (lf 129204361732267) (lf 129204361732267)) (node (lf 680003) (lf 1597526) (lf 680003) (lf 680003)) (lf 1843297)) (node (node (lf 32437673631771) (lf 3244301) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450033) (lf 123155772080156) (lf 1450033) (lf 1450033)) (node (lf 15638012103) (lf 123159932829786) (lf 15638012103) (lf 15638012103)) (lf 2007269)) (node (node (lf 53328528793629) (lf 3408225) (lf 53328528793629) (lf 53328528793629)) (node (lf 1368215) (lf 704547) (lf 1368215) (lf 1368215)) (node (lf 132506252353737) (lf 138553901154406) (lf 132506252353737) (lf 132506252353737)) (lf 139104127639725))) (node (node (node (lf 11208351879) (lf 9150688575524852891828) (lf 11208351879) (lf 11208351879)) (node (lf 1859747) (lf 86871082516496) (lf 1859747) (lf 1859747)) (node (lf 139100906021037) (lf 1597632) (lf 139100906021037) (lf 139100906021037)) (lf 1558296054712582170)) (node (node (lf 11745222791) (lf 1711436585663037532) (lf 11745222791) (lf 11745222791)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (node (lf 1859779) (lf 16107724912) (lf 1859779) (lf 1859779)) (lf 1585320401054597152)) (node (node (lf 120409073885339) (lf 3522847) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607919) (lf 12886196254) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432139) (lf 15369764960) (lf 14027432139) (lf 14027432139)) (lf 1908841)) (node (node (lf 53328528777241) (lf 3539297) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581225) (lf 16107462768) (lf 1581225) (lf 1581225)) (node (lf 7852433491) (lf 138555109113976) (lf 7852433491) (lf 7852433491)) (lf 1657386792259289136))) (node (node (node (lf 84122371432583) (lf 991319) (lf 84122371432583) (lf 84122371432583)) (node (lf 1876141) (lf 9664380944) (lf 1876141) (lf 1876141)) (node (lf 106115557073053) (lf 1876160) (lf 106115557073053) (lf 106115557073053)) (lf 68725718605853)) (node (node (lf 17044108140563) (lf 1139548161054703804) (lf 17044108140563) (lf 17044108140563)) (node (lf 11879686285) (lf 131951596797976) (lf 11879686285) (lf 11879686285)) (node (lf 1745097) (lf 15033172054) (lf 1745097) (lf 1745097)) (lf 1859683)) (node (node (lf 8117414157133615890572) (lf 3506491) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 132504104607889) (lf 123155906297886) (lf 132504104607889) (lf 132504104607889)) (node (lf 122059348295822) (lf 138553498501216) (lf 122059348295822) (lf 122059348295822)) (lf 136904835915945)) (node (node (lf 106113677910161) (lf 3506545) (lf 106113677910161) (lf 106113677910161)) (node (lf 2039961) (lf 12886327342) (lf 2039961) (lf 2039961)) (lf 14564368533) (lf 1990771))) (node (node (node (lf 1171471) (lf 8121131097) (lf 1171471) (lf 1171471)) (node (lf 1450153) (lf 136349106503696) (lf 1450153) (lf 1450153)) (node (lf 9298010295745849426076) (lf 16241918066) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1843423)) (node (node (lf 10671546503) (lf 2048222) (lf 10671546503) (lf 10671546503)) (node (lf 96768768688294) (lf 102265050841116) (lf 96768768688294) (lf 96768768688294)) (node (lf 1876181) (lf 16107044950) (lf 1876181) (lf 1876181)) (lf 958565)) (node (node (lf 122606352326811) (lf 3277139) (lf 122606352326811) (lf 122606352326811)) (node (lf 7852171315) (lf 11678277678) (lf 7852171315) (lf 7852171315)) (node (lf 15101206729) (lf 16913309820) (lf 15101206729) (lf 15101206729)) (lf 1126029664987136202)) (node (node (lf 123708011454621) (lf 3424633) (lf 123708011454621) (lf 123708011454621)) (node (lf 1126003273486450842) (lf 136351119769646) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 5839151127) (lf 1126034063570518194)))) (node (node (node (node (lf 1335431) (lf 139104933028083) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 3383707) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 15369453626) (lf 106115557187741) (lf 106115557187741)) (lf 1117012018828214424)) (node (node (lf 96217938927759) (lf 16846315739) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053944578930204834) (lf 13087473688) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1630403) (lf 14631329882) (lf 1630403) (lf 1630403)) (lf 1585320401323098192)) (node (node (lf 50029859676187) (lf 3522845) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751783085) (lf 136349911810076) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663051) (lf 15369715802) (lf 1663051) (lf 1663051)) (lf 127558852821158)) (node (node (lf 18144022437905) (lf 3440993) (lf 18144022437905) (lf 18144022437905)) (node (lf 11946737814) (lf 1335382) (lf 11946737814) (lf 11946737814)) (node (lf 1728595) (lf 136355146301546) (lf 1728595) (lf 1728595)) (lf 139104396091565))) (node (node (node (lf 13355835527) (lf 9298276040562678857908) (lf 13355835527) (lf 13355835527)) (node (lf 1417379) (lf 10939924496) (lf 1417379) (lf 1417379)) (node (lf 139100906021021) (lf 1572950) (lf 139100906021021) (lf 139100906021021)) (lf 1810525)) (node (node (lf 114909770817673) (lf 1711436585662906428) (lf 114909770817673) (lf 114909770817673)) (node (lf 12684992683) (lf 15369175064) (lf 12684992683) (lf 12684992683)) (node (lf 696397) (lf 16241942642) (lf 696397) (lf 696397)) (lf 1013431976714764448)) (node (node (lf 119857371906203) (lf 3326259) (lf 119857371906203) (lf 119857371906203)) (node (lf 106114751766673) (lf 13087522846) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832771277) (lf 131956428636256) (lf 14832771277) (lf 14832771277)) (lf 136905372803303)) (node (node (lf 53328528777233) (lf 3391851) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581209) (lf 16241680498) (lf 1581209) (lf 1581209)) (lf 5704933397) (lf 132506990739664))) (node (node (node (lf 900812294652559497) (lf 942183) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1026919682631073954) (lf 123154966773776) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 139101174472877) (lf 15436611686) (lf 139101174472877) (lf 139101174472877)) (lf 68725987057693)) (node (node (lf 17044108140551) (lf 1139548161054572732) (lf 17044108140551) (lf 17044108140551)) (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (node (lf 1876169) (lf 1876054) (lf 1876169) (lf 1876169)) (lf 133606435250403)) (node (node (lf 1288047087694594070) (lf 3522875) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 11289920812058490978322) (lf 15369224222) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1712209) (lf 16108003440) (lf 1712209) (lf 1712209)) (lf 9150666052578913616040)) (node (node (lf 123708011454623) (lf 3539313) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414163272303001626) (lf 13087653934) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 16443482325) (lf 64329148424243))) (node (node (node (lf 25840603766799) (lf 1693419988130267224) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400875) (lf 85772107743256) (lf 1400875) (lf 1400875)) (node (lf 12953559217) (lf 16644571256) (lf 12953559217) (lf 12953559217)) (lf 1827035)) (node (node (lf 86871620378758) (lf 3227907) (lf 86871620378758) (lf 86871620378758)) (node (lf 96768768688270) (lf 12886179868) (lf 96768768688270) (lf 96768768688270)) (node (lf 1026937276964864194) (lf 16241279062) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 1876195)) (node (node (lf 122606352326807) (lf 3359067) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548469) (lf 12483584058) (lf 1548469) (lf 1548469)) (node (lf 16175079633) (lf 131956831289446) (lf 16175079633) (lf 16175079633)) (lf 1126029114627145898)) (node (node (lf 106113677861009) (lf 3449251) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126002723126591642) (lf 12886425658) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 66526963769431) (lf 1126034063570387122)))) (node (node (node (node (lf 13020446854) (lf 139104664576181) (lf 13020446854) (lf 13020446854)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 103916399665309) (lf 136351925076026) (lf 103916399665309) (lf 103916399665309)) (lf 1794139)) (node (node (lf 10671497359) (lf 16846315707) (lf 10671497359) (lf 10671497359)) (node (lf 1417261) (lf 10201251864) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 15033983072) (lf 1663171) (lf 1663171)) (lf 1585320401323098144)) (node (node (lf 50031738724379) (lf 3359007) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751783081) (lf 138548935098396) (lf 106114751783081) (lf 106114751783081)) (node (lf 1053962173263995074) (lf 136354072559706) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 127558852591782)) (node (node (lf 53328528793625) (lf 3490145) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581237) (lf 14631067738) (lf 1581237) (lf 1581237)) (node (lf 102158438002440724053245970) (lf 136355548954736) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298226494919463764140))) (node (node (node (lf 11208417415) (lf 991347) (lf 11208417415) (lf 11208417415)) (node (lf 1417385) (lf 12886081552) (lf 1417385) (lf 1417385)) (node (lf 106115557138589) (lf 14631305306) (lf 106115557138589) (lf 106115557138589)) (lf 68725987057755)) (node (node (lf 5570453523) (lf 1711436585126035516) (lf 5570453523) (lf 5570453523)) (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (node (lf 1646787) (lf 16644595832) (lf 1646787) (lf 1646787)) (lf 1013431976714698912)) (node (node (lf 85837127537679366701088780) (lf 3359035) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 132504104607917) (lf 10603905054) (lf 132504104607917) (lf 132504104607917)) (node (lf 122059750981830) (lf 133055940280416) (lf 122059750981830) (lf 122059750981830)) (lf 132506789404873)) (node (node (lf 53328528744465) (lf 3506539) (lf 53328528744465) (lf 53328528744465)) (node (lf 2040001) (lf 16644333688) (lf 2040001) (lf 2040001)) (lf 16443416787) (lf 132506990543024))) (node (node (node (lf 2885787659) (lf 942167) (lf 2885787659) (lf 2885787659)) (node (lf 15503581351) (lf 15369109520) (lf 15503581351) (lf 15503581351)) (node (lf 139101174472861) (lf 15705047146) (lf 139101174472861) (lf 139101174472861)) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 1139548160517701820) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906349229) (lf 138548666662936) (lf 15906349229) (lf 15906349229)) (node (lf 1745101) (lf 15435874390) (lf 1745101) (lf 1745101)) (lf 8634112179769926238370)) (node (node (lf 1288047087694594062) (lf 3350935) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 12550840499) (lf 126454441230366) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192721) (lf 16242221170) (lf 62128917192721) (lf 62128917192721)) (lf 1630362445917470762)) (node (node (lf 106113677893785) (lf 3342709) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414163272302936090) (lf 11677646894) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 5973401683) (lf 134706483716275))) (node (node (node (lf 25840603750411) (lf 16980599027) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827831894059) (lf 86871619387416) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953460897) (lf 16913006716) (lf 12953460897) (lf 12953460897)) (lf 14967070879)) (node (node (lf 1253401) (lf 3260675) (lf 1253401) (lf 1253401)) (node (lf 96768768655502) (lf 10469687324) (lf 96768768655502) (lf 96768768655502)) (node (lf 15503777927) (lf 16643981398) (lf 15503777927) (lf 15503777927)) (lf 1908965)) (node (node (lf 999887088878010510) (lf 3391835) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 2007221) (lf 1573027) (lf 2007221) (lf 2007221)) (node (lf 15101206673) (lf 133056342933606) (lf 15101206673) (lf 15101206673)) (lf 1941613)) (node (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548349) (lf 13087752250) (lf 1548349) (lf 1548349)) (lf 53332287348761) (lf 1126033512673722546)))) (node (node (node (node (lf 10134610055) (lf 9298276040563618513076) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 103916399599773) (lf 138550948364346) (lf 103916399599773) (lf 103916399599773)) (lf 1558296054712647706)) (node (node (lf 10671480967) (lf 2072701) (lf 10671480967) (lf 10671480967)) (node (lf 7315234829) (lf 119856968712216) (lf 7315234829) (lf 7315234829)) (node (lf 1728707) (lf 1876163) (lf 1728707) (lf 1728707)) (lf 1585320401323032608)) (node (node (lf 50031738740763) (lf 3408159) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783057) (lf 10940039198) (lf 106114751783057) (lf 106114751783057)) (node (lf 7315496973) (lf 138553095848026) (lf 7315496973) (lf 7315496973)) (lf 127008761233574)) (node (node (lf 53328528793617) (lf 3514795) (lf 53328528793617) (lf 53328528793617)) (node (lf 2039989) (lf 15033720928) (lf 2039989) (lf 2039989)) (node (lf 119860996235458) (lf 136355683172466) (lf 119860996235458) (lf 119860996235458)) (lf 1657386792527724592))) (node (node (node (lf 7305658333200028598407) (lf 991335) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482925) (lf 13087408144) (lf 1482925) (lf 1482925)) (node (lf 139101174472885) (lf 15033958496) (lf 139101174472885) (lf 139101174472885)) (lf 53332555816989)) (node (node (lf 1237015) (lf 1139548161054703836) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 128653061865496) (lf 12685025453) (lf 12685025453)) (node (lf 1679561) (lf 14630469718) (lf 1679561) (lf 1679561)) (lf 1013431976446263456)) (node (node (lf 85837127663781805736280076) (lf 3391803) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106114751733905) (lf 119857371365406) (lf 106114751733905) (lf 106114751733905)) (node (lf 122059750949006) (lf 136354475212896) (lf 122059750949006) (lf 122059750949006)) (lf 136904835915977)) (node (node (lf 106113677910173) (lf 3285391) (lf 106113677910173) (lf 106113677910173)) (node (lf 2039977) (lf 16912769148) (lf 2039977) (lf 2039977)) (lf 14832836821) (lf 132506722107568))) (node (node (node (lf 9887797121270329483274) (lf 843863) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15503515783) (lf 126453501706256) (lf 15503515783) (lf 15503515783)) (node (lf 139100905971869) (lf 16107700336) (lf 139100905971869) (lf 139100905971869)) (lf 8265136760400524181660)) (node (node (lf 10268893319) (lf 2056415) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 1876173) (lf 15704342614) (lf 1876173) (lf 1876173)) (lf 8929278099347788546210)) (node (node (lf 1288047087694561294) (lf 3547567) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 16308986035) (lf 136350046027806) (lf 16308986035) (lf 16308986035)) (node (lf 15101206733) (lf 16644874360) (lf 15101206733) (lf 15101206733)) (lf 1630361895557480490)) (node (node (lf 106113677893777) (lf 3252619) (lf 106113677893777) (lf 106113677893777)) (node (lf 1126003273486450858) (lf 15369355310) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 5973401623) (lf 138005018599603))) (node (node (node (lf 87420906365063) (lf 16980599019) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816082665643) (lf 10939990040) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115489988768) (lf 704579) (lf 106115489988768) (lf 106115489988768)) (lf 1826975)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 96218677297294) (lf 119857237147676) (lf 96218677297294) (lf 96218677297294)) (node (lf 14564270279) (lf 16912449622) (lf 14564270279) (lf 14564270279)) (lf 1941733)) (node (node (lf 1318945) (lf 3375457) (lf 1318945) (lf 1318945)) (node (lf 1466535) (lf 1597603) (lf 1466535) (lf 1466535)) (node (lf 132506252353741) (lf 136354877866086) (lf 132506252353741) (lf 132506252353741)) (lf 68727060930667)) (node (node (lf 123708011454609) (lf 3391869) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570860061) (lf 12482953274) (lf 68723570860061) (lf 68723570860061)) (lf 66526426882073) (lf 2007157)))))
set_option maxRecDepth 65536 in
private def p1425243 : Prog := (q (q (q (q (q (q (q (q (w 0xac2122c2830489 0xac61b2834b0302 0x97a13cc27b04f1 0xa0c126427b848a) (w 0xd6c0aa8296849b 0x92611f8248852f 0xd2e0aa806d0351 0xcd610782110669)) (q (w 0xcd41af82170679 0xdae023805486b7 0xbd617c821105e9 0x82a043c0870009) (w 0x40c18340dd81ba 0x42c17d4103863a 0x982081c103022a 0x12085c27f0502))) (q (q (w 0x99217cc32105c6 0xa0c12d430784ce 0xa04127425b84be 0xbf416d8004849f) (w 0xc8c17280048507 0xc2416e800485b7 0xb9c192800485bb 0x55e0ab813a85cb)) (q (w 0xb9e0df81c1045d 0xbf619f821106d1 0x44c184c0c3023d 0xc9604a80e28647) (w 0xd3a13fc28104fd 0x24a1b6c3310422 0x8c2171c33305c6 0x24a1b7c1bf0382)))) (q (q (q (w 0xc12177c35905de 0xb5a1acc2ff0422 0xc621b8c2cd0422 0xdd61858373842a) (w 0x9721bbc1990471 0x84419943798502 0xb2c002433386ae 0x48c09481c68597)) (q (w 0xb6417980048247 0xd440c8834085b3 0x4f40a742c18582 0x3fc04e80f485e7) (w 0x46606d81188683 0x28a0f2c1bf03c9 0x8fc12943518152 0x936126827c847f))) (q (q (w 0x2ea129c02700b9 0x9aa057c0ab015e 0x5cc11a426b8502 0xdee0ef822c84fb) (w 0x79a1bec02705b9 0x5640ab437f83be 0xa8c14f800482af 0x36e06d811e82b3)) (q (w 0x6aa09dc1610275 0x4d40c181af0296 0x11415e4135825e 0x6ec0da414b865e) (w 0x6d60aa81a882c3 0x692133c26704e1 0xa7e029827184f6 0x91a151c03500a5))))) (q (q (q (q (w 0x11c02942818502 0x976140825c8703 0x14a09dc15f0275 0x89411c415f8082) (w 0x8be10e822e8503 0x96e0c3825b0349 0x7e2132c26704c9 0x88411c426781ae)) (q (w 0x9ee13d80528707 0x8ba178c0ed05e1 0x11c0c4422f8406 0x6b40b781ae8313) (w 0x586044816082df 0x822093c12702cd 0x2240db41678382 0x28e04280a2835b))) (q (q (w 0x3720dbc1c1040d 0x70410540dd8382 0x4960928144840f 0xd420a2c1bd03a5) (w 0x6e410041bd810a 0x20604080d28373 0xb2a069c12102c9 0x22c0024121858e)) (q (w 0x59611d80008117 0x90a000c23d0001 0x9dc0b241d384ae 0x6137800082cb) (w 0x12100c2550495 0x22400240838106 0x21604280048113 0x12104c2eb0009)))) (q (q (q (w 0xbb4002420b85d2 0x1614580048477 0x24a001c0030125 0x4a40b0409385be) (w 0x6b60dd81ac82c3 0x24a044c1290111 0xcac1044093864e 0x82e194820a8413)) (q (w 0x1211dc32d0475 0x87411c4005851e 0x90e1118238847b 0x7f2043c003010d) (w 0x5320b6c1f902da 0x2cc0f2414d824a 0x47a0f2c1eb03de 0xc16c41eb8222))) (q (q (w 0x58e0b181fa83df 0x61a0fdc2f105e9 0x7c02e424b84ba 0x95601f8052803f) (w 0x47a0f7c2f703dd 0x6cc0ec425781a2 0x8ac08581a483b3 0x71c0a081c28217)) (q (w 0x4bc0e681e48283 0x14e1258052825f 0x7360f081090469 0x41608280d501f1) (w 0x3e20f2c30704d9 0x78c118424b81ae 0x79e13281e684bb 0x71604b813d0389)))))) (q (q (q (q (q (w 0x5540da826503d1 0x4fe09f814c83d3 0x6d20a6c21d06ed 0x1720aac15503ce) (w 0x3940f74025804a 0x6d60d981da80bb 0x2fa0edc18f04b5 0x7aa0dec0bd037a)) (q (w 0x1141a041e78196 0x7be021805483d7 0x3fc1a0824d06f5 0x21404180be843b) (w 0x5941208016817f 0xae0158012849b 0x26004800b038d 0x692005c02705e5))) (q (q (w 0xc10440278326 0x30c001420986aa 0x2ac0514265818a 0xc141426d8172) (w 0x20c05c426f8606 0x20e0498003010a 0x482129c19f04a5 0x59a090c2d30006)) (q (w 0xb720b9c23102e6 0xc4404f82778006 0x9de18882768507 0x3760fc816d01b9) (w 0x71a145c13d001d 0x5cc0e641b38366 0x42608481e1043e 0x49a0b3c27d02cd)))) (q (q (q (w 0x59c0db412782da 0x6340c782c482cf 0xafc0c9834682e7 0x7fc0b1417382e6) (w 0x6de0b982c082c7 0x5560c0806d02a9 0x36003800d0179 0x2ce05680b30171)) (q (w 0x4c4096813b025d 0x5ec0bf82a8825b 0xacc0be834e825f 0x604152412f825e) (w 0x4be097833d0662 0x482098c17d0615 0x6b209dc111021a 0x8840ec41298252))) (q (q (w 0x2e0cf800a82f7 0x21a084c08f0211 0x81c0fc40878126 0xc1c0d2416d82da) (w 0x6b6072808282ff 0x75202ec0e900b9 0x5040a241cd83be 0x99405f41418386)) (q (w 0x2fe06180c50126 0x5161ab80030475 0x3da0eac0890281 0x35c06e41d9844a) (w 0x78c0b3825c83bf 0x6ec001808883c3 0x7e604a81408113 0x81e16181910689))))) (q (q (q (q (w 0x8aa0ecc0d703b1 0x5620b1c18702c6 0x2120acc2ab0006 0x2240b641878006) (w 0x8220b6c0ed01d2 0xc1724209841a 0x1ac0348284843f 0x11402382b680d7)) (q (w 0x97602182b88457 0x99603180650525 0x9d210fc349043d 0x36404081b90402) (w 0x366063811e8103 0x6e607b80df0171 0x2ca100c0cb023d 0x6c02a40b3812a))) (q (q (w 0xbca13ec04704eb 0x10415e428f8042 0x49e09381fc8527 0x58e13f837902c5) (w 0x4620fec11105c5 0x4340fe40af815e 0x1460b8805083fb 0x6d20b8c11305c5)) (q (w 0x43c0b841b58442 0x886106833a82e3 0xaae0c6827104f9 0x51c00a80a70499) (w 0x3d411680310066 0x8fc13f815f009e 0x9a4130824903a6 0x80200ac04101fe)))) (q (q (q (w 0x39407482e302e2 0x8541b3404f8616 0x5e413d40a78422 0x14a07ac25b034a) (w 0x14e07a817502ee 0xd1207ac043053d 0x35c1ba41478336 0x24e049818682e3)) (q (w 0xb9a07ac18f01e9 0x8dc09b8139032e 0x4e601f824a826f 0xa2a0bac04700a5) (w 0x4401b8021012e 0xde11b81048023 0x5d2002c0030009 0x4161a28369031a))) (q (q (w 0x5de0cd819f059d 0x29c0bcc2210679 0x61e001820a814f 0x3c418d82110615) (w 0x82e0548092832f 0x24a0f0c11303c1 0x8dc07c80fb0202 0x21e043812681f7)) (q (w 0xd12093c19d046e 0xd8c1b482c303d6 0x1041a0419d860a 0xc141b482c305ae) (w 0x49e04481268083 0xbfa0afc06102bd 0x97402942158526 0x67c1b8422182ea))))))) (q (q (q (q (q (q (w 0x93603382aa845b 0xa820cbc0eb032d 0x45c13b425d80ca 0x8dc1178233016a) (w 0x40c12541178406 0x14c0ba803f05f6 0x3bc08b4053846e 0x14c108818b0636)) (q (w 0x3d415d822706ea 0x974185803502fa 0x65c18682c90542 0x3940a240538336) (w 0x47c06580cf0207 0x3a40a240cf80ee 0x8d411981e3040a 0x6941a5818b06ca))) (q (q (w 0x6c02b824904d2 0xd410880cf0532 0x13a067c115046e 0x3a4171404f80ee) (w 0x8d411981e3040a 0x6941a5818b0672 0x4e417f4117846e 0x9a4124836b00aa)) (q (w 0x13c148801b022e 0x8dc05380cf065e 0x6840cb812f022a 0x21e0448086809f) (w 0xaca001c00305b5 0x13c067c2a50422 0x13e0cd819701da 0x13c08bc0ed06e1)))) (q (q (q (w 0xa140658158809f 0x45c065c06700ca 0x17c08f809901ca 0x65c08a804f0273) (w 0xd1407a82c2809f 0xaf407a832e82eb 0xaca0bac1750422 0x1320f1c211006a)) (q (w 0x34c095816b002e 0x594000824104b2 0x74c0f7801b003a 0x69412d82690492) (w 0xcc021818f014a 0xb8418f82e30062 0x78c15282bd065e 0x7c40ba80e501d2))) (q (q (w 0x65c076812f014e 0x45c0cd804f0342 0x194030829a8003 0xa7403482b6802f) (w 0x13c0008017802e 0xd4c0c34001832e 0x60008052803b 0xa018c0770401)) (q (w 0xa5400240038686 0xa6c0368286800b 0x67c000403380d6 0x6d4056817a8003) (w 0x48401882888087 0x8b413e8290809b 0x6940c6833e809f 0xbfc027824504be))))) (q (q (q (q (w 0xd62027c2e30062 0x8b4029c211020a 0xda2027c185009e 0x13a035c2b50302) (w 0x3940d08197025e 0x9f400a404f81da 0xcfc170831f057a 0x65c11682ff054a)) (q (w 0x9240c281a1036e 0x6840db81a504d2 0x65c09740a5830a 0x88411640ad8342) (w 0x13c0db80ad014a 0x13e07681a1030a 0x66c1168053065d 0xcba027c04f01da))) (q (q (w 0xd40af40ad8336 0x66c1538301057e 0x2b4134824902ee 0x13415b40ad832e) (w 0x32c14e806900da 0x394027805f023e 0xcba026c0e9032e 0xbf2027c3450422)) (q (w 0x69402780cb831a 0x65c076819b025e 0x9d416640d38342 0x84417141058522) (w 0x35c053412b828a 0x15401f815f81f2 0xa44108829880ab 0x12c11b815e82cb)))) (q (q (q (w 0x15400d81650062 0x3b40cd822d0256 0x34c134824901ca 0x4e4074804d046e) (w 0x2b40d24031832e 0x6840018111036e 0x12e02981fc8007 0xc02580530149)) (q (w 0x65c0cd822d025e 0x77c10440038342 0xc0808089028a 0xc411b80e501da) (w 0x44403281588007 0xc00b810d0276 0xa72001c031032e 0xa12018c06700da))) (q (q (w 0xc6018828900ca 0xcda001c0e90005 0x67410882bd03d6 0x12e02782fd06b2) (w 0x13619c821106c9 0xa8a001c19f0005 0xc2c023818d04e2 0xa8418e819b061a)) (q (w 0xc164825d05f6 0xa8409881970002 0x67c0cb80010006 0xaec024803680ab) (w 0x19e0c68193061a 0xaec1248255006d 0xd40d280f504d2 0x66c186830b02fa)))))) (q (q (q (q (q (w 0x974150831d00ce 0x65c00080030592 0x1240b880f8806f 0x64c18682bb020e) (w 0x12618e8237031a 0x41c07c803f0545 0x9a415d80d70492 0xd40d280f506e6)) (q (w 0x66c185830d02fa 0x97401b82770092 0x65c15082370592 0x67c02a80010006) (w 0x844077831a806f 0xc2c0008003006e 0x29a000c0010006 0x14a001c0ed0486))) (q (q (w 0xe032800301da 0xc076823d014d 0xa0405340038002 0xc01bc00101da) (w 0xfe04781e08007 0x79a024c0010485 0x5415e805380ee 0x63412681a50522)) (q (w 0xc7c17f82e3025e 0x684197833f05c2 0x1240018065007a 0x5607480ed01ca) (w 0x5201ec0e502d9 0x51200ac0010502 0x83c1ae40498412 0x1041b14055841a)))) (q (q (q (w 0x19e10983668083 0xc00a80ed02f1 0x154033835e8007 0x19e000823c802b) (w 0x19c036c0ed014d 0x942001c00300cf 0xc08b407782fe 0x29611f804a8007)) (q (w 0x33a056c2150209 0xe00180eb01da 0x6dc025812f00ed 0xe0c11c82230342) (w 0xe400f40778002 0x8ec10882f8803f 0x7dc00440cf81da 0xe412940098472))) (q (q (w 0xc03780cf01a7 0x1bc019807680df 0x512037c0ed01d6 0x14e02981fd0422) (w 0x54c0d180a504d1 0x4640db80b503da 0x95c0d0812f00a6 0xe0c11c822301a2)) (q (w 0x3b407580e50002 0xc037807101d2 0x9407081d480a7 0xc0378071003e) (w 0x3b407480530002 0x3b405380ed06b6 0x384091808a803f 0x7e01b801e804b))))) (q (q (q (q (w 0x99a01bc1330259 0x3b401f4053844a 0x9601c8024807f 0x76a030c06101e9) (w 0x19c00f406f808a 0x1c6075812e80cf 0xdb203bc23f01e5 0xdb2039c06700e6)) (q (w 0xa04056408b80ce 0x1041128376815b 0x78c02b8247049e 0x6e00d83830422) (w 0xddc11282230095 0x2b41c18247049e 0x1f41b881650036 0x29c045807900fe))) (q (q (w 0x29a00dc07300be 0x19c00d836d029a 0x5bc0c1401b81da 0x3340954041835e) (w 0x102025c11f01ca 0x8341a6407382b6 0x1440d54079869e 0x2a401e4051832a)) (q (w 0x1f606b822503b2 0x4d40d7813f0081 0x14405282728083 0x1040a9815706fe) (w 0xbf419983770446 0x1fe1c183370642 0x144139823f0339 0x1040a9815706fe)))) (q (q (q (w 0xd8c19683770446 0xccc03f82110706 0x4ac058804d05fa 0x394074806706da) (w 0x47c03e80c101d6 0x3a4025806d0036 0x12e08d80418036 0x35c11281010079)) (q (w 0x52c0c8821c807b 0xcdc12182bd009e 0x872028c2fd06b2 0xb0c0278207008a) (w 0x14410883630486 0x44402682fd06b2 0xf407480db0256 0x1b4020801b0096))) (q (q (w 0x1ca01ec06d0706 0x3ac1ad836d006e 0xf400d838300ce 0x6e036823d00da) (w 0x22201bc0e90091 0x30c06281f901ca 0x34012803a807b 0x3a40fc81f701c6)) (q (w 0x25405c80a301d6 0xe0c08e835b0472 0x29c00d828103f6 0xee0888308804b) (w 0xf404a826d023d 0x7ec1c1802506b6 0x96053801b0502 0x2f4006800901c5)))))))) (q (q (q (q (q (q (w 0x48c04280c9012a 0x7ec06480950172 0x29c012801b06b6 0x6e07581588013) (w 0xb42012c25d0591 0xc601882a904ca 0xc201ec07704d1 0xc62018c05f01b2)) (q (w 0xc3a020c0a701da 0x2fc05e40018002 0x47c04c820a8093 0x13612e830e8097) (w 0x30c04f81010371 0x1341684051846e 0x7c03c4025804a 0x14406b80ed03f6))) (q (q (w 0x4a40a08014803f 0x23406f80ed0212 0x7c11b80d7007e 0x35406b8036802b) (w 0x82200ac0ed002a 0x704048835700a6 0x3a407280ed0376 0x24c08d80f6803f)) (q (w 0x39411b8051035a 0x19c02e403781d2 0xfe07480e5043e 0x12c02c800306d9) (w 0x3dc07480e501f6 0xdc01f82370202 0x7ec0768015003e 0xe00a801f006e)))) (q (q (q (w 0xbc02d805706e1 0x7d409583250646 0x86c00c81c90386 0x25412482790092) (w 0x69419a826904c6 0xc8c093401583fe 0x4bc00a805f0062 0x62c072816701d6)) (q (w 0xdbc0748231046a 0x46c0414015846e 0x7c0cd8136803f 0x44c08a810f01d2) (w 0x5540ac4015802a 0x31c075801d000a 0x39404180c10192 0x5407481dd037e))) (q (q (w 0x76059835a800b 0xe02002c015000a 0x66c16b8345006a 0x6941348249033e) (w 0x17c0018305002b 0xcf40c582b30646 0x7411a812f000a 0x760758113046e)) (q (w 0x1400e80e90205 0x3a401d8144800b 0x4bc00a401d81ca 0x17c03a82b3067a) (w 0xc140a3818d003a 0x5600283690006 0xb40b481f30101 0x3fc0c6806f0216))))) (q (q (q (q (w 0x3fc0388027007a 0xc14161804506d2 0x3ac159401d8006 0x54161801d00d2) (w 0x36200ac005028e 0xcc00b8023015e 0x48200bc05f01d6 0xec00d8065033e)) (q (w 0x5c02f80e901ca 0xa8c171401783f6 0x9a41248121008e 0x67c0ac8181034a) (w 0x9bc177818d01d6 0x5400b80e501d2 0x6e00181fb000a 0x37c050816101b9))) (q (q (w 0x8dc02480bb012a 0x760618091011e 0x7ec00a821105fd 0x7402a401f8006) (w 0x1400a8049012a 0xb3200ec091011e 0x8a41b040238422 0x8640f681dd0166)) (q (w 0x97c0d381a502a6 0xdac123824504fe 0x8e10780c30046 0x9e14b807b0559) (w 0x1ac157809b0399 0x3ac05c81b10562 0x9c04a81f90086 0x69c0d281430302)))) (q (q (q (w 0xde4135825f0312 0x3a41b58247048a 0x834020820f0186 0x67c00e80190046) (w 0x8441668005002a 0x14065819f002a 0xdac0b182468047 0x37c02082d506c2)) (q (w 0x2e4106820f012a 0x5cc11580fd0156 0x64011803b023e 0x30c00f819f003a) (w 0x8dc0c280170036 0xc0fd8015000a 0xc0cd804e8007 0xdb2001c0b701da))) (q (q (w 0x22a001c00301da 0xe00181fb01da 0x21c141810703b1 0x89418880ef01ce) (w 0x260768008800b 0x560a88149029d 0xe00481990005 0x2c078802b001d)) (q (w 0xc1be803901a6 0x7ea004c13d012e 0xa411c83770002 0xc071800f03ee) (w 0x2e09e8097038e 0x5f400680c103d1 0x664000830f03f6 0x7140e583170392)))))) (q (q (q (w 0x84418d80f10542 0x3600182170626 0x54400a82430249 0x18c0058007001a) (w 0x6cc07882a10026 0x7440e7813d012e 0xc6c10b8313038a 0x1e001828d0422)) (q (w 0x75c0be81e50351 0x50c04e830f004a 0x6f40fd815302ba 0xa04147815105f6) (w 0xa8401081c70362 0x25c0d983150022 0xaea005c003027a 0x5f403081bd000a))) (q (w 0x4187830d03f6 0xd400581990336 0x1c01080110542 0x73c0e880090592) (w 0x25c09e81c50366 0xdd410b831b0626 0xc16e830b0422 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1425243 : (runProg 5 (evenMask 217) (s1425243,get4 s1425243 0) p1425243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h61 h69 h73 h91 h92 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1425243 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2989,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R u1 Z838 1) 18),Z3875,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1528,Z4055,Z1528,Z1528⟩,Z2242⟩,⟨⟨(R u103 Z333 103),(R u127 Z3161 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1053,(R Z3925 u32 32),Z1053,Z1053⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z4082 u107 107),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,Z2435⟩,⟨⟨Z621,Z3375,Z621,Z621⟩,⟨Z1182,Z3952,Z1182,Z1182⟩,⟨(R u98 Z1828 98),Z4124,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z781,Z3759,Z781,Z781⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z3995 u107 107),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨Z2054,Z4157,Z2054,Z2054⟩,Z2788⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3015,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3897,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1535,(R Z4066 u32 32),Z1535,Z1535⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u103 Z345 103),(R (R Z3198 u61 61) u64 64),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u82 Z1103 82),Z3931,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4096,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z654,Z3467,Z654,Z654⟩,⟨Z1217,(R Z3966 u32 32),Z1217,Z1217⟩,⟨(R u98 Z1932 98),Z4134,(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2647⟩,⟨⟨Z790,Z3764,Z790,Z790⟩,⟨(R u92 (R u91 Z1425 91) 92),Z4010,(R u92 (R u91 Z1425 91) 92),(R u92 (R u91 Z1425 91) 92)⟩,⟨(R u34 Z2125 34),Z4167,(R u34 Z2125 34),(R u34 Z2125 34)⟩,(R (R Z2884 u55 55) u64 64)⟩⟩,⟨⟨⟨Z172,(R u63 (R u59 Z3024 59) 63),Z172,Z172⟩,⟨(R u82 Z912 82),(R Z3907 u107 107),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1540,(R Z4072 u32 32),Z1540,Z1540⟩,Z2339⟩,⟨⟨Z513,(R Z3225 u128 128),Z513,Z513⟩,⟨(R u82 Z1114 82),Z3936,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u98 Z1736 98),(R Z4115 u107 107),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2488⟩,⟨⟨Z723,Z3595,Z723,Z723⟩,⟨Z1228,Z3972,Z1228,Z1228⟩,⟨(R (R u103 Z2010 103) u119 119),Z4140,(R (R u103 Z2010 103) u119 119),(R (R u103 Z2010 103) u119 119)⟩,Z2682⟩,⟨⟨Z811,Z3831,Z811,Z811⟩,⟨(R u92 (R u91 Z1430 91) 92),(R Z4019 u32 32),(R u92 (R u91 Z1430 91) 92),(R u92 (R u91 Z1430 91) 92)⟩,(R u98 Z2158 98),Z2912⟩⟩,⟨⟨⟨Z300,(R u59 Z3074 59),Z300,Z300⟩,⟨(R u92 (R u82 Z1007 82) 92),Z3916,(R u92 (R u82 Z1007 82) 92),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1551,(R Z4076 u32 32),Z1551,Z1551⟩,(R u127 (R u103 Z2416 103) 127)⟩,⟨⟨(R u91 Z555 91),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3945,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1742 98),(R Z4120 u107 107),(R u98 Z1742 98),(R u98 Z1742 98)⟩,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z754,Z3703,Z754,Z754⟩,⟨(R u18 Z1297 18),Z3982,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u103 Z2042 103),Z4152,(R u103 Z2042 103),(R u103 Z2042 103)⟩,(R Z2747 u119 119)⟩,⟨⟨Z819,Z3860,Z819,Z819⟩,⟨(R Z1496 u95 95),Z4032,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u59 Z2186 59),(R Z2960 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z3881,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1529,Z4058,Z1529,Z1529⟩,(R Z2273 u107 107)⟩,⟨⟨Z334,(R u127 Z3162 127),Z334,Z334⟩,⟨(R Z1074 u69 69),Z3927,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4084,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z622,Z3458,Z622,Z622⟩,⟨Z1210,Z3959,Z1210,Z1210⟩,⟨Z1852,Z4126,Z1852,Z1852⟩,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z782,Z3760,Z782,Z782⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z3996 u107 107),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨Z2064,Z4160,Z2064,Z2064⟩,Z2794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3017,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z902 82),Z3899,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1536,(R (R Z4068 u32 32) u107 107),Z1536,Z1536⟩,Z2329⟩,⟨⟨Z397,(R (R Z3200 u61 61) u64 64),Z397,Z397⟩,⟨(R u82 Z1107 82),Z3933,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 Z1723 34),Z4098,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R Z2484 u128 128)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3561,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1222,Z3968,Z1222,Z1222⟩,⟨(R u98 Z1942 98),Z4137,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2678⟩,⟨⟨Z792,Z3803,Z792,Z792⟩,⟨(R u92 (R u91 Z1426 91) 92),Z4012,(R u92 (R u91 Z1426 91) 92),(R u92 (R u91 Z1426 91) 92)⟩,(R u34 Z2126 34),(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u63 (R u59 Z3029 59) 63),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3909,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1541,(R Z4073 u32 32),Z1541,Z1541⟩,Z2345⟩,⟨⟨Z517,(R Z3226 u128 128),Z517,Z517⟩,⟨(R u82 Z1115 82),Z3938,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1737 98),(R Z4117 u107 107),(R u98 Z1737 98),(R u98 Z1737 98)⟩,Z2525⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3596,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1259 u27 27),Z3974,(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2011,Z4146,Z2011,Z2011⟩,Z2699⟩,⟨⟨Z813,Z3832,Z813,Z813⟩,⟨(R (R Z1470 u31 31) u61 61),Z4021,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u98 Z2160 98),Z2922⟩⟩,⟨⟨⟨Z308,(R (R Z3097 u28 28) u64 64),Z308,Z308⟩,⟨Z1023,Z3918,Z1023,Z1023⟩,⟨(R u92 Z1643 92),(R Z4077 u32 32),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R u127 (R u103 Z2422 103) 127)⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3321,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3946 u32 32),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z4121 u107 107),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z757,Z3733,Z757,Z757⟩,⟨(R u92 (R u82 Z1325 82) 92),Z3986,(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩,⟨(R u103 Z2045 103),Z4154,(R u103 Z2045 103),(R u103 Z2045 103)⟩,(R Z2752 u119 119)⟩,⟨⟨Z820,Z3861,Z820,Z820⟩,⟨(R Z1499 u95 95),(R Z4050 u32 32),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2229,(R Z2961 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z2998,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u82 (R u65 Z862 65) 82),Z3895,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1532,Z4063,Z1532,Z1532⟩,Z2276⟩,⟨⟨(R u103 Z335 103),(R u127 Z3163 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1076,(R Z3929 u107 107),Z1076,Z1076⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4086,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z628,Z3460,Z628,Z628⟩,⟨Z1213,Z3960,Z1213,Z1213⟩,⟨(R Z1903 u69 69),Z4131,(R Z1903 u69 69),(R Z1903 u69 69)⟩,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z784,Z3762,Z784,Z784⟩,⟨(R u92 (R u91 Z1421 91) 92),Z3998,(R u92 (R u91 Z1421 91) 92),(R u92 (R u91 Z1421 91) 92)⟩,⟨Z2088,Z4163,Z2088,Z2088⟩,Z2804⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 (R u59 Z3019 59) 63),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z906 82),(R Z3903 u32 32),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1538,(R Z4069 u32 32),Z1538,Z1538⟩,Z2332⟩,⟨⟨(R u1 Z426 1),(R (R Z3201 u61 61) u64 64),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u82 Z1109 82),Z3934,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1730 98),Z4100,(R u98 Z1730 98),(R u98 Z1730 98)⟩,(R Z2485 u128 128)⟩,⟨⟨Z693,Z3589,Z693,Z693⟩,⟨Z1223,(R Z3970 u107 107),Z1223,Z1223⟩,⟨(R (R u103 Z2005 103) u119 119),Z4138,(R (R u103 Z2005 103) u119 119),(R (R u103 Z2005 103) u119 119)⟩,Z2679⟩,⟨⟨Z795,Z3808,Z795,Z795⟩,⟨(R u92 (R u91 Z1427 91) 92),Z4014,(R u92 (R u91 Z1427 91) 92),(R u92 (R u91 Z1427 91) 92)⟩,(R u98 Z2151 98),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u63 (R u59 Z3030 59) 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u91 Z961 91),Z3911,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1542,(R Z4074 u32 32),Z1542,Z1542⟩,Z2368⟩,⟨⟨Z519,(R Z3227 u128 128),Z519,Z519⟩,⟨(R u82 Z1120 82),Z3939,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1739 98),(R Z4118 u107 107),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2537⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z3613,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u91 Z1262 91),Z3975,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z2031,Z4148,Z2031,Z2031⟩,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z815,Z3849,Z815,Z815⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z4023 u107 107),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u59 Z2173 59),Z2947⟩⟩,⟨⟨⟨Z314,(R u127 Z3151 127),Z314,Z314⟩,⟨Z1038,Z3919,Z1038,Z1038⟩,⟨(R u92 Z1649 92),(R Z4078 u32 32),(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u127 Z2424 127)⟩,⟨⟨Z565,Z3323,Z565,Z565⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3950 u107 107),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u103 Z1791 103),(R Z4122 u107 107),(R u103 Z1791 103),(R u103 Z1791 103)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z775 u95 95),Z3735,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R Z3988 u32 32),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u103 Z2046 103),Z4155,(R u103 Z2046 103),(R u103 Z2046 103)⟩,Z2753⟩,⟨⟨Z822,Z3873,Z822,Z822⟩,⟨Z1500,Z4052,Z1500,Z1500⟩,Z2230,(R Z2964 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3013,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3896,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1534,Z4064,Z1534,Z1534⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u103 Z344 103),Z3177,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u18 Z1095 18),Z3930,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4090,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z634,Z3462,Z634,Z634⟩,⟨Z1216,Z3962,Z1216,Z1216⟩,⟨(R u34 Z1924 34),Z4132,(R u34 Z1924 34),(R u34 Z1924 34)⟩,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z786,Z3763,Z786,Z786⟩,⟨(R u92 (R u91 Z1424 91) 92),Z4000,(R u92 (R u91 Z1424 91) 92),(R u92 (R u91 Z1424 91) 92)⟩,⟨(R (R Z2112 u73 73) u107 107),Z4165,(R (R Z2112 u73 73) u107 107),(R (R Z2112 u73 73) u107 107)⟩,(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨⟨Z139,(R u63 (R u59 Z3023 59) 63),Z139,Z139⟩,⟨(R u82 Z910 82),Z3905,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1539,(R Z4070 u32 32),Z1539,Z1539⟩,Z2333⟩,⟨⟨Z512,(R Z3224 u128 128),Z512,Z512⟩,⟨(R u82 Z1113 82),Z3935,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1735 98),(R Z4114 u107 107),(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R Z2486 u128 128)⟩,⟨⟨Z695,Z3591,Z695,Z695⟩,⟨Z1225,Z3971,Z1225,Z1225⟩,⟨(R (R u103 Z2009 103) u119 119),Z4139,(R (R u103 Z2009 103) u119 119),(R (R u103 Z2009 103) u119 119)⟩,Z2681⟩,⟨⟨Z806,Z3823,Z806,Z806⟩,⟨(R u92 (R u91 Z1429 91) 92),Z4016,(R u92 (R u91 Z1429 91) 92),(R u92 (R u91 Z1429 91) 92)⟩,(R u98 Z2154 98),(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R u63 (R u59 Z3035 59) 63),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u91 Z963 91),Z3912,(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z1545,(R Z4075 u32 32),Z1545,Z1545⟩,Z2377⟩,⟨⟨(R u91 Z546 91),(R u127 Z3255 127),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1129,Z3940,Z1129,Z1129⟩,⟨(R u98 Z1740 98),(R Z4119 u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2539⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z3620,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u91 Z1274 91),Z3979,(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R u103 Z2039 103),Z4150,(R u103 Z2039 103),(R u103 Z2039 103)⟩,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z817,Z3854,Z817,Z817⟩,⟨(R Z1495 u95 95),Z4027,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u59 Z2180 59),Z2956⟩⟩,⟨⟨⟨Z331,(R u127 Z3152 127),Z331,Z331⟩,⟨Z1051,Z3921,Z1051,Z1051⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4081 u107 107),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u127 (R u103 Z2428 103) 127)⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨(R (R Z1181 u95 95) u119 119),Z3951,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1827 98),(R Z4123 u107 107),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z777,Z3758,Z777,Z777⟩,⟨(R u92 (R u91 Z1369 91) 92),Z3992,(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,⟨Z2051,Z4156,Z2051,Z2051⟩,Z2755⟩,⟨⟨Z823,Z3874,Z823,Z823⟩,⟨Z1510,(R Z4054 u107 107),Z1510,Z1510⟩,Z2233,Z2965⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1425243 ok1425243)
