import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129205167022219) (lf 136903762043033) (lf 3506547)) (node (lf 113810124955787) (lf 136901614182553) (lf 123709622460577) (lf 136349911810076)) (node (lf 84122774184073) (lf 127007486173319) (lf 68727329415221) (lf 138550679928886)) (node (lf 1318945) (lf 63228026216531) (lf 3227941) (lf 16242229362))) (node (node (lf 10134610055) (lf 32439284424723) (lf 121510733439179) (lf 3539325)) (node (lf 936836693155233928) (lf 1548349) (lf 1908965) (lf 136350046027806)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 9298276040562678857908) (lf 15033172035)) (node (lf 123705863938201) (lf 1089990970954113170) (lf 3440955) (lf 123705863938201))) (node (node (lf 2885804043) (lf 7852204085) (lf 68725987057749) (lf 1917072)) (node (lf 117108257235091) (lf 1135011022429847708) (lf 130307900334283) (lf 1884195)) (node (lf 120409073901723) (lf 1053962173263995018) (lf 1711436585662906428) (lf 15369683030)) (node (lf 1417379) (lf 1540279456911474758) (lf 3342663) (lf 1417379))) (node (node (lf 1155085) (lf 1396146124410372118) (lf 139103322218701) (lf 15704719384)) (node (lf 87421443301511) (lf 11953940565911115726914) (lf 1990771) (lf 1917102)) (node (lf 6936696433977169445004) (lf 114363102478534) (lf 3449251) (lf 15436873824)) (node (lf 127005875298439) (lf 53332287348809) (lf 3539291) (lf 127005875298439)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 136904298930377) (lf 3342709)) (node (lf 113811198828687) (lf 1414163272303001642) (lf 123709823778976) (lf 100066161770526)) (node (lf 119307280507017) (lf 1035945575462789254) (lf 139104933028083) (lf 119859250413626)) (node (lf 2214846489) (lf 118211795902611) (lf 3309863) (lf 16644915320))) (node (node (lf 13355901063) (lf 133603213615283) (lf 990912328639266970) (lf 10604380190)) (node (lf 1812127763) (lf 68723570860061) (lf 128108608643239) (lf 12214255651)) (node (lf 32437673615371) (lf 129206509478091) (lf 206716307144760) (lf 14631419994)) (node (lf 1008894837821505688) (lf 14564368595) (lf 3375425) (lf 1008894837821505688))) (node (node (lf 5033517067) (lf 12685058227) (lf 105181121531399715324264476) (lf 85772107743256)) (node (lf 1237015) (lf 1499311) (lf 129758144512202) (lf 16241680498)) (node (lf 8043618172539944263818) (lf 14027432139) (lf 139104597410012) (lf 136353804124246)) (node (lf 1876137) (lf 119311441748167) (lf 3342667) (lf 1876137))) (node (node (lf 918828891648401546) (lf 12416639143) (lf 139103053652125) (lf 10940022812)) (node (lf 118208171532435) (lf 1745101) (lf 1666395641519685682) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 113813011087502) (lf 3244303) (lf 138553498501216)) (node (lf 12416524455) (lf 66526426882073) (lf 3408225) (lf 12416524455)))) (node (node (node (lf 1006706695) (lf 1062952877763674252) (lf 8265118743802991411352) (lf 3424633)) (node (lf 114908697059469) (lf 12685107379) (lf 1594329250314862626) (lf 117658348077086)) (node (lf 101715631349897) (lf 15638012103) (lf 139104664576181) (lf 15436562490)) (node (lf 6509830173) (lf 133605361377491) (lf 3162419) (lf 138555109113976))) (node (node (lf 92918464454791) (lf 6863008549520194945170) (lf 1810525) (lf 12483428410)) (node (lf 10403111059) (lf 103916399599773) (lf 127558852821158) (lf 1335363)) (node (lf 87421711769739) (lf 129206375243915) (lf 136905641238745) (lf 1884366)) (node (lf 417827) (lf 14832836821) (lf 3522881) (lf 417827))) (node (node (lf 13624254603) (lf 16443187381) (lf 123709890977949) (lf 102264782405656)) (node (lf 47832447000599) (lf 499769) (lf 1062978719843958954) (lf 1425475)) (node (lf 33537319477261) (lf 14832771277) (lf 1139544861982818492) (lf 15369715802)) (node (lf 1026919682631073954) (lf 118761685926086) (lf 3408215) (lf 1026919682631073954))) (node (node (lf 96216999387275) (lf 3825655861) (lf 9298167940976408625308) (lf 13825703964)) (node (lf 118209782145159) (lf 1630279) (lf 134706483585203) (lf 119858981978166)) (node (lf 1288047087694594070) (lf 114912858284177) (lf 3391773) (lf 1917157)) (node (lf 15637881001) (lf 123709622509781) (lf 3539297) (lf 15637881001)))) (node (node (node (lf 4764917767) (lf 11745419407) (lf 1558296054712647754) (lf 3375485)) (node (lf 720655664502898824) (lf 12550824107) (lf 1089999767986790562) (lf 15369224222)) (node (lf 7969822186296669536392) (lf 14027399305) (lf 136905641074869) (lf 138550948364346)) (node (lf 88521357598865) (lf 1089990970954121427) (lf 3506487) (lf 88521357598865))) (node (node (lf 756688309946753158) (lf 1482805) (lf 53332555816989) (lf 14630912090)) (node (lf 14161240211) (lf 139100905906333) (lf 136904835915977) (lf 14362632278)) (node (lf 120407060603019) (lf 129207314768011) (lf 136904768684216) (lf 16913121404)) (node (lf 1466531) (lf 16443416725) (lf 3260741) (lf 1466531))) (node (node (lf 11476885643) (lf 1499191) (lf 121510733389981) (lf 119856968712216)) (node (lf 47832447049751) (lf 614467) (lf 130307900154029) (lf 15033811040)) (node (lf 86322065875085) (lf 14832738445) (lf 3227907) (lf 136354072559706)) (node (lf 127005875314855) (lf 118211594469526) (lf 3359067) (lf 127005875314855))) (node (node (lf 113809185431687) (lf 8120639541) (lf 1585320401323098144) (lf 15369207836)) (node (lf 7896026205551422750854) (lf 127008023060679) (lf 134156727763122) (lf 15436529718)) (node (lf 10805829775) (lf 1008921229322191048) (lf 3440927) (lf 16644874360)) (node (lf 129204361732267) (lf 136904298930391) (lf 3285391) (lf 129204361732267))))) (node (node (node (node (lf 1138823) (lf 6862972516324592599178) (lf 136904298930389) (lf 3539315)) (node (lf 113811198697611) (lf 833265998702641304) (lf 123709823844560) (lf 138548935098396)) (node (lf 101715094462613) (lf 127008023044231) (lf 112434528969722038816768052) (lf 12482797626)) (node (lf 18144022470681) (lf 102157552558725185994768402) (lf 3260709) (lf 16644882552))) (node (node (lf 11208351879) (lf 63225878470707) (lf 121510733373595) (lf 3383707)) (node (lf 936836693155217544) (lf 4094124085) (lf 1941733) (lf 138549069316126)) (node (lf 50029859676187) (lf 1663051) (lf 2039929) (lf 1884227)) (node (lf 123705863938193) (lf 1744981) (lf 3506491) (lf 123705863938193))) (node (node (lf 5033287691) (lf 4094074901) (lf 68725987057741) (lf 16241524850)) (node (lf 99516339658901) (lf 1532087) (lf 130307900334251) (lf 1884323)) (node (lf 120409073868939) (lf 1679437) (lf 208915598639164) (lf 15436791894)) (node (lf 1482915) (lf 1540279456911474710) (lf 3162443) (lf 1482915))) (node (node (lf 86321394720907) (lf 12416639155) (lf 123709890863261) (lf 133051108442136)) (node (lf 100615985504407) (lf 1679561) (lf 64329148424243) (lf 16241770610)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 3514795) (lf 15705309280)) (node (lf 6715398561535624495238) (lf 66526963769431) (lf 3277149) (lf 6715398561535624495238)))) (node (node (node (lf 1335435) (lf 12684992653) (lf 123709622395033) (lf 3252619)) (node (lf 6420178585566483398790) (lf 1414163272303001626) (lf 123709555343520) (lf 102265185058846)) (node (lf 119309428007063) (lf 1646665) (lf 136905641320661) (lf 123157785346106)) (node (lf 53328528793625) (lf 133605361361107) (lf 3244331) (lf 16913350780))) (node (node (lf 13356032135) (lf 133602810945683) (lf 120960977617050) (lf 1335440)) (node (lf 5570453523) (lf 8389107765) (lf 128108608413863) (lf 12215148598)) (node (lf 50029859659787) (lf 113813212455051) (lf 1693419988130136120) (lf 15034073184)) (node (lf 1008894837821505680) (lf 14832804051) (lf 3408193) (lf 1008894837821505680))) (node (node (lf 9597722763) (lf 16443154611) (lf 123709890978005) (lf 86871619387416)) (node (lf 17044108140563) (lf 1499295) (lf 129758144512170) (lf 16644333688)) (node (lf 8043618172539877081226) (lf 14832738507) (lf 139104597409980) (lf 138552827412566)) (node (lf 1482925) (lf 119311441748119) (lf 3375437) (lf 1482925))) (node (node (lf 1171471) (lf 12282388631) (lf 9298167940976811344076) (lf 11678220316)) (node (lf 118209782145171) (lf 1876173) (lf 1666395090623021106) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 123709085573325) (lf 3178773) (lf 1884261)) (node (lf 11342766217) (lf 66526963769429) (lf 3440993) (lf 11342766217)))) (node (node (node (lf 2617368583) (lf 11745452199) (lf 9150562459341049888920) (lf 3449251)) (node (lf 88520417992841) (lf 12685107371) (lf 133606435250403) (lf 119857371365406)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 134706483601589) (lf 15704997946)) (node (lf 6509830169) (lf 120410953375891) (lf 3359031) (lf 6509830169))) (node (node (lf 110511187370119) (lf 8929061901273753084066) (lf 53332555817045) (lf 1179715)) (node (lf 12013723795) (lf 139100906021037) (lf 1044962122311188646) (lf 1687587)) (node (lf 120407194837147) (lf 129207314800843) (lf 136905574121688) (lf 1917134)) (node (lf 811043) (lf 16443449557) (lf 3547567) (lf 811043))) (node (node (lf 10403045515) (lf 16443220149) (lf 139103053766869) (lf 10201096216)) (node (lf 30238650327059) (lf 499745) (lf 129207784521898) (lf 1687726)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 1139544861982818492) (lf 15436824666)) (node (lf 1368103) (lf 972895731106496662) (lf 3424599) (lf 1368103))) (node (node (lf 113809185431691) (lf 3825655833) (lf 1843297) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 1468213065706651654) (lf 133605898215603) (lf 123157516910646)) (node (lf 1288047087694594062) (lf 123709085573265) (lf 3490077) (lf 16241279077)) (node (lf 15637749897) (lf 136903762043093) (lf 3162467) (lf 15637749897)))) (node (node (node (lf 9597689991) (lf 96218677297294) (lf 1558296054712647706) (lf 3391869)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 827491) (lf 15436333086)) (node (lf 7969822190145161576584) (lf 15638143177) (lf 139104664330421) (lf 1687619)) (node (lf 123705863954585) (lf 981902380739747986) (lf 3522871) (lf 123705863954585))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 68725718605909) (lf 15033565280)) (node (lf 14161436819) (lf 851282596235411612) (lf 136904835915945) (lf 14630469667)) (node (lf 120409073885339) (lf 1053962173398221003) (lf 2072701) (lf 119861129461846)) (node (lf 1859747) (lf 9003002018649834406036) (lf 3293509) (lf 1859747))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 139103053766813) (lf 123155503644696)) (node (lf 47832446984199) (lf 680003) (lf 1135037413930598604) (lf 1425509)) (node (lf 103914386186389) (lf 15906480269) (lf 3293443) (lf 138553095848026)) (node (lf 127004935774343) (lf 1777753) (lf 3391835) (lf 127004935774343))) (node (node (lf 96217938927759) (lf 8120639513) (lf 193520556802080) (lf 15436316700)) (node (lf 1253401) (lf 118210990497927) (lf 133605831098546) (lf 15704965174)) (node (lf 10671579279) (lf 941365585509941392) (lf 3490079) (lf 16912449637)) (node (lf 129204227498123) (lf 123709622509721) (lf 3359091) (lf 129204227498123))))) (node (node (node (node (lf 1204359) (lf 8633913990596238000266) (lf 123709622493337) (lf 3277173)) (node (lf 113810124955783) (lf 1116994424628740264) (lf 1013430876934635680) (lf 10940039198)) (node (lf 101715631349911) (lf 963883583378350214) (lf 112434676543674628493180980) (lf 13825949754)) (node (lf 2214846493) (lf 120410953392339) (lf 3326245) (lf 16913318012))) (node (node (lf 13355835527) (lf 92487031301390908245950482) (lf 120410684874907) (lf 10201727000)) (node (lf 1204243) (lf 4094124061) (lf 2007269) (lf 1425443)) (node (lf 50031738724379) (lf 1486229663507824650) (lf 66528305946681) (lf 1916995)) (node (lf 123705863905425) (lf 7852433491) (lf 3522875) (lf 123705863905425))) (node (node (lf 2885902347) (lf 7852236853) (lf 53332555702301) (lf 16644178040)) (node (lf 117108525703317) (lf 1532079) (lf 130307900137643) (lf 1916963)) (node (lf 6862900449933387776138) (lf 6241755211) (lf 139104664527069) (lf 15705227350)) (node (lf 1417385) (lf 1540279456911376406) (lf 3244363) (lf 1417385))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 139103322218653) (lf 136349643374616)) (node (lf 118208171548823) (lf 1745097) (lf 1666395641519816786) (lf 16644423800)) (node (lf 8117414157133615939732) (lf 114363102478478) (lf 3547567) (lf 133055940280416)) (node (lf 8486322021408760414342) (lf 53332287348761) (lf 3318163) (lf 8486322021408760414342)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 136904298930329) (lf 3375481)) (node (lf 7600842271574581174410) (lf 1414163272302936090) (lf 1013430876934635680) (lf 10603749406)) (node (lf 119307817394325) (lf 14027399367) (lf 136905641320629) (lf 12483076154)) (node (lf 6509830175) (lf 120410819158163) (lf 3309867) (lf 136355683172466))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 120960977551514) (lf 1425552)) (node (lf 12013707411) (lf 8389107741) (lf 127008828350631) (lf 12482723875)) (node (lf 50031738740763) (lf 129207314784459) (lf 206716306915384) (lf 1687653)) (node (lf 319523) (lf 16443416787) (lf 3440961) (lf 319523))) (node (node (lf 10403029131) (lf 12685090997) (lf 123709890977997) (lf 11678187544)) (node (lf 30238650343447) (lf 1433759) (lf 1062978719843958954) (lf 12215238710)) (node (lf 1286173) (lf 15906480331) (lf 139104597278908) (lf 123159932829786)) (node (lf 1876141) (lf 119311441649815) (lf 3162451) (lf 1876141))) (node (node (lf 148435076464646) (lf 100617327796375) (lf 8265136760400524181660) (lf 100066027552796)) (node (lf 118208171532423) (lf 1876181) (lf 134706483716307) (lf 13825916982)) (node (lf 1302559) (lf 114912858316945) (lf 3490073) (lf 1884389)) (node (lf 15637749927) (lf 66526963769417) (lf 3490145) (lf 15637749927)))) (node (node (node (lf 4764852231) (lf 96218744414351) (lf 9150593986187708924056) (lf 3506553)) (node (lf 114909770817679) (lf 103916399648939) (lf 1053968771944571042) (lf 123155906297886)) (node (lf 7969714099905612644488) (lf 14564335817) (lf 139104933028053) (lf 133053390143546)) (node (lf 88521357631633) (lf 133605092909203) (lf 3408183) (lf 88521357631633))) (node (node (lf 92919001391241) (lf 8929061900174174208146) (lf 53332555817037) (lf 1687696)) (node (lf 14161207443) (lf 139100906021021) (lf 127558852591782) (lf 1687715)) (node (lf 120407060603027) (lf 120410416439435) (lf 136905574121656) (lf 16242032754)) (node (lf 1368227) (lf 14564368533) (lf 3178821) (lf 1368227))) (node (node (lf 11476787339) (lf 16443154581) (lf 121510733455517) (lf 13825671192)) (node (lf 30238650327047) (lf 175925887434784) (lf 139104127639757) (lf 14362722390)) (node (lf 85837127663781805736280076) (lf 14027432077) (lf 3162371) (lf 15705260122)) (node (lf 161630826807302) (lf 118761685926038) (lf 3490135) (lf 161630826807302))) (node (node (lf 87420906365063) (lf 8120639543) (lf 53332555800609) (lf 119857237147676)) (node (lf 7896026205551489900690) (lf 118211393167559) (lf 134156727894226) (lf 12214640694)) (node (lf 1288047087694561294) (lf 123709085556881) (lf 3359007) (lf 16242221170)) (node (lf 1400875) (lf 119311441764505) (lf 3309923) (lf 1400875)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1558296054712582170) (lf 3416479)) (node (lf 936828446616682632) (lf 12550758555) (lf 958565) (lf 15704768542)) (node (lf 7969822190145161560200) (lf 14564270217) (lf 9150688575524852891828) (lf 14362001475)) (node (lf 123705863954577) (lf 1089988771796639890) (lf 3359035) (lf 123705863954577))) (node (node (lf 900812294652502150) (lf 7852171315) (lf 68725718605901) (lf 1876112)) (node (lf 10182981059645284720658) (lf 1135011022429913260) (lf 1049465172316979368) (lf 14631067738)) (node (lf 120407194820755) (lf 981897982156300426) (lf 208915598835804) (lf 123159664394326)) (node (lf 160535408967714) (lf 1761367) (lf 3342661) (lf 160535408967714))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 139103322218709) (lf 15369175064)) (node (lf 87421443301523) (lf 811075) (lf 1067481769849749676) (lf 1876142)) (node (lf 103914386186381) (lf 114912858300615) (lf 3326211) (lf 15033213024)) (node (lf 127005875364007) (lf 53332287348821) (lf 3440987) (lf 127005875364007))) (node (node (lf 113810124972175) (lf 136901614297241) (lf 193520556769312) (lf 15704752156)) (node (lf 84628054252200188107210772) (lf 127008023109831) (lf 2007157) (lf 133053121708086)) (node (lf 10671546511) (lf 1008921229187940496) (lf 3522847) (lf 16913309820)) (node (lf 129205167055019) (lf 136903762043081) (lf 3391859) (lf 129205167055019))))) (node (node (node (node (lf 1335431) (lf 12684992683) (lf 136903762026649) (lf 3309941)) (node (lf 113811198697607) (lf 1531963) (lf 123709823844512) (lf 11678236702)) (node (lf 101715094462601) (lf 1035941177416278150) (lf 112434676557187076642734132) (lf 117660227125306)) (node (lf 53328528793629) (lf 133605092925651) (lf 3162407) (lf 16242262130))) (node (node (lf 11208417415) (lf 133602945179827) (lf 120960977617098) (lf 10470162460)) (node (lf 1812111379) (lf 8389107771) (lf 128108608643271) (lf 1425571)) (node (lf 32437673615379) (lf 120410416455883) (lf 206716307144792) (lf 14362984534)) (node (lf 725166411895472272) (lf 7852466261) (lf 3350935) (lf 725166411895472272))) (node (node (lf 5033385995) (lf 12416622771) (lf 68725987057693) (lf 16912613500)) (node (lf 954862087519248530) (lf 1532063) (lf 129207851638955) (lf 1917091)) (node (lf 8043618172539944263826) (lf 1495245658989871116) (lf 139104664395965) (lf 133055269191766)) (node (lf 1482921) (lf 1540278906820018198) (lf 3260747) (lf 1482921))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 139103053717661) (lf 86871887822876)) (node (lf 118207768879239) (lf 1876169) (lf 1666395641519816754) (lf 16912859260)) (node (lf 8117414157133615939724) (lf 114363102445710) (lf 3383707) (lf 136354475212896)) (node (lf 8486322024707295297670) (lf 66526426882121) (lf 3375457) (lf 8486322024707295297670)))) (node (node (node (lf 89070240874630) (lf 15906218125) (lf 136903761928345) (lf 3408249)) (node (lf 7600842271574581174406) (lf 1414162721943142426) (lf 1859683) (lf 13825720350)) (node (lf 119309428007061) (lf 14564270279) (lf 139104664576213) (lf 15369453626)) (node (lf 2214830105) (lf 133604958691475) (lf 3326251) (lf 138554706460786))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 120410617757850) (lf 12214992950)) (node (lf 14161191059) (lf 103916399665309) (lf 127558852821190) (lf 12483584058)) (node (lf 87421711769747) (lf 120410282221707) (lf 1693419988130136120) (lf 1876174)) (node (lf 352291) (lf 14295916693) (lf 3506497) (lf 352291))) (node (node (lf 11476770955) (lf 12416622741) (lf 139103322218715) (lf 100065759117336)) (node (lf 47830836387863) (lf 102266796621982) (lf 129758144315562) (lf 12483674170)) (node (lf 33537319477275) (lf 13758980237) (lf 139104060407996) (lf 14630559834)) (node (lf 1876149) (lf 118211661586583) (lf 3359063) (lf 1876149))) (node (node (lf 87420906365067) (lf 1515577) (lf 9298154428528259072156) (lf 102265050841116)) (node (lf 118209782210711) (lf 125358554317000) (lf 134706483716275) (lf 117659958689846)) (node (lf 10551681742394114621454) (lf 123709085573321) (lf 3522841) (lf 1917029)) (node (lf 12416524425) (lf 66526963769369) (lf 3514795) (lf 12416524425)))) (node (node (node (lf 2617434119) (lf 11745452175) (lf 1794139) (lf 3187075)) (node (lf 114908697043081) (lf 103916399648923) (lf 1089997568963535010) (lf 10604027934)) (node (lf 7969822190145161576596) (lf 15638077641) (lf 139104933028021) (lf 136351925076026)) (node (lf 123705863954589) (lf 133605361344659) (lf 3424567) (lf 123705863954589))) (node (node (lf 110511187435657) (lf 8929061901273685835922) (lf 68725987057755) (lf 14362476630)) (node (lf 12013756563) (lf 139100905971869) (lf 127008761233574) (lf 14362001443)) (node (lf 102814874558603) (lf 129206509461643) (lf 136905573990584) (lf 16644685944)) (node (lf 1400995) (lf 16443482325) (lf 3227973) (lf 1400995))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 139103053766861) (lf 117657945423896)) (node (lf 47830836371463) (lf 581699) (lf 139104127639725) (lf 14631157850)) (node (lf 103914654638235) (lf 15906611405) (lf 3187075) (lf 133055537627226)) (node (lf 127005338443943) (lf 118761685827734) (lf 3539287) (lf 127005338443943))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 193520556802136) (lf 123155772080156)) (node (lf 7896026205551489900678) (lf 127007486189767) (lf 134156727894194) (lf 15369420854)) (node (lf 1288046537603203086) (lf 123709085524113) (lf 3408159) (lf 16643981413)) (node (lf 163830118498314) (lf 123709622509769) (lf 3342691) (lf 163830118498314)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 1558295504352788506) (lf 3441021)) (node (lf 936836693155233932) (lf 102816351084699) (lf 1876195) (lf 133051511095326)) (node (lf 1269787) (lf 15638012041) (lf 9298262528114529304756) (lf 14630469699)) (node (lf 88521223381137) (lf 1089990970819895442) (lf 3391803) (lf 88521223381137))) (node (node (lf 1006739467) (lf 4094107701) (lf 68725718605853) (lf 1884304)) (node (lf 86321931657363) (lf 1135011022429913244) (lf 1117020815994978472) (lf 15033720928)) (node (lf 120407194820747) (lf 1053955576194228362) (lf 208915598835772) (lf 14362124374)) (node (lf 1384611) (lf 48934106587159) (lf 3162439) (lf 1384611))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 123709890928797) (lf 15436283928)) (node (lf 118207768879251) (lf 630857) (lf 1135037413527748780) (lf 1884334)) (node (lf 121506572181645) (lf 114912858300559) (lf 3350935) (lf 15369764960)) (node (lf 127005338427527) (lf 66526426882133) (lf 3490139) (lf 127005338427527))) (node (node (lf 113811198713999) (lf 136901614280857) (lf 123709890961617) (lf 133051376877596)) (node (lf 84628054252200188107210760) (lf 118211393151111) (lf 68727597867123) (lf 136351656640566)) (node (lf 720663361889681550) (lf 1728595) (lf 3178789) (lf 1917158)) (node (lf 129204361715851) (lf 119311441666201) (lf 3424627) (lf 129204361715851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa3c9c39107a1 0xbba3cac6df00fe 0xc341b24797862a 0x188c2ba479986d2) (w 0x5c43cdc5a90aeb 0x1e7e1b6862c8f3b 0x5c23d0c3ef0cbd 0x1c5c0c687a3825a)) (q (w 0xd923d2c7590d42 0x1ea603f87a786da 0x1d822d8c5650b61 0x18423d0c7830f42) (w 0x1eb62d687ab8c26 0x4b438547af8a52 0x1ece18a84148f63 0xbba3dac493095d))) (q (q (w 0x1e431647b787fe 0x184c2f547b9810e 0x11f2308c6110f77 0x4b438847bd831a) (w 0x15d42f347bf8ea6 0x1f0e13d852a8f83 0x16723e2c6230bcd 0x8b4007459d8c46)) (q (w 0x1f2619984268f8f 0x109a3e5c1ed097d 0x841b347cd8722 0x1f461a487968f9f) (w 0xdc417747d386ce 0x15942be47d586da 0x1f5e17883688afb 0x1f6634381fd0d15)))) (q (q (q (w 0x5ca3edc0e707ad 0x1f4c1b447dd825a 0x1f7e0c6863a8fa7 0x1f860dc822f001d) (w 0x16423f1c37306cd 0x6f4112857f0c2e 0x164613a825a844b 0x1f96186831507ad)) (q (w 0x1f9e0c580cd02e9 0x152a3f4c2470461 0x16a23f5c2070412 0xb5414487ed8b3a) (w 0x19f23f7c18d054e 0x1fc633a86710666 0x12243f9c3a90fa1 0x1fd6216842b090e))) (q (q (w 0x14e23fbc1dd0961 0x142427c47f98802 0x186c30e85e88ff7 0x1ffe0d086948ffb) (w 0x17b2400c5670c31 0x200e2d785ed8bde 0x11ea2b0c5610b2d 0x18742d545978f82)) (q (w 0x188c2ec48058c36 0x168a404c5e7100f 0x18742cf480b8ac6 0x177a406c5770b3f) (w 0x1af4007480b9016 0x203e40386188d7b 0x3a408c45b0ed1 0x1abc00746bf8d7e))))) (q (q (q (q (w 0x204e1b782ee8d5f 0x121c245846108ba 0x205e17e8360902b 0x1222409c44d1025) (w 0x1014177846106d6 0xbba40cc8150816 0x10b240dc46108ba 0x1eda40ec457064e)) (q (w 0x206439447b787ea 0xaec2a5481f8ea2 0x7340e784a3094a 0x52400481469043) (w 0x5261b582ee828f 0x14aa411c6230b25 0x208c2d447ad8f5a 0xa2a413c25f104b))) (q (q (w 0x158c2cc4829843a 0x20b62bd825f1057 0x20be25184a50a91 0x15e4418c6130ba5) (w 0x173a41ac3c51067 0x20e630688378c46 0x3a41dc5610af1 0x9d43a446ab8d56)) (q (w 0x115c177483d8dde 0x1bbc1f186fe907f 0x20dc2f348418de6 0x211630e861a9087) (w 0x14da2b1c5630af5 0x9d43b3457b8802 0x1ae40e848478de6 0x16d417046b98e82)))) (q (q (q (w 0x128c252854a8b6b 0x6f42af85849093 0x161605a842a8abf 0x13da425c5090a6d) (w 0x1652426c49f094a 0x984145884f8b3e 0x214e28484f690a3 0x132a42ac059001d)) (q (w 0x18742ed48578926 0x106c42dc5d110b3 0x217e17a836690bb 0xbba430c5090a65) (w 0x218e24483610696 0x1a1c36a883502e9 0x218e1b5886290cb 0x1d4a433c335084d))) (q (q (w 0xa9434148698702 0xa9433d486b854e 0xab4373486d8e22 0x1a9c007486f8cd6) (w 0x1ad635a800e90e3 0x21ce24f84a509e9 0xca40fc84d90999 0xfd41c483d490eb)) (q (w 0xc541a4837c90ef 0x1b9243cc36706d2 0x1d3243dc6d507c6 0x21f633b8769087e) (w 0x21fe103820d099d 0x2206251835309bd 0x220e17282e906f9 0x17fa442c30106cd)))))) (q (q (q (q (q (w 0x184e2d085ff8c26 0x16a4443c6230bf5 0xa12445c4e71113 0xb52446c1c50396) (w 0x18742ca4805900a 0x20042fd488f8bfa 0x22460f883209003 0x224e07680e9001d)) (q (w 0x155244ac7ed0515 0x6f4000857f0c2e 0x226627f86a0912f 0x139a2fec61d0bf9) (w 0x31a44dc5670bf6 0x9d43c4489d876a 0x226644c86a2913f 0x15562ab85550001))) (q (q (w 0xd9a2abc30d0611 0x13fc27448a18052 0xda42ab83649147 0x9cc13a86648aaf) (w 0x229e13a86cc914b 0x1cda2b2c5650b49 0x127c24b45a584ea 0x167430c44978376)) (q (w 0x22ae153828a9153 0x22b602c805b09a5 0x134a457c33306d1 0x139a458c05500ae) (w 0x13f42a448b389fa 0x13f4150854c916b 0x22e6427825a916f 0x20fa45dc22309d5)))) (q (q (q (w 0x22f6213883f88a6 0xb5445fc82504b9 0x1edc06f83d29183 0x231627e854c9187) (w 0x231e2a782530a91 0xa2a464c2230515 0xeb41ce48cb854a 0x233e2b28288919b)) (q (w 0x18b22e6c6170b99 0x170a468c08900fa 0x13fc39c45c38c2e 0x204e225881291a7) (w 0x216042808910e1 0x153246ac333085d 0xbdc1b348d78a2a 0xbd41f882ee91b3))) (q (q (w 0xf5a46dc3d907aa 0x237e1fb88dd85ea 0xeac241835d07ad 0x237c46d82ef0752) (w 0x238e1c8842e91c3 0xbba472c2fd06d1 0xac1ec48e7889a 0xec417748e9804e)) (q (w 0x23b61d982ee91d7 0x23be1f883f705dd 0x1222478c2ff07b1 0xc3417748f3832e) (w 0x23d624183d70692 0xbba47bc40905dd 0x17ec27248f9861e 0xeac17745fb8ace))))) (q (q (q (q (w 0x14e4128851e91f7 0x112c47348fd8a66 0x24061f4852a91ff 0x12f2481c2470505) (w 0x2416299853703e2 0x522483c1e30961 0x2241b4414986de 0x159c30c85429213)) (q (w 0x151c12985208acf 0xf541d584869217 0x6fe0df800e921b 0x243e29984a511f9) (w 0x24462448315090d 0xa2a489c3b30a91 0x9cc32649158aca 0x127c24a49178d9a))) (q (q (w 0x5fc02d8368892b 0xe441ea49198102 0x24760ce862c9237 0x13d248fc7b70fb5) (w 0xe2c2158921876e 0x249619983609247 0x14da493c44f0a99 0xf52494c53303e2)) (q (w 0x10aa495c3d9061e 0x5c2496c42f0696 0x12b424b492f819e 0x24c630e8576895b) (w 0x24ce18b830d0969 0xf5249ac49309e9 0x16c19f493787f2 0x5d219fc42b084e)))) (q (q (q (w 0x74249cc25d1076 0x24a42a4824d041a 0xab416a493b8a6e 0x1eb63d682d4927b) (w 0x120c24381a306f5 0x176249fc2e905ca 0x250620c85678ace 0x11f24a1c3810ddd)) (q (w 0x251e1e289459086 0x1e8c2edc9310bb5 0xbba498c12d083a 0x23da4a4c40b080a) (w 0xd4c26648f78806 0x133618a87d105de 0x5c23e0c7c108f9 0xe1419e494b8242))) (q (q (w 0x6c01e494d85de 0xf6201ec0a3013e 0x10dc20e494f85fa 0x16c029836492a3) (w 0x106c404847892a7 0x13942f7860092ab 0x169c2e449578bbe 0x256600083250aba)) (q (w 0xca44adc4d50991 0x11ec169854292bb 0x257e28584be85a7 0x17524b0c18105a9) (w 0x694316482b9056 0x20ee41d825c92c7 0x1eec23c496582e2 0x20cc0ba45d38ba6))))))) (q (q (q (q (q (q (w 0x1f040b847bb8786 0x20d641a817092cf 0x644335496981b2 0x25b60c5864c92d7) (w 0x10fc15081690cd5 0x19aa4b7c53d0a7e 0x10e43738971856a 0x6343434973886e)) (q (w 0x16f62de82e092eb 0x12bc4bbc02b0961 0x143c26f81c512be 0x25e6174849309ea) (w 0x1b3a2c9c7c50b25 0xdcc31647c5854e 0x17562f785d492f7 0x80a100c2010fc1))) (q (q (w 0x1a1a4bec2310012 0x229c296497f858e 0x166e2d9859a914f 0x26061e8802907a9) (w 0x260e1b2802506c1 0xbfc4c2c02106d1 0xb1c3e2498791e2 0xaa414547c58d0e)) (q (w 0xa7e14f82029313 0x257c258826d03c5 0x71426f498b8926 0x25e417483d51316) (w 0x13ec1d986a70dba 0x1b7c24984f50a1e 0x78c19b87c69317 0x134c25784b1060a)))) (q (q (q (w 0x124c0e2820912be 0x25e4174898b09be 0x143c27d86a70dba 0x1f1e36f849309ea) (w 0x257e4c0830707a1 0x18b44bcc07d0d0d 0xd844c183089317 0x18b403e89748613)) (q (w 0x263e051862c931b 0x120a4c8c3f91209 0xf6c241499387f2 0xa7e02c829e932b) (w 0xac0ec820112f9 0x148425d84af0962 0x13ec269824b03a2 0x136436f849309ea))) (q (q (w 0x1f1c177834d09aa 0x11ea3e3c6dd0d4e 0x3640b8497d9012 0xd5c1a98482932f) (w 0xfe44cdc2ef1333 0x258c209499d870e 0x267e191894092c7 0x19ac43784d3087e)) (q (w 0x12c40f485389343 0x13640e849a38976 0x26961d6850d05de 0x269e24989a30a6e) (w 0x1364004820309a5 0x26a6177839b069a 0x12c24d5c26309ed 0x15324d6c4bb03b2))))) (q (q (q (q (w 0xbbc1d483ab1276 0x263a49dc4d50a12 0x18742f484790302 0x263e21b853d0c36) (w 0x1b5c1cb88550859 0x134c0ed81eb131e 0xd5c1a9835b0962 0xbbc37384bb069a)) (q (w 0x13f41d68509134a 0x124c3e386dd0d4e 0x205c36948558dbe 0xe6c1a68353131f) (w 0x2ec36e89af85de 0x1b7c249885509ee 0x179c23b49b18f8e 0x17644dac6231367))) (q (q (w 0x134c1918419136f 0x26c417484df0412 0xdfc36e8417086e 0x14ec36f84930f8e) (w 0x134c14f842c9363 0xbbc1a6835709b2 0x1b5c14fc4930716 0x124c42a89b109ee)) (q (w 0x1f1c49d86e70dbe 0x219242ac6a70dba 0x6041b280d900d6 0x1224182868705e2) (w 0x1416384af0d9a 0x26b41a6835706a6 0xbbc1cd89a90976 0x124c35383ad134a)))) (q (q (q (w 0x267436a84170dbe 0x25024d4c6dd0f8e 0xc8c335886f087e 0x98c14184d30342) (w 0x268c4d381cb0412 0xea41d584df090e 0x13dc05d839b05d2 0x124c1bf84171352)) (q (w 0x1b7c353893b0dce 0x1f1c42a86d9133a 0xa7410148558dba 0x1364269842d00b2) (w 0xe2c177834d06ae 0x1b7435388550dae 0x215636f84930f8e 0xf841ee85b705c1))) (q (q (w 0xbf42e286d50c16 0x106c02386d3064a 0x12bc31185d90832 0xbbc25d86190686) (w 0x13f41d689a50a7a 0x124c1bf86db0da2 0x24ec37384370dbe 0x16de35386dd0f8e)) (q (w 0x1b7420b89af0dbd 0x19aa2e2c7c70176 0x11ec0a8818102d6 0x17e42dc82e1068e) (w 0x14f412285030c0a 0x188c2e585e70c32 0xc8c20c89410bb2 0x83410783e109a6)))))) (q (q (q (q (q (w 0xeac26f86d50412 0xba41d18387075e 0x10dc2db84f70b8a 0xdfc27086db0da2) (w 0x215429186df0926 0x1b743e3893b0dce 0x5a44d041518d4e 0xa6c14c8291041e)) (q (w 0x8c40e883af0756 0x2ec13182470736 0x268c4d389a509ee 0x105c0a886d9133a) (w 0x1b9c36f849306fe 0x1a9c36e87c71276 0x3a0a8c85507b6 0x12ec02c84b103b6))) (q (q (w 0xd5c4d284d3085a 0xa7c17784f7069a 0x54436b838b072e 0x124c3e386dd0d4e) (w 0x17a423b41518dbe 0x13f429e861b0c3a 0xe6a122c6e7086e 0x91427b80bb131e)) (q (w 0x8c2122c493082e 0x21ea131c1d90402 0x13541a98245131e 0x1f1c36e82ef069a) (w 0xc12122c1510dbe 0x12c4015800f066e 0x82425f84d3095e 0xc040f1429b838a)))) (q (q (q (w 0x74425784b1044e 0xc041314347897e 0x71c24984af0962 0xf044da85ce84c7) (w 0x98c0f684b705e2 0x134c36e86a7068e 0xac18245b78926 0x172e25785c58962)) (q (w 0x76c2ecc301096d 0x16dc42ac337001e 0x1b541bf86d3068e 0xa6c1d684f710f6) (w 0x1f1c122838f070e 0x1b7436f849302a2 0x60423e45b78d4e 0x13c31181630bce))) (q (q (w 0xf0400785cf00b2 0x7b425b82f10602 0x215424984d304c6 0x19ac3698493068e) (w 0x13dc14d85b70872 0xeb41d586d510f6 0x9141c78387075e 0x1f1c1bf86dd0d4e)) (q (w 0x13e0a886df0926 0x91625787cb096d 0x1b9c27b84fd12dd 0xd6c05c80bb015e) (w 0xbbc1cd84d506ae 0x1b7c24987c70dba 0x13f42934263882e 0x124c14f84f70537))))) (q (q (q (q (w 0xf042e786230c1a 0x1b5c1c886d510f6 0x1f1c1bf86a7009e 0x54412282f10dca) (w 0x13e36e86df0926 0x1b741c383c91335 0x26541e043478f8e 0xd4c30d861d0ba2)) (q (w 0xdfc177826306ae 0xd1c36a82f10f8e 0x124c122804f0db2 0x98e0a886df0dba) (w 0x120c1a3c97b0da5 0x98c1d483ab0b6f 0x13e02786d90f8e 0x71c00784bf12ed))) (q (q (w 0x134c216852100b2 0xd3426a835709ee 0xe2c1cb82ef053e 0x544122804f0dae) (w 0x124c3e386dd0d4e 0x14242a4404f8dbe 0x98e4b6868682a3 0x1a9c007889301be)) (q (w 0x173e1948308853f 0x186e196844d084d 0x18b2311c4fd0a81 0x33c32647c78346) (w 0x2156096841c8f97 0x14822ddc5bb05c1 0x224e27a84fb0496 0x149a49dc5e70f79)))) (q (q (q (w 0x25c436746118c22 0x14da4a0c12d0246 0x17bc2ef496d880e 0x25be0a1842e8bbf) (w 0x9724b8c97f0d9d 0x4944b8497781b2 0x3141dd497b8246 0x132402e833c931f)) (q (w 0x26341b249958996 0x267622e85489337 0x152437349a18a1e 0x269e2188437134b) (w 0x15224d4c44b0f91 0x12fc48349af9036 0x3c101822d038a 0x80a483c3010fc2))) (q (q (w 0x172a4d8c295040e 0x26d64c984830a62 0x1a9c12289070da5 0xf42353c05d0dba) (w 0x142c353490785fa 0x132427a84fb10ae 0x1a9e36f804f0926 0x1b4a4dcc8a90a81)) (q (w 0x1b7435382ef0652 0x13c36f84930992 0x26ee0c1892e8d4f 0x8d224ac1bb0929) (w 0x6d40f142358372 0x79e0da81e683c7 0x147a28ec4a50a39 0x6ec24c451f894a)))))))) (q (q (q (q (q (q (q (w 0x80e0db82028933 0x792102c1b70409 0x6e411b41e5836a 0x8ce0dc8232846f) (w 0x1482118c1b90461 0x128c26e4521894a 0x1e563ca873089bb 0x12fa25ec4a10979)) (q (w 0x128c26f44bf8942 0x136e25184da89bf 0x2123f4c1b90fd1 0xedc48540818102) (w 0x242e0dc89b0810b 0x14120fbc1af03ed 0xb641924505893a 0x141e24e8506864b))) (q (q (w 0xe0a281c49d0a05 0x6b40ea438385b6 0xbce16b82f283ab 0x21da0d9c1b30921) (w 0x6c4112449181be 0x89622f893e8363 0x218a43bc2d912b1 0x156c000486385c6)) (q (w 0x15762ae80008ab7 0x6f2000c5590001 0x16040de45598afe 0x6f62c181bc8aff) (w 0x15c2170c5b905c1 0x17bc2b645718c3a 0x15ce2f785728adb 0x17ca2b7c5b30add)))) (q (q (q (w 0x185c2df45818c2e 0x161e30b85868b07 0x15fa000c60b0001 0x17e42e3457f8c16) (w 0x6f62fc81bc8b67 0x156a170c5f905c1 0x17942dd455b8bca 0x163e2d3858e8b73)) (q (w 0x3a2aec5a70ab9 0x70c00741b5836a 0x6ee0dd800e8387 0x3a0dbc1b7001d) (w 0x70400741b98372 0x169e358800e8383 0x3a2ddc685001d 0x1b2400745bf8d86))) (q (q (w 0x1796334800e8b8f 0x3a2f7c6cb001d 0x18ac00745f38d8e 0x1e00381d0801f) (w 0x742005c00b03a1 0xb740d9400d801a 0x127c24c41b38936 0x216252808483a3)) (q (w 0xd8224cc2eb10c5 0xa643f445f985e2 0x91425b853703c2 0xcf40db84f70602) (w 0xe2c1c783a9075a 0x8c2305c05d05de 0x80c25b81cb03c2 0x6e414c839b0606))))) (q (q (q (q (w 0xf2412246178176 0x185c27b89b512c6 0xba402e84830912 0xcb41a583290692) (w 0x1b7435388570c16 0x1b7c02784930992 0x185e09289888c17 0x1b8230ec2670fd1)) (q (w 0x1c0dc460b8c16 0x2474343462b8016 0x1a1613d893c8cd3 0x1ac61cd80bb09ed) (w 0x34434382cb0d99 0x1b1e1e180cf0d87 0x1b2629588390785 0xa94365c1210515))) (q (q (w 0x218e19383089073 0x13ea490c3ab1241 0x1a1a49ec4f7075a 0x15c1a0493f82e6) (w 0x13724acc36706c2 0x26c62a68989841a 0x203c20e499d933a 0xaa421f81250a86)) (q (w 0x26f61788244936b 0x12224dfc387120d 0x270623183750346 0x21c24e1c067013d) (w 0x2716005800d000e 0x5ca4e3c37f09f1 0x48c49749c980d6 0x3ac07888709397)))) (q (q (q (w 0x47c1bf842a939b 0xe441a48426939f 0xb524e8c44d1326 0x203c20d49d38b62) (w 0x275e4bd841a93ab 0x276636a89070da5 0x186440389d70702 0x1b9c218886f0a82)) (q (w 0xeac22f83b10cd6 0x1b9427f844b0dae 0x1174373860b0dc6 0x276e36f86dd05de) (w 0x2412364c0d10d91 0x1b7417783b70762 0x159c20d49db93b6 0x10c41c0886f12f6))) (q (q (w 0x276c4ec866b0dce 0x117c1d5845d0762 0x1b74177844b0dae 0x15022b3c60b0dc6) (w 0x2756154812513aa 0x16da4ecc79b05a9 0xee40b245b78ace 0x2504091854d0cd6)) (q (w 0x88c4b249db823e 0x277e0b8868693bb 0x134c4f0c20909bd 0x19324f2c4c913c7) (w 0x18840d285b10d0a 0x10fc15685410c5a 0xf0a342c18109fe 0x8c0da49e781a2)))))) (q (q (q (q (q (w 0x159c1a3848893d3 0x1b2613b86c8868f 0xb542d488370d8d 0x1b9c13d854d0542) (w 0x1f1c33581810d0a 0x1b5432683470702 0xf6c1f884050766 0x159c36e82ef0b6e)) (q (w 0xd1e30586e30dca 0x1b1e24784fd09c9 0x183416a88b70a55 0x1f1e2eb88370b62) (w 0x21c24f5c05710e1 0x16c1ea89810162 0x27b61c284270856 0x21c24f7c7c90dc1))) (q (q (w 0x109621289531306 0x16dc1d489ef0da5 0x1b7417783470dae 0x10fc4ea43478ace) (w 0x27561c086d48acf 0x14544d8c9b10a91 0x135c12689c493e3 0x24a429b85490a9a)) (q (w 0x16da4f9c6dd0a2a 0x1b7417783470806 0x16de08f842a868f 0x27924fac5150a91) (w 0x13f429b49e58666 0x10fc20d49f784de 0x13fc4d249f98246 0x94c28e49a589fa)))) (q (q (q (w 0x255e4ab84188a3b 0x153a4fdc02507b1 0x271228ec5490a3a 0x25cc2a749c58dba) (w 0x88c36649fd8862 0xbba4ffc2cb0d9e 0x1062500c46708d2 0xc8c20c4a0386fe)) (q (w 0x124c1bf84c9140b 0xec44894a078d4e 0x1932504c51d1227 0x2d41cf4a0b8326) (w 0x12ba506c3d707a2 0x3941eb4a0f85f2 0x1f6e18187da9423 0x1322509c4931125))) (q (q (w 0x9042824a158926 0xe1c27a42418a5a 0x9042934a178a1e 0x286617c84b48483) (w 0x1a9a50dc51109ed 0x287636e82ef0716 0xe0a50fc2b71389 0x2ae27384e50156)) (q (w 0x10b41c9813910e1 0x39c1314383884e 0xf42131c29f01da 0xb94353429f85f2) (w 0xf42510c6dd1426 0x1a9c17c87b50636 0x82417184de9447 0x124c50a84d3009e))))) (q (q (q (q (w 0x4cc03a817e944b 0x1934335862d01c2 0x1a1c0c081930322 0x10b402c84d2944f) (w 0xc442584a298672 0xb0c3664a2b896e 0x28541a58994945b 0xc0c1eb4a2f8926)) (q (w 0x28ce2cb81709463 0x21c23d7c7af05a9 0xe7251ac0e701be 0x186c51bc42d0172) (w 0x28e6174844d065a 0x289451083231405 0xb9417c8a0c9407 0x275e42c89d69443))) (q (q (w 0xf6c20587cb0785 0x1f1413782d48f97 0x11541774a3b8a6e 0x12e447e4a3d88b2) (w 0x6443358455147a 0xd5c4f04a3f8dba 0x7da4f0c4c909a6 0x28c22bfc57f0b16)) (q (w 0x88c465458b81da 0xb1c16586cf0d9a 0xa2c4e784ea9197 0xb2c36786cd0446) (w 0x273e34387c5058e 0x27fa520c02b03c5 0x290425749ff858e 0xf6c23e4a418962)))) (q (q (q (w 0x290418789a29487 0x291625c82cb095e 0x291e17c83fd07ad 0x21c2524c3db0a6d) (w 0x9a45204a4b81d2 0x293625889a30a72 0x293e1fe83f305dd 0x1364528c0590405)) (q (w 0x12ba529c4c909a6 0x12e45074a558972 0x3c60788a30941f 0x295e22083dd08ed) (w 0x2966257830f0b95 0x296e207840705dd 0x1e5a52ec3b711f9 0x29423cbc3b106a2))) (q (q (w 0x27dc16a429d853a 0x1b3c4fbc2a70a82 0x28dc2134a518586 0x135c43f854e946f) (w 0x297e26a82ee90ff 0xa7643f829d09a5 0x10aa530c2a705a9 0x21c41c98a63826a)) (q (w 0x256a532c383065e 0xa74216495b865a 0xb9418b88fc853b 0x29a6129851e94cf) (w 0x123c2a48a4514bd 0x27fc27484eb09fa 0xae42a74a458dba 0x24a450f4a5f89ae))))))) (q (q (q (q (q (q (w 0x145c4e24a1f8a9a 0xb94174834694d7 0xd241a5899294db 0x12f40e3851e94df) (w 0xadc15c89c48a3f 0x32407789de94e3 0x29ce25384c893bf 0x10e43358a710a99)) (q (w 0x297c3354a758862 0x11f253bc4310872 0x20142a04a798326 0x29f64d18a4094f7) (w 0x54253fc39709f5 0x1b740278a81907e 0x2a16106854c9507 0x109a543ca7112d5))) (q (q (w 0xbba544c357069a 0x10c42a14a8b86a2 0x19341f28a78951b 0x9fc5054a7984fa) (w 0x6344bf4a0b938a 0x2a3e137853892ff 0x283a358c6b109e9 0xc8c2fc4a918926)) (q (w 0x2a4e02a82028bf3 0xca454ac8170dbd 0x1b74527879f152f 0x17e420c479f8da6) (w 0x17e641b88070782 0x157416f85c105e5 0x2a402382df90ee 0xf0c20c841b0032)))) (q (q (q (w 0x20dc4038a998782 0x273a54dc4770bce 0x159444383691392 0xf2408f848f0afa) (w 0x10b426485f10bce 0xd4c0c984770f92 0x100454b864d0f2e 0x1b8c1ed86dd149e)) (q (w 0x28da4e7c6d30666 0x2a764f289e105d2 0xccc1848361094e 0x1f241d48a36953f) (w 0xe0454d4aa18f2e 0x1e7c551c6d51537 0x1b8c1ed86a50da2 0x47c0bd893e8f3f))) (q (q (w 0x20dc1e0837f085e 0x11e42f885e70afa 0xd94178898d00d6 0xf6c0bdc6d306c2) (w 0x273c5508aa58daa 0x1b743cf86d70666 0xbf4257479f8da6 0x1b643cf86e0939f)) (q (w 0xea43e4479f8dce 0x1b8454b86d29543 0x1541498202954f 0x1f4c43f854f099e) (w 0xd4c36f86e105fa 0xfcc55387970692 0x1e7c36986dd149e 0xb7e05482de954f))))) (q (q (q (q (w 0x1a943688aa71545 0x2a8e1ed86e30db2 0x24fe0358081127d 0x11e42f8857d0fa6) (w 0x47c0c983930792 0xc9c40e864d084e 0x293c20083f308ae 0x2a9e1ed86d30dba)) (q (w 0x2a9636983331549 0xbbc554c327146d 0x2aae2078407107e 0x2622552caa50dc1) (w 0xea4489854d0f92 0x1e5c20882e90766 0x2a9c5558aa5062a 0x1b4c36e8aa30dae))) (q (q (w 0x80a3cfc79f0db2 0x292c3434aa38412 0x2a9654a86d29497 0x5f451a89cd01e5) (w 0xf5c1b383890042 0x241c51082fd05de 0x1f3c1eb49cd8dba 0x273436f47cf85fe)) (q (w 0x1b8454b8aa5066e 0x24124e6c4170da6 0x119c4f94aa58a2a 0x2a92555c2ef154f) (w 0x1cc1b44aa585ca 0x28341d589f2955b 0x21c2557c90705fa 0x25f2558c07900e6)))) (q (q (q (w 0xc8c19b841904c6 0xe244418ab106d2 0xbf41bf8a0d07ae 0x1b7c20b86d9120e) (w 0x1b4c3cf89cd0dc2 0x16d42e1832484c7 0x584032862c8b87 0x24a43358a0b018a)) (q (w 0x13f4150814f0a6e 0x299c29e854305de 0x60408f86dd0dce 0x13ac11e8506829f) (w 0x1454177423d89ca 0x1b3406d8896939b 0x13f4280853704fa 0xbc41e3853d0152))) (q (q (w 0xc8c023864d06c2 0x211420c841b07ca 0x17a441b88070bf2 0x1a9436886db0bce) (w 0x25c2054c3810da6 0x29e43668223031a 0x139427584fd0a6e 0x201c30c82d281b7)) (q (w 0x1064191899a85a7 0xe04369847b05a6 0xd0c55540a98152 0xd842e1866b05ee) (w 0x25c6191804712f6 0x106420d83e107ba 0x1b6c36e88070bf2 0x106a53cc6d30da2)))))) (q (q (q (q (q (w 0x1b6c36e841912e2 0x152a4b8c6d30da2 0x14dc5058a8709ae 0x12e419482ef0a2a) (w 0x123c4d18a4d1336 0x25c42ee85ff01b6 0x11ec23b83e107ba 0x29e42f386d30dba)) (q (w 0x6cc11e49718702 0xb842dc86050bea 0x2a44b886e685c3 0xf0c00c82de8153) (w 0x58216fc0470782 0x21bc062819f00ca 0x14dc494827f138a 0x14f42a184fd0542))) (q (q (w 0x19341a182ef06fa 0xf841ee83e50b86 0x106c08f804705be 0x20dc40388450832) (w 0x1b6c36e85e70bd2 0xe0436c86a50da2 0x140427449718dce 0x634343855f13fe)) (q (w 0x6cc2fb86a50db6 0x53c30c888701b6 0x193402385c30686 0xf841f284190836) (w 0x295c23d847705a6 0x1b743738a6712e2 0xe0436c86d10db6 0x1b1c526414f8dc6)))) (q (q (q (w 0x2a9c17784b90a66 0xf7433582e10686 0x106c16f897b07c2 0x20dc40388870832) (w 0x1a9436886db0dba 0xb4e29d83810a46 0xbbc17b898d06d1 0x170c3358343154e)) (q (w 0x106c191804712f6 0x1b4436d86dd0832 0x2a9c4b542df8da6 0x123c526831705de) (w 0x17fc17080db0686 0xf841ee82df0bba 0xb4c2f3847b08ee 0x1b74054814f0a76))) (q (q (w 0xe0429186d10db6 0x1e7c13186d50dc6 0x2a637086df0db2 0xda406dcab10c59) (w 0x1b840a7c6d30666 0x1b5448382fd0726 0x27cc51b42638da6 0x1f22169c6dd107e)) (q (w 0x23f416fc3b7075a 0xbdc1698a9f0a66 0x140619986dd06c2 0x19ac4cb88cb0d0d) (w 0x1f242178a3d023e 0x279a363c3330dba 0x1f14311496b87ca 0x21142f885b11476))))) (q (q (q (q (w 0x1ac3eb46238bd2 0x3640ba87c5878e 0x1b34363837f0c46 0x16c4369833314a2) (w 0x20dc2f885650afa 0x17a62f488450bce 0x14cc55884a706d1 0xeb41c6888313ca)) (q (w 0x28fc3e48a3705d2 0x1b9c53385e9071b 0xccc1de85010dba 0x1b6437186d304c6) (w 0x17a63cf80a90dae 0x8c0f4826903c5 0x24cc25c83690a72 0xe3423d426985ee))) (q (q (w 0x140413482d30bd2 0x98c1de86d30666 0x1b643cf80a90dae 0x98e4f882ee8153) (w 0x1b82134c2e91551 0x27d417740a98152 0x2a436f42d3907e 0x1f3c4f583668153)) (q (w 0x170a1c6c2fd102e 0x5d43434047808e 0x170e1998a9c8a03 0x24fa2f4c3710c59) (w 0x28f42164623823e 0x840ba8a4a8d8f 0x10641bf83d90192 0x17c42f3857d100e)))) (q (q (q (w 0x1edc326819308f2 0xc8c194833700d6 0x1b7417e881706ce 0xbca3cfc3db0da6) (w 0x661e183c10032 0x25c61c085f91365 0x1b641ed879f0daa 0xf5a3cfc6e30da6)) (q (w 0x241c17e838d016a 0x1b5443d8970871b 0x2a436c879f071a 0x149a3cfc6e30da6) (w 0x5f4280497189fe 0x14720bec06b0192 0xda2280c2ef09aa 0xf64260819302fa))) (q (q (w 0xbf412283f50c9a 0x2a624cdc3a90dba 0x244c4cd86d50702 0x1eac4b886e70a02) (w 0x17ac2be8837100e 0x1e5c23b85f10bce 0x1b4436e83db062a 0x1b8c36986e50d4a)) (q (w 0x13044d289569337 0x123c55883690646 0x91444183ab0712 0xbf4510837f141a) (w 0x1b8c37286dd120e 0x21ec54d49578dae 0x1e7c4cd89570daa 0x1b6436986a50da2))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c37186d70152 0xb9417a8a0c8d4b 0x134c02a83648f3f 0x123c2fd4055866e) (w 0x11dc122837f0bce 0x205c18a879713de 0x1b741ed86df05fa 0x1b9437184ff0da6)) (q (w 0x241c1c9814e8bf7 0x1b7c4abc6d305fa 0x17ee36983330bf6 0x1e5c3e483a90a01) (w 0x20fc14e499b862a 0x205c1b0849705ea 0x2d40a749b38666 0x20fc17a87e507a2))) (q (q (w 0x266c4ab8497053a 0x1b742fd86e71366 0x2a820a7c6d30666 0xbdc1b0429d8762) (w 0x5ee0bd86d48bf7 0x11dc2f587ab12e1 0x1f5a4abc6e30fcb 0x2e444183c11562)) (q (w 0x1f24216850106fe 0x17a419986dd107e 0x5ec23b85e7106e 0x21ec4ab86e70daa) (w 0x2a437286d30666 0x2a436c814f0db2 0x2ac444140a98d4a 0xbf44838a0d0712)))) (q (q (q (w 0x253c0648174829f 0x1f417783890d0e 0x1ac36e836d1562 0xf5c51a864c82f7) (w 0x21c22f4c3db07de 0x188a352c0550f9e 0xccc3e4842d0726 0x10b405c842492af)) (q (w 0x1f5a212c3330f92 0x47c05c83c1127e 0xccc3e4842d06fe 0x266e18d82448faf) (w 0x78c1c280eb129d 0xcd401182ef10e2 0x205c1b3831b064e 0x7b417e86dd071a))) (q (q (w 0x26ce27f854081d7 0x11b2054c0a90dc1 0x47c0b949e785ca 0x3640ba49eb8d0e) (w 0x12e417b87b493df 0x1b5c20c837f0d4e 0x27c651283230666 0x201c05486d30dbe)) (q (w 0xe3c17749f58bce 0xbdc43886a713ff 0x25d2505c6dd0602 0x27d423b49758596) (w 0x100432649f58db2 0x1b8251ac193071a 0x28524fac6e513ea 0x285c02782ef0652))))) (q (q (q (q (w 0x28ee24986dd1522 0x13c358892102a1 0xbc43da84b91506 0xdfc51d86d50782) (w 0x1b7c2848493126a 0x11dc36985e7106e 0xfcc0be87d2947f 0xbf436e8907129e)) (q (w 0x10044df82ee82fb 0x18b4326836d06e2 0x26fe36e8193146a 0x1b82475c34b11d5) (w 0x1b6437289f5147e 0x26dc50149f58152 0xccc51249b78dc2 0x1b5c51ac6e11407))) (q (q (w 0x148c36989b7147f 0x1b7c36c80a913ea 0xc5c18d86a4936f 0x288c3da8245072a) (w 0x1a9617e86dd0926 0x27d42918a238dc2 0xf02525c6d30152 0x1ac41bf82e5137a)) (q (w 0x20dc3d5829b09ea 0x1b5436e85e70bd6 0x11dc24984170a46 0xc5c1b0429b8dc2) (w 0x256c50e82f70f6a 0x1b844dec4930666 0x292c14d86d7143b 0x26dc4fa86d90da6)))) (q (q (q (w 0x1b8214dc6df0152 0x1b942f3880713e2 0x26fc23d49b78da6 0x27c6137825a937f) (w 0x9c00e86cd0232 0x21c410e859b03c2 0xebc1c7893d0bc2 0x1a9c02782ef140e)) (q (w 0x1ed425b84b903a6 0xca419b86d71416 0x1b842498a251406 0x26fc36a83e50c9a) (w 0xf6c36986dd136e 0xcdc1b2401d8dca 0x13d24dbcab110e2 0x7436f49bf8a16))) (q (q (w 0x7614d80a90db2 0x13c35883ab02a1 0x124c51d89bd126a 0x26f636f85090972) (w 0x7428485330da6 0x1b9414d83db0152 0x288c43d401d8dc2 0xa6c36f86d30a46)) (q (w 0x7600e86d90152 0x1932054c3290f4d 0xca41b0429b81ba 0x27d61ca83d48f4f) (w 0x14b22e7c2e30b9d 0x1a1c07786cd04ee 0x3be4a780c90f46 0x8c2503c0d90f45)))))) (q (q (q (q (q (w 0x28b43674a238492 0x1b5c09680d9144b 0x1ac199817302ea 0x23ea516c36706c2) (w 0x15f44ab48fb8696 0x11f417f85f106d2 0x19ac21883330706 0x7421b86d7088e)) (q (w 0x292e37086d30db2 0x28c424b8a5313c9 0x4ec17f83690042 0xe0e199842d0706) (w 0xc5c0138a6505dd 0x27b41c683d7096e 0x74436f82fd139e 0x1b7452583db0706))) (q (q (w 0x1b5c223866b0862 0x1b6400e86e7086e 0xc041b44a4b8da6 0x220c4388ab1149b) (w 0x28dc24b80b90272 0x1f2419985c3085a 0x292c3708a51884a 0x10dc36b84310da6)) (q (w 0x1b6400e84470cd6 0x20dc3eb4a4b8dce 0x11f42f885e70afa 0x1b4c00e84310db2) (w 0x230611188c08faf 0x298a529c3330dc1 0x28d43694a57872e 0x1b6437384370dae)))) (q (q (q (w 0x28d652586df003a 0x844a783a9073d 0xe341b3805710e2 0xe7a525c2fd102e) (w 0x298e557817d07e6 0x5a40b3810d0829 0x12c18a89411106 0xda40a7893f1562)) (q (w 0x292c17e86d7066e 0x15444b986ce821b 0xea41d984c101de 0x1b7418a87d3048a) (w 0x1eac2f8857d0862 0xbf41b486e50bd6 0x5c44a0855081df 0x91406483ad0982))) (q (q (w 0x1e7c1eb8981141a 0xca448f864d01de 0x298c52586dd06d2 0x10c417e85f10afa) (w 0x28d436c86d7003a 0xe7c4c349738da6 0x25cc558835f1106 0x298c525810d10e2)) (q (w 0x10e433585f10afa 0x1b6436b801d0862 0x1eca086c6d3146a 0x247c4a78a310752) (w 0xca419b887101da 0x434343808106d2 0xbf436e8a4b14c6 0x17c42be8a350da6))))) (q (q (q (q (w 0x1f743f38a248103 0x1ac326898b021b 0xe341b383290f6e 0xbf436c86dd102e) (w 0x291404547b38da6 0x293c1bf87d306da 0x1b74557817d07e6 0x19320bec2fd0dc6)) (q (w 0xca436e80ef0f6e 0x241a077c2fd06d2 0x25ce17e83d7016a 0x3bc0bd88830a01) (w 0x1ecc0be8973062a 0x221c04080050012 0x1b742f885e70afa 0x1b4c36a801d0862))) (q (q (w 0x11f436c8a350dae 0x253a040c6e10db2 0x3ba0bdc0b90162 0xd241a08907149e) (w 0xc8c02d841f06fe 0x15f4403893f06d2 0x292c23e85f10bce 0xbf4040811f02f6)) (q (w 0x7436b8a350dba 0x20636986d50db2 0x250405f819f02c9 0x1a1c08681730c9a) (w 0x2a9a077c06b00fa 0x20436f410d87e6 0x1b9419b85e88103 0x28340a7810d06d2)))) (q (q (q (w 0xf6c36c82fd071a 0x1b5c21c866b0dbe 0x1b84369801d0db2 0x20651a86d50102) (w 0x43625d853114e9 0x139448b89d30c05 0xa8453884fd03b2 0x123c260854f134e)) (q (w 0x296c08684af096a 0x10e433584310dba 0x27140f584b4821b 0xbbc28b84b90642) (w 0x29dc0868aa7143e 0x10e433584310dba 0x5f64cd84ae829f 0x20dc27e860d0a4d))) (q (q (w 0x160c0f6801914ea 0x13042da84b7095e 0x1b74280851d0616 0x10d421886d10db6) (w 0x1b9437183810866 0x17f4307852683d7 0x123c26089a509ca 0x1b740f582e5048a)) (q (w 0xe0436c801d0862 0x28d436b86e30102 0xca40a781eb8dca 0x2041c086d306c2) (w 0x7451a86e30dae 0x184423e414f8db2 0x27f454984ce871b 0x27ac0b1451d94ee))))))) (q (q (q (q (q (q (w 0x24403e89f3076a 0x13541be82ef012a 0x1b741b4806b0a3a 0x1b6421c866b0862) (w 0xd240868aaa812b 0x148c170830b012a 0x14ec36886db0dba 0x19ac2198435146a)) (q (w 0x1b4c36c801d0872 0x1f44f580ee812b 0x62077c06b1562 0xda200cc5b50b06) (w 0x140444180ef03d6 0x10e433584310dba 0x641858a350da6 0x7421a8433106e))) (q (q (w 0x221c04a86db0da2 0xe042f8857d0bce 0x11f437186d70102 0xf0204ac6d9029e) (w 0x1b6404a82f1128a 0x1b5c37180810702 0x3be2ea8600812b 0x25637080950dbd)) (q (w 0x43625d82810a71 0x1b8453b8a6b14e9 0x1b7c36c801d021a 0xf6c43d83e50c9a) (w 0x1b5c04083bd012a 0x28c2040ca350db2 0x15d401085e71486 0xda4029895710e2)))) (q (q (q (w 0x1f241998393085a 0xbf400e84310db2 0x277c0f140958da6 0x10ac4a788e9023e) (w 0x20743118368829f 0xe141c982ef064e 0x53e17e86dd029e 0x2074438805306d1)) (q (w 0xf5c1778027064e 0x11f41ed89ed12e6 0xc5c0a785750bce 0x273c25b80eb03da) (w 0x1b7417e809503a2 0x20400e84310db2 0x21ea04ac6d3146a 0x1f5c51b83db13e6))) (q (q (w 0x7421886d90666 0x1b5451a80810da6 0xbdc52a4081812a 0x20604086e0812b) (w 0x1b7a075c35305dd 0xd4c4c440818102 0x1a920a7c54d0a92 0x7b44e241eb9476)) (q (w 0xbdc515824b095e 0x124c35384fb09ea 0x54404a804e85c3 0x1834120451d8926) (w 0x642dc88370c0e 0xe3402788b48033 0x147437280190616 0x7ac36a82e106fe))))) (q (q (q (q (w 0x10c436986d10db6 0x10cc21a84e10a76 0x1b6436b801d14ee 0x1b8436f8a350102) (w 0x14740f5887a8033 0x28d404080190dc2 0x1b4c36c801d0862 0x287451a40198dbe)) (q (w 0x1b7c36980190102 0x20621286e08033 0x7421b86d70862 0x7ae37386d30db2) (w 0x1b84528829d0705 0x18b41b6837105de 0x111c33584310dba 0x1b6400e84370dae))) (q (q (w 0x7ae0f586e70da6 0x1b6400e8437147d 0x1b7c37386d303d6 0x9061c083c283d7) (w 0xc8c17e89d5083d 0x1b82170c36506ce 0x36c1b38301136e 0x64c14d430b8da6)) (q (w 0x47c4ed868702fe 0xf042e8885905c2 0xbdc36a82ef0702 0xd9c19482f105fa) (w 0x26340c086dd06ca 0x10c4369830b0dc2 0x1b5c0f5801908ea 0x18b437186d9003a)))) (q (q (q (w 0xbf43db8a108537 0x74c2cd89f085c3 0xbc01685e10226 0xc8c08f8871083e) (w 0x3241b4817f1232 0xc2e1e083c305e2 0xeec52d88a70dc9 0x17f430684e909fa)) (q (w 0xe0418585d1106e 0x1a1c17086d50742 0x1b3c0c680c50446 0x64c4bf86cd0c9a) (w 0x11d40c080db12ea 0xdc417784310dc6 0x10e4335829b06da 0x1b6400c801d0dae))) (q (q (w 0x5fa06dc6dd0da6 0xb8606482cf025e 0x123c25b835d09a5 0x17f413084eb03a6) (w 0xf0c2eb85d10b36 0xc2c4c682e08617 0xe043708a770406 0x1b3c24882230daa)) (q (w 0x64c4bf86cd0c9a 0x60406d800912ea 0xdc417786e308ea 0x10e4335829b06da) (w 0x640f5801d0dae 0x18b436e86d30db2 0xa6e031809e81b7 0x1b7a170c3810781)))))) (q (q (q (q (q (w 0xca450540db81b6 0xd941b3829b0dc2 0xa6e36980190302 0x153402782b909b9) (w 0xdc4177850f0a92 0xa6a027c6dd06da 0x19ac0278019131a 0x10c40f586d90872)) (q (w 0x18b436f86d3003a 0x21c2027c6d701b6 0x289c21680dd066a 0xb3c0c6813302fe) (w 0x19344bf89750302 0x10c402786d30326 0x263436c8019003a 0x19ac36986d90032))) (q (q (w 0x6636c80190322 0xe043718a130dbd 0x15dc42c841906fe 0x6453686dd02ea) (w 0x7636a8687019e 0x1f419186870312 0x25641b3836100d6 0x1144187864d0dae)) (q (w 0x23dc4a488ef0862 0x122c4e08489068e 0x1b743698a6d0292 0x1b7a027c0190346) (w 0xca4370407d85fa 0xd9c187834701b7 0x64536814906ca 0x1eea0f5c6dd0da6)))) (q (q (q (w 0x1b8214dc0cf0702 0xa6c36a88ef152e 0x1b4c00c8a6d0292 0x1b7a185c3db0dba) (w 0xc3c1c1c9590f6a 0x1b8c30582e30636 0x1b5c0f5806b0616 0x1b4c00c8a6d0292)) (q (w 0x21920f5c64d0dba 0x1b541b080cf05e2 0x1b7447b83f9064e 0xf1a185c68707b6) (w 0xd921c6c41910b6 0xca40e840db81b6 0x1096171824506c2 0x1b4a027c04f0c59))) (q (q (w 0x275c2e8407d80fa 0x1f436a838105c2 0xf6c237849905e2 0x29b40a4848b0912) (w 0x10fc36e86d30032 0x13c33586e70dae 0x1b7c17e842480fb 0x1b4c00c8a6d0292)) (q (w 0x641fc88ef0dba 0x25e2212c4e10dba 0x103431680db03d6 0x150427f86e511ee) (w 0xe042fc861910de 0x5241ed84250daa 0x1b74369801914da 0x19ac37386d7087e))))) (q (q (q (q (w 0x7ae03e8181009e 0x13c237834b1529 0x29b40a481eb0906 0x126636980190dba) (w 0x1a143728a7311f9 0xd844cc84e10dc2 0x11bc1a582e30612 0x29b40a481eb0906)) (q (w 0x1b5c03e86d30dba 0x6424c866b0dce 0x294c1b0407d809e 0xc261a3830f03d7) (w 0x645368149089a 0x126603e86dd0da6 0xd94035891d0615 0x23dc20683270c9a))) (q (q (w 0x1b4c00c8a6d0292 0x258a185c1810dba 0xc2400c8a6d05c6 0x52424c84890616) (w 0x1b74369801914da 0x7aa184c07d084a 0x1b4c536814905ea 0x6422683470dba)) (q (w 0x125c2e186e08617 0x524241830b09c2 0x6436986dd14da 0x7aa185c07d0612) (w 0x11341a3830b05ee 0x29b40a483090906 0x6403e86d30dba 0xc8c0bc801c80fb)))) (q (q (q (w 0x25641b3836100d6 0x102c18781810c9a 0x120c244840907ee 0x52436b846f087e) (w 0x1b9c36e86d314da 0x182c171804f0cd6 0x7600c807d0dc6 0x1b4c00e8a030dbd)) (q (w 0x76370807d0dc6 0x23dc1fc844d146d 0xe4417a83d0809f 0x7ae14d866880fb) (w 0x1b5432680db00d6 0x7440d84890302 0x1b4c36e8a6d0292 0x23dc1fc840d0032))) (q (q (w 0xf6c00c86dd0812 0xa6e40d850081b7 0xf6c244818103d5 0xfdc36a840b0c9a) (w 0x524187836700d6 0x1b74369801914da 0xf0c3e586c283d7 0x10c420c85dd1062)) (q (w 0xd841c0832303d6 0x102c18786d50c9a 0x29b40a4829b07ee 0x6400e86dd0da6) (w 0x1b8437180db07b6 0x48c33440db8dae 0x28b434341eb8032 0x159436f82f71196)))))))) (q (q (q (q (q (q (q (w 0x7ac20d85e10afa 0x1b743698a6d0292 0x1b8400c83810302 0x122c36b879f0daa) (w 0x19ac371881b0862 0x52406d848308ca 0x6436986dd14da 0x5241c140db803a)) (q (w 0xb8c36e86d314da 0x36c305830f0636 0x26f429941eb8032 0x1b4c0f580db0a12) (w 0x176c5164309803a 0x5e41918687083a 0x1b541b3836112f6 0x182c36b86a505ee))) (q (q (w 0x10c4245818101b6 0x7ac24184650cd6 0x1b4c36e8a6d0292 0x1b7c184801d0032) (w 0x113c04040db8dc2 0x29b40a4801d01b6 0x6636980190dba 0x206a00ec5170a6d)) (q (w 0x20624584890812 0x106a06dc0cd1271 0x124c1224179824a 0xc260e584de83d7) (w 0xc2e01380b50369 0x1be21a3c07b0d99 0x10c42a0438385fa 0x126609786aa884b)))) (q (q (q (w 0x1bfa280c3fb07ad 0x394327451d84f6 0x11cc37f884107de 0x16e624984d28b07) (w 0x17a61b4836d0681 0xbfc1eb83a90fa5 0x4c424c45f991e2 0x49c094855c8933)) (q (w 0x9e415582d48abb 0x118c22f82ee8557 0x182e23388d68c0f 0x1aaa308c3290f51) (w 0x188e37b800d0016 0x1bb4334c07f0c5d 0x1a1637683670d9a 0x1b32352c315061e))) (q (q (w 0x10e44aa46698cd2 0x188e00386228d4f 0x1b0e1d983a909e9 0x18ba367c2cd0d99) (w 0x124c36146d386e6 0xbbc1b6862e8daf 0x1bb434286a50dee 0x1aac04386cc8db3)) (q (w 0x10b43e980530172 0x1e5c14e83330f92 0x1b6e37686f70d0a 0x32420f894f1285) (w 0x4b42f38967100e 0x1ba40c687bd0646 0x1fc16286fd06d2 0xdf437c86cd0dae))))) (q (q (q (q (w 0xea417486a507b6 0x1bc436c86d30de6 0x1bb436786890db6 0xda2342c6fb0d0a) (w 0x124c26646d98106 0x7fc14e87c9073a 0x1e5c37c86fb05fa 0x2434286f706ca)) (q (w 0xea41cd439d8106 0x20dc49d86f2899b 0xb3417086890da6 0xbc41ed84930dfa) (w 0x134c34282fd0dde 0x1bc437c86fb03fe 0xe760418365073a 0x1bea369c2490a99))) (q (q (w 0xe76366839d066e 0x1f0a23bc43708ed 0x1b6e37f864f09fe 0x217236ec6110c5d) (w 0x1b32372c2e10702 0x210c3de46dd8dba 0x23dc4a486da8dcf 0x18342f384770de6)) (q (w 0xa7437882e1106e 0x1c0434282f107b6 0x1a9436e82ef1226 0x21da36dc6fd0dee) (w 0x29421e80d70086 0x1b9420f817102e6 0xc0408f81810d56 0x83437c816902d6)))) (q (q (q (w 0x27e433684df041e 0xec41ce86a90a76 0x175c2be8381076a 0x1bc417085d110b2) (w 0x1a9436e82ef053a 0xbc437e83db0dee 0xed637786db0d0a 0x178c3d1818d0891)) (q (w 0xc9443b85b301ae 0x107c14683450092 0xad4374812d0dca 0x15f41c086a9029a) (w 0x174442c85d70aca 0x35e150870105c2 0x1bcc4a489bb0c9d 0x19b409186e50872))) (q (q (w 0xc0435580a501ae 0xed4380854d0df2 0x1bbc17085d70afa 0xe7434282f107b6) (w 0x1bc41d983b10746 0x1a9436e82ef053a 0x1a141c186fd0dee 0x35c166868881af)) (q (w 0x1b5c37c40d78d9a 0x1bdc36e82ef01ae 0x138425640d78d4a 0xad61d888e6829b) (w 0xe0e21680b9084d 0x35e37680d70df5 0xf021cec3490681 0x188a1d1c41f10b6)))))) (q (q (q (q (q (w 0xdcc24443b58dee 0x7cc18f803c887b 0x7b40f244498146 0x285424989e2895b) (w 0x178e18d82ee8b67 0x188e24986d714b2 0x1a1635587e114fd 0x1a96114850d09ed)) (q (w 0x86a354c2f705dd 0x20fc21546db83a6 0x1b9652e85328dbb 0x24123d9c22309cd) (w 0x15228fc8fd0a3e 0x223c12f47bb86a6 0x14e427e826f09ca 0x79410d47c38a66))) (q (q (w 0xf5a0f2c2bb038a 0x10aa3e5c3d10616 0x6e23ebc2ef0762 0xeac545481d8166) (w 0x2176186842f085a 0x13d4432c24b0461 0xe741b3486f89f6 0xd9c3f983d6873b)) (q (w 0xbfc47889090fe7 0x9cc41382d490e3 0xc3c1834827854a 0x13ea183c3d907aa) (w 0x92c27d48778722 0x13ea43dc39109ea 0x21ee1c8887b0462 0x21c23ebc92d0fad)))) (q (q (q (w 0x78a076c08901da 0x21c625784b703da 0x209a453c1930cb1 0xbe44384827831e) (w 0x22e645c828a916b 0x232e2698aa30991 0x1f5a46bc31b0969 0x12da3ebc3d51256)) (q (w 0x21741b248e785fa 0xbe4177485d86d2 0x23f617e887091e3 0x11b2484c37f09d5) (w 0x244e2a6854b06ae 0xdf248bc22309d1 0x88c12d491986a2 0x12844e7876c923b))) (q (q (w 0x1fcc4a7492b893e 0x1f4a3f9c2fd11ca 0x12d249dc3a90792 0xc441eb493f85fa) (w 0x151c53449418636 0x8c01284b68a8f 0x250e17c83d68047 0x2556177838b0db9)) (q (w 0x18aa46bc2f711ad 0x128414c84cb09ae 0x24a429987e9048e 0x293c35849578a6e) (w 0x134c2a684a30842 0x13dc14c82910996 0x14d24b1c50909ea 0x8c43f481cf0bc6))))) (q (q (q (q (w 0x2ec4ab89630bc7 0x255e28484f709ea 0x92426882950461 0x13542a4854b0696) (w 0x135c159854a852b 0x1fa412384a10c56 0xace29b89290a66 0xa5415986c312ad)) (q (w 0x142427b84f50176 0xa0c0e284de852b 0x296c177831b0a6a 0xa6435284cb0946) (w 0x13d405d82950bc6 0x134a159c6c309ee 0xc12268c4cb069a 0x7fc02a88710792))) (q (q (w 0x260c31a45e38006 0x12dc011801f013a 0x72c10181b703be 0x178c05d82990462) (w 0xd4c1a6835b097a 0xa6411881c705c6 0x12f2011c0bb09a2 0x80c1e48213096e)) (q (w 0x132419683310d62 0x71c0e585350046 0x134414c82310fd2 0x13d405d82b305c6) (w 0xf0a011c6c309ee 0x113421642b381b2 0x36449c44bd865a 0x24e616280188bc7)))) (q (q (q (w 0x13dc27a80bb0fd2 0x1aba011c0230a6e 0x34387800b000e 0x1c00585ba92af) (w 0x258e34c800d0d32 0x7a412382650509 0x25d65158304850b 0x12c24bcc493096d)) (q (w 0xeac1cd497b8926 0xce019811492ff 0x15342a5835709b9 0x26265428548930f) (w 0x262e0fc84d70995 0x263621b84390d05 0x266e34083ef0c91 0x269638584390cdd))) (q (q (w 0x1d6a183c395060d 0x269e4c68675088e 0x152a469c8d30e69 0x174c12049b78a12) (w 0x46c44e81128ba7 0x26ee27e89c6913b 0x26f617182e508dd 0x121a43ec9a710f9)) (q (w 0x269e295843107b6 0x27161ba837705dd 0xd4440d883f08d9 0x10b24e3c3b71402) (w 0x120a4e9c3390272 0x4524eac6c31242 0x271c2a749d7806e 0x21142e849c78a96))))))) (q (q (q (q (q (w 0x277e09d842a93b7 0x8a4f1c2b70a99 0x1a4a4d5c4931356 0x277c23c89eb886e) (w 0x185434586670bda 0x1eb429582a7055a 0x1ed230ac19304f6 0x232a4efc31b061e)) (q (w 0x7640eb82310012 0x13ec286820112c6 0x1a1a100c49309ea 0x258c25d84b103ae) (w 0x1eea4f6c4930a1a 0x1eee19b8a150926 0xa5411389ad12c5 0x16ec19b87bb0b66))) (q (q (w 0x124c4f684f70176 0xca44ff47bb8602 0x8240fd8a150b76 0xbdc18086990f76) (w 0xbbc1c785ba8f77 0x1eec26984d1066e 0xbdc18084930d32 0x27b625d84b08f77)) (q (w 0x285426c820112c6 0x143417784d10652 0x1a643dd84f50a16 0x80617b83010926) (w 0x106c1ef83e7008d 0x20dc40383c10832 0x199c21f853d0c32 0xe5c05c869302d2)))) (q (q (q (w 0xdfc34886970d1a 0x15602a85ba808f 0x13f42908253008d 0x1541cb80af0d62) (w 0xd4c26a86a31126 0xca450a835706b6 0x124c34c82e90686 0x7fc34340478d42)) (q (w 0xe3c2dd833709a6 0x5a433340558926 0x137c4da820f041a 0x12fc52043438d46) (w 0x18521e0c1c503f2 0x2754325869507de 0x12c40f881f30232 0xf044b1820303ae))) (q (q (w 0x2dc345834310ae 0x16ec3f0881d045a 0x16cc191835d066e 0xee428786930d46) (w 0x13d43e484fd0a26 0x248436b893d00aa 0x804350804705de 0x1a6417e830105ee)) (q (w 0x1a1a023c2f10926 0xe6a02ac96303f2 0x16ea08cc305000a 0x1a3a100c3970672) (w 0x2743144047808e 0xd0e1f486c8860b 0xee627b82270045 0x258c26b87eb10ad))))) (q (w 0xa5427b8227135a 0x29f21efc4930a12 0xb8c2d94615858a 0x143434bc511097e) (w 0x21c44b1822709ee 0xc02e81ff03f6 0x1ed424984b703da 0x1fb808e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(12,174),(14,1139547609419415733),(17,9187577560622870315190),(25,65289410570967669760229511),(30,62871522074282909435568268),(35,8966176092742223118366),(39,616567287988934789903635087562),(42,8670780456595935707166),(62,8966104026902922125513),(64,9335174022963675136160),(66,136355885326525),(74,1121523315976560841),(84,1058459725644046478),(85,916177787583101432530488442964),(107,14564114486),(109,16926990841650492131713038),(117,1067478470241165512),(118,8412683685342639022215),(119,3039575),(120,1040450275608289415),(134,1121523315305160857),(140,65894353330339971014918343),(163,981886983952629915),(164,1026944424327389391),(166,124807925784691),(167,1139544861848600785),(168,1139547611231781084),(188,12765561280206010277917),(189,1040449725315375251),(190,9150625517433354133702),(216,4206308038458818846738),(217,2900067),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,220458792681506),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,16242262243),(234,19730325510),(241,819750800968704134),(242,38219138714800128892264596842663231622),(243,1035927981531652230),(245,74962366992199753001402566),(251,19998793738),(253,73450914551728898623758366),(256,601709891565221448482181660702),(257,837765199746654346),(258,1053944578930204810),(274,1013428677710037149),(280,837769598330101906),(281,1089973376620331187),(282,1089973376486105234),(283,1089973376620322962),(286,921139219441970303187357958226),(288,12618090910408166268950),(290,9150625517433353994438),(305,76473745623141674552754376),(308,8929215044004330725581),(322,136351858450599),(330,9335174031210683580598),(333,626472622208501129055070486728),(334,1058466323519676623),(335,1040450275608510665),(341,1441220608355901472),(345,12617969311018801094687),(346,8412728729038447386824),(361,76473745632148873740386504),(367,1103511116020621519),(368,12618090910408166268998),(377,179225227747334),(386,7674557181479019937822),(387,73450730012249808406995078),(388,138554371571893),(389,116009685147786),(402,181424519471114),(415,8634067138824709456076),(417,4464634531228745654297),(419,819742553087795254),(449,120960977551507),(454,27808651550416138681237526),(462,70730204160228680669446282),(465,27506309415048039130251290),(474,819754099772031030),(476,9187577560622870315189),(480,614089292400864661346956189867),(495,76473745663677920227606558),(530,1711489362825216060),(542,1013430876330262673),(548,8597119575042276073612),(571,1585335794821455960),(584,118211795427475),(586,15705358563),(587,16242229475),(588,6715331001493094449206),(598,1049465169229701254),(606,1058469622188712090),(607,136355079848104),(614,981904030141407378),(616,129207784546474),(621,138554371817676),(622,130307833036972),(623,138554371571884),(640,1013428126947156118),(641,13724918087124272185396),(642,13724936101522781667380),(643,13724936103172250435636),(654,1116992766971658265),(655,623997044361362754163825082568),(656,1135043461982617780),(675,1103514964445528253),(682,14351864145614343323654),(683,8486466158039661658246),(684,213311967100962),(685,14942159955973048975366),(686,123615100291544634567647238),(687,224856839192610),(688,3449143),(689,3514655),(690,3547451),(691,4612208486017445355549),(694,3514649),(695,3547417),(696,3416349),(697,3514653),(698,3383583),(701,1121530462063755417),(702,3547423),(703,450388552925331466),(704,3187043),(705,74960116147105199498666038),(706,990912324880752787),(707,3186983),(709,1040450275608092807),(711,3350827),(712,1396182408629731366),(713,2892087),(715,157786428899360),(717,3547447),(718,3383611),(719,3416379),(722,136353266737207),(723,80273610948675),(728,3547457),(729,9298253517067185127626),(730,14315123807345938333762),(731,120960977616923),(732,1094503917571096746),(733,711649014735487006),(734,15052993570294320398402),(735,126453636219014),(737,76171255918323485374070991),(738,70126220951341723301773511),(739,1089951383434608754),(741,8560329705974331457736),(742,3187027),(743,8671005660219488985293),(745,284755528881373903497283764246),(746,3514711),(748,1040455772629418119),(749,2842911),(751,3514715),(753,26296202859679909463449614),(754,702641815480746012),(756,579421832554398342737652990090),(758,3514721),(759,1116972981198831736),(761,128652659474566),(764,8412683685340961161351),(765,1040445877025063113),(766,3416435),(767,3449203),(771,1026944424931295389),(773,1139547609218121885),(776,1058459725644292241),(777,3039547),(778,75264192600716640590979254),(779,11585118278274758623261),(781,1058469622188753101),(782,837771247530205330),(785,601709892008019875145216278732),(789,8412526043962317013138),(820,113811668459574),(834,601707171482019217629267410998),(843,5030644245775778662242705070268584),(850,1121529913046163637),(851,29319808829438021958082586),(852,8523422699330979070151),(853,819735405792378934),(855,837749804301860922),(856,9003105606939157643476),(858,113259496685702),(860,963869287847886934),(862,981864992377716826),(863,1008886590141939808),(865,133605831155925),(867,8412701696994047139994),(869,11584825526706189361181),(871,12215115830),(873,1139544860908757171),(875,1094503917571219669),(876,932356186829086859),(877,96218677100583),(878,9335079442422691332250),(882,76171514204269013838307544),(883,188572754444319),(969,1094495120471548102),(970,1884303),(971,125359158403281),(972,113813011112078),(973,2629919),(974,1445673074652561430),(975,8929206035155875651785),(976,1117019166458708057),(977,10551947470165694996502),(978,708176663915671796788658708502),(979,1058460275534569670),(980,932357836364963985),(981,3449209),(982,4464634531777025081376),(983,544999330613231648),(984,8264979067335235330075),(985,13651113095330338922551),(986,1094503917638443206),(987,1026940026482163865),(988,13892706439),(990,193520556769311),(991,1035947773545144347),(992,157786428866592),(993,5050894460773731803735194545209366),(994,103370795438872269179502607),(995,103674724075314193145200672),(996,1058466873409683663),(997,972895730300936330),(998,1094495670428688586),(999,972895730972352647),(1000,1026940026280878283),(1001,8412692695292820635790),(1002,1026937277300465809),(1003,8412701704141543784598),(1004,1058439931279917086),(1005,1040450275608043655),(1006,10551947470165694996494),(1007,123154966257695),(1009,1013423728900579470),(1010,4612231017210728644696),(1011,10551974489564368805902),(1012,837771247731761298),(1013,139104596893867),(1014,2629947),(1015,37782510797050629058805791),(1016,111610899939356),(1017,8523422700980246069390),(1018,8412728728488691105946),(1019,1044962122311065775),(1020,1121523864993988761),(1021,1139547611231568050),(1022,3121505),(1023,5940563246797531381790),(1024,3121523),(1025,2892097),(1026,209460992081952),(1027,3383643),(1028,2892123),(1029,2842939),(1030,2580767),(1031,3121499),(1032,8265136760946588352608),(1033,8412728729038447321295),(1034,9335079445721628926112),(1035,1040449725382910154),(1036,9335079445721024561305),(1037,1139536065151606984),(1038,98416425255046),(1039,9335065931070697578586),(1040,139103590367388),(1041,3383607),(1042,2629943),(1043,2176963519569899757590),(1044,1414228693312036890),(1045,2810167),(1046,1292563883072208918),(1047,16980418780),(1048,3449175),(1049,2810143),(1050,26599578080260235488083990),(1051,3383639),(1052,1414162721943052317),(1053,1292563883072307222),(1054,1117010367546572857),(1055,1139536064883155144),(1056,9150593984536427307062),(1057,2892119),(1058,3416445),(1059,1117015865104793657),(1060,16980418748),(1061,1139547611231617208),(1062,16309330098),(1063,2580791),(1064,18136064257745605194104854),(1065,1139547611231699122),(1066,12765561280205473407007),(1067,1094504467595583658),(1068,3416411),(1069,2842967),(1070,8412701699742960402574),(1071,968388282987126926),(1072,1139547611231748312),(1073,69521315265630145689002184),(1074,1103484175502434450),(1075,990912328639307915),(1076,1035947768780873811),(1077,138548934582331),(1078,126456320720957),(1079,8966135548799832473746),(1080,8523413684433464967302),(1081,16309330130),(1082,8670987641972487217325),(1083,1094498968963571890),(1084,8265118739953760731278),(1085,73450582456316567458594962),(1086,1135030266030686301),(1087,1139539913106604205),(1088,138554371612844),(1089,123159598211216),(1090,1040445877024571527),(1091,3383667),(1092,3039553),(1093,1445719259778662450),(1094,136351858475181),(1095,3039543),(1096,65289669010057027776749704),(1097,76171477315282266889027794),(1098,1445688469694595098),(1099,30225580694789332557447174),(1100,9298275992726473170974),(1101,1860050425496748082),(1102,455616342022563348727372857480),(1103,136355145785399),(1104,936862532081139847),(1105,13651153631026661179442),(1106,136349642858551),(1107,981868288160776225),(1108,3121467),(1109,1414199006430904346),(1110,129207784136843),(1111,1058466322848465038),(1112,129207784038539),(1113,1666466560019808306),(1114,69823804979450584575099014),(1115,139102985822269),(1116,18136064262251954405949466),(1117,13651108582383788974135),(1118,9335079442422691348680),(1119,1445686270402904086),(1120,34758831188952601950683158),(1121,68916704763853643288092819),(1122,139102986403957),(1123,139104060407989),(1124,11585073225236054728730),(1125,8670987639222433071242),(1126,1103514963975757970),(1127,1950091627960090666),(1128,13892837519),(1129,1135040160829743221),(1130,1058466323049865370),(1131,1040450824827379878),(1132,1040445877025054862),(1133,68917073721256414755258518),(1134,972895730905194646),(1135,1013428127551529110),(1136,68917073721254765286482070),(1137,1094495120404332698),(1138,1040449725315760270),(1139,1040455773166624934),(1140,118211594215559),(1141,1026942225639629000),(1142,1103507267595632840),(1143,1026944424662982860),(1144,8523422700980582056135),(1145,1013430876397363357),(1146,564568668109027016408521334934),(1147,1121521666642092236),(1148,1026940026280837319),(1149,1026942225236975816),(1150,69823804979453883109982342),(1151,1026944424931451080),(1152,13872496542762007986201),(1153,833265998635532440),(1154,9187577553475574890696),(1155,1040450275608510671),(1156,1666447868322136114),(1157,851278747542053002),(1158,8302007728900605739158),(1159,9298280542513307254996),(1160,123709823721632),(1161,76473561110659443088392348),(1162,1950091627960090650),(1163,13651113095329265180727),(1164,1008927826593251472),(1165,1094495120471548054),(1166,11437499272096421175334),(1167,8412683683694915035271),(1168,133605831188693),(1169,1094498968963555482),(1170,1058466322915647686),(1171,1139544861244612796),(1172,136905573990569),(1173,15369691343),(1174,120410617782426),(1175,10551929440923711389721),(1176,27808651491856696322809878),(1177,127007620407462),(1178,1099011915513651410),(1179,1121520016703504534),(1180,187),(1181,8412692696942356586638),(1182,133605831123122),(1183,1044962121573064870),(1184,128107534688406),(1185,1040450275608436886),(1186,188572754444320),(1187,3579064714900315308054),(1188,1026944424662892697),(1189,10551803340134145040406),(1190,564565645462391544464620978314),(1191,1040449725517127830),(1192,12765709902292852490266),(1193,114363102093451),(1194,76473524235186243397812378),(1195,8412553066109837049914),(1196,8634058125577939419334),(1197,1139539913509396685),(1198,1139539913509298381),(1199,8486475169637500305608),(1200,175932665462840),(1201,810742502202261534),(1202,16926990841650492131721238),(1203,3579064684661128249366),(1204,26599578080272879938953242),(1205,12618009843415447429145),(1206,1121530461929537689),(1207,986403780672577675),(1208,1693422187489157208),(1209,1040450275608486035),(1210,69823804974949734867583110),(1211,11437373169657520209951),(1212,1094503917571063974),(1213,1094503917638443174),(1214,190771777732640),(1215,995415378779332754),(1216,118761685926023),(1217,114363102478471),(1218,932356186828890247),(1219,1139544861848338604),(1220,139104597278893),(1221,1139539913509036205),(1222,1134992874514653275),(1223,73752592536779443454320793),(1224,75264635318071910108684488),(1225,1121520017039089872),(1226,8707921672962785788108),(1227,10551929453568162258970),(1228,130307229155533),(1229,9150287705671201398812),(1230,76473561155699288189870284),(1231,7489941094463141724220),(1232,1139544312227045589),(1233,1121523315976634537),(1234,8264979100320718872634),(1235,113647328799250780338757688),(1236,8670983144970466771151),(1237,9187577560622870356153),(1239,9335151509363786260680),(1240,1139544861848600780),(1241,14020088512500852293692),(1243,1139547611231781052),(1244,1418702609883824188),(1245,133602609111123),(1246,1135028616763613340),(1247,1121529913046376658),(1248,123708816728209),(1249,7674768860558251925646),(1250,1026944424327389329),(1251,9335115476167445512380),(1252,1288108110657085466),(1253,86441553801698162977775641),(1254,9335174032309725266120),(1255,1044962122311327951),(1256,9187573047126564462797),(1257,1058466873409249419),(1258,1094498969366208720),(1259,65289410570967669760229521),(1260,157783945576480),(1261,3121495),(1262,284744042757759830836367278102),(1263,1094503917571219657),(1264,1135036313882042570),(1265,1139544860908757149),(1266,9298217483321558556876),(1267,8265136760399987286172),(1268,91819019985034),(1269,8043492053604476100638),(1270,1121523315976249510),(1271,10551929453568162258958),(1274,1094493471136465043),(1275,940931153109909574209830871072),(1276,12765709898993713274909),(1277,968389378673074311),(1280,1139536064882999453),(1282,1558357077675171922),(1283,86441553801713007995387935),(1284,9335169527061367455961),(1286,8929206035155875692742),(1287,1121523315976626377),(1289,623996742166823858302160109778),(1290,1094504467595583690),(1291,1139544311555875029),(1292,1044962121573015718),(1293,1139544311555596466),(1296,8929264583050610270409),(1297,851282596369686674),(1300,1058470172011749515),(1301,127008761258150),(1303,73450951463264434129682638),(1304,1040450275608019079),(1305,3579082699059637731350),(1307,8929215044004330766538),(1308,8929282601297611768013),(1310,1026942225773822109),(1312,8560329705972183711912),(1315,1121523315238314134),(1316,136905573728345),(1318,1040445326933213319),(1319,1121521666105204940),(1323,1094495670428213395),(1324,8560329705974532849870),(1325,1121521666105114777),(1327,1139539913106366621),(1328,1441220604195176480),(1331,76171514204266814009647305),(1334,15101239470),(1335,1121520016703463627),(1341,4612208486565724749856),(1343,1094498968963268755),(1344,76473745663678469782593736),(1348,130306826453197),(1350,208922041360444),(1351,136904768684089),(1352,9187573052624927908041),(1362,9335174024063388156117),(1364,73148129640483477639520461),(1366,932356186828841099),(1368,932340790176391311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c05d81df0b75 0x143435284f509ee 0x16ec0ef8202844f 0x13d427b80bb0452) (w 0x258c11386970453 0x12dc0f68209098a 0x7ec02387b50926 0x77416182028d2f)) (q (w 0x199c3ff81648587 0x10640928431086e 0x9d429446a5883e 0x192c35285dd0f56) (w 0x2e434986910686 0x1f642dd8201072a 0xb0c344868703be 0x144444986a306fe))) (q (q (w 0x13f4289825304aa 0x72c11382290d42 0x11c24984b70d32 0x1a5c50a832303f6) (w 0x124c25b81ed00aa 0xc1202ac0470f6a 0x77c2dd88b100a2 0x12fc18b831f0d0e)) (q (w 0x1ed425b81ed07be 0x124c02a84d3008e 0x774162823083f7 0x13dc0eec6870396) (w 0x7b425f82e50a42 0x72c02387b5096e 0x132c0fd84d109be 0x24f2100c49300aa)))) (q (q (q (w 0x80425c82ef03ba 0x12dc3da869909be 0x15426884cb008e 0x7aa0eec1fb0926) (w 0xbba0fdc2e50a16 0x135c0fd88930972 0x2ec11584f512c6 0x1ed425b81ed0d32)) (q (w 0x15426884cb008e 0x14820eec1dd0926 0x137a0fdc96309ae 0x12e40fd81cb0a22) (w 0x77427b893d05de 0x7b402a84cb09a2 0x124c02387b5096e 0xccc1b240478d32))) (q (q (w 0xdcc03f836480ab 0xafc0e582c083bb 0x1bfc1f4864e83f7 0x89e18b84be8403) (w 0x8a61f183e90cb5 0x8a433283e50ecd 0x1cf41f786568453 0x13c405d823484a7)) (q (w 0xba41bd42358496 0x94c3a4425585ca 0xf9439342538452 0xc444af42bf8caa) (w 0xf9433042c187a2 0xf943b242c38ec6 0xd6c03443058cc6 0x2cc13588648687))))) (q (q (q (q (w 0x1b0c1c383d509ea 0x11c34f426b927a 0x90407784ea86b7 0x163c2e443df8702) (w 0xc4e189803a87df 0x153a289c7df0c51 0x11443fa458f89aa 0xd241a984ce8b93)) (q (w 0x1a1e24384891292 0x47234bc8ef0915 0xedc24346a58186 0x23b2364c4030a6e) (w 0x1e5c4e3854d06a6 0xfdc15a47bb862a 0x37407086aa856b 0x151e1db85468fb3))) (q (q (w 0x1f623efc07f1561 0x3431540e381c6 0x1f660c189ca8c57 0x2a923f0c8731125) (w 0xb8c43147ff85da 0x13e201804e90c7 0x2360468003011d 0x23e07a800501ed)) (q (w 0x1b207ac3fd0f3d 0x255a000c0010ad2 0x148427b406d8e1e 0x844fd40f7927a) (w 0xc00281448807 0x219619981dc8ad3 0x1712449c4310855 0x21722e2c7b50926)))) (q (q (q (w 0x12ac25648ed8666 0x82410244ab8056 0x2652102c4c500ba 0xc8c1d144ad8946) (w 0x12fa1d1c36505e2 0x80a4abc4b11456 0x257e26584c900ba 0x137a4d6c2a91365)) (q (w 0x12da4dac4cb09a2 0x13fc3a5497592ea 0x203c2a049c78e8e 0xe04272480f93f2) (w 0x2c00681ba9397 0x6d24f8c49f000e 0x21c52649f3801a 0x27f61c8898093f7))) (q (q (w 0x25ba4ffc33709a5 0x17f4273496f8672 0x224e1bf88929407 0x26ca505c1d912e9) (w 0x26ec2a048019002 0x11c34e49bb8836 0x97250ec69f1423 0xb343264a1f8446)) (q (w 0x3400381b6944b 0x2c00386b4944f 0x19d2516c72f001a 0x142429a4a358242) (w 0x28d60968a349477 0x28fe06c80cd0cad 0x2c00680070d7d 0x49409686669487)))))) (q (q (q (q (q (w 0x193c06786ee948b 0x62c31d4a4b947e 0x290e3af8a42949b 0x2c00680070b7d) (w 0xe443eb4a518eda 0xc4418d87928faf 0x6e419a82c094a7 0x1e4c27c84a70166)) (q (w 0x23ac1db892113fa 0x1f5c4718a5305de 0x6e61c8842b125a 0xf5252ac0d904bd) (w 0x62416a4a5d903a 0x1140fb4a6384e6 0x6da532c2890516 0x245a534c0df01ce))) (q (q (w 0x13f452449178702 0x129425085329493 0x29c6004823094d7 0x29ce32f81890d35) (w 0x203e156843f101d 0x29d63778a4b13b9 0x16f253bca5f0e89 0x134a220c4430882)) (q (w 0x77c2ec4a798672 0x16741118a648bb3 0x29f600b81d494cb 0x1eca541c06302c1) (w 0x1d0a542c747138e 0x1e44424a878926 0x2a2e0fc885680f3 0x3da549c3330705)))) (q (q (q (w 0xcd41854a958396 0x260e1998982952f 0x1ef254cc1290aa9 0x1fbc41e853707b6) (w 0xa9c14485a30bda 0x271c4d389b29537 0x1d1c29d8749107a 0x2a762068536934f)) (q (w 0x2a6c39e81a1134e 0x195c30c85a10f56 0xa242ce85a914c6 0x1bbc15387470446) (w 0x1d1454384f6953f 0x97c00981749543 0x1674146855d01aa 0x16a422085751046))) (q (q (w 0x1eb416a8a7b07da 0x1cfc38e8749107a 0x63415386ef0d6e 0x27b60eb89ec8883) (w 0x1ae43a18aa38926 0x2a8427e84410a1a 0x11063a281f903ea 0x2a6c552c4fd0a7d)) (q (w 0x1fbc2ce826f0c32 0x11043a382230512 0x11060fa82a70dde 0x1d0c249821312ad) (w 0x85c02a4aa78e8a 0x71c2868aa69557 0x124c55180f6954f 0x14ec55386b90e86))))) (q (q (q (q (w 0x2a9e3a28aa103f2 0x258641e8961134d 0x269e4b0827f1539 0x1eac4b0840d1251) (w 0x298c32b86190b42 0x88c144859d0b52 0x258637782a70e8e 0x1eac4b089a70d71)) (q (w 0x298c32b86190b42 0x88c144859d0b52 0x2a9437782a70e8e 0x88c144859d0c32) (w 0x110439e8aa70e8e 0x7d434882a70dde 0x1106383874503f2 0xccc39d812d12a1))) (q (q (w 0x2a544da49518646 0x1c9a4b0c53b150e 0x134449e82ef012a 0x1d044b087430926) (w 0x15742fb49618e8a 0xa2c54280170366 0x16744438591143e 0x14ec35b871d1046)) (q (w 0x16463a38223054e 0x16444d3c6190a7d 0x14ec3a4883d138e 0x29922c8c6ef054e) (w 0x34c022855b0b1a 0x287c00bc28b002e 0x16a4411859d04b6 0xa9c0c687ef05aa)))) (q (q (q (w 0x5c144458d8446 0x208c2ce825b143e 0x2a3434340178446 0x298c16a86570302) (w 0x1cf400b85a90c32 0x1adc3a0871d0b1a 0x5e3a28747054e 0x1cec2478909085d)) (q (w 0x254408f812d09a6 0x167440388870516 0x1ef4524853e885f 0x1c9c21785e70c32) (w 0x235439d442f854e 0x13a408f812d06fe 0x269c2ce88870516 0x103429b84fd0e4e))) (q (q (w 0x9cc32b842f0e7a 0xa9c2c8801704de 0x1bbc3a382230e8a 0x10be1b9848a802f) (w 0x16364b080170d21 0x122c243845f1389 0x1a1e4e089490b23 0x122a484c6370ce6)) (q (w 0x69431b4951834a 0x1c1c220858c92c3 0x614484873c8883 0x195c3a08181031a) (w 0x24f41cd458d8312 0xb34220490989f6 0x211442c89ba8883 0x26ee2238542934f))))))) (q (q (q (q (q (q (w 0x11ea431c36b10c5 0x4b414585a30bda 0x2aa2524c437138f 0x18da532c2e9089a) (w 0x258439e4a85833e 0xa2c2ce86191376 0x87454286730242 0x298a4b0c707054e)) (q (w 0x195c5258273117e 0xd4c55548bf8dde 0x124c2d98a1509a6 0x14ec3a287430666) (w 0x16341538a490e76 0x1c9c3838441043a 0x1a1c31b49bb8d22 0x27142454a498e82))) (q (q (w 0x20f4364840d150b 0x18dc2d482d504de 0x19cc090828b0b3a 0x25844dd873d1492) (w 0x1a4445f87410b1a 0x1c1c220821d054e 0x69420681168d93 0x20f431b8a9b0e7a)) (q (w 0x19cc2d4818505aa 0x7d41448a9f0b3a 0x2b41258247002e 0x1b2411b82330166) (w 0xa9c220821d117e 0x86a00bc6910e0e 0x11060e9824783ea 0x5a364c36b1291)))) (q (q (q (w 0x10dc5194017859a 0xae435c4961825a 0x135c54549bb856e 0x14a2524c7450e86) (w 0x25242434a8b89fa 0x75c2498a2a951b 0x1ef439e4a958e86 0x16a45314a9b87b6)) (q (w 0xd3426084dc953f 0x1d2226ec54909ee 0x2a9627e85090a52 0x4b439d842d09ba) (w 0x75c3a144dd823e 0xa340358246954f 0x91e2ce857502e6 0x4b426e845b0e75))) (q (q (w 0x16a42d687ab048e 0x26ec55382b905aa 0x28ec25d874289bb 0x26ec26e826f107a) (w 0x28ee552854c89bb 0x28ec552c43108f5 0x16b42d787ab0bda 0x103c50045ad85aa)) (q (w 0x20f428485370a9a 0x1d0426e85ad04de 0x2a542c782ee881f 0x143c28886b90e8a) (w 0x1d1226ec7410a9a 0x16b628886b9152a 0x13e41bf897d0835 0x280439d812d0b5a))))) (q (q (q (q (w 0x292426e843108b6 0x103e3a0840f0542 0x1cf40d088190e4d 0x1c1c3a0840f0b5b) (w 0x103e00b874b0d22 0x4c2ad858903a9 0x91c3f3825f0252 0x16a411085751046)) (q (w 0x26ec53188bf154e 0x1c1c35b871d0542 0x9cc52580170e96 0x13720eac6ef0cae) (w 0x68c31b42219492 0x1e8c08f873b0fea 0x1cf42d48575048e 0x26ec0ea8a63154e))) (q (q (w 0x1c1c3a082210542 0x195c00b874b0dde 0x52424141d59496 0x7560ea869089bb) (w 0x11e41bf87fb04a5 0x15d442c85e70836 0x1cf409687a30aee 0x10c422d84650e76)) (q (w 0x1c1c2078a4b03aa 0x75600b874b0d22 0x54a129ca870e89 0x15ac2da80bd088a) (w 0x35410f80410aaa 0x5cc145828d01a6 0x15d42ce85711296 0xfb41f585a90b56)))) (q (q (q (w 0x1d2441e87ad05aa 0x1c7455084fd0a12 0xa9437786b70e7e 0x1c9a05ec0fb0242) (w 0x1eb41ed84830292 0x14242878749107a 0x2f439e8aa109fa 0x1d2c33982a50e82)) (q (w 0x1a440ea8707002e 0x1ae40308210817b 0x15c41098aa702aa 0xb542d485ab048e) (w 0x14440428545107a 0x4841528aa10a12 0x5c3a580bd0862 0x1c1c0ea86730d22))) (q (q (w 0x121c3dd848880c3 0x1ac220828c817b 0x15d42ce816f104e 0xa9454f8121054a) (w 0x292c34886730cae 0x1bbc38381d500c2 0xe9428340618d22 0x54e08686b881f7)) (q (w 0x1d0c3de8a5f07b6 0x75628b816f8e8a 0x3542ad85f50365 0x1ac1bf817509d6) (w 0x7d439d821b0856 0x47c093812d0252 0x167444382470512 0x88c35b871d0aea)))))) (q (q (q (q (q (w 0x5bc41e42478e8e 0x91c2d485e705aa 0x278c2a689bb154e 0x10ac39d416f8dde) (w 0x13a408f812d06fe 0x91e2ce88870516 0x179c16a81d51079 0x5bc27e82470b52)) (q (w 0x1d1c11180170e96 0x1d042d687070dde 0x226a0b7c0170e96 0x14a42fb860d0366) (w 0x1cfc3a4883d0abe 0x145c0a941d58d6e 0x1d0c26a81d514b6 0x1d2c3a08a770e8a))) (q (q (w 0x1bbc3a38223002e 0x15342a784fd0e0e 0xa8c15080170e96 0x6ca0a9c70702de) (w 0x139c2ac81d58b02 0x1840a98690848f 0x2a7454d853682a7 0xe9427e8246874b)) (q (w 0xb54137883d04e2 0x17fc2f686b70e7e 0x168c2ce85a90b42 0x1bbc3a382230516) (w 0x1c1c33982a50242 0x1843488153048f 0x295c15b823082a7 0xa2c096873b0442)))) (q (q (q (w 0x20f416a85a90b3a 0x87400b874b0e0e 0x2ec12984f487db 0x14242a682b70462) (w 0x5c3a5816f07da 0x20f428483a482df 0x17b42d482d504de 0x48414585a30b3a)) (q (w 0x1c1c0b78673048e 0x87434880170e96 0x67c1a1416f82a6 0x92c0b281690aa6) (w 0x2405b80ad0396 0xd0a11bc2370466 0x5940b4819f041e 0x21bc00480b7015a))) (q (q (w 0x15342a784ef046a 0xa841528673046e 0x1d2c383815302de 0x1843a34153802e) (w 0x1bbc383821d0446 0x5be45f869080c3 0x5bc15082210e95 0x83e00b806102a6)) (q (w 0x1e8c39d85b714e9 0x13a41bf85990ac6 0x287c2ca85fd09fa 0x153438386ef1496) (w 0x5bc150820f0e8e 0x1bbc0a9865704e6 0x18434880170e96 0x1cec4e3873c82a7))))) (q (q (q (q (w 0x10c4348845b08ca 0x83e090889482df 0x1552110c9150be1 0x5cc06980d5007e) (w 0x5542ac81211296 0xa2c2d185730ac6 0x1cfc38e82d504e2 0x48421886ef0d6e)) (q (w 0x1a440b78673041e 0xa3c4058854807f 0x3542aa80410086 0x4b40b8817301a6) (w 0x1adc39f871d0ab2 0x119439d873d0b2e 0xa94151867308b6 0x10c434886ef007e))) (q (q (w 0x1d2c383806102a6 0xb34348858d002e 0x122420289c4802f 0x14242a6403f890e) (w 0x1e6448c836480c3 0x35627e87b281a7 0x122a0a9c1271531 0x118c0a4815591ee)) (q (w 0x118c47b416f88be 0x1b52107c4890916 0x3ec2754017802e 0x160430481b309ce) (w 0xa5207dc5590abe 0x2ec11842358926 0x91e287854c846f 0x121a129ca4b0d21)))) (q (q (q (w 0x4b44d342959036 0xb2400b4343886e 0x16442e43a58daa 0xd0a1f6c4d31162) (w 0x14121a1c12d1052 0x1016294852d074e 0x2712207c22d14fd 0x23dc2434441844a)) (q (w 0xfe0d2803e88c7 0x163434882cd0da9 0x13be18c811489d3 0x19b2282c27505a9) (w 0xac41da450784ea 0xb6c1e342af855e 0x11c34d42b185ae 0x20ec4cb42d78d3a))) (q (q (w 0x10dc2a0452981b2 0x136626c84ce8aa7 0x13c627884f30045 0x12d2279c38113f1) (w 0xc6c20845558976 0xc6e29b85350762 0x1046452851d0c9d 0xef452580d10c95)) (q (w 0x156e0058a268a3b 0x15ae28b827f0a6d 0x15c626a8329099d 0x1dd22b9c2f105c1) (w 0x9d4317458990e6 0xce4267458d8c8a 0x17d64f586a28b5b 0x17de39d80d90de1)))))))) (q (q (q (q (q (q (q (w 0x18aa0b3c06502cd 0xa8410846378496 0x1ade09686e88caf 0x59a377c06702c5) (w 0xadc0b241678572 0x4d435a40c38186 0xf8c29647278272 0x1e5c0b1473b84ea)) (q (w 0x141e28386808e7b 0x4722d2c5a50dd9 0xe042754749818a 0x19410847b38446) (w 0x1e2c21b87548feb 0x20a614089f0904f 0x15ca41dc21d1171 0x34484457387b6))) (q (q (w 0x18ac484483d8c56 0x61e0c3894a912b 0x226e0c681930c95 0x225600689f11129) (w 0x3400580070d79 0x62c31248a58ea2 0xccc46548b18c52 0x22fe31588529173)) (q (w 0x245612088330f45 0x246638c812d0eb5 0x10524bec17d07ad 0x24ac4be49a785d2) (w 0xcdc556497d85fa 0x288454b88169377 0x5f41228227120e 0x255c17e892b139e)))) (q (q (q (w 0x271e25084ae848b 0x27ca4f5c2fd07ad 0x1f4a4f9c00b000e 0x269438449f985fa) (w 0x252c3d18674944f 0x29260db84d29477 0xba419689e1146d 0xb0e161874494eb)) (q (w 0x1d1632883e50e0d 0x14720dcc4a10371 0x11744ce451d84b2 0x299e1738a66933b) (w 0x2672343c19f0d0d 0xc54533499d8a1e 0x29de104855a94cf 0x28da353c1250d4d))) (q (q (w 0x189a53fc4890fa2 0x1c720c1c6250306 0x113c2444a878562 0x1c1c1f1870a952b) (w 0x1da41f1874a8e0f 0x266e4cd86768e97 0x239c4be81ed0489 0xaa43654245939e)) (q (w 0x2714477890c8d97 0xa7c177437586ea 0x243621f89ac853f 0x1c5a0c1c1830c51) (w 0x28d434947078e0e 0x1f7c1b3497d948a 0x2a5e0db89b4935b 0x2a6619989e10705))))) (q (q (q (q (w 0x32541c19f1505 0x28040b38165056e 0x3605f8035006e 0x27fe3bf89ff0e61) (w 0x13e253cc1ff14f1 0x67c0b04a9b870e 0x17ac3d5852c82c3 0xb2400c452d88fa)) (q (w 0x6440c68666953f 0x2a9e0c6868e9543 0x16ea554c18d0d35 0xdc04d4aab831a) (w 0x2ab60cf81168137 0xaea125c24b0da5 0x2e427d46d3849a 0x24842354aaf816e))) (q (q (w 0x2ac60c6869888d7 0x2ace4c482bb0a99 0x1952493c157124d 0xab43374ab58312) (w 0x13544d74ab7854e 0x143c54d4ab985c6 0x5241c388da9537 0xe5427d48db86d6)) (q (w 0x18f40a4422d845a 0xcbc2134abb86e6 0x2af61d78114865f 0x2afe174834d146d) (w 0x5f2533ca6706f5 0x6ec473417d938e 0x25ce17e89730f96 0x109a197c32f067d)))) (q (q (q (w 0x282219fc33f0672 0x271e1fc88ef06a6 0x14fa504c3850291 0x184c4644805900a) (w 0x2b0e19388ee9583 0x184e464861309d5 0x94a562c32911dd 0x26740a442538a3a)) (q (w 0xcdc4b9451d86d6 0x26f2563c7cf102e 0x26f60d081051096 0xa6c47783910c35) (w 0x122a564c3f1105e 0x63c3134acb8302 0x27d607489f4959b 0xf4a54bc1c1152d))) (q (q (w 0x6ec54b43d385f6 0x1e4e4788792952f 0x14dc494890309ed 0x240e1fd848691e3) (w 0x2302567c19b090d 0x18f440948c1854e 0xdac546463d86e6 0x46c12780c6951b)) (q (w 0xd4c26440c7822a 0x2b36566862495a3 0xf5a19dc34b0675 0x189a012c0250042) (w 0x4b420d4ad3830a 0x2b5e3d185db15ab 0x22c432d8a4d0d29 0x2936553872a9163)))))) (q (q (q (q (q (w 0x196a553c18d0ec5 0x6343494ad98312 0x2b76553869c95b7 0x2b7e34981850ce9) (w 0x11ba570c1890c91 0x28bc24983571242 0x2b8e166801888df 0x298e53180cd0f39)) (q (w 0x1d32256c49f0959 0xd5c2354ae595b6 0xa7a235ca2f0926 0xdfc4cf429f90e6) (w 0x124c49087e113c2 0x1ccc15384310e62 0x128c30348738e52 0x28bc548846f08d6))) (q (q (w 0x11ae39888730e66 0x17a237c0b30c39 0x29ac482408d811a 0xd0e2cf834290e7) (w 0x11261a883590891 0x241629984a709e9 0x11ac39c4a9187a2 0x2b860c28ae088d7)) (q (w 0x2b9e3948ad70d1d 0x247a4a8c37712a1 0x1284520491f85f6 0x1a52574c49f0392) (w 0x2bae5508677030a 0xf5443780b309f5 0x20b6416817095db 0x2bbe05f80df0229)))) (q (q (q (w 0xb3417782cb1169 0x162c2518357142e 0x2b5a2c5ca2f0926 0xbe41bf83d70192) (w 0x285c1778047053e 0x28bc24984a306ae 0x1012023c46b0862 0x285c236429f8c12)) (q (w 0x1016517849306ae 0x1cc245ac2e313cd 0x8c427b49e7880a 0x28040e7849f094a) (w 0x11c3944af18596 0x11e3998ae30e62 0x206c18b830d0f69 0x28bc20284a30916))) (q (q (w 0x604399846b0e62 0x11943954405808e 0x2bc2579c46b080a 0x2bc65008ab113ea) (w 0xa1431580370d49 0x144c44d87b503da 0x12dc26b854509ee 0x28bc249858b05f2)) (q (w 0xa1617384730302 0xa142c5cae31551 0x2bcc202828715e2 0x11e2358733008e) (w 0x26f427b826711e1 0xc5c4a084950102 0x29ac425881b0972 0xa0a133c5090a66))))) (q (q (q (q (w 0x244c1eb824d01ca 0x1fa44298a9b094e 0x24a4299884b0596 0x13da142c9f50a12) (w 0xa1424a82cb0fd2 0xa16425850913ea 0xb24224808d0381 0xd640d4828301e2)) (q (w 0xf5c0648ae6811b 0x9f43f48853094e 0x93415d87eb011a 0xe541d5846d1226) (w 0xcec4948a9106fe 0x10c428485331096 0x11c1338285028e 0x1424439828708d6))) (q (q (w 0x11ac0238267116a 0x99c143828515d6 0x1872046c46b008e 0x125416084f7072a) (w 0x23450084b91282 0x14cc535884b050e 0x23623580470a12 0x252a0d4c5091355)) (q (w 0x1cc2133c2a513b2 0x11c425808d0352 0x2914145404788d6 0x20841fb881a811b) (w 0x6a44f387328353 0x6a6023828708d6 0x9f620a89df0e61 0x1ccc13e872f0f6d)))) (q (q (q (w 0x11a423280470762 0x280213ec46b0352 0x1ccc0d48469095a 0x11ac023827d07fa) (w 0x192c0c78666808f 0x61434141a995c2 0xa160eb855484fb 0xb0618181df096d)) (q (w 0x11e02389390e09 0xb2e1bb819d0915 0xcee3b3818d0d41 0xec6379818d0d11) (w 0xff644d8ad90d29 0x18a2202c9f1117d 0x234c39b441595a6 0x243445486168893))) (q (q (w 0x97c03586da88d7 0x11b62be859b02ea 0x1a22256c5db0839 0x20f2129ca4b04a6) (w 0xf1a2aac6b10a1a 0x202c0bc461d9066 0x15dc42c841a8d4b 0x1fa619388168db7)) (q (w 0x293c0e887cb11cd 0xbf43ba83270666 0x208610d80188fd7 0x58a3f5c3350fd5) (w 0xb34371483380c6 0xa0e1288282907b 0x22a63ee879b14c1 0xde245ac517130d))))))) (q (q (q (q (q (q (w 0x4840b943798692 0x3f40538170917f 0x20f434f40a78196 0x47241ec18d0197) (w 0xf12469c1630f2e 0x119405e48f185e2 0x19fc0c280ca817b 0x20f43b287750d0e)) (q (w 0xb3434f40cb8c86 0x1b8c06586630312 0x18c09881628197 0x198e2be81748263) (w 0x1d1a246c9490919 0x20f61ed83e3158e 0xc5618a830f1249 0x2402486c39d06d1))) (q (q (w 0x484294490189fe 0x15324c3c2231227 0x145c29b89bd849a 0x82e10580a293b3) (w 0x245a077c0ef078d 0x176c20f49e79582 0x27d61a5833c8bb7 0x2a46111812d0a51)) (q (w 0x1742560c4310831 0x68c2434a039406 0xb2c14a4ad388ca 0x65c243419d833a) (w 0x176c3ee419788ca 0x20fc2a64295825a 0x2b9e406828c95b3 0x2bc626483491329)))) (q (q (q (w 0x12ba531c18914c5 0x95a2e5c5cb061a 0xfbc0fb4257856e 0x107c0248345064a) (w 0x15942ef828f15aa 0x4b427586030c02 0x1ccc24987308093 0xc960c2867083ef)) (q (w 0xd1603b802f0141 0xfbe01781810145 0x28a579c0670145 0x24439e4af5938a) (w 0x2bde05f81628e7b 0x14e257cc4a70a65 0x212a141c5330506 0xc9c3544afb94b6))) (q (q (w 0x1aa63ea836506ce 0xbbc57ec2f71249 0x2546205895095ff 0x1072580c03f1036) (w 0x72c45a4b038872 0x5c16286d4916b 0x287c2928916802f 0x17842cd80d90566)) (q (w 0xe042ee85ff1062 0x1b560ba86888a4b 0xf761ee83e10b79 0x159a092c1251605) (w 0x90c44b456789fe 0x3fc05380fd0022 0xc3c475401182ea 0x2b22053c36506ce))))) (q (q (q (q (w 0x44401c40fd87ee 0xd9c0f480930036 0x122c29c8321096a 0x6e20484b905ee) (w 0xb52008c01105a9 0x17dc34940398f3a 0x1c5a049c2e1078a 0x203436540ff84ea)) (q (w 0x5d64158a1e8223 0xfa40688243878a 0xf6c1bf8906861f 0x1d94096852d083e) (w 0x11b41b987570bc2 0x131c06483670666 0x1fcc17e81d10646 0x9d43c0824511ca))) (q (q (w 0x1fc06587750f1a 0xb1438a82c90dfa 0x107a190c2cd0d3e 0x15dc483885906fe) (w 0xdb43d1812d149e 0x1fac06483670eae 0x23943f982fd0646 0x1c5403f80cb0eea)) (q (w 0x1e04166869f058a 0x14541dd43218642 0x3043c6878f078b 0x1d94182883d086e) (w 0x171c42a84310906 0xca419b875705de 0x221417b878700aa 0x15dc42c87750f02)))) (q (q (q (w 0xd94191836707b6 0x153c10384ca8183 0xbc430e8170840f 0x109c1b4811f06fe) (w 0x23b43ab45bd885a 0x1a7c3ba811f025a 0x2a943b245c795c6 0x32c19988650b7a)) (q (w 0xc843a380d900fe 0x2b8c34f82c90dfa 0xf1606283c48b7b 0x1e343c7837f0cfe) (w 0x10c421c83db060a 0x1ef439d8961078e 0x1d943ea82f108f6 0x1dd40ee836506d2))) (q (q (w 0x1d1c06c807f0196 0x1a7c16486fd0642 0xf143ea46cb95c6 0xc143c6878f0cfe) (w 0x258409283db0182 0x1dd423987bd0e76 0x15e43d580d90196 0x215421885750bce)) (q (w 0x15dc42c8ae30d3e 0xd9c06088f0824b 0xdfc092876506e6 0x1d5c3658323083e) (w 0x1eac41885e70b7a 0x15dc2bc857510b2 0x1d1c06c85c7132e 0x1cd43c3832100fe)))))) (q (q (q (q (q (w 0x1b8c32182c90dfa 0x1c54571869f0196 0xcdc0ff84d28183 0x49619983ec8197) (w 0xf0a182c0b10b09 0x67c4eb4321928a 0xfb61998798878b 0xf6c4f5458580d6)) (q (w 0xb8c48f45bd8192 0x11940d084888b8f 0x9cc0c480da8c87 0x145447c853881b7) (w 0x1f5446c46cb8a6a 0x27040d184628dfb 0x120443c44638c0e 0xeb41cf448186ce))) (q (q (w 0x1cd62fa86948e2b 0xde239dcab10ebd 0x7f42654379862e 0x1d1e5358a8483fb) (w 0x1d5e0d18373041d 0xd9a3b2c5df0835 0x252a1a4c3690692 0x138c2a941118222)) (q (w 0x2114145855395aa 0x4b42bb859f10b2 0x1a3a3bac4370fba 0x115c1344781956a) (w 0x1e1e0ef8a2a84d3 0x1e36172851515b1 0x11f23c7c3e308f1 0xe1436e479d87c6)))) (q (q (q (w 0x271c53f46dd85ca 0x1ef62438a950766 0x121a3f5c4a314ed 0x13e241ec19b089e) (w 0x13d242ac50f0716 0xdbc00d48798a12 0x2216174899c8037 0x4c244bc46511e5)) (q (w 0xbb43c64131832a 0x1e361758ab8832b 0xcba46cc357157d 0x219c19f432f90ce) (w 0x1b7617686dc867f 0x29d2372ca6b0dc9 0x6bc2bf486792b6 0xc3e13b830e8aff))) (q (q (w 0x24a37ec2e50df9 0x29ac28f4093877a 0x147e17385c6877b 0x3f22e3c2e70df9) (w 0x11fc4e340fd87f2 0x1bf617883c688ff 0xf0a41ec40d1079 0xd5c4db47c78f8e)) (q (w 0x9d434448f18a9a 0xb54401878e91e7 0x2c0431748038d2a 0x247e28e848291f3) (w 0x3ae3cc80eb06c9 0x13e2451c3811145 0x142c482446f88de 0x18ae125862a920b))))) (q (q (q (q (w 0x251632c80cd0de1 0x52c0a3804d02d5 0x1ca40968704828f 0x7e400c494b8d1e) (w 0x80e538820292c3 0x13ea4cec8ad0295 0x1a824dbc395045e 0x3fc37449c791e6)) (q (w 0x184106815081ff 0x275e13a8a60841b 0x22723e0c7c102e5 0x10dc39c41ab8356) (w 0x19bc1568718913b 0x14444f142ad90d6 0x51e0a381648a23 0x134a0b2c89d0e51))) (q (q (w 0xa3a3f5c4c90fd6 0xe04111841f1016 0x98441583c690d7 0x22764c580189057) (w 0xee2538c8f70a71 0x6ec27d43b98a1a 0xf54215881d0162 0x1f341c889810672)) (q (w 0xbc0cc81148a1b 0xee61dc87ea8333 0xa2c14480450afd 0x199c152808c808b) (w 0x83c1bb8462811b 0xfc4a888ea86ef 0x1102475c1dd085e 0x11064e0869711de)))) (q (q (q (w 0x11044e083730d2d 0x52440b83988883 0xe6647f83ab11f6 0x232253ac3f9120d) (w 0xaa452281791016 0x1a4449c83810d16 0x11aa0bcc66714ea 0x24e434542a98446)) (q (w 0xe640bc86a10552 0x199c47f86930862 0x284434f86890c0e 0x1a6440d86a3153e) (w 0x206a0bcc69b0d1e 0x48c25642a98eda 0x19ec3a1865f0fb2 0xbd4165869b0ea6))) (q (q (w 0x25441b380a70646 0x1194218807f03ba 0xdbc17386df089e 0xaa631f87310552) (w 0x5e4165c1850cf1 0xb2e16586988733 0x71418b89cd044d 0x93c08a446b839a)) (q (w 0x2914337424f8236 0x19e440d41238246 0x5e40c284ad88ca 0x28d409187088d23) (w 0x1b6e36d81708d3f 0x24a23a1c4b91035 0xa9433847d98a12 0x232445b8916939b))))))))) (q (q (q (q (q (q (q (q (w 0x196245bc5fd0b3e 0x1adc3784a1184e6 0x1a841f4864a8d6f 0xd9c02b8972946b) (w 0x26f202bc7cf102e 0x14183425184a2 0x9ee13d8648860f 0x1012103c4d7040d)) (q (w 0x212c3ec8a6b049a 0x124c557440580c2 0xe1c1fa83d48fb3 0x277c3e58a2a9097) (w 0x29724dec49305f2 0x29761c3893d0d86 0x196a123c467048d 0x19da233c6490322))) (q (q (w 0x119e2338193031e 0x29d637985290d29 0xa7614e831505dd 0x100a4dcc9b90519) (w 0x254447f44038722 0x1016106840494ef 0xbf453fc3370db1 0x13fc48b4a8592e6)) (q (w 0x1b5c4ef82ee954b 0x1d4070817e8daf 0x277e096841e81c3 0xea408a4ab18702) (w 0x18ae417862a956b 0x1d3c3b989cb0e7d 0xb8239fc49d0936 0x228c323477387c6)))) (q (q (q (w 0x23c2451c6390c8a 0x82c15e48f18a12 0x29843cd87a28417 0x228601088a09397) (w 0x2ad232bc65705a9 0x1b6400c4ab5875e 0x2afe06580189573 0x2b2605a80b111a9)) (q (w 0x122c243839906e9 0xfec20a818112a2 0x122a1bacaeb0352 0x1fc00c439987f6) (w 0x604217867095b3 0x62581caeb082a 0x19c433c818111d6 0x199c5758ae1082a))) (q (q (w 0x213e427828895c3 0x12fa313c3730c4d 0x19aa18fc31f03e6 0x2a143384b0580f6) (w 0x14fa583c67d0cf6 0x15a2584c60f108a 0xf8c3398b07059a 0x149a585c66b07b6)) (q (w 0xb145858ab71612 0x13fc33587f1085a 0x21f429d898d0862 0x149e33b86810a76) (w 0x19ec4f580e7160d 0x19cc43ec66b0ce2 0x1a041ed899b07c6 0x19dc29387e50cee))))) (q (q (q (q (w 0xfec43e45278d02 0x26a40a48afe90fb 0x170c24784e506fe 0x14f22e1c4e114ca) (w 0x13fc4b8860f108a 0x48c36d453d8d02 0xb1433381830fe2 0x3b41bf837311ca)) (q (w 0x241c56380c90042 0x19e443e89eb160e 0x19ec338866b0cfa 0x1864156854081db) (w 0x14ec3378ad5100e 0xb14335412389fe 0x48e33a86810246 0x60e29386270ce1))) (q (q (w 0x48c49282f711fd 0x120c245819b0cce 0x19c433e86790306 0x19cc1f486490cf6) (w 0x1a0429383db01da 0x204c57e41238a7a 0xe0433a87c911fe 0x3b4339812306fe)) (q (w 0x149c33c86710cf6 0x3b629e83db0cfa 0x14aa091c2c90cd5 0x166c3068a1f0b7a) (w 0x88c2738603110e 0x48c33682c50cde 0x21f4122827b091e 0x19c4335868109c2)))) (q (q (q (w 0x240432441238cf6 0x9d44bb418384f6 0x18340c1819b0cce 0x66e30188870b36) (w 0x19e455285c30ce9 0x9ee33984ff0a76 0x121c24486c90305 0x9ec443819b0c1a)) (q (w 0x60e33986790446 0x19bc0c182c90cd9 0x19f433d86710cd6 0x10c43358123058a) (w 0x1a0427f852701da 0xb543cd8a3a81db 0x6fc57080d91532 0x239c4ab83010ce6))) (q (q (w 0x199c33780cb12f2 0x124c16282ad059a 0x19ec164866d04ea 0x19f4335853b0ce2) (w 0x48e34080ed0cfe 0x72c34f883b01ed 0x84c2f289b51532 0x9d409181d303be)) (q (w 0xb343368667055a 0x32c162866f0592 0x19c433d867d0926 0x19fc29d86810cd6) (w 0x2a3424440f781da 0x150c3fe847a8247 0x288c04284f88307 0x66e1a482ee810b)))))) (q (q (q (q (q (w 0x142c1ea846f0a6d 0x3343d141cb870e 0x24ac04489f884f7 0xbf4495819a8113) (w 0xfa640484188337 0xf42237caf907a1 0x149e52782ef120a 0x14f61e884a715d9)) (q (w 0x13e425380b307b1 0x129c4db454189ea 0x150429883d10a7a 0x15062ef84188a7b) (w 0x3022dec1a30881 0x49445c40c1858a 0x179603183408b87 0x2432060c0c10dc5))) (q (q (w 0x14b2306c36900ba 0x21c1b4460f87c6 0x1e9a17fc33305fe 0xe04024462786d6) (w 0xca440b865e8c93 0x23bc32a81490cc2 0x153a335c3f10cba 0xeac27c4297852e)) (q (w 0xbf402b4673876e 0x10143a1886080af 0x6454286548cff 0x121a364c6610cbe) (w 0x88c02446e388ca 0xdfc327848f0cb2 0x260407882c105fe 0x198432f80190caa)))) (q (q (q (w 0x2894325866b0d92 0xb02078c6510182 0x198432f80190926 0x24e433580f10d92) (w 0x19ae1d689b081e3 0xbc4364c9790181 0x11d41df841a8e87 0x10cc21a85b4877f)) (q (w 0x196c166889a8837 0x23c406044338c9a 0x16d61b689c2886b 0x3023f8c8770181) (w 0x33407843438686 0x18de25286368ffb 0x15da27dc4fb0181 0x10c456b4809916e))) (q (q (w 0x28bc0604813916e 0x1fee3fd80c09077 0x28fa430c04702a1 0x233c30147fd8ffa) (w 0xc1e18380c090ef 0x103443ec1851605 0x1a3a443caeb0352 0x10540d4840d085e)) (q (w 0x221e443818115d6 0xc7c25f81f10239 0x10bc43e868e863f 0x10be57584150302) (w 0x10541658179007d 0x6a4575842f0816 0x9f40c280f682f3 0x105416581791602))))) (q (q (q (q (w 0x3de4438aeb0352 0x5e613f85191539 0x9f631481890c49 0x112165c12d1155) (w 0x302022c22304e2 0xe44060442f90ae 0x8ae11580c08723 0x30227bc4f70181)) (q (w 0x13e406044f589ea 0x124e24980c089f3 0x3020e8c4e103a1 0x13841cf44ed89da) (w 0x142628480c0873f 0x302287c50f0181 0xe2c0604387870e 0xe3e1c780c08717))) (q (q (w 0x3021d0c4e10741 0xe540604397872e 0x8ce2708232872b 0x302285c50b0181) (w 0x238c060422f845e 0x215e27088cc8c4b 0x243a24bc4e1092d 0x248c060487d89c2)) (q (w 0x1f863f080c0910f 0x3020a8c1510181 0x221406048ab9342 0x22de4e880c0910b) (w 0x283245cca130181 0x285c06048cd89c2 0x1ed63da80c0919f 0x302471c9210181)))) (q (q (q (w 0x285406048f1927a 0x243e2708a209203 0x302490c4e1146d 0x13843cf46b18d62) (w 0x248e2708a388f3f 0x30214dc4e10535 0x1b0c06041eb83d6 0x1f603e80c08d87)) (q (w 0x3d2027c4e1009d 0x295c06040f589c2 0x21ee43d80c0927b 0x302011c0230181) (w 0x13841de45b38b66 0x25564aa80c0877b 0x1b92342c6850181 0x13842a346e589c2))) (q (q (w 0x188e31180c08a8f 0x3024b8c9ab0181 0x214c060497993aa 0x17162e280c090a7) (w 0x3024c6c9fd0181 0x286c060426b84d6 0x21be43780c09337 0x3024d0ca810181)) (q (w 0x1f5c06041b98372 0x26a652980c08faf 0x302030c0610181 0x8d406049099212) (w 0x16e62dc80c0846b 0x3024d5caa30181 0x138412242d785ae 0x24d649a80c0848b))))))) (q (q (q (q (q (q (w 0x302433c4e110cd 0x103c060422d845a 0x270e54d80c0881f 0x23624e8c4e114cd) (w 0x236c06048d989c2 0x11fe270847e91b7 0x3024eacaaf0181 0x2bb40604047808e)) (q (w 0x1f363e680c093f3 0x3023c9c7930181 0x138422444f189e2 0x225644a80c08893) (w 0x3022aac5550181 0x2bec060487990f2 0x25ee4bd80c093fb 0x9a248fc91f0181))) (q (q (w 0x13843de426989c2 0x215642a80c08f7b 0x1c52426c84d0181 0x2414060471589c2) (w 0x26fe4df80c0920b 0x302106c20d0181 0x1444060450d8a1a 0x26de4db80c08a23)) (q (w 0x3021dcc3b90181 0x26f40604247848e 0x1f663ec80c0937b 0x30236bc6d70181) (w 0x149c0604085810a 0x1386270873e8a4f 0x302202c4050181 0x297406041cb8396)))) (q (q (q (w 0x246e48d80c08e7f 0x302425c84b0181 0x14f4060451d8a3a 0x100e20180c08a7b) (w 0x302339c6730181 0x2184060467f8cfe 0x3060fb80c090c3 0x25ca0fbca77007d)) (q (w 0x28360048005149e 0x1d6230bc6a50c2d 0x12d2352c74d07c6 0x269a0edc30303b6) (w 0x115c49049a785c6 0x19b2509c2e9065a 0x1bcc2328a15831e 0x1bca50bc64f0326))) (q (q (w 0x64637b819111f2 0x1b3c1d848f9942e 0x23e43368465142f 0x1bdc58083b091f3) (w 0x126457b86aa9437 0x246048806f00ea 0x1eec0cc4a218132 0x5fc24c815902ba)) (q (w 0x244510806301c6 0x2461a380a10dee 0x12640b380c30769 0x286c048802f006a) (w 0x19b2048c8f90302 0x193a048c0910322 0x2b4a061c091142a 0x193c0c986f301ae))))) (q (q (q (q (w 0x24631780c30122 0x614061c6cf0d11 0x60405041678cda 0x1aac07083b08323) (w 0x18c0c08159017e 0x38c1d8419982ce 0x18c0c081990226 0x1d244e2419982ce)) (q (w 0x1bdc1aa81991292 0x2640ccc1670302 0x1aaa0c8c1810322 0xec403ac06f00ea) (w 0x59c3438191017e 0x8435546cf8dee 0x44c02980b10e93 0x1bdc0cc86cf11a6))) (q (q (w 0x6660c881670302 0x1b3e0c080d70239 0x59c0cc80630145 0x1dc36640a38302) (w 0x1b3c05f80a30d56 0x82a03bc1670322 0x5fc0b0873d049a 0x43c08582c7025e)) (q (w 0x42e34383b08147 0x2440c086f70146 0x2bd2087c07702ce 0x4be17481810dee) (w 0xec40b0c0750131 0x43e0c0810f025e 0x25241d880a302c1 0x2440c086f7021e)))) (q (q (q (w 0x285a051c07702ce 0x1bdc05180671292 0x38435540a382ce 0x38c08a80bf02b2) (w 0x59c03180a30302 0x3860b386f70216 0xaf409b87490131 0x58c0b580b1049a)) (q (w 0x1bdc1bb845f111a 0x42e0b380910302 0xec4071806f0131 0x40c07081810216) (w 0x2bd41d8406f80ee 0x60437b80e300ef 0x1b32037c0e100de 0x60404c806f00e2))) (q (q (w 0x38404c406f81c2 0x1d403b41038302 0x31407086f70206 0x6040378115017e) (w 0xec2037c1670146 0x59c37b8687068e 0x1bdc343816680eb 0x19c04b848c80ef)) (q (w 0x27a04bc0370c0e 0x21428582ef06a2 0x21651186f709f2 0x160c4d989db0481) (w 0x2142a385370dfe 0x10c451e86f112fe 0x37400b813100c6 0x41c08080e501c6)))))) (q (q (q (q (q (w 0x12640bf80c90212 0x1bdc15082af0762 0x59c04887010302 0x1bc01a802f006e) (w 0xde03b86f300ea 0x5fc0808a8301c5 0xbc0b381810932 0xec401b807500de)) (q (w 0x30a01bc62f00ee 0xde01b864f0312 0x1bdc06b81a30b21 0x3244f5825280df) (w 0x1be037862e80eb 0x290203bc2a70a7d 0xa441184085858a 0x287a048c24b0a9a))) (q (q (w 0x1542051c917111e 0x247434540c3895a 0x1ebc39b40dd94aa 0x9d43d740e18b4a) (w 0x97453e825a81c7 0x119457183fc81cb 0x19740c786788203 0x2c140c7864c8207)) (q (w 0x27140c080a100f6 0x6a4081819d063a 0x40c40d8acd08ce 0x1ee080846708ba) (w 0x1a42080cae30829 0x2bac080807b12a2 0x1bdc3c986f88203 0x40c36b86f88207)))) (q (q (q (w 0x40e37b845308ae 0x1fc44ea80b30fad 0xa5c496410790f6 0x23bc3f0844d1512) (w 0x1b0c3f8839107f2 0x1aac4b786fa8213 0xe444968a4f131a 0x1bdc08387f1045e)) (q (w 0x7c04e862e8217 0x5cc064806b07b2 0x15d4344803702e2 0xf6c23c85e70282) (w 0x1a141a88359131a 0x47c09d814308e2 0xe4401b87e10216 0x10c423986f7020e))) (q (q (w 0x12cc37c401f91c6 0x7c41f89a905f6 0x263447481090de6 0x41c1c881430d0a) (w 0x40c37d401f8dee 0xe44471810b0fc2 0x35c4c6401f803e 0x10ac0a18685013b)) (q (w 0xe4437b8107003e 0x2c406b891a803f 0x10ac02d809d0d56 0x1b5204ec3910f9a) (w 0x1f5c0dd80c901d2 0x15f400f8423066a 0xad437984790be2 0x10c41ed80370dee))))) (q (q (q (q (w 0x100c03586ed013a 0x6ec09e86888207 0x189408f895302e6 0x29c03584030206) (w 0x17c42be8797003e 0x1bdc15a86f308f2 0x27421883db006e 0x28cc34440a78dda)) (q (w 0x2b2408f86ab027e 0x23fc24a86f311aa 0x1bdc01b807d120e 0x274218801f0722) (w 0x29c48d80c9131a 0x223c3d9401f8dda 0x2004552409d923a 0x2844460875a814f))) (q (q (w 0x9cc3304103914e 0x1e2c0c187628213 0x16c430c89f68217 0x4be227882e821f) (w 0xa9c15280c30ef9 0x128c25282e70542 0x214411186b08187 0x7f438780c3025a)) (q (w 0x128c17684a5093e 0x73435c80d90ea2 0x273c3b881c9039e 0x12c40e98a9f0dee) (w 0x1db4574849f0942 0x1cba061ca9f0e5e 0x1a62098c7411256 0x1a62061c0c315c6)))) (q (q (q (w 0x27943b84137859a 0x4ee175849f0e5e 0xaea061c0c3025e 0x8dc2c4412f88b6) (w 0x6416481cf109a 0x50613a860e827b 0x73c424812f105d 0xb3439d412f839a)) (q (w 0x174c06c896282b3 0x20bc1ed8431059a 0x7240a0877914d6 0x30c3af81cd039e) (w 0x30c16486f702b2 0x4c40978751027a 0x73452840c38032 0x4da097c1cf0392))) (q (q (w 0x1ae41c0882b01b2 0x4ec3a8872f1256 0x643fb86f70446 0x12c425781d305e2) (w 0x30c38784a1093e 0x4bc0e781cd0392 0x30e00c82c5027a 0x2aac35f412f9602)) (q (w 0x4de1f4847a8263 0x4ee03987d506c5 0x4f60c081630829 0x5663d1812d0bb5) (w 0x744499838b05dd 0x12dc45788a10692 0x4f20b0c0c30042 0x58a025c0530096)))))))) (q (q (q (q (q (q (q (w 0x1c2a029c05100b6 0x14a09ec74d02b2 0x30c09d40538342 0x59e0cf88328277) (w 0x5ae1b981a50909 0x1dfa0bfc32302b1 0x3e40108029115e 0x9c0b08a9f016a)) (q (w 0x2a7c05a80f90052 0x1d8c1f1832082c3 0x5643a9418f8f12 0x1c4424381810323) (w 0xdfc31486df058a 0xda41a086c90646 0x8406484cd12fe 0x9c001839b05d2))) (q (q (w 0x3e401481610742 0x22820ccca9f016a 0x2a7c07c819906fa 0x5841cd82e905ca) (w 0xc8c09b4199816a 0x4de010802906d2 0xf8c0cec6e70785 0x6740ac87068393)) (q (w 0x32436f82c5031a 0xd0401386c905ae 0xc8c001839b05d2 0x5ac010802906d2) (w 0x3e400b808f0332 0xe84202837f153e 0x2d40b084cd12fe 0x1d640e4874c839b)))) (q (q (q (w 0x7240e687608393 0x1b2416b80c9080a 0xe6c1748341004e 0x8401483690006) (w 0xe84047819902d6 0x5c0b084cd12fe 0xdfc54f80b501f2 0xf0c4218476839b)) (q (w 0x7243c1878507c6 0x21cc3b080170192 0xd0436482d7039a 0x9c001837f06d2) (w 0xb941d080210052 0x5ac1cd83ad05d2 0x5840cc84cd12fe 0x2a7c05a80f9011e))) (q (q (w 0x2d43ea89ac8053 0x30c0148387079e 0x2d4041800e811f 0xa4073808f0032) (w 0xda419b800e82c3 0xf3c05a80e702c2 0x4da0b0c08f0052 0x131c10d416b886e)) (q (w 0xb5c0c887108333 0xda41918019058a 0x22c401380210d92 0x324047816101e6) (w 0xf3c54f80b506fe 0x1a7c519408f8052 0x17d409b4161827a 0x1f3a09bc6950d26))))) (q (q (q (q (w 0x2d454f80f31106 0xf2c1e7808f119a 0xcdc2df41c98052 0x2334441805706c2) (w 0x73653f801880af 0x2d40e480e700ad 0xa41e583cf011e 0x70c4b98a5080af)) (q (w 0x39c0dfc1bf0382 0x70e01483cb016a 0x5640b589390e31 0x24e409e416b8192) (w 0x5ae064816b027b 0x6416281030e11 0x4dc0b586f10e9a 0xc8c047837f0192))) (q (q (w 0x70c079802106d2 0xa41e780b5153e 0x239c26085488207 0x1e920b5c7ff026f) (w 0x6416284110a5a 0x11f42f8857d0192 0xda409b87a08393 0x1a5209bc0210392)) (q (w 0x40c0b58137027a 0x3cc01083690646 0x2a7c1bf80c90386 0x23341d580b50e2a) (w 0xa41e583cf011e 0x39c098408f8616 0xff405a8029011e 0xf3c02b89bb011e)))) (q (q (q (w 0x6ec26940578052 0xccc01081cd036e 0xf3c05a8057115e 0x239c3bf40578052) (w 0xe440e8808f8616 0xf3c55c802900ae 0xb1438141038052 0x40c19a808e826f)) (q (w 0xa41c8805703a2 0x40e010890c811f 0x1c6209ec0570d39 0x1c4a0b5c75b02b2) (w 0x5643aa41918322 0x79a0b0c161144e 0x70e01382c511fa 0x59c0e18aeb02c1))) (q (q (w 0x1cc1b4832300b6 0x9c07989591106 0x2a7c1bf80c90f96 0x15c0e880b5027a) (w 0x23341d583af05d2 0x23c01483cb079e 0x20c306821a80b7 0x16c04783cf0032)) (q (w 0x17ca02dc0570052 0x2d402d8341130a 0xf2c1e788cd05d2 0x16e02b8029011e) (w 0xc8c3aa81590e25 0x24e400c837f0db2 0x4f402b808f0192 0xbba09ec029079e)))))) (q (q (q (q (q (w 0x4ec19580510136 0x144c06187d500e6 0xc079813d0302 0xe1c1e78a9f016a) (w 0x3a028c02900b6 0x23c1e780b50206 0x16e014805100ae 0x16c00c807f1219)) (q (w 0xf3c02b808f00a2 0x1fc00740518052 0xd9a007c0b50042 0x3c48680579412) (w 0x30c0288029079e 0x15e0618056801f 0x1aba007c00f0031 0x69414a808b058a))) (q (q (w 0x1af419186970302 0xdfc49287a706c2 0x3cc0358029079e 0x3c01085bb153e) (w 0x16e06180b500a2 0x6ec02d835f09a5 0x3c05a8021036e 0xf2c05a81be8043)) (q (w 0x213c50f405b8052 0x5a415087110446 0x121c0d3841100de 0x86c0fa81f900d2) (w 0xdbc47d83731322 0x5241c383ad075e 0x239a034c0c3058a 0xb140a580690332)))) (q (q (q (w 0xd9c1a48369115e 0x8402d80e70032 0x2d4064830b001e 0xa41e783cb153e) (w 0x14c1b4400f80a2 0x642010c04b082a 0x15ec1228629058a 0x7440108487020a)) (q (w 0x23ec1c383af075a 0xc8c1b783730292 0x20c36c805706ce 0xc079801914fe) (w 0xf2c1e78051001e 0xdfc0648a9f0052 0x3e57180c3016a 0x1f4a010c42112fd))) (q (q (w 0xa606183cd07ea 0x2482025c39f008d 0xbba028c2e9065a 0x30c3e840538186) (w 0x16e061881880af 0x206a034c0c31029 0x30c3db40738186 0x23e06188e08117)) (q (w 0x230a04dc0c3107d 0x30c47741038186 0x4ee06188f4820b 0x1f4a09ec0c31299) (w 0x30c4c841498186 0x58606188f68297 0x22e20b3c0c31291 0x30c00541698186))))) (q (q (q (q (w 0x1e06180068017 0xb4a0c8c0c3135d 0x30c52741998186 0x6fe0618262834b) (w 0x28f20e1c0c30f2d 0x30c14d41c98186 0x2060618080839b 0x7aa0e7c0c314b5)) (q (w 0x30c02741e78186 0x7ae0618a00809f 0x1fca0fcc0c30bf1 0x30c42e41fd8186) (w 0x8be06189548417 0x188a126c0c31179 0x30c49d425b8186 0xa5606189c484c7))) (q (q (w 0x5ba14bc0c31341 0x30c01f416f8186 0x83e061820e807f 0x1b1a14dc0c30ab5) (w 0x30c46d42af8186 0xb1e061847e857b 0x2b12169c0c31585 0x30c3c942e78186)) (q (w 0xbb606188fe85d7 0x2252177c0c30c0d 0x30c05e431d8186 0xc860618554817b) (w 0x1f52195c0c313f9 0x30c09243418186 0xd1e0618756824b 0x27ca1acc0c308c5)))) (q (q (q (w 0x30c48f435f8186 0xdbe06186ca86c7 0x1ef21bec0c30b91 0x30c07543a18186) (w 0xec60618a7081d7 0x1aa21bbc0c306ed 0x30c47543cb8186 0xfa606188ec879b)) (q (w 0x1102201c0c30b79 0x30c36b44218186 0x110606185268847 0x48a22ec0c309b9) (w 0x30c28e41238186 0x11de06185c288c7 0x19fa14ec0c30539 0x30c0fb447f8186))) (q (q (w 0x556061815483ef 0x32246c0c31419 0x30c04b400d8186 0x41e0618106812f) (w 0x99a061c0c30569 0x1da133c18501b2 0x13fc49c868b0c3e 0x1c7406c8a86856b)) (q (w 0x241c00789ea8933 0x1a32250c1a5093f 0xac406c84a3859a 0x88c27586010baa) (w 0x22ea158c2db05ba 0x277a16ec2db05ba 0xb6625182db05b2 0x1f216dc3f9093d))))))) (q (q (q (q (q (q (w 0xe44199824d062a 0x129616286d080fb 0x128a256c07f0c65 0x12ce36884a38932) (w 0x131e3ec839711a9 0x253c16c885b0931 0x2ce46a80b30e3e 0x1c7c2e8885905b1)) (q (w 0x1b441ca83970932 0x126405984fa8933 0x169c3ec82cd0d1a 0xb7424980cb0bb2) (w 0x1c9430087230da2 0x2ce36881370e36 0xc0445782d90e3d 0x1c7209bc725010e))) (q (q (w 0x20c19b88e50562 0x1c0c39281370b4e 0x177c39186d1094a 0x175425941378166) (w 0x62c13d42b18166 0x1c7c39087030d1a 0xb9c16280e90ca6 0x23940fe8029115e)) (q (w 0x127c05985630da2 0x3a639182b105fa 0x3a20c5c6270209 0x1a32074c6d1095a) (w 0x194c044806b0fce 0x10041f983490e42 0x7440be848d07f2 0xac424f82fd01d2)))) (q (q (q (w 0x158c3688723026e 0x128a044c71b0166 0x175416c871f020e 0x1c0c24980b30bbe) (w 0x1b443918089058a 0x1baa044c72504b2 0x22636880890592 0x2ce196813d0855)) (q (w 0x3a624f81c3102d 0xbf424f83f10291 0x23c427881e6826f 0x6209ec49305ca) (w 0x120a0a4c6c903be 0x108c0298047062e 0x86413584d1026e 0x1ed436482c50426))) (q (q (w 0x9ae0a4849310e2 0x89c13dc38f137d 0x6d419e83671576 0x4f41cd41ed83da) (w 0x13440f6800910de 0xb1410982190b72 0x124c43887b50d92 0x16ca09ec26b0292)) (q (w 0x2a7c09e414985c6 0xec426b8168827b 0x10bc0ec82650c6e 0x124c26880531456) (w 0x7b62a2848283b3 0x21bc0f6861502d1 0x24484839b03b2 0xc4417c833d0d62))))) (q (q (q (q (w 0x10bc02982f7061a 0x124c26884230b72 0x25c429b41d9827a 0x76426884230a16) (w 0xcdc2e242658926 0x255c25f802b036a 0xae24984df038a 0x16e4217838f070e)) (q (w 0x764172813d09a2 0x21ba0dac2650926 0x255c25f826d010a 0x137c01581c507aa) (w 0x134421185b9085e 0x76447882e5027a 0x2160da82650926 0x2419e835d12f1))) (q (q (w 0x4f426885b9010a 0xaea042c49303b2 0x120c148835d044a 0x135c287854d0496) (w 0x76447888e3010a 0x10bc2dc84d10846 0x2aca042c13d0926 0xdec0298ad30a1e)) (q (w 0x6d6241824b061a 0x238c2a280470d61 0x7fc5364047836a 0x143c49a838f036e) (w 0x11c18082f700a6 0x108c04284930532 0x14a023c13d09aa 0x13dc47881ed061a)))) (q (q (q (w 0x124c26a8423008e 0x2aec5784047827a 0x4661e48118836b 0x265441d82e30906) (w 0x4f402388ab036a 0xca402941d98926 0x1eb4322424b85ee 0xb2432181a30822)) (q (w 0x242c1ed81810576 0x13ec27e82a10526 0x120c10388c70912 0x7643c6854f02a2) (w 0x6d412589951076 0x11c455890100ba 0x11e042813d0926 0x5a44c985310b89))) (q (q (w 0x4f4249811909ea 0xb8c08cc483008e 0x6d412589951076 0x6d6480813d0926) (w 0x238c4ca835d0905 0x24040da82e90d86 0x16ca0dac13d0926 0x6d4262804705d2)) (q (w 0xd4c08c41d9810a 0x7640da805306ae 0x131402381488233 0x620a4c085036a) (w 0x52408c80eb042a 0x76404281b5098a 0x71c25d8520842b 0x92c19089568497)))))) (q (q (q (q (w 0xbf410a86b10962 0x8240ec81490232 0x4f40428047036a 0x12e414140478926) (w 0x46628c8052810b 0x27941998ad11305 0x10b41c18144827b 0x5261ca81b6828b)) (q (w 0x9f20dac3330c49 0x1d820ecc1a90806 0x5c2104c72b129e 0x92e096821595ce) (w 0xe44286861b0209 0x9ae54584f684cb 0x124c48d895b0845 0x14c21189428523))) (q (q (w 0xf5451881488527 0x79c29880228293 0x26f43da86c903c2 0x124c0018a310606) (w 0x257c0eb829a83cf 0x3fc29742998782 0x15943d582890e6e 0x822158c5f10bd6)) (q (w 0x163c15082b108fa 0xf02104c4d103ea 0x60410442b185c6 0xa6c0f981f10226) (w 0x13f414c897b0562 0x24d410e822b015a 0xe544db822d09f6 0x5240db89a707b6)))) (q (q (w 0xca4198834b10c2 0xb8c26884d51202 0x233c1488293008e 0x5a2056c1e70926) (w 0x124c00483950e7e 0xa4c1c383d48227 0x7fc00c41498846 0x79c08981b703e3)) (w 0x44e249814909a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2435123350013602775046),(3,98967590600839),(5,98967590600843),(6,626446022704158281875865084041),(7,14161666199),(8,29233222134314316329596796922178171858345584148490),(11,14362787926),(12,174),(13,1121523315909451977),(14,1139547609419415733),(15,986406528108871734),(16,995413179554685074),(17,9187577556224219463794),(18,118761685377159),(20,8006855315719552426126),(21,2810231494505990400167230255670170055290798194),(25,65289410570967669760229511),(27,12214255649),(28,2213861508018545573910),(30,62871522074282909435568268),(31,123709823328401),(34,94904920041278295457079351),(35,1058472921126355058),(36,34760233285631685872205855),(37,66801195282514881545879698),(39,9187491979034602586227),(40,8670960626972396986483),(41,14228750536),(42,1058466322915647630),(43,119311240405195),(45,1139534414675706009),(48,1139547609687883890),(52,1139534415280070816),(54,837768498281513018),(55,123707273224246),(57,139103322218696),(58,69823436008529866393845783),(59,208915598835771),(60,1040445877024596103),(61,139103053217825),(62,9335110967620418527346),(64,1139547610023592096),(66,75264155639660752584114328),(68,67),(69,119311441690777),(70,94906506713487256041439262),(71,8302003220902328230038),(72,9335151500564605853842),(73,846816880043695580120248672326),(74,1121523315976560841),(75,68007981018575742002372745),(77,139103053766856),(78,284755831075917288663650066470),(81,287236849089221411387440816150),(83,2535600816705977789725482202652727),(84,1058459725644046478),(85,916177787583101432530488442964),(86,9335110974217487827058),(89,4766911016672049768654339180806282),(94,1139534413400637597),(96,15235399794),(97,1013431426891849943),(99,534854175943384603354314457224),(101,1058470171138973835),(105,8265136754352538648718),(106,13651694059682269716535),(107,14564114486),(109,247725469376651278),(110,767579045237236939775961128998),(112,9150512902146519171104),(113,544999330613223456),(114,1396277516452683826),(116,1040453024387555530),(117,1067469673812541582),(118,1116978477884399644),(119,1670883296013762582),(120,123709487775768),(122,9187460451637516640371),(123,10604478497),(125,916113110199326003556279271458),(126,76473229073770815925461207),(127,1116994974383554617),(128,1139532212364083233),(129,7933045819780329840787),(130,123709622509772),(131,8338914727845095194738),(132,128653061464119),(133,9298212978613895528480),(134,1121523315305160857),(135,1072180602568011019820156280864),(136,37781108803955435071840278),(137,76171477279255118398799986),(140,1121531011081502901),(145,1013430876330262681),(146,1058470171944542347),(151,139103321661585),(152,8264852994036614610977),(155,1040455223410811022),(157,68010194893611054520688790),(158,9298217483321558556807),(160,544988887064698912),(162,66499000662538279307149450),(163,4462669911486872350414054800654482),(164,8671010164368603267186),(165,9187577553475373555912),(166,124807925784691),(167,1139544861848600785),(168,1139547610761887858),(169,117570471193471488694116358),(170,1121520016233693344),(172,27506087995559712257204246),(176,136904298930380),(178,1135026966690013277),(179,123709622419609),(180,76171477279255118197964914),(181,5111707018196975146580953457221654),(183,9187491980133442781341),(186,12654984380961251581974),(188,1121520016569049241),(189,1040449725315375251),(190,1117019716349272262),(191,61356343022191452939870230),(193,563003285909766176),(195,10551974491763392094230),(197,8670983143871089336518),(199,74962034901187655691927574),(200,1139544861982859464),(202,1139547609620979900),(203,1139534415279677597),(204,9335174027361318961352),(205,8523364152535823220878),(206,3579064714901120606230),(210,136903762043084),(212,86871888822305),(213,37222116291050888817349565011710836872),(216,4206308038458818846738),(217,2900067),(218,8670956121173276180594),(219,94018043199622),(220,1049459124130234482),(221,124804368777350),(222,220458792681506),(223,9335174026261874442440),(224,95117554827398),(225,14832836817),(228,121510733349021),(229,9187451444438664429682),(230,76473708734155476956676211),(231,136903761952921),(232,15705333875),(234,3186787),(236,1013428124262793249),(237,1044962121572753543),(238,1013423729169260689),(241,819750800968704134),(242,38219138714800128892264596842663231622),(243,8671010164364979265650),(245,139103053611165),(246,9335156013512968044752),(248,15771984011),(251,123709756219537),(252,968387729405624455),(253,138551150198940),(254,1040449725315334286),(256,9150404799260976144438),(257,56221766037669437796352171),(258,130305752514731),(259,1139539913509404845),(261,986402131404865678),(262,1139547609687761010),(263,1121520016233332893),(266,18136064199188913963876374),(272,1589803657770450970),(274,1013428677710037149),(275,136355079921832),(276,1117015863091470423),(277,99517816004722),(278,1017931725567844466),(279,9335038901779036323954),(280,837769598330101906),(281,837769598330101875),(282,9335174026812368273522),(283,950361788171845811),(286,921139219441970303187357958226),(288,12618090910408166268950),(289,284752808613717738307371589654),(290,9150625516333104226419),(291,1139527816330846322),(293,27505276271257128777539606),(294,1139531116342493384),(295,7969808679346279465096),(296,139102986379445),(297,963870386419859479),(298,117112015798416),(299,76473560930495114746503316),(301,71032915275520298536501362),(305,977399330801049742),(306,8670983145520625279090),(307,3209999211993493659677),(308,9335038907277064642675),(309,13872969454810024525880),(317,1121520566324584562),(318,86871620321313),(321,9187523502580377649304),(322,1121523314097250473),(330,123709286916241),(331,9335174027361318928498),(333,98967590625448),(334,1058466323519627468),(335,123324306110748487301136436),(340,139103657795805),(341,1441220608355901472),(342,138550948626493),(343,986399382491603098),(345,12617969311018801094687),(346,15495976659384745746462),(350,8302003222002040750194),(351,963883580156289113),(352,1040455773166362759),(353,1053965472469549145),(355,9335065930524633210995),(357,11585118278274758623263),(361,8302021240799134081227),(363,10604134430),(365,1121523315909517519),(367,1103511116020621519),(368,12618090910408166268998),(373,69823546729544850863652978),(374,123709890977992),(375,123709890822301),(377,179225227747334),(383,8670956121173276352647),(386,120960977133715),(387,8486470661086043594866),(388,138554371571893),(389,116009685147786),(391,36574249186331140179812377),(393,896308694488260742),(394,1058466323519627465),(397,75264635291046463315312792),(398,8043744285425212391538),(399,74961997971732838896312468),(400,616562451916671906465533198450),(402,113260166914079),(405,9335174009766783688818),(407,1053963273782313099),(413,1117015863494377505),(415,990912328639283339),(416,116562259992721),(417,1032479775902164654429017956383),(418,7674633752569162375303),(419,1121520016166199441),(420,113813212414094),(428,1121520015696437393),(429,1058472916629209118),(431,98967590600871),(433,76473192180282668304949362),(439,9335174025161289031864),(442,968360791773462561),(443,1121520013012082833),(444,1049461872507076811),(446,1013430323420307610),(449,120960977551507),(453,120410819158130),(454,27808651550416138681237526),(456,120410953375858),(458,118211661160562),(459,120410684416114),(460,1013428127618302105),(462,70730204160228680669446282),(463,981901281160478835),(464,76473598008652290116026483),(465,4219253764885110406635521900691482),(466,14362820694),(472,1121523865665241272),(474,819754099772031030),(476,9187537018878160076914),(478,76171514150217021142925427),(479,856683826994317094600625569815),(482,65289410557456870878118033),(485,8523382166934332252302),(486,8301967174510170022033),(489,7969961829224621981831),(494,123314123386405015691821122),(495,34760233285634986286137366),(500,1058466322848104590),(502,1058466322848489614),(503,7674534665130150518817),(510,123155906756641),(513,123709487816849),(514,1139547609688113266),(519,1017933924591100018),(520,136351656902713),(522,86871888756769),(525,117269494288334069109948482),(528,1013428124397052049),(529,1058472920589369458),(530,1711489362825216060),(537,123155503128600),(538,1139547608681250930),(542,1013430876330262673),(544,75264155635162102235725938),(548,1135043459364593779),(558,1013430876934668495),(561,9335106467318923386994),(563,123155772538913),(565,9335156011312870949037),(566,1072108970797892674968132771862),(567,75264635322574959376261330),(571,8670987648569691291822),(575,9335174024612942643314),(576,8006819281975267950734),(584,118211795427475),(585,129208120270962),(586,15705358563),(587,15436898419),(591,127008090284239),(592,1121523315238363340),(597,128106460790951),(606,1058469622188712090),(611,8671010166567827824754),(616,129207784546474),(620,1058458625931321514),(621,138554371817676),(623,138554371571884),(624,1666451723256750181),(628,14362001441),(630,134705409843314),(631,65289705903524282327285908),(633,104576695600647841765384221),(634,134155586912370),(636,134154512908402),(637,124258908258418),(640,1013428126947156118),(641,13724918087124272185396),(642,1441218405239021600),(643,1116992773615460380),(644,139104933027954),(645,136905641074802),(647,139104664330354),(648,1139531664151781490),(649,123155906691105),(655,118210990121095),(658,859166961513258265664530341919),(660,26296202859679909463449626),(662,544988887131815968),(670,616564568016476080483823935602),(672,1932094823784398922),(681,517286689366230118061172669833153459150879),(683,8486466158039661658246),(684,213311967100962),(686,123615100291544634567647238),(687,224856839192610),(688,3449143),(689,3514655),(690,3547451),(691,37783396492986989851140125),(692,837756402579759239),(693,1139547609419391129),(694,3514649),(695,3547417),(696,1139539912234213546),(697,12618550336945597931607),(698,3383583),(701,1121530462063755417),(702,3547423),(703,54979071401994),(704,3187043),(706,1058466322848489487),(707,3186983),(709,15435833377),(710,136351656837177),(711,1139539913106628796),(713,2892087),(715,157786428899360),(717,3547447),(718,3383611),(719,3416379),(722,136353267761209),(726,1062978719373934731),(728,3547457),(730,7637875372410832822414),(731,120960977616923),(732,1058472919582457970),(733,711649014735487006),(735,126453636219014),(739,1040445326866129038),(741,8560329705974331482318),(742,3187027),(743,8671005660219488985293),(746,3514711),(748,1040455772629491847),(751,3514715),(753,26296202859679909463449614),(754,70730204146717879035895949),(756,579421832554398342737652990090),(758,3514721),(759,1116972981198831736),(763,8043744286519219970071),(765,1040445877025063113),(766,3416435),(767,3449203),(773,1139547609218121885),(776,1058459725644292241),(777,284755830743754298146871984154),(779,37782326473739374294351901),(782,1292580927314640918),(789,1139531664017686696),(798,1013431426891784399),(804,34760233285634434651275295),(811,96722773211589328304013344),(817,1950076232918024206),(820,113811668459574),(821,9335106464570412785868),(825,121510330515570),(847,8043618172539943247899),(850,9150593986729276547159),(851,29319808829438023770046493),(853,819735405792378934),(858,113259496685702),(859,8043618185727237677083),(868,1058472919313989746),(873,851282596570955932),(876,932356186829086859),(877,27808651527870649867649046),(878,1139531116678127770),(881,1139534415279685789),(882,9298280537015010918515),(887,66498483964537087903039633),(894,1540340479806816278),(899,9150593984536695742522),(915,986401578629161094),(922,9298167939323516395550),(929,1058472917166080071),(930,7896044216647773003834),(931,9187491977384999256209),(933,9298167937122211668057),(946,1932094823784398874),(953,103367622207083921718042694),(954,2535585955985303143781221217329166),(960,113260302106657),(963,1040455772226838663),(966,1139544861915750605),(967,12987052816778924843040),(970,1884303),(972,113813011112078),(973,2629919),(974,1585333595798167584),(975,8043753311868269699187),(976,1117019166458708057),(977,10551947470165694996502),(980,932357836364963985),(981,3449209),(984,8264979067335235330075),(985,111829881506892948957519927),(988,13892706439),(991,1035947773545144347),(992,3579064684661128249358),(993,5050894460773731803735194545209366),(994,103370795438872269179502607),(995,5131994359914411246737366922297366),(996,1058466873409683663),(998,990912328974811250),(1004,1058472916428152946),(1005,1040450275608043655),(1006,10551947470165694996494),(1007,113809252556943),(1009,1013423728900579470),(1010,4612231017210728644696),(1012,8523382168583667310797),(1013,1058470170803470504),(1014,2629947),(1015,37782510797050629058805791),(1016,1017933926738837618),(1018,8707709974640019611793),(1020,1121523864993988761),(1021,1139547609016713330),(1022,1013393482733314071),(1023,1139547610359202005),(1025,4543650976843788991229304192106526),(1026,563013729122713632),(1027,3383643),(1028,5821678020403071053908916688052250),(1029,2842939),(1030,2580767),(1031,4612208486017445126173),(1032,8265136760946588352608),(1033,4650049758758457268843672161872494016852082710),(1038,98416425255046),(1039,9335065931070697578586),(1040,11409866894),(1041,3383607),(1042,2629943),(1043,1135035763588341853),(1044,9187500967539676381337),(1046,16926990787607296603275286),(1048,3449175),(1050,26599578080260235488083990),(1051,3383639),(1052,1414162721943052317),(1054,9335174021314004639897),(1056,9150593984536427307062),(1058,3416445),(1059,1117015865104793657),(1061,968391028141899890),(1064,18136064257745605194104854),(1065,1139547610090455154),(1066,1139531116543623282),(1067,1103499570611110003),(1068,3416411),(1071,968388282987126926),(1073,8486515704233438339277),(1074,8670983144970063831185),(1075,8670987648570161209459),(1076,1035947768780873811),(1077,284753715308100463677694885914),(1078,126456320720957),(1079,8338874179505261527154),(1082,8670987641972487217325),(1083,1670868451063119914),(1084,1139547610090717298),(1086,9298280537014675341427),(1087,1139539913106604205),(1088,138554371612844),(1090,1139539363686424690),(1091,1017933926604423282),(1092,3039553),(1093,1445719259778662450),(1094,136351858475181),(1095,3039543),(1096,65289669010057027776749704),(1097,120406858768467),(1099,1139534414742806685),(1100,9298275992726473170974),(1101,86871619936289),(1102,139103993348269),(1103,136355145785399),(1105,916151800548384049514618216498),(1106,981883686357368922),(1108,37782289436121743336136718),(1110,129207784136843),(1111,1058466322848465038),(1112,1008893188151312417),(1113,1666466560019808306),(1114,1139547610627408053),(1115,9187491979034468393074),(1119,10551803340134145040398),(1120,37783174879837282938126358),(1122,139102986403957),(1123,139104060407989),(1124,11585073225236054728730),(1125,8670987639222433071242),(1126,8043753311868605218931),(1128,13892837519),(1130,1058466323049865370),(1131,1040450824827379878),(1132,1067473522573025395),(1134,972895730905194646),(1135,1013428127551529110),(1138,1040449725315760270),(1139,1040455773166624934),(1144,124259109585010),(1145,819742001720664094),(1153,1013430876867133593),(1154,75264155639667351533183090),(1159,8523377665534265466995),(1160,123709823721632),(1161,215419400557778545337688121373),(1162,284753715345052498618726211606),(1163,111829918476942290041921591),(1164,9298140900131283918875),(1165,986407080079573106),(1166,11437499272096421175334),(1168,8117553798412569755763),(1169,8670983144970533838963),(1170,1058466322915647686),(1171,76473561115163589048770715),(1172,136905573990569),(1175,10551929440923711389721),(1176,27808651491856696322809878),(1177,127007620407462),(1179,1121520016703504534),(1180,187),(1182,990912325082046578),(1183,1044962121573064870),(1184,128107534688406),(1186,8043600154838469697559),(1187,3579064714900315308054),(1189,981897980947972123),(1191,1040449725517127830),(1195,1117019716348870822),(1197,1139539913509396685),(1198,1139539913509298381),(1199,8707921672960638042284),(1200,15772000427),(1201,810742502202261534),(1202,16926990841650492131721238),(1203,3579064684661128249366),(1204,26599578080272879938953242),(1205,12618009843415447429145),(1206,1121530461929537689),(1210,8523413693231168536710),(1211,11437373169657520209951),(1213,1058473471284396146),(1214,981871590654828571),(1215,995415378779332754),(1216,118761685926023),(1217,1058466322915647623),(1219,284752505349182113926925770781),(1220,139104597278893),(1221,1139539913509036205),(1223,73752592536779443454320793),(1227,10551929453568162258970),(1228,130307229155533),(1229,1139534962686836850),(1230,71032730812567764683939986),(1231,7489941094463141724220),(1233,1121523315976634537),(1234,8264979100320718872634),(1237,9187537021625127215218),(1240,1139544861848600780),(1242,1135036313881641130),(1243,1017931725836279922),(1244,37783211921946417352228890),(1248,123708816728209),(1249,1139528917520367730),(1251,1116992773749678110),(1252,1288108110657085466),(1253,37782289436121743336136726),(1254,113260167143483),(1256,76171514055635930872676467),(1257,1058466873409249419),(1259,11806479223651947700256),(1260,1139547609688113333),(1262,284744042757759830836367278102),(1264,1135036313882042570),(1265,1139544860908757149),(1267,287236849089221411937397956634),(1268,91819019985034),(1270,1121523315976298665),(1271,10551929453568162258958),(1272,124806650757288),(1274,995415378242396298),(1275,940931153109909574209830871072),(1276,68312278770055771986509938),(1277,1040445326933483655),(1279,126459005190283),(1281,1544798451580813362),(1282,1558357077675171922),(1283,86441553801713007995387935),(1285,69823804974949733793865862),(1287,1121523315976626377),(1288,981868287690743863),(1289,9335110967620351402099),(1292,1044962121573015718),(1294,127004197142558),(1295,11437499272096421175318),(1299,8265123232005697019962),(1300,1058470172011749515),(1301,127008761258150),(1302,113261778665640),(1304,1040450275608019079),(1305,3579082699059637731350),(1306,9150296712869919252510),(1313,1008905284121591904),(1314,711654509138894875),(1315,1121523315238314134),(1316,8670987639219748421766),(1317,963870386016215063),(1318,123159128031265),(1322,11437373169657520111647),(1324,8560329705974532849870),(1327,1139539913106366621),(1328,1441220604195176480),(1329,270246216292581401),(1332,968367938397724810),(1335,1121520016703463627),(1337,126454441639969),(1338,4543710409148386094868209466605594),(1340,1058470171944280203),(1341,4612208486565724749856),(1343,1058459725174530187),(1348,130306826453197),(1351,136904768684089),(1352,284753715308032908034016804895),(1353,1058466873409659027),(1354,1139534415481405600),(1355,1135036308512653446),(1356,9298217483321558556819),(1358,1121530462734844057),(1359,183),(1360,86871888371745),(1363,128657893105695),(1364,126454441189409),(1366,65288783368158364753363089),(1368,104576326557677776622018591),(1369,9335151500564874297500),(1370,7859263322892843270280),(1373,123709286916303),(1374,65289853522512868277403784),(1375,129207784562827),(1376,1558366973212639306),(1380,1058466322848080019),(1381,123709555343393),(1383,1013430876934234265),(1385,1139534415279661201),(1387,27808651527885493341773846),(1388,13892722831),(1389,981871586695659553),(1390,128657894129697),(1391,981871590655082529),(1392,86871887847452),(1393,159),(1394,1008926173902356513),(1397,123155906789409),(1399,65289927079803932852248712),(1401,7674768860558251925640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c0a481f109a1 0x78c0e2820283e3 0x13ec4bd822b0426 0xe544db822d0a7a) (w 0x79c08981f1036e 0x2b4249814909a2 0x44e15c87f4815b 0x28620a4c2a710ed)) (q (w 0xc0c36441e39282 0x2392013c1e7004e 0xbf40be41e7873a 0x127c200824482fb) (w 0x2bbc0f7811683e3 0x7be05f83fb0342 0x1520edc4bb03b5 0x125414e87c906a2))) (q (q (w 0x2c43f8891b060e 0x40a058c0b9016e 0x62446040b785ea 0x20e2081c273019a) (w 0xbba0c3c187101a 0xca43bf41f38816 0x27ba101c36503fa 0x27a104c5050f36)) (q (w 0x25e1b980a1012e 0x8b639880470e65 0x2aea091c1f30245 0x48c245848708be) (w 0x37c1ea41238342 0xa46044855c83e7 0x420a9c08902a5 0x2241ee40118112)))) (q (q (q (w 0x604480008527 0xe92044c0890835 0x5b434f4287850e 0x12e025897e8533) (w 0x153a07ec0c301f9 0xe1407588c703ca 0xb143cc824d0136 0x239454f80590272)) (q (w 0x7960418003066a 0x6a2158c49713fd 0x6045758415079a 0x239402c82b085b3) (w 0x8c2158c083066a 0x11c426786730612 0x41c1768351092a 0x4e40f282b10f9a))) (q (q (w 0xd943cc800900b2 0x20c19a88e5058a 0x20c19a820b153e 0x292c114883483cb) (w 0x227c01c41ab8356 0x2a114c6fb01b2 0x8a44f681790422 0x7ec26d81a70c52)) (q (w 0x7444d88487055a 0x109c1c588570752 0x7741768abb06d6 0x5c1b287990012) (w 0x20c0f28557153e 0x16408f83350006 0x4fc16c804d0286 0x12ac10d404d8272))))) (q (q (q (q (w 0x215c1d4853302f3 0x70c0bc86e483f7 0x16400481fb065e 0xcbc0e1890482f3) (w 0x265a0bcc1790716 0x18bc0e1c0d90c3a 0xd44213837f0c52 0x1e640bc80530682)) (q (w 0x5c1b286d905e2 0x20c0f28557153e 0xb6408f83350006 0xa5a0bcc139027e) (w 0x26c0df835304d2 0x20c1b2879902f2 0x6aa0bcc1e5066a 0xaec0e2888d0076))) (q (q (w 0xd04463854f0c52 0x3e41b2879901d6 0xba4335403b802e 0x20d434a403b8076) (w 0x93404d803a8357 0x20c36c82f10f32 0x240a1811f066a 0x4e409f82d90006)) (q (w 0x2a7c0f28179009a 0x6ae4a381aa8077 0x210444f80390d39 0x1a820d5c0170356) (w 0x1bea0dfc9c71006 0x6ac0df81fb81b2 0x3640c741ab802e 0x109c1bf869d0df6)))) (q (q (q (w 0xec15681ab0862 0x1b64178804d02f2 0x2a7c0f28017066a 0x4fc16c8143023e) (w 0x53410d403b8272 0x1b6401d81250b72 0x16419a80830aae 0x1a7201dc1e50006)) (q (w 0xec105404d83f6 0x27ba01dc3350106 0xec00c40598b2e 0xec5498a488077) (w 0x20e1c1803b0376 0x4963b4818d0d45 0x7e209cc3910855 0x138c12e4087810e))) (q (q (w 0xe9209fc2750a56 0x15fa0a1c0c903fa 0x224c23c414d8082 0x16bc41b85ed0786) (w 0xb2436f41798b52 0x6ae1998082831f 0x2b8c28941bf9306 0x3ba0fcc47303cb)) (q (w 0x123c24987b30702 0x7ee249886e81df 0xf7c30084750a81 0xe0425b848f0f66) (w 0xc8c06480e709d2 0xda4016822315b6 0xbc0ef8037115e 0x64c2198a9f0602)))))) (q (q (q (q (q (w 0xb14345835b08e6 0xb657181f90032 0x17542ef83bf05c1 0x123c07787b30c02) (w 0x13a401b811f133a 0xbf41648adb00be 0x18c01d833705e2 0xb42dd8a7f03fe)) (q (w 0x2a841ad82c50d16 0x6340fc8ae30032 0x11cc52681f90fbe 0x634345402d95c6) (w 0x94428d825680bf 0x2aa40eb835f0c56 0x2a8452f889b018a 0x143c261854883bf))) (q (q (w 0x7e610e822311e2 0x239c19d877309d1 0x2b6c2ea8aa913da 0x57414483e90b46) (w 0x23c41b4809905e2 0x130c10282a1006a 0x278c2a4854d0536 0x226c03f84730302)) (q (w 0x84c0fa8aa114be 0xb14166805f03f2 0x13a20aec2c9006e 0x324534826f0146) (w 0xa6c01a8115023a 0xecc16f851b15b6 0x3140c084fd0a1e 0x13d201acaa11136)))) (q (q (q (w 0x130c04880bb0466 0xd44f1854902ba 0x17c164803703fe 0xb345508a5f058a) (w 0xd40ef821a806b 0xb34550834103d6 0x1faa01ac37100fe 0x7fc2d6409193e2)) (q (w 0x10c42a787348147 0x57606689648177 0x14120efc22304ee 0x93a0fcc8c90fda) (w 0x14a0ffc0e7005e 0xfcc0e54205818a 0x82e078865a8397 0x1a0a108c3cf0d91))) (q (q (w 0x1c400c40ed81da 0x31c55e83d480e3 0x86e200856a818f 0xa60fe8029093d) (w 0xce1ff80e70065 0x262114c3db0a55 0x41204cc0a106aa 0xf2118c27d15e6)) (q (w 0xbec44840318062 0x19c0328053000e 0xfbc2458512807b 0xff2032cae30302) (w 0x60403282338916 0x604119406595c6 0x57c019423395c6 0xf2019c48505de))))) (q (q (q (q (w 0x7fc08d8115018a 0x39c0198513005e 0x2b8c0c080650466 0xcc2458aea8067) (w 0x1d82019cae30302 0x17c385403d9552 0x144c0178af280bf 0x6041fd808b15d6)) (q (w 0xca032c03315c6 0x6a40c083fd0462 0x19c0188ae300ca 0x6a413e83f7020a) (w 0x604019806507fa 0xbbc243403195c6 0x9f4289841507f6 0xc418c8ae30302))) (q (q (w 0xff420181a88067 0x2b8c019802f00cb 0x46e57181d88067 0x1144177804b07a5) (w 0x140628abb090e 0xfec07381150062 0x31c01981810236 0x60408d80e707f6)) (q (w 0x14a002c033000a 0x314012851f0132 0xff401980e7022a 0x140c0851315d6) (w 0xd04526402595c6 0xff4289802507ea 0x165718031000a 0x961c981350851)))) (q (q (q (w 0xc60d481f70829 0x14a019c3db093d 0x614345404b8756 0xc9434740998cde) (w 0x39e57180f6818f 0x18d407381810841 0xda073cae3149a 0x127c01e4115953e)) (q (w 0xff4289836d0116 0x105208dc0e715c6 0xdcc571827d0246 0xf4208dc11b01ce) (w 0x237c17a815f801e 0x9f41cc851283ef 0x46c56541ff8302 0x8ce571803d0463))) (q (q (w 0x60400c807f013d 0xffc1fa805300ce 0xfec575811b03fe 0x7fc0328ae30466) (w 0xff2032c11b15c6 0x19407341d983b2 0x39e5718a4c80cb 0xf5402980b90ddd)) (q (w 0x2e606f80bf0922 0x14c1a580e901cd 0x7fe032849105de 0x2932119c3ff0789) (w 0x2e40b183fb02f6 0x8cc02981ff00ce 0x124406f8ae30302 0x2bba033c0bf00ca))))))) (q (q (q (q (q (q (w 0xfec0f785010626 0x140c080670a26 0x37c1ba80df15c6 0x127c526406795c6) (w 0x196571823100ca 0x1403380710261 0x2b8c03283fb0a26 0x144c0988063013e)) (q (w 0x19c03283fb15d6 0x46c57180050302 0x14a002cae303b2 0x13540a8406385ea) (w 0xf5c13183d880cb 0x1e418085e880cf 0x2b8c56e40038006 0x11f203cc47300e3))) (q (q (w 0xbaa08dc4430526 0x58e0d2844105ca 0x98203cc0790a59 0xb2403a417b8446) (w 0x76625c809a80eb 0x9020f7c2850031 0x74c3a1417582ea 0x20c409f83c283ff)) (q (w 0x4209fc7ab0ac2 0x15bc139892f0256 0x1ab438685b10afa 0x90448a85d70dd2) (w 0x16a4008412b819e 0x208c094856d0ac6 0x88c50f89650b32 0x1d3c378870904e6)))) (q (q (q (w 0x46067812b0d76 0x4a409380150001 0x88c1c087088003 0x1d3200ac4e709ca) (w 0xb4402240cf8f62 0x22436d4045943e 0x3641c0812d0eee 0x210435283e307c2)) (q (w 0x10c436d4127850e 0x4ae15381828253 0x112118c701086e 0x5ea022c59b0aca) (w 0x201c087417b81b2 0x271c296410f8bc2 0x204c2bb42338d42 0x93e06c8914849b))) (q (q (w 0x1bc37884f30cd9 0x95e177848484a3 0x159c0fc806f0cd9 0xa9c4f3425d854e) (w 0x98e1ed809284c3 0x9de14c89a50db5 0x99a003c00712e9 0x1bc433a875904ea)) (q (w 0xa1e21c8a32850b 0xa5e15383430aed 0x7e2158c0d90dd9 0xa9c46442c5854a) (w 0x7e2166c6ff0f22 0x8444fc42d1854e 0xf6c3a581d3015a 0x1da42498967105a))))) (q (q (q (q (w 0x36405683a48423 0x272c10842dd8192 0x84613a812d05ba 0x45c01780b501f1) (w 0xcc1d240b5823a 0x1bb44eb87388067 0x199207cc7050e6e 0x1d9c4b3808b019a)) (q (w 0x9d453a411787b6 0xb8642083e30446 0x93a172c3a306cd 0x1ac0a142e787c6) (w 0x158c3ee87a3140e 0x4b437f82cd0b46 0x8ae115899a8287 0xb3614c82ad0071))) (q (q (w 0x8463c882110e01 0x2e41cf83af028d 0x18d40cf83d5121e 0xf6c064890f03d6) (w 0xa844e683a50e72 0xb4429689650caa 0x88c0ef81f90282 0x5b439b86ed0b4a)) (q (w 0x1cac54f8705025a 0x68c05e40b98e52 0x11940d08902817b 0x273432a8739074a) (w 0x7e40ef82d10a52 0x1cdc37685a50446 0x2e454f8705025a 0x127c38340b98e52)))) (q (q (q (w 0x127c1d2414787b6 0xbbe29683db07c6 0x1c5c07f852d0e15 0x75409340ff828e) (w 0xe941c0824f0092 0x49e37f82230ece 0x2a40938117093d 0x1bfc3c4864500fe)) (q (w 0x2a7c07f812d0032 0xcc29641178172 0x18bc31d81410067 0x31455641278b1a) (w 0x1a9c06483410cda 0x21041c0891505ca 0x211c06b8029074a 0x4b413782750822))) (q (q (w 0x35c06489dc818b 0x1bca0a3c49f03fa 0xe94170824f0a5a 0x49c03f80c5028e) (w 0x6407f812d022e 0x31654f80b902da 0x1bc40a082750065 0x2e406287590e9a)) (q (w 0x1ff44b24033953e 0x19140978411018b 0x1bfc0a1812d0446 0xbf40c541178e2e) (w 0x68c21e4127893e 0x70c1c682990862 0xbc41d2838101b2 0x7741b381370646)))))) (q (q (q (q (q (w 0x64318837300fe 0x2e454f80330dd2 0xfec11180c48287 0x14a2062c49f01ae) (w 0x3141d2862f0446 0x1c02062c12d0b1a 0x70c12e8201025e 0xe94178838105ca)) (q (w 0x6403f81370fc6 0x50c09680c506e6 0xcc54f80b9022e 0x1d6c40f8658818b) (w 0xa14460830f0346 0x1f8c1d285f705e2 0x6431c807f026e 0x1c243ac86f104ea))) (q (q (w 0x2e454f8033018a 0x2e60b68a4c8067 0x98439c40c58066 0x1e0431a812f0892) (w 0x13a40b68705025a 0x2a7c01b8729000a 0xda2062c033018a 0xc8c2ea807f0dfa)) (q (w 0x287c20f85990032 0xdc42380d90a4a 0x144c0678381153e 0x5b402f833b15ca) (w 0xcc002818d09d2 0x2b6404b4117818a 0x50e3188651026f 0x16c50f888f1145)))) (q (q (q (w 0x13a40c0827d0b1a 0x16e01b8223000a 0xd9c1ed82f704ad 0x16c1b9807f05ca) (w 0x2b840a1812d0032 0xe0454f803701b2 0x614274818102da 0x31401980050312)) (q (w 0x4dc32c405b822e 0x45c02d8adf0c72 0xcc0c08189018a 0x74c364403382da) (w 0x2b44fc882d079e 0xf6c39980c105ba 0x16940a0852d074a 0x252c39b872b0dda))) (q (q (w 0x8b40198a9f02da 0x5f424f405b8066 0x79c00480f28183 0x1fc00181fd0052) (w 0x2a7c07f805a8007 0x2b2004c033008e 0x3408e402981be 0x84428380bf033e)) (q (w 0x9bc3ec82a7054a 0x2d427d40c58822 0x141c10e80bf033e 0x108c06282870516) (w 0x104401486450c22 0x1d9c096816d04de 0x1e8c2bb859f008e 0x642ec80cb0bde))))) (q (q (q (q (w 0x2454f86ff05ba 0x2d6019849300b6 0x23c4322861100a5 0x25940e9821d1456) (w 0xb7400c80b5105a 0x2a7c249805b0dfe 0x2d6004812d0066 0x3143ce81b10441)) (q (w 0x2941d280d70c5e 0x9e437a86ab0052 0x11c13a8411108e 0x2d4004812d153e) (w 0x124c02d80cb0bb2 0x210429640298066 0x1eac13540a58de6 0x281c2948579043a))) (q (q (w 0xe940968493014a 0x2fc0148018817f 0x124c00480b50182 0x2a7c02d8033008e) (w 0x1bea014c7130013 0xc31d40b584ea 0xf6c05a852d0032 0x2fe0b6849f05fa)) (q (w 0x2d405281410ec5 0x16c3c480bf074a 0x1902052c009153e 0x5b417e80190006) (w 0xa8405e86408007 0x272c01c867d0f16 0x2d437d80d904ce 0x2943c48003074a)))) (q (q (q (w 0x16c0048029025a 0x5041d24003953e 0x124c3a680c10013 0x1bc43aa8759008e) (w 0xcc02d8a9f0006 0x5b40238a4c8007 0xa639980030066 0x25ec5158205063d)) (q (w 0xc7202dc4230926 0x296249898b0456 0xb2c146821f0299 0x5dc0528125054e) (w 0x16642ca85630b3e 0x4c40e981d714aa 0x18442ec80cb00b6 0x33c3ae88470032))) (q (q (w 0xff402f8ae50a26 0x3dc0c080470926 0xa40c6803302da 0x13a454f803701b2) (w 0x9f2019c003000a 0x27a02dc16d0246 0x77403f85b50bca 0x3dc0c0805b06e6)) (q (w 0xa40198aa702da 0xaba001c0190006 0x116c39389d30166 0x3243388a3103c6) (w 0x247450f883903a6 0xa611188230b3a 0x16542fe88c50155 0x161c2e681b301ca)))))))) (q (q (q (q (q (q (q (w 0x27342ac845b0b02 0x16a428282a10546 0xe941ed83eb0052 0x169411181410a5a) (w 0x1cdc00c82c90dda 0xc20b872d0d66 0xb2407040298e0a 0x112439c82a70032)) (q (w 0xa639587050052 0x20744bd88ad0371 0x2b401387f104da 0x41c00440278926) (w 0x1cdc3958a9f0dda 0xa600180290926 0x7241f6806b00b1 0xe9406c81870d02))) (q (q (w 0x27ec041843101d2 0x1bfc3b382230032 0x4fa019c3330e2e 0x161404d405b81b2) (w 0x1c0422d866d117e 0x15f402d86e90fca 0xf8c3c785f10bd6 0xccc21880e9074a)) (q (w 0x27e4fd801880b7 0xccc02d80a58106 0x2304408867680b7 0x3a41d280d91226) (w 0x88c00c89fb0106 0x16c38586f3108e 0xa41998a9f0066 0x131c0db40338006)))) (q (q (q (w 0x124c2dc84770bb2 0xa4199803b0066 0xc2c49940298006 0x10ac09d81cd0672) (w 0x3f424186dd085a 0x4840fc86ec8067 0x114422780ed055a 0x77c078405b8006)) (q (w 0x7e2055c06f0342 0x47c05586ed139a 0xce07e8033090e 0x112439c82a701c5) (w 0x1c1402d80330dda 0x2a7c39b80030052 0xdf40d186348067 0x261c2948671023e))) (q (q (w 0x1c1437685a50446 0xa454f8033074a 0x2b4c2b440338006 0x89c117837b1416) (w 0x108c24185cb062e 0x9c249844f12b6 0x2784010816880b7 0x257a010c4930896)) (q (w 0x28ac4ab802b038a 0x2a5c19681e10d92 0x124c20780271196 0x16c0108a290592) (w 0xc0148027081e 0x86019849302da 0x221c1c587d903f5 0xc5c2e540278926))))) (q (q (q (q (w 0x256c21180530906 0xf1a015c493089e 0x208c41b8a5503fe 0x1bb42d280f90b52) (w 0x9c015816906fe 0x8408383a50562 0xc01480330926 0x51416f89268043)) (q (w 0x113c034845d085a 0x17ea015c03b0666 0x18b2019c2ed0c7a 0x6fc041837313f6) (w 0x8402dc3330066 0x2e4010c0030052 0xbdc1b883608053 0x3c0178ab480d3))) (q (q (w 0x7243e480831242 0xc014833300d2 0x2bac1fe80050302 0xbe0b680210a26) (w 0x27ec055c1c90105 0xa4199847700d2 0x2bac289802f0926 0xa6010800302da)) (q (w 0x18d43c08451007d 0xc010816d0062 0xccc052402f8052 0x5b40188451005e) (w 0x8600180210052 0xb2437040298e66 0x1d8c1f18078805f 0x9141d2878904ea)))) (q (q (q (w 0x840e8802f0df6 0x47c10a402f8052 0x843c4403183ea 0xf6c08f896680f3) (w 0x97a052c0c9093e 0x10c40e984790b26 0x2940dc8139127e 0xf6c13a894f0192)) (q (w 0x7e24f801f0722 0x29654f80210df5 0xa400f83a50282 0xc0178079153e) (w 0x8456e80210ec6 0x30c175401f82da 0x2a52017c44b089a 0x1e622783a1029e))) (q (q (w 0x1c4a059c4631529 0x68c32040b58042 0x1e2413a89870cfa 0x9141d280b50df6) (w 0xc01481d100f2 0x1e600f8021153e 0x5140d3832702cd 0x1fc1e540bd8076)) (q (w 0x2fe16987cc80ff 0xbdc46b89e90901 0x48c49e80bf0826 0xb3c442807f017a) (w 0x113c03c83630166 0x2a7c00f802102da 0x1e600180290076 0x2d444f88c10f15)))))) (q (q (q (q (q (w 0x9141d280a501b2 0x8403c802903a2 0x127c01780be8167 0x1c4c090867c805f) (w 0xbca05ac2ad0072 0xacc1e385c107ce 0x6b4009837f0522 0x20dc08f8a550856)) (q (w 0x16a401c82091046 0x1e243c589d7054e 0x227c05a84510e26 0x29401783a501b2) (w 0x8400180790166 0x9f2017c029003e 0x1e60c08123087a 0x5b407b84510052))) (q (q (w 0xe001801f005e 0x1c2414c8a270839 0xa60018710803f 0xf542df838900a5) (w 0x1b7c39880870f3e 0xe94064852d07b6 0x88c13a82e712ca 0x1b7c0658a9f0df2)) (q (w 0x1cc44ae8753025a 0xa43c18761092e 0x2dc04d402f8006 0xbfc2df80830726) (w 0x14b40a087a1074a 0x1b7c54f86f904ea 0xec24b895b0f06 0xbc3b087310666)))) (q (q (q (w 0xbe001877f0006 0xb2a043c1530ab1 0x167440388450aa6 0x29615385a90b56) (w 0x1bd402082ab0afd 0x1dd416889b9014a 0xa9c27f812d086e 0xc3c18a9f0ea6)) (q (w 0x4f401d85be8083 0x1e1402087311532 0xbc00184970e22 0x1dfa017c0030ec2) (w 0x1e0a017c02f0006 0xca404740418006 0xae14e802a811f 0x4b40ef818f0df1))) (q (q (w 0x4bc31f40a58e22 0xac3a980a50cbe 0x1cc424b816d12ba 0xbc00187850efe) (w 0x11440d5402f8082 0x2961fd83a48083 0x9d4059c2c90df1 0xa9c40286df0f06)) (q (w 0xbc3c184ff0e22 0x217c029402f8006 0x218c01540b78682 0xaf404783648057) (w 0x2f619181dc811f 0x99205fc49d0a7d 0x13e424a84fd084a 0x2114145821d0fe2))))) (q (q (q (q (w 0x18a060c3910b3e 0x7d403389c30ae2 0xa2c146806b043a 0x3242ba859d02e6) (w 0x18e16a80390b52 0x1dac360855f053d 0x30e13a85790f56 0xbd402981eb0b1d)) (q (w 0x5cc064806b00ce 0x1cc412380c302e2 0xa84151886d0efe 0x4b43bf873100c6) (w 0x1d8400486f904ea 0xc37c802f0f06 0x2aec0f640098052 0x163c2a68247020a))) (q (q (w 0x18c150886d0a9e 0x18e154877f0e62 0x91c27e822908b9 0xa8443687ab0a9a) (w 0x3644cb80390af2 0x241548063074a 0x1d4c37c812d04ea 0xa43c18a9f0e62)) (q (w 0xc3c28003005e 0x1d840a080b28013 0x1dfc03e83a50056 0x1e0c0b687310dbe) (w 0x1e1401780090006 0x237402940098006 0xd0c2d540638116 0x1d8416486f913ae)))) (q (q (q (w 0xa40048019054e 0xbc00187830ea6 0x212c101805280cf 0xe941fd82bd03ee) (w 0x1ac06480d90ffa 0x1be413a88a91396 0x1d4c3c180670592 0xbc00180190e62)) (q (w 0x2c2033c0090052 0x1ac1f4407d9392 0x2a5a059c11f0163 0x6d417f811f00fa) (w 0x15d42f6879d074a 0x1be44eb85a90b5e 0x14ec01487610592 0x1dfc36f802f0012))) (q (q (w 0xc398803b0f06 0x47c060407d80ce 0x2cc4cb40c1836a 0x15d406083a50412) (w 0x1be44eb85a90b56 0x1dfc3c1807d0592 0xa9c03387310dbe 0xbc00180290012)) (q (w 0x29cc3ca80968013 0x6040b6863f0cf6 0x6343b08731030a 0x14a004c0090006) (w 0x278421640298a2a 0x167c11d828a805f 0xe414985770abe 0x1f0a033c96702e2))))))) (q (q (q (q (q (q (w 0xf4406481d306fe 0x12e417c8a47096a 0x14dc0ad86d280fb 0x1b741c283bb09ae) (w 0x14c0cc8515032a 0x256c50780978136 0x6ec0ed89f08167 0x256c0d280b28183)) (q (w 0xc1419f81ba8167 0x11bc1ea8981076e 0x12e402940c3870a 0x10aa061c0c310fa) (w 0x58a062c86f0fb2 0x246a065c391116e 0xfcc0cd40df8802 0x142c4b640e1893e))) (q (q (w 0x3c40e84fa81c7 0x24c405e8640801f 0x2f63aa867d087e 0x198a072c22d0e55) (w 0x11f409685f1128a 0x10fc30b40ed8f82 0x3e622d810081e7 0x249445880af09dd)) (q (w 0xbdc18a806911aa 0xccc0c081c9026a 0x8fc2bf40af9592 0x23241478ab10086) (w 0x159442c8177143e 0x174424d857d0b36 0xf6c12083df0bae 0x88c00284e901b2)))) (q (q (q (w 0xdea01bc12d006e 0x20a021c4891222 0x3ac17f888108a6 0x265c03583a500aa) (w 0xa3c2d1856302e6 0x88c26484d303ea 0x16202ac333092e 0x57c03140598862)) (q (w 0x18e02982f50116 0x22e3fe80d90149 0x1fa419383510f99 0x3f61c981f2814b) (w 0x3fe1c9830507a9 0x21e2082c0f501c1 0x512083c853046e 0xccc01983330076))) (q (q (w 0x45e10980188067 0x6208ec2170031 0x21d400c412f8432 0x4de3d480188263) (w 0x6209cc6110031 0x219400c413b83ba 0x5064d58018827f 0x620a1ca790031)) (q (w 0x27b400c414788da 0x53e1608018829b 0x620a9c3450031 0x176400c415b8f0e) (w 0x58e16c801882bf 0x62051c0a30031 0x1d400c4035806a 0x15602a801880eb))))) (q (q (q (q (w 0x6203fc07f0031 0x142744019817a 0x59e44c8916817b 0xa625c80290a6d) (w 0x124a003c9f1000d 0x21420b4c48f0f66 0x29c05e416d83a6 0xa9c349873514f6)) (q (w 0x2434d40a78d46 0x212c031417395c6 0x1b8c080848680c7 0x47426941018302) (w 0x14c07a833307da 0x125c4ae81a50ffe 0x47c05887be82ef 0x10b2058c5290bc6))) (q (q (w 0xccc02a845b023e 0x5c202ac497113a 0x1efc3a98869049a 0x5c06c867b00aa) (w 0x61c12c817302ee 0x5c388822301b2 0x9640b9873102ee 0x1e5405480b680ab)) (q (w 0x15439881cb0c7e 0x3aa054c1730ec2 0x215404181510f72 0x18205bc33308b6) (w 0x2b5c01c84310542 0xdfc05b87530f7e 0x2c433d821d0ff6 0x1cc4388817304ce)))) (q (q (q (w 0xd44032406181b2 0xcac32f40658b9e 0x5cc030826f04e6 0x154054801700ca) (w 0x9643b087310d36 0x156571803d02e6 0x21a030cae30d15 0x5ec4cb8013035a)) (q (w 0x4b4404401393de 0xac34d8753140e 0x1cc438880550552 0x5dc5718259002e) (w 0x6a2015c1730e62 0x10340b0827d1382 0xac57180658202 0x1012015c05502e6))) (q (q (w 0x14243c681610552 0xae02a81730056 0x60a02ac3330155 0xa9c3a98087886e) (w 0x4f44f080828153 0x2a43c240ab8666 0x1d8439880ab0153 0xf438884970056)) (q (w 0xb2c3c2403d95c6 0xac0b885770b3e 0x2c63a9812d0446 0x24dc0a583ad0779) (w 0x364045801701ea 0x2ac34d80b10192 0xf424b802b04b2 0x2b8c398871102e6)))))) (q (q (q (q (q (w 0x2641bb86308163 0x5bc03c40998302 0x58a07ac181016f 0x6040b9803d016e) (w 0xa5420a403d8162 0x55424384510896 0x140c0892302c2 0x2b8c01e87308163)) (q (w 0x5c06f865e807b 0x96406480d9019a 0x47c2188a32816f 0x37e19981b50f9a) (w 0xfa4216806b00b1 0x157c08d40598666 0x179c13881018306 0x47c0b885750072))) (q (q (w 0x2dc06f801700b2 0xa9c12c86c10ed6 0xf416b873102e6 0x1d84054802b0f0a) (w 0x18fa054c02b0e22 0x2de39880a9027e 0x52c08e84ed09a1 0x7dc047893700c6)) (q (w 0x36404587fd002e 0x5cc01e82590192 0x1824281807680c7 0x150c05f843b0abe) (w 0x15dc13881af108a 0x18c3d189cb0496 0x1e1415380b70ea6 0x148c388873105ae)))) (q (q (q (w 0x2a401e802b02e6 0x162c3b0402b95c6 0x3d407b403d8056 0x1cc4045cae300c7) (w 0xae0b9802b007a 0xf64cb811f00b1 0xb2a047c27302b9 0x134a054ca07101a)) (q (w 0x34446040b7933e 0x20944bb40bf84e6 0x47c0bc40df85aa 0x44606c811081eb) (w 0x1a8434a83e30465 0x1a5209ec01715c6 0x127c1ed8ae30466 0xac010813c827f))) (q (q (w 0x8412c813f04b2 0x84347413d8056 0x4f4571802b027f 0xac093813e827b) (w 0x10209fc13d15c6 0x1f1a020c333013e 0x11940918a3504a6 0x275a0a5c6a1002e)) (q (w 0x52c35181671112 0x5c02086930702 0x199a0a5c6a104b2 0x52c019897d058a) (w 0x1a84479868b0d1e 0x4fc09e802b0042 0x2a4a09ecae304b2 0x226405340af815e))))) (q (q (q (q (w 0x3405040a78d42 0x29c01a82e5023e 0x2b6405786930702 0x1a541f1868f005a) (w 0x60428983fd15d6 0x1a84479813d017a 0xac010868b04b2 0x59c2ff82b4801b)) (q (w 0x1e2016c6a10d46 0x104349802d08ca 0x1a3c0b1868f017a 0xac010868b001a) (w 0x225a006cae3027a 0xd6a016c197058e 0x34015802115c6 0x145425388cc801b))) (q (q (w 0x86200857b0ff2 0xd651683330121 0xa0a020c1cf0ad5 0x36a03cc9d903b2) (w 0x88c121808f0002 0xa7438286b30caa 0x10403c800187b6 0x22740a680d9006a)) (q (w 0xac059801712b6 0x1e2050c259001a 0x258c020868f053a 0x22740a6895b0142) (w 0x28612c800d0056 0x1952053c95d0941 0x86c0968223011e 0x29c51687290e0a)))) (q (q (q (w 0x229209ec02b001a 0x1c1209fc06d1522 0x25741ed8729049e 0x52e00680410ad6) (w 0x5c3a280110ca1 0x1d3c35d80fa8023 0x14a42ca812d0bfa 0x52c0088223143e)) (q (w 0x5c06c813f0472 0x14ec2918259027a 0x2274015800d029a 0x94c1f28174827f) (w 0x29c02080170c96 0x258c349868f12ba 0x534050813f0d16 0x964006802b113a))) (q (q (w 0x10414e86548143 0x29e0068035003a 0xac44e814d12b6 0xe040bf413f801a) (w 0x1b603688a50122 0xf6c508824f0021 0x364036801d0296 0x53412c813d002e)) (q (w 0x9bc44e802b001a 0x1044ae868e80db 0x4fc03689630c96 0x2274050826f04e6) (w 0x1b6006802b029a 0x340d2807d012d 0x21fc060407d8056 0x28c4638145004a))))))))) (q (q (q (q (q (q (q (q (w 0x1f426a8457065a 0x96247800d0056 0x180c29980d50e09 0x133c0a384b90666) (w 0xd426b89610332 0xac0068041039e 0x5c06c80008123 0x135c0cc400184b2)) (q (w 0x1e414180350972 0x284c24780910002 0x1b4012801701b2 0xd612c800d0056) (w 0xbdc38282bf0485 0x4494851500a6 0x7bc178836f0502 0x36450980350976))) (q (q (w 0xac0368025002e 0x1952000c259001a 0x12e41998539039e 0x135c4b08199099e) (w 0x12ec1b781ee806b 0x9bc1398035014e 0x284c006802b0002 0x18a2000c06d004a)) (q (w 0x27c041809b00d2 0xac000868f0666 0x2764025846e8003 0xd628b81a5121e) (w 0xa640748a630ca9 0x152c0f5834b0542 0xd417184d5118e 0xac00685170436)))) (q (q (q (w 0x26241d5846e8097 0x69448780530a2a 0x88c27e888a80d3 0xd3c38289890cae) (w 0x133c03485710696 0xac00684d712c2 0x14544944079891e 0x432048c1a500a6)) (q (w 0x88c04786550802 0xbf43948705025a 0x25e006802b03de 0x9bc13980210ca9) (w 0x258403480790ae2 0x34025809713e2 0x130407540218056 0x252c035854b0c16))) (q (q (w 0x14a42f182a10532 0x278a025c00d01be 0xe04020827708d2 0x145c00b87090022) (w 0x19d40f589e280f3 0x14d41ed84b9049e 0x61c025826f003a 0x36428b80790446)) (q (w 0x1b40008021002e 0x1e612c800d0056 0x7c1c08ac114bd 0x22cc025401f8e12) (w 0x1784301801f0446 0x5c06c848f028e 0x258426b84cf0646 0x964000806d0042))))) (q (q (q (q (w 0x9041d384e48097 0x181441885ff047a 0x7c0de83810bba 0x14ec356870d0e12) (w 0x73c0148538803f 0xd2c52f86708053 0xe040ac40978ae2 0x61c04b80291422)) (q (w 0x9bc138801f0446 0x258426783230096 0x364247852309ae 0x1b40008021002e) (w 0x7e12c800d0056 0xe0408683db0339 0xac00687090022 0x4612c801701b2))) (q (q (w 0x12e15185fd01f5 0x37c2ca874f0d76 0x441118a1f01de 0x5c06c853b0a46) (w 0x7bc17882590042 0x280a04bc02b001a 0xf6c00880930446 0x9bc29a853909fa)) (q (w 0x12ec0f782f1012e 0x5c03c801f13e2 0x964006802b0042 0x46000806d091e) (w 0x231c1a580e90d1d 0x1a3a00fc03509aa 0x1a3a010c1ef05fa 0x27c44b080690ae2)))) (q (q (q (w 0x152a00fc01f0042 0x145c15b804109aa 0x7bc2b9810c8043 0x2ec50284ce806b) (w 0x27c426b89610572 0x25ac3258021006a 0x15942ea85df011a 0x5a41c086030c02)) (q (w 0x1a4c111801f002e 0x1b400080110d16 0x612c800d0056 0xbdc1f6812f0969) (w 0x27c041809b0972 0x34015872b0666 0x52c00b40118002 0x53444e8a430436))) (q (q (w 0x196c015800d04b2 0x1c2c11180cf011e 0x100424f872a803f 0x23c32d800d0056) (w 0x1b63858223019e 0x123c0368649002d 0x88c008874d003e 0x964000870b0d2a)) (q (w 0x2cc247807c8003 0x268a008c02b001a 0xdba00fc4bb14b2 0x12ec25884af03d2) (w 0x694487809080f3 0x6571800080fb 0x2bac010818d12c5 0x2b8c0a6889d07fa)))))) (q (q (q (q (q (w 0x236000802b001a 0x3e40148a5f1051 0x23e01080051426 0x27c426b89610225) (w 0x5a430085d5006a 0x2bac010808f15ca 0x2b8c02f851307fa 0x405e802b001a)) (q (w 0x119c03d89e28043 0x23201ac5170082 0x227452140218042 0x219c03c803500f7) (w 0x1744fa408d800a 0x13444ae84c9118e 0x1e201ac03509aa 0xd403d801f12ba))) (q (q (w 0x14015800d011a 0x2baa01ac0210002 0x3457183fd011e 0x17601a80010056) (w 0xe0457180490d29 0xd4247805d0e9a 0x2f4010870b0446 0xccc00340018002)) (q (w 0x1e44ec835f0fd6 0x256c059820702c2 0x1cc2414007889e 0x12dc515833d06ba) (w 0x2e005835f0fd6 0x276429984b900e5 0x58403c800b0a2e 0x231c0a6829a8017)))) (q (q (q (w 0x2c26a846109a2 0x582003c89d000e 0x2e4ec88c709aa 0x7a428a893300a5) (w 0x5841d889290906 0x4cc15d40218976 0x248c25e858f004a 0x2c00389f10042)) (q (w 0x340158001089e 0x139c1118704804b 0x74c06e85950bfa 0x5c499883d04de) (w 0x12e424182830a72 0xccc02981610022 0x21fc27e8515065a 0x113c01281c51312))) (q (q (w 0x340008007091e 0x212008c2590056 0x118403981610082 0x3ba005c9f10016) (w 0x1ca4382865501a2 0x7a400d84b505e2 0xec4086801700e6 0x1c0b0807d0042)) (q (w 0x12ec00882590002 0x92a010c02b001a 0x1ca4382868f0ffa 0xb408684cf03ea) (w 0x441fc82db14de 0x163c15d82a109aa 0x2c01081c708c2 0xac0068001000e))))) (q (q (q (q (w 0x3bc382402584b2 0x43422e82530e52 0x96400b800d0056 0xba40f782f104c6) (w 0x5c00a86010baa 0x118426a854909fa 0x1c24780110042 0x3412c802b0002)) (q (w 0x34003800b15c6 0x2e00082590056 0x2e00580050049 0x2b3c010ca4513cd) (w 0x2aec14187290e0a 0x13f428a82a108d6 0x297c4c4854f0906 0x5c0b084d7038a))) (q (q (w 0x1c008800b00d2 0x964015800d0002 0xe045228764804b 0x1ca4382860115c6) (w 0x12e429984fd002a 0x10c423280730036 0x5840348017004a 0x340008007091e)) (q (w 0x2c00882590056 0x1c145718020800f 0xca453780170e52 0x262443f82a109fa) (w 0x1c230858f14be 0x96400080110016 0x54c4ba4001801a 0x604002851307fa)))) (q (q (q (w 0x14dc13787ee800b 0xf9432a4007834a 0x2e137827f0486 0xea44b4831b0b6d) (w 0x2c29b83db039e 0x88c003801701b2 0x1cac39c87050d1e 0xbc40298519000a)) (q (w 0x12c425b8a2b06f2 0x2b8c0a681170536 0x26d426f81f50992 0x400682590156) (w 0x53c0db40058056 0xbc4f08383115a 0x1419684d110ce 0x6ea002c0010056))) (q (q (w 0xf2003c0fd0fb6 0x2e385868b00be 0x1c2c005805f0b2d 0x460578aea8017) (w 0x30a00ac4470305 0x129c3724021834a 0x27c08e8083115e 0x96199829d099e)) (q (w 0x14dc4f884b90231 0x9bc0e7810d0a72 0x63408180df0caa 0x1c143478223054e) (w 0x2b8c012872b0e72 0x14010801709be 0x964015800d0002 0x20c08e80d2804b))))))) (q (q (q (q (q (q (w 0xcb42678139013e 0x1a016c02b004a 0x1a3c08186550802 0x3457187390e0a) (w 0x19c2003c0010056 0x1a3c11180358222 0x2b8c57587390e0a 0x1c00b805108b2)) (q (w 0x412c80a3005a 0x184a003c025000a 0x1ce43828223054e 0x1fa41bf842d023e) (w 0x23644408a8906ae 0x123c000802b000e 0x16012832d000a 0x17a003c43708f5))) (q (q (w 0x179c003802595c6 0x10dc1c08419100e 0x438587190e12 0x1d6c48c886a805b) (w 0x1c349403d8d46 0x17fc27080130d2a 0x16842b185ed0ac2 0xf415382890b46)) (q (w 0x5c01682230002 0xa6c11c8ae304b2 0x344da814d03ea 0x1e002802b0002) (w 0x4e35186490eb5 0x9c401ec5f10201 0x1aec2fb80df008a 0x96400b874f0d26)))) (q (q (q (w 0x21c020c2a70446 0x2a43a64051854e 0x5c00980510d2a 0x146247822304b2) (w 0xb4000800715c6 0x1412c80170646 0x10644058288800f 0x21ac0968735054e)) (q (w 0x150202ec3810446 0x5a402486010e6a 0x1740fa84cb091e 0x88c57281250702) (w 0xc8c016800715c6 0x5c01580050002 0x1f144f7400784b2 0x17c42f3857d106e))) (q (q (w 0x184024c0d908f6 0x438c870b086e 0x128400b87090702 0x9412c800d0056) (w 0x2b940a4816880bb 0x88c571801300a2 0x133c24781f500ba 0x128400b80070992)) (q (w 0x14015800d04b2 0x5aa003c00109be 0x1a8c3ad80d90702 0x1ce40b2812a80bb) (w 0x17e00087050e56 0x1a3a034c007000a 0x39c034407995c6 0x1ac0764007800e))))) (q (q (q (q (w 0x41403683db0802 0x340158259093e 0x1d6c020874c80d3 0x10405486468083) (w 0x9643148069002e 0x1c09c86310446 0x7945718001000a 0x17a003c0070272)) (q (w 0x16002800701ce 0x36409a81870d05 0x1e09586a300b2 0x3642a180450c41) (w 0x1d743b48695054e 0x10c40058223000e 0x2b8c0e08083002e 0xccc26c809f0942))) (q (q (w 0x3401582590076 0x1e00289610002 0x122005c0690c51 0x5c1c0802d0646) (w 0x4e457184a10d16 0x1c643848631086e 0x3401582590e16 0x2a016c0070002)) (q (w 0xac08288d115b2 0x2e0168007001a 0x160436d83e10111 0x6cc096824f01b2) (w 0x1d6c00986a30702 0x102009c2230ef6 0x96400b82230152 0x1cd41c080b68083)))) (q (q (q (w 0x4c15380410d26 0x96400b800512c2 0x1c005802d00a2 0x10434a40138002) (w 0x1c00080130ed2 0x1e571800b005a 0x50c19c84d90041 0x100407e87db0382)) (q (w 0x2b8c34781030caa 0x1c382873912c2 0xac0068001000a 0x1acc022803c8017) (w 0x37c13880d90e5a 0x5c03c8223054e 0x1cac39c82590016 0x17c00080070e0a))) (q (q (w 0x440e04007800e 0xccc01d809f15c6 0x2e00380050056 0x2c008c0e7000d) (w 0x12a4547809c8017 0x20840e980b7091e 0x4e456c82a7039e 0x144c09287350702)) (q (w 0x6344b080bd15ca 0x4e57181930866 0x364067816d1041 0x2f4289869515b2) (w 0xa9c571802512c2 0x9411180130ed2 0x14000800d0056 0x16008800b000e)))))) (q (q (q (q (q (w 0x48c27e880f0cdd 0x9bc1398651153a 0xd643184007801a 0x6c06c8007059a) (w 0x1c241c080010e32 0x1416d801700b6 0x18412c802b001a 0xc8c09d8646800f)) (q (w 0xb6c00b800100ba 0xac006800500b6 0x48c33a400b84b2 0x4605481110cb2) (w 0xe0409180f30ccd 0x2fc00886930c96 0x16c16d80170016 0x964015800d000a))) (q (q (w 0x22c57180070446 0x13a003c00d000a 0x83c243825500ae 0x1ce2005c45106ee) (w 0x9cc51880c91182 0xfe407f80f1152e 0x2c0d0845113a6 0x5844e884828023)) (q (w 0x2c0d180111246 0x2664061400b88a2 0x1f6c35a81430146 0x11cc1fc820b01fa) (w 0x4401a80168023 0x2c39c868f0206 0xac12c87050446 0x1c0028001001a)))) (q (q (q (w 0x4600387048017 0x27dc31a8431007d 0x167420685a90c32 0x1a3c08182cb0caa) (w 0x4411187290e72 0x1c00680050002 0x1d1a000cae30016 0x31c31a8037044a)) (q (w 0x26405887290d1e 0x1c006800504b2 0x657180010302 0x9ec190813100a5) (w 0x2afc54b800f015a 0x254055814102be 0x34002c2350926 0x1e015800104b2))) (q (q (w 0xcb42688031005d 0x31421881828017 0x14c0ad8a97072e 0x1cac39c82a70016) (w 0x1c1424980270286 0x8d450e82dd000e 0x9640158001001a 0x1ce414b87a28017)) (q (w 0x8d400580e50e52 0x1c1416e8259001a 0xac0008a1d000e 0x1dc382400795c6) (w 0x29542ca88450e72 0x74c571826f143a 0x14c25c8a2b0a72 0x7c1dc832d04b6))))) (q (q (q (q (w 0x32c05584fd002e 0x1c0238023004e 0xac0068493046a 0x2872003c00104b2) (w 0x3400080050172 0x2b8c00382590056 0x11441bb80428017 0x2b8c1dc80f7065a)) (q (w 0x124c0a0800b008e 0x400380050302 0x612c802b001a 0xc8c09b40078efe) (w 0x36571869c8017 0xe00080070006 0x234434e80db0cc1 0x2540f880e100d6))) (q (q (w 0x1652007c1d10e66 0x88c4bb80df0096 0x56400586408023 0x1ccc13487550702) (w 0x3c00b804d0d3a 0x1c38982230006 0x1982005c00104b2 0x9bc00582730052)) (q (w 0x14ec3b786c50022 0xc00780170a46 0x96400387130446 0x2e57180010d3a) (w 0x240c680650ec5 0x40058ae30d3a 0x17c408d810a8017 0x1dbc3b180450abe)))) (q (q (q (w 0xa9c06f82710d8a 0x48c33040118446 0x134088867d0022 0x240078103002e) (w 0x1ccc00382590d3a 0x1c4c111800b0f16 0x22005cae30002 0x1c4399869d00c6)) (q (w 0x40058ae3001f 0x41c12488b48017 0x2c000825910a6 0x4e00087128023) (w 0x234417e83490941 0x15241a68136803f 0x2b642e381eb1362 0x4424a85090c82))) (q (q (w 0x127a010c00b0002 0x111403340238802 0x5c06c89970b2e 0xa9453186610046) (w 0x19f43b786c50242 0x4c12c87330042 0xc0008011092a 0x1fa010c0010ec6)) (q (w 0x84006402581c6 0x3600080710002 0x43c482ef0ec5 0x1ccc0038001113e) (w 0x8600080710002 0x1154203838b131d 0x1e2a013c07f0a16 0x1d52014c00d0002)))))))) (q (q (q (q (q (w 0x1a7413980cd1396 0x128400f8661014a 0x190200fc7330046 0x3439980b5004e) (w 0xa400f801701b2 0x2c0098021000e 0x1902011c2590002 0x1ccc011826f004a)) (q (w 0x40058021000e 0x298407a80388047 0x209c0c14025854e 0x92013c2a70002) (w 0x8c161866104e6 0x5c00680d9004e 0x840038029003e 0x964000800b0026))) (q (q (w 0x561538014801b 0x2c0068ae31439 0x1c40008763000e 0x4b43aa40078002) (w 0x10b40f782f112d2 0x14440ab862913e2 0x83424a8ae30346 0x69c09d8732801b)) (q (w 0xd4c1a68081001a 0x5c0398191086a 0xfe4204840d02c2 0x125423f8ae307b6) (w 0x96400180110a12 0x1c009800b0002 0x64176845c801b 0x48c05a826f01c6)))) (q (q (q (w 0x1ccc00d878b081a 0xd1c32040118efe 0x400380030e66 0x6408480b48033) (w 0xb6c00b804d0022 0x96434e87330efe 0x3400380130016 0x3c57180030002)) (q (w 0x1a22000cae30002 0x2b8c0048001153e 0x2a7c00086f88007 0x19b400a8700800f) (w 0x20c1f680550136 0xccc04f86690666 0x4a2005c6fb0de6 0x3613f89d900ea))) (q (q (w 0x258444e84a91041 0x14cc494800d076a 0x171c02985150a6e 0xe0431786890272) (w 0x1bc437d86b7002e 0x1ba4344800b093e 0x4001800701ae 0x36006801c801f)) (q (w 0x8c40008669001d 0x1ba4379800b0de2 0x2b8c54f80070002 0x1400086fa8017) (w 0x2a7c00180070016 0x1172001c001022a 0x1cc0068ab30a2a 0x35c00d86e912fa))))) (q (q (w 0x1bc41c086890012 0xe940378033008e 0x40018007024e 0x94421f810e800b) (w 0x1bc406b80050e02 0x1a240198009008e 0xe94037866d0dd2 0x40018007024e)) (w 0x2a7c00086fb15c6 0x1bb2001c001022a 0x24e454f80030002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h97 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u56 (R u55 (R u24 Z2863 24) 55) 56)
  have u52 := (R u56 (R u55 (R u24 Z2866 24) 55) 56)
  have u40 := (R u56 (R u55 (R u24 Z2869 24) 55) 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1069,Z2259,Z3840⟩,⟨Z341,Z1440,Z2479,Z3959⟩,⟨Z593,Z1791,Z2972,Z4049⟩,⟨Z777,Z2076,Z3491,(R Z4155 u51 51)⟩⟩,⟨⟨(R u65 Z125 65),Z1247,Z2307,Z3879⟩,⟨(R Z404 u88 88),Z1500,(R u98 (R u82 Z2583 82) 98),Z3979⟩,⟨Z621,Z1850,Z3017,Z4085⟩,⟨Z816,(R Z2116 u97 97),Z3593,Z816⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1303 18),Z2341,(R (R Z3913 u8 8) u53 53)⟩,⟨Z489,(R Z1550 u96 96),Z2732,(R Z4005 u51 51)⟩,⟨Z660,(R Z1903 u97 97),(R (R Z3200 u61 61) u64 64),Z4117⟩,⟨(R u82 Z902 82),(R (R Z2191 u47 47) u59 59),Z3651,(R u82 Z902 82)⟩⟩,⟨⟨Z247,(R (R Z1367 u31 31) u59 59),Z2369,(R Z3935 u53 53)⟩,⟨Z543,(R u34 (R Z1729 u2 2) 34),Z2912,(R (R Z4029 u23 23) u53 53)⟩,⟨Z718,(R (R Z2005 u111 111) u119 119),Z3333,(R Z4135 u51 51)⟩,⟨Z963,Z2228,Z3741,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2266,Z3849⟩,⟨Z346,(R (R Z1469 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3964⟩,⟨Z600,(R Z1796 u97 97),Z2992,Z4055⟩,⟨(R u32 Z783 32),Z2094,Z3505,(R Z4160 u53 53)⟩⟩,⟨⟨(R u65 Z129 65),Z1268,(R Z2324 u111 111),(R Z3897 u8 8)⟩,⟨(R u1 Z417 1),Z1510,Z2624,Z3983⟩,⟨Z632,Z1881,(R (R (R Z3093 u52 52) u59 59) u64 64),(R Z4104 u39 39)⟩,⟨(R Z826 u96 96),(R u98 Z2145 98),Z3614,(R Z826 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2355,Z3918⟩,⟨Z512,(R u127 (R u95 Z1597 95) 127),(R (R Z2747 u119 119) u125 125),Z4012⟩,⟨Z668,(R u98 Z1932 98),(R (R Z3224 u125 125) u128 128),Z4122⟩,⟨(R u82 Z909 82),Z2198,Z3670,(R u82 Z909 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1372 95),Z2375,Z3942⟩,⟨Z551,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z4034⟩,⟨Z722,(R (R Z2010 u111 111) u119 119),Z3385,Z4140⟩,⟨(R u82 Z998 82),Z2233,Z3759,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1126 u88 88),Z2271,Z3860⟩,⟨Z383,(R u95 Z1474 95),(R (R Z2511 u51 51) u53 53),Z3970⟩,⟨Z608,(R u98 Z1828 98),Z2998,(R Z4059 u51 51)⟩,⟨(R u32 Z793 32),Z2102,Z3553,Z4167⟩⟩,⟨⟨Z173,Z1282,Z2329,(R Z3902 u8 8)⟩,⟨(R u65 Z443 65),Z1534,(R (R Z2642 u119 119) u123 123),Z3991⟩,⟨Z646,Z1888,Z3111,(R (R Z4108 u39 39) u51 51)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3619,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1329 82),Z2359,Z3924⟩,⟨Z522,(R u32 (R u24 Z1617 24) 32),(R Z2751 u125 125),(R Z4020 u23 23)⟩,⟨Z685,(R u98 Z1942 98),(R Z3228 u125 125),Z4126⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2217 u111 111) u123 123),Z3718,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z329,(R u32 Z1395 32),Z2381,(R Z3949 u39 39)⟩,⟨Z558,Z1746,Z2948,Z4040⟩,⟨(R (R Z747 u31 31) u47 47),Z2044,Z3452,(R Z4144 u53 53)⟩,⟨(R u82 Z1011 82),Z2250,Z3764,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u95 Z1172 95),(R (R Z2297 u47 47) u61 61),Z3873⟩,⟨(R Z400 u88 88),(R u95 Z1484 95),(R Z2539 u97 97),Z3974⟩,⟨Z615,(R u98 Z1838 98),Z3007,Z4064⟩,⟨Z808,(R Z2111 u97 97),Z3578,Z808⟩⟩,⟨⟨(R Z188 u66 66),Z1288,Z2333,(R Z3908 u8 8)⟩,⟨(R u65 Z450 65),Z1546,Z2681,Z3996⟩,⟨Z653,Z1898,(R (R Z3122 u123 123) u128 128),(R Z4113 u39 39)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2163 98),Z3637,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,Z2364,Z3930⟩,⟨Z531,(R u34 (R u1 Z1666 1) 34),Z2789,(R Z4025 u23 23)⟩,⟨Z702,(R u98 Z1949 98),Z3321,Z4131⟩,⟨Z952,(R (R Z2222 u111 111) u123 123),Z3733,Z952⟩⟩,⟨⟨Z333,(R u32 Z1407 32),(R (R Z2458 u47 47) u64 64),Z3954⟩,⟨Z564,Z1780,(R (R Z2961 u123 123) u125 125),(R Z4044 u51 51)⟩,⟨(R u95 Z758 95),(R Z2058 u120 120),Z3463,Z4150⟩,⟨Z1053,Z2255,Z3823,Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1070,Z2261,Z3841⟩,⟨Z342,(R Z1441 u96 96),(R (R Z2482 u111 111) u128 128),Z3960⟩,⟨Z594,Z1792,Z2989,Z4051⟩,⟨Z778,Z2086,Z3493,(R Z4156 u51 51)⟩⟩,⟨⟨(R u65 Z126 65),Z1248,Z2311,Z3881⟩,⟨(R Z405 u88 88),(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3980⟩,⟨Z622,Z1852,Z3071,(R Z4091 u51 51)⟩,⟨Z818,Z2117,Z3595,Z818⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1305 18),Z2343,(R Z3915 u8 8)⟩,⟨Z497,(R u127 (R u95 Z1592 95) 127),Z2733,(R Z4006 u51 51)⟩,⟨Z664,Z1905,(R (R (R Z3201 u54 54) u61 61) u64 64),(R Z4118 u51 51)⟩,⟨(R u82 Z903 82),(R (R Z2193 u47 47) u59 59),Z3661,(R u82 Z903 82)⟩⟩,⟨⟨Z275,(R u95 Z1368 95),Z2370,Z3937⟩,⟨Z544,(R u98 Z1735 98),Z2922,(R Z4031 u23 23)⟩,⟨Z719,(R Z2006 u111 111),Z3337,(R Z4136 u53 53)⟩,⟨Z964,Z2229,Z3746,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1119 82),Z2267,Z3854⟩,⟨Z347,(R (R Z1470 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3965⟩,⟨Z601,Z1799,Z2994,Z4056⟩,⟨Z784,Z2096,Z3521,(R Z4161 u53 53)⟩⟩,⟨⟨(R u65 Z130 65),Z1271,(R (R Z2325 u111 111) u125 125),(R Z3899 u8 8)⟩,⟨(R u1 Z426 1),(R u32 Z1513 32),Z2630,Z3984⟩,⟨Z633,Z1882,(R (R Z3094 u59 59) u64 64),(R Z4105 u39 39)⟩,⟨(R Z827 u96 96),(R u98 Z2148 98),Z3615,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),Z2356,Z3919⟩,⟨Z513,(R u127 (R u95 Z1598 95) 127),(R (R Z2748 u119 119) u125 125),Z4014⟩,⟨Z670,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z4123⟩,⟨(R u82 Z910 82),Z2200,Z3671,(R u82 Z910 82)⟩⟩,⟨⟨Z300,(R u95 Z1379 95),Z2376,(R Z3943 u23 23)⟩,⟨Z554,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨Z723,Z2039,Z3412,(R Z4141 u51 51)⟩,⟨(R u82 Z999 82),Z2235,Z3760,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1166 95),Z2273,Z3861⟩,⟨Z384,(R u95 Z1475 95),Z2525,Z3971⟩,⟨Z612,(R u98 Z1829 98),Z3001,(R Z4060 u53 53)⟩,⟨(R u32 Z796 32),Z2103,Z3572,(R u32 Z796 32)⟩⟩,⟨⟨Z176,Z1283,Z2330,(R Z3904 u8 8)⟩,⟨(R u65 Z446 65),Z1535,(R Z2644 u123 123),(R Z3993 u39 39)⟩,⟨Z648,Z1892,(R (R Z3118 u123 123) u128 128),(R (R Z4109 u39 39) u53 53)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3620,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2361,Z3926⟩,⟨Z524,(R u32 (R u24 Z1620 24) 32),(R (R Z2752 u119 119) u125 125),(R (R Z4022 u23 23) u39 39)⟩,⟨Z694,(R u98 Z1943 98),(R Z3229 u128 128),(R Z4127 u51 51)⟩,⟨Z917,(R Z2218 u111 111),Z3719,Z917⟩⟩,⟨⟨Z330,(R u32 Z1400 32),Z2435,Z3950⟩,⟨Z559,(R (R Z1769 u39 39) u51 51),Z2958,Z4041⟩,⟨(R (R Z748 u31 31) u47 47),Z2046,Z3456,Z4147⟩,⟨(R u82 Z1012 82),Z2252,Z3765,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1178 u88 88) u119 119),(R (R Z2299 u47 47) u61 61),Z3874⟩,⟨Z401,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),(R Z3975 u51 51)⟩,⟨Z616,(R u98 Z1839 98),Z3010,(R Z4079 u39 39)⟩,⟨Z810,(R Z2112 u97 97),Z3579,Z810⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),Z2335,(R Z3909 u8 8)⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z2682,Z3997⟩,⟨Z654,(R Z1899 u97 97),Z3177,Z4114⟩,⟨(R u82 (R u65 Z866 65) 82),Z2166,Z3639,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),Z2365,Z3931⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),(R Z2800 u120 120),(R Z4026 u23 23)⟩,⟨Z703,(R u98 Z1950 98),Z3325,Z4132⟩,⟨Z953,Z2223,Z3735,Z953⟩⟩,⟨⟨Z334,(R u32 Z1413 32),(R (R (R Z2459 u40 40) u47 47) u64 64),(R Z3955 u51 51)⟩,⟨Z565,Z1781,(R (R Z2964 u123 123) u125 125),(R Z4045 u53 53)⟩,⟨(R u95 Z764 95),(R Z2060 u120 120),Z3465,Z4151⟩,⟨Z1059,Z2256,Z3833,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1074,Z2262,Z3847⟩,⟨Z344,(R Z1442 u96 96),(R Z2483 u111 111),Z3962⟩,⟨Z597,(R Z1794 u97 97),Z2990,(R Z4053 u39 39)⟩,⟨(R u32 Z780 32),Z2091,Z3496,(R Z4157 u51 51)⟩⟩,⟨⟨(R u65 Z127 65),Z1259,Z2320,(R Z3895 u8 8)⟩,⟨Z406,(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),(R Z3981 u23 23)⟩,⟨Z628,(R (R Z1875 u39 39) u53 53),Z3087,(R Z4093 u53 53)⟩,⟨Z821,(R u34 Z2125 34),Z3596,Z821⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),Z2344,(R Z3916 u8 8)⟩,⟨Z498,(R u127 (R u95 Z1594 95) 127),Z2736,(R Z4007 u53 53)⟩,⟨Z665,(R u34 Z1910 34),Z3220,(R Z4119 u53 53)⟩,⟨(R u82 Z906 82),(R (R Z2195 u47 47) u59 59),Z3665,(R u82 Z906 82)⟩⟩,⟨⟨Z287,Z1369,Z2371,Z3938⟩,⟨Z545,(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R Z4032 u23 23)⟩,⟨Z720,(R (R Z2008 u111 111) u119 119),Z3339,Z4138⟩,⟨Z967,Z2230,Z3756,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1120 82),Z2268,Z3858⟩,⟨Z350,(R (R Z1471 u31 31) u61 61),(R Z2487 u128 128),Z3967⟩,⟨Z604,(R u98 Z1826 98),Z2995,Z4057⟩,⟨(R u32 Z787 32),Z2097,Z3524,Z4165⟩⟩,⟨⟨Z139,Z1277,(R (R Z2326 u111 111) u125 125),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u65 Z440 65),(R u32 Z1516 32),Z2636,Z3985⟩,⟨Z634,Z1886,(R (R (R Z3096 u52 52) u59 59) u64 64),(R Z4106 u39 39)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),Z3616,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),Z2357,(R Z3922 u23 23)⟩,⟨Z518,(R u127 (R u95 Z1599 95) 127),(R Z2749 u119 119),(R Z4017 u23 23)⟩,⟨Z671,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z4124⟩,⟨(R u82 Z912 82),Z2205,Z3697,(R u82 Z912 82)⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),Z1381,Z2377,Z3944⟩,⟨Z556,(R u98 Z1742 98),Z2946,(R Z4038 u39 39)⟩,⟨Z724,Z2041,Z3437,(R Z4142 u51 51)⟩,⟨(R u82 Z1000 82),Z2240,Z3762,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1167,Z2275,Z3863⟩,⟨Z388,Z1478,(R Z2537 u97 97),Z3972⟩,⟨Z613,(R u98 Z1836 98),Z3003,Z4062⟩,⟨Z805,Z2106,Z3574,Z805⟩⟩,⟨⟨Z184,Z1286,Z2331,(R (R Z3906 u8 8) u39 39)⟩,⟨(R u65 Z447 65),Z1536,(R (R Z2645 u119 119) u123 123),(R Z3994 u39 39)⟩,⟨Z651,Z1893,(R (R Z3119 u123 123) u128 128),(R Z4111 u39 39)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3632,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1334 82),Z2362,(R Z3928 u39 39)⟩,⟨Z529,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2787,(R Z4023 u23 23)⟩,⟨Z695,(R u98 Z1944 98),Z3317,(R Z4128 u53 53)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R (R Z2219 u111 111) u123 123),Z3722,(R (R (R Z940 u20 20) u23 23) u51 51)⟩⟩,⟨⟨Z331,(R u32 Z1401 32),Z2448,Z3951⟩,⟨Z561,Z1777,(R (R Z2959 u123 123) u125 125),Z4042⟩,⟨(R (R Z749 u31 31) u47 47),Z2052,Z3460,Z4148⟩,⟨Z1023,Z2253,Z3773,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R Z2300 u47 47) u61 61),Z3875⟩,⟨(R Z402 u88 88),(R u95 Z1487 95),(R u34 (R u18 Z2561 18) 34),(R Z3976 u53 53)⟩,⟨Z617,(R u98 Z1840 98),Z3015,Z4081⟩,⟨Z812,(R Z2114 u97 97),Z3589,Z812⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1297 18),Z2337,(R Z3911 u8 8)⟩,⟨(R Z483 u2 2),(R Z1548 u96 96),(R Z2696 u120 120),Z3998⟩,⟨Z657,(R Z1900 u97 97),(R (R (R Z3198 u54 54) u61 61) u64 64),Z4115⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2170,Z3641,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),Z2367,Z3933⟩,⟨Z539,(R u34 (R u1 Z1669 1) 34),(R Z2802 u120 120),(R Z4027 u23 23)⟩,⟨Z705,Z1985,Z3327,Z4133⟩,⟨Z961,Z2224,Z3737,Z961⟩⟩,⟨⟨Z335,Z1430,(R (R (R Z2460 u40 40) u47 47) u64 64),(R Z3956 u53 53)⟩,⟨Z588,Z1789,Z2965,Z4047⟩,⟨(R u95 Z767 95),(R Z2063 u120 120),Z3467,Z4152⟩,⟨Z1064,Z2257,Z3835,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1107 82),Z2265,Z3848⟩,⟨Z345,Z1447,(R (R Z2484 u111 111) u128 128),(R Z3963 u23 23)⟩,⟨Z599,(R Z1795 u97 97),Z2991,Z4054⟩,⟨Z781,Z2093,Z3498,(R Z4159 u53 53)⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R (R Z2323 u111 111) u125 125),(R Z3896 u8 8)⟩,⟨(R u1 Z411 1),(R u32 Z1504 32),Z2623,(R Z3982 u23 23)⟩,⟨Z630,Z1880,(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z4103 u39 39)⟩,⟨(R Z824 u96 96),(R u34 Z2131 34),Z3613,(R Z824 u96 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2345,(R Z3917 u8 8)⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1595 95) 127),Z2745,(R Z4008 u53 53)⟩,⟨Z667,(R (R Z1929 u40 40) u54 54),Z3222,Z4121⟩,⟨(R u82 Z907 82),(R (R Z2196 u47 47) u59 59),Z3666,(R u82 Z907 82)⟩⟩,⟨⟨Z288,Z1370,Z2374,Z3940⟩,⟨Z547,(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),(R Z4033 u23 23)⟩,⟨Z721,(R (R Z2009 u111 111) u119 119),Z3341,Z4139⟩,⟨Z969,Z2231,Z3758,Z969⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1121 82),Z2269,Z3859⟩,⟨Z351,(R (R Z1473 u31 31) u61 61),Z2488,(R Z3969 u39 39)⟩,⟨Z607,(R u98 Z1827 98),Z2997,Z4058⟩,⟨(R u32 Z789 32),Z2100,Z3525,Z4166⟩⟩,⟨⟨Z172,Z1280,(R (R Z2328 u111 111) u125 125),(R Z3901 u8 8)⟩,⟨(R u65 Z441 65),Z1532,(R (R Z2641 u119 119) u123 123),Z3986⟩,⟨Z645,Z1887,(R (R Z3097 u52 52) u64 64),(R Z4107 u39 39)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2152 98),Z3618,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),Z2358,Z3923⟩,⟨Z519,(R (R u95 Z1600 95) u96 96),(R (R Z2750 u119 119) u125 125),(R Z4018 u23 23)⟩,⟨Z674,(R u98 Z1938 98),(R (R Z3227 u125 125) u128 128),Z4125⟩,⟨(R u82 Z914 82),Z2211,Z3716,(R u82 Z914 82)⟩⟩,⟨⟨Z328,Z1394,Z2380,Z3945⟩,⟨Z557,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2947,Z4039⟩,⟨(R Z745 u31 31),Z2042,Z3439,(R Z4143 u53 53)⟩,⟨(R u82 Z1010 82),Z2242,Z3763,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1169 95),Z2276,Z3866⟩,⟨Z392,Z1479,(R Z2538 u97 97),Z3973⟩,⟨Z614,(R u98 Z1837 98),Z3004,Z4063⟩,⟨Z807,Z2109,Z3575,Z807⟩⟩,⟨⟨Z185,Z1287,Z2332,(R Z3907 u8 8)⟩,⟨(R u65 Z449 65),Z1545,(R (R Z2646 u119 119) u123 123),Z3995⟩,⟨Z652,Z1894,(R (R Z3120 u123 123) u128 128),(R Z4112 u39 39)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3635,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1337,Z2363,Z3929⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),Z2788,(R Z4024 u23 23)⟩,⟨Z700,(R u98 Z1948 98),Z3318,Z4130⟩,⟨Z950,(R (R Z2221 u111 111) u123 123),Z3724,Z950⟩⟩,⟨⟨Z332,Z1404,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3952⟩,⟨Z563,Z1778,(R (R Z2960 u123 123) u125 125),Z4043⟩,⟨(R (R Z750 u31 31) u47 47),Z2055,Z3462,Z4149⟩,⟨(R (R (R Z1046 u22 22) u23 23) u53 53),Z2254,Z3774,(R (R (R Z1046 u22 22) u23 23) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,(R (R Z2302 u47 47) u61 61),Z3876⟩,⟨(R Z403 u88 88),Z1490,(R u98 (R u82 Z2577 82) 98),Z3978⟩,⟨Z618,(R u98 Z1841 98),Z3016,Z4083⟩,⟨Z814,(R Z2115 u97 97),Z3591,Z814⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1299 18),Z2339,(R (R Z3912 u8 8) u51 51)⟩,⟨Z486,(R Z1549 u96 96),(R Z2699 u120 120),Z4000⟩,⟨Z659,(R Z1901 u97 97),(R (R (R Z3199 u54 54) u61 61) u64 64),Z4116⟩,⟨(R u82 Z901 82),Z2174,Z3642,(R u82 Z901 82)⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),Z2368,(R Z3934 u51 51)⟩,⟨Z542,(R u34 Z1719 34),(R Z2805 u120 120),(R (R Z4028 u23 23) u51 51)⟩,⟨Z715,Z1988,Z3328,Z4134⟩,⟨Z962,Z2226,Z3739,Z962⟩⟩,⟨⟨Z336,Z1436,Z2472,Z3958⟩,⟨Z590,Z1790,Z2966,Z4048⟩,⟨(R Z772 u111 111),Z2064,Z3488,(R (R Z4153 u51 51) u53 53)⟩,⟨Z1065,Z2258,Z3837,Z1065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
