import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2480456 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1630279) (lf 136905641320629) (lf 123159664394326)) (node (lf 12282175639) (lf 132505178595473) (lf 3342661) (lf 12282175639)) (node (lf 127005875298439) (lf 9150562459341049888920) (lf 133051108442136) (lf 127005875298439)) (node (lf 1499191) (lf 136905372803273) (lf 119858981978166) (lf 1499191))) (node (node (lf 13355835527) (lf 14027399367) (lf 136905641107641) (lf 131956428636256)) (node (lf 10268893333) (lf 120410819158163) (lf 3514795) (lf 10268893333)) (node (lf 8633859947400709554314) (lf 139103322218701) (lf 15704752234) (lf 8633859947400709554314)) (node (lf 136901614297269) (lf 1062978719843958954) (lf 12483076154) (lf 136901614297269))) (node (node (lf 13892706443) (lf 129206509461643) (lf 1135040162709586106) (lf 16913317990)) (node (lf 1581209) (lf 1540279456911474758) (lf 3383707) (lf 1581209)) (node (lf 62126769446959) (lf 1859683) (lf 15033720928) (lf 62126769446959)) (node (lf 9150418326558640242840) (lf 876623) (lf 131954281152576) (lf 9150418326558640242840))) (node (node (lf 14161436819) (lf 114363102478478) (lf 3227941) (lf 14161436819)) (node (lf 1417385) (lf 66526963769369) (lf 10470227992) (lf 1417385)) (node (lf 8855301943827497287824) (lf 6912794663) (lf 119858445107246) (lf 8855301943827497287824)) (node (lf 1630403) (lf 132506722107568) (lf 16107044931) (lf 1630403)))) (node (node (node (lf 1597575) (lf 127007486189767) (lf 136905641074869) (lf 131955757547606)) (node (lf 12282159251) (lf 132506252353737) (lf 3359055) (lf 12282159251)) (node (lf 11879653543) (lf 1558296054712647754) (lf 11678220334) (lf 11879653543)) (node (lf 1396146124410372118) (lf 9150666052578913616040) (lf 128655075131446) (lf 1396146124410372118))) (node (node (lf 13745036271623) (lf 15638077641) (lf 136905573990584) (lf 15436914790)) (node (lf 12416393353) (lf 8929188018558074372242) (lf 3359091) (lf 12416393353)) (node (lf 15906250925) (lf 139103053652125) (lf 2064540) (lf 15906250925)) (node (lf 101717107875993) (lf 139104396091597) (lf 133053390143546) (lf 101717107875993))) (node (node (lf 113811198697607) (lf 14027432139) (lf 139104664527069) (lf 16913350762)) (node (lf 12953297049) (lf 1540278906820018198) (lf 100065222246416) (lf 12953297049)) (node (lf 132503030849709) (lf 8929260084949279064226) (lf 15704809578) (lf 132503030849709)) (node (lf 12550824107) (lf 647215) (lf 13825065027) (lf 12550824107))) (node (node (lf 99516339658901) (lf 62128917192783) (lf 3506487) (lf 99516339658901)) (node (lf 1876141) (lf 123709622509769) (lf 102264782405656) (lf 1876141)) (node (lf 100617462112403) (lf 127558852821190) (lf 126455514972206) (lf 100617462112403)) (node (lf 630857) (lf 1666395641519685682) (lf 16644595832) (lf 630857)))) (node (node (node (lf 1335443) (lf 127007486173319) (lf 9298276040562678857908) (lf 123159932829786)) (node (lf 14429642887) (lf 8855378520966094717072) (lf 3490135) (lf 14429642887)) (node (lf 15637815465) (lf 120960977617098) (lf 1278019) (lf 15637815465)) (node (lf 101167352037526) (lf 130307900334283) (lf 16912924726) (lf 101167352037526))) (node (node (lf 13624270987) (lf 1663051) (lf 2072795) (lf 16242221170)) (node (lf 14765236372) (lf 14832804051) (lf 3309941) (lf 14765236372)) (node (lf 97318524510351) (lf 53332555800657) (lf 12482723875) (lf 97318524510351)) (node (lf 136902151184565) (lf 8855504637150434525356) (lf 13087801408) (lf 136902151184565))) (node (node (lf 44533509398537) (lf 15906513101) (lf 3326211) (lf 136355683172466)) (node (lf 1368227) (lf 118761685926086) (lf 113259361976336) (lf 1368227)) (node (lf 132504104607919) (lf 958565) (lf 2064547) (lf 132504104607919)) (node (lf 175926222979120) (lf 7583965233) (lf 14631329882) (lf 175926222979120))) (node (node (lf 1237015) (lf 53331750363153) (lf 3375425) (lf 1237015)) (node (lf 56628540203047) (lf 136903762043033) (lf 113259898847256) (lf 56628540203047)) (node (lf 8929061900174174208146) (lf 127008761233574) (lf 136351119769646) (lf 8929061900174174208146)) (node (lf 1745091) (lf 16309313747) (lf 123159127523406) (lf 1745091)))) (node (node (node (lf 4764917767) (lf 8486466154191170060422) (lf 1693419988130136120) (lf 16913219674)) (node (lf 1253401) (lf 120410953392339) (lf 3318163) (lf 1253401)) (node (lf 129204361732267) (lf 139103322218715) (lf 14631010394) (lf 129204361732267)) (node (lf 66524816023607) (lf 130307900137643) (lf 113262180548666) (lf 66524816023607))) (node (node (lf 11745239183) (lf 129206509478091) (lf 1990843) (lf 128658296356966)) (node (lf 1286289) (lf 16443449557) (lf 3539321) (lf 1286289)) (node (lf 96768768655502) (lf 193520556802128) (lf 1597603) (lf 96768768655502)) (node (lf 136901614182553) (lf 925799) (lf 123158187999296) (lf 136901614182553))) (node (node (lf 188435) (lf 114912858300615) (lf 3490073) (lf 188435)) (node (lf 19596607522) (lf 1777753) (lf 131951059927056) (lf 19596607522)) (node (lf 132504104607913) (lf 2007269) (lf 11677491246) (lf 132504104607913)) (node (lf 581699) (lf 132506789224625) (lf 15435874371) (lf 581699))) (node (node (lf 47832446984199) (lf 123709085573321) (lf 3547567) (lf 47832446984199)) (node (lf 127005875314855) (lf 136904298930329) (lf 15369175064) (lf 127005875314855)) (node (lf 12416622741) (lf 132506789404873) (lf 12214362166) (lf 12416622741)) (node (lf 1745101) (lf 66528306159701) (lf 131955220676686) (lf 1745101))))) (node (node (node (node (lf 1138823) (lf 56630687948871) (lf 134706483601589) (lf 15369683030)) (node (lf 14429659287) (lf 132506252353741) (lf 3162439) (lf 14429659287)) (node (lf 6715398561535624495238) (lf 9150593986187708924056) (lf 136349643374616) (lf 6715398561535624495238)) (node (lf 1396146674501828646) (lf 136905372803241) (lf 123157516910646) (lf 1396146674501828646))) (node (node (lf 11208417415) (lf 14564270279) (lf 136904835801273) (lf 133055940280416)) (node (lf 12416393367) (lf 133604958691475) (lf 3539297) (lf 12416393367)) (node (lf 8633913990596238000266) (lf 123709890863261) (lf 16107405424) (lf 8633913990596238000266)) (node (lf 106115288719529) (lf 139104396091627) (lf 126456320278586) (lf 106115288719529))) (node (node (lf 113811198697611) (lf 8634058124478226456770) (lf 16980549869) (lf 131957099724906)) (node (lf 1843353) (lf 12617969311018801217558) (lf 83572547584016) (lf 1843353)) (node (lf 62125695688721) (lf 63229100089443) (lf 1876131) (lf 62125695688721)) (node (lf 9150449853405433495704) (lf 876591) (lf 133053792796736) (lf 9150449853405433495704))) (node (node (lf 945853788350218387) (lf 114363102445710) (lf 3162407) (lf 945853788350218387)) (node (lf 1482921) (lf 123709622509781) (lf 10939990040) (lf 1482921)) (node (lf 8855301943827363070096) (lf 128108608643239) (lf 123156980039726) (lf 8855301943827363070096)) (node (lf 1663171) (lf 1085497268139327664) (lf 16107724912) (lf 1663171)))) (node (node (node (lf 1204363) (lf 127008023060679) (lf 139104664330421) (lf 133055269191766)) (node (lf 14429642899) (lf 123709085524113) (lf 3359063) (lf 14429642899)) (node (lf 12416524455) (lf 121510733439179) (lf 12215091254) (lf 12416524455)) (node (lf 101717107859607) (lf 1925227) (lf 131953610063926) (lf 101717107859607))) (node (node (lf 756688309946753158) (lf 15638143177) (lf 136904768684216) (lf 15704342629)) (node (lf 14564139161) (lf 8929206032956583854226) (lf 3391859) (lf 14564139161)) (node (lf 1433647) (lf 9298167940976811344076) (lf 11677319203) (lf 1433647)) (node (lf 136901614297257) (lf 139104396091565) (lf 136351925076026) (lf 136901614297257))) (node (node (lf 13892968591) (lf 14832738507) (lf 139104597410012) (lf 133057014022256)) (node (lf 15100780697) (lf 119311441748119) (lf 105562780467216) (lf 15100780697)) (node (lf 106114751783081) (lf 8929278099347788546210) (lf 16107462768) (lf 106114751783081)) (node (lf 12550815914) (lf 1974385) (lf 13826023502) (lf 12550815914))) (node (node (lf 117108525703317) (lf 53331750412305) (lf 3522871) (lf 117108525703317)) (node (lf 1876149) (lf 136904298930391) (lf 105563317338136) (lf 1876149)) (node (lf 133602945179827) (lf 127558852821158) (lf 128654538260526) (lf 133602945179827)) (node (lf 11953940565911115726914) (lf 1666395090623021106) (lf 2064451) (lf 11953940565911115726914)))) (node (node (node (lf 1597587) (lf 127008023044231) (lf 2039929) (lf 126458467762266)) (node (lf 14429905047) (lf 8855446076609772716176) (lf 3539287) (lf 14429905047)) (node (lf 15637881001) (lf 1810525) (lf 1597596) (lf 15637881001)) (node (lf 100617260679318) (lf 130307900334251) (lf 105565599039546) (lf 100617260679318))) (node (node (lf 13624500363) (lf 58829979639883) (lf 2072763) (lf 16644874360)) (node (lf 1237135) (lf 16443416787) (lf 3375481) (lf 1237135)) (node (lf 97318524477583) (lf 1585320401323098192) (lf 12483584058) (lf 97318524477583)) (node (lf 136901614280857) (lf 9298226494919463764140) (lf 113262583201856) (lf 136901614280857))) (node (node (lf 9731956873) (lf 15906611405) (lf 3514795) (lf 16913416306)) (node (lf 1400995) (lf 118761685926038) (lf 117657408552976) (lf 1400995)) (node (lf 132503030849681) (lf 1876195) (lf 100067235512366) (lf 132503030849681)) (node (lf 12953526449) (lf 132507057856721) (lf 15033172035) (lf 12953526449))) (node (node (lf 47830433718279) (lf 62128917192721) (lf 3440961) (lf 47830433718279)) (node (lf 10847144907794593103878) (lf 136904298930389) (lf 117657945423896) (lf 10847144907794593103878)) (node (lf 8929061901273685835922) (lf 1908841) (lf 16912859182) (lf 8929061901273685835922)) (node (lf 1679561) (lf 16309313715) (lf 15369617486) (lf 1679561)))) (node (node (node (lf 9597689991) (lf 7047028807) (lf 1693419987324829752) (lf 15369764960)) (node (lf 10330573011789929414664) (lf 133605092925651) (lf 3375457) (lf 10330573011789929414664)) (node (lf 102816082649227) (lf 121510733455517) (lf 15033663584) (lf 102816082649227)) (node (lf 66524279136281) (lf 15772442827) (lf 117660227125306) (lf 66524279136281))) (node (node (lf 13892722831) (lf 113813212455051) (lf 1925339) (lf 131956831289446)) (node (lf 1581213) (lf 14564368533) (lf 3187075) (lf 1581213)) (node (lf 96218677297294) (lf 193520556769360) (lf 13825761358) (lf 96218677297294)) (node (lf 7084382990303170461848) (lf 925775) (lf 15369502784) (lf 7084382990303170461848))) (node (node (lf 14161191059) (lf 114912858300559) (lf 3522841) (lf 14161191059)) (node (lf 1384611) (lf 66526963769431) (lf 133050571571216) (lf 1384611)) (node (lf 132503030800529) (lf 1892455) (lf 13087653934) (lf 132503030800529)) (node (lf 614467) (lf 132506990739664) (lf 15436636262) (lf 614467))) (node (node (lf 10268893331) (lf 132505178595529) (lf 3178821) (lf 10268893331)) (node (lf 100617059360903) (lf 136903761928345) (lf 126454038577176) (lf 100617059360903)) (node (lf 16443187381) (lf 132506789404841) (lf 13087719478) (lf 16443187381)) (node (lf 1876173) (lf 1675403390463279188) (lf 133054732320846) (lf 1876173))))) (node (node (node (node (lf 1204359) (lf 98531217785703672605851654) (lf 139104933028053) (lf 126458199326806)) (node (lf 118207768879239) (lf 123709085556881) (lf 3342663) (lf 118207768879239)) (node (lf 8486285992611741450374) (lf 1794139) (lf 16912678936) (lf 8486285992611741450374)) (node (lf 1396146674501828630) (lf 8855486620552901755048) (lf 15369420854) (lf 1396146674501828630))) (node (node (lf 13355901063) (lf 15638012103) (lf 136905574121688) (lf 136354475212896)) (node (lf 14563877015) (lf 133605092909203) (lf 3211625) (lf 14563877015)) (node (lf 11879686315) (lf 139103322218653) (lf 16241623154) (lf 11879686315)) (node (lf 106115288719513) (lf 132507057873101) (lf 128655343566906) (lf 106115288719513))) (node (node (lf 11745222791) (lf 8634058123378647646346) (lf 16980549853) (lf 133056611369066)) (node (lf 1843345) (lf 1540279456911474710) (lf 10939924496) (lf 1843345)) (node (lf 62126769446929) (lf 133606435250403) (lf 15436374118) (lf 62126769446929)) (node (lf 9150449853405299277976) (lf 843855) (lf 136352327729216) (lf 9150449853405299277976))) (node (node (lf 1220629) (lf 113813011087502) (lf 3211559) (lf 1220629)) (node (lf 1876137) (lf 136903762043093) (lf 95667712540696) (lf 1876137)) (node (lf 1466419) (lf 128108608413863) (lf 11677769774) (lf 1466419)) (node (lf 1728707) (lf 1990771) (lf 16241942642) (lf 1728707)))) (node (node (node (lf 1335435) (lf 127008023109831) (lf 9150688575524852891828) (lf 136353804124246)) (node (lf 118209782145171) (lf 132505178546321) (lf 3408215) (lf 118209782145171)) (node (lf 15637749927) (lf 14832853195) (lf 12483526714) (lf 15637749927)) (node (lf 101167352135846) (lf 7181459531) (lf 133053121708086) (lf 101167352135846))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 2072819) (lf 15705350250)) (node (lf 7969822186296669536392) (lf 8929206034056095482002) (lf 3506547) (lf 7969822186296669536392)) (node (lf 3288719399) (lf 8265136760400524181660) (lf 11678277678) (lf 3288719399)) (node (lf 136901614297241) (lf 132507057627309) (lf 16912957498) (lf 136901614297241))) (node (node (lf 7600842263877932630150) (lf 15906480331) (lf 3162371) (lf 136355548954736)) (node (lf 1008911880117485712) (lf 119311441649815) (lf 9664225296) (lf 1008911880117485712)) (node (lf 132503030849705) (lf 827491) (lf 16241680498) (lf 132503030849705)) (node (lf 2588730) (lf 7584161873) (lf 14362001475) (lf 2588730))) (node (node (lf 117110136348821) (lf 62127843434513) (lf 3244349) (lf 117110136348821)) (node (lf 1026919682631073954) (lf 136903762043081) (lf 10201096216) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 1044962122311188646) (lf 131953073193006) (lf 133602945163411)) (node (lf 1646787) (lf 16443662563) (lf 2064579) (lf 1646787)))) (node (node (node (lf 873787397950750854) (lf 8486466157489772093634) (lf 1693419988130267224) (lf 128657491050586)) (node (lf 118209782145159) (lf 1728595) (lf 3359067) (lf 118209782145159)) (node (lf 15637749897) (lf 53332555817045) (lf 13825704014) (lf 15637749897)) (node (lf 1515577) (lf 15906726091) (lf 12482797626) (lf 1515577))) (node (node (lf 1171471) (lf 12175328513094859710530) (lf 1990891) (lf 2064485)) (node (lf 1228942) (lf 14295916693) (lf 3424633) (lf 1228942)) (node (lf 96768768688294) (lf 1585320401323098192) (lf 12886237248) (lf 96768768688294)) (node (lf 136902151184553) (lf 9298240007367613317292) (lf 117660629778496) (lf 136902151184553))) (node (node (lf 14026940559) (lf 1695823) (lf 3547567) (lf 16913465464)) (node (lf 1466531) (lf 118761685827734) (lf 123154966773776) (lf 1466531)) (node (lf 132504104607917) (lf 1908965) (lf 102266258800686) (lf 132504104607917)) (node (lf 12953518256) (lf 132507057856689) (lf 15033983072) (lf 12953518256))) (node (node (lf 47832447000599) (lf 123709085573325) (lf 3506497) (lf 47832447000599)) (node (lf 100617059377319) (lf 136903762026649) (lf 119856968712216) (lf 100617059377319)) (node (lf 12416622771) (lf 13282160193960349040712) (lf 102266795671606) (lf 12416622771)) (node (lf 1745097) (lf 1099011914909499570) (lf 126457662455886) (lf 1745097)))) (node (node (node (lf 10134610055) (lf 7047094345) (lf 136905641238745) (lf 126458870415456)) (node (lf 10330573028832560988180) (lf 118211795902611) (lf 3440993) (lf 10330573028832560988180)) (node (lf 129204361715851) (lf 121510733389981) (lf 1876124) (lf 129204361715851)) (node (lf 66524816023577) (lf 15772442795) (lf 119859250413626) (lf 66524816023577))) (node (node (lf 113811198713999) (lf 129207314800843) (lf 1925307) (lf 133056342933606)) (node (lf 1843357) (lf 16443482325) (lf 3219847) (lf 1843357)) (node (lf 1450033) (lf 15101272273) (lf 14362632278) (lf 1450033)) (node (lf 9150449853405433594024) (lf 925743) (lf 126456722931776) (lf 9150449853405433594024))) (node (node (lf 12013723795) (lf 114912858267791) (lf 3178789) (lf 12013723795)) (node (lf 1417379) (lf 53332287348761) (lf 136349106503696) (lf 1417379)) (node (lf 7084346957107568115856) (lf 7047274567) (lf 113261375242286) (lf 7084346957107568115856)) (node (lf 680003) (lf 132506990739632) (lf 15704342595) (lf 680003))) (node (node (lf 100615582834835) (lf 132506252353743) (lf 3195205) (lf 100615582834835)) (node (lf 127005875364007) (lf 9150593986187843240136) (lf 128653061865496) (lf 127005875364007)) (node (lf 16443154581) (lf 136904835915977) (lf 113261912113206) (lf 16443154581)) (node (lf 1876181) (lf 139104933028083) (lf 136353267253326) (lf 1876181))))) (node (node (node (node (lf 1335431) (lf 118211393167559) (lf 139104933028021) (lf 128657222615126)) (node (lf 118209782161559) (lf 132505178579089) (lf 3342667) (lf 118209782161559)) (node (lf 8486322021408760414342) (lf 6107586635) (lf 1335452) (lf 8486322021408760414342)) (node (lf 1396146674501730326) (lf 9150634525732254580904) (lf 126456051843126) (lf 1396146674501730326))) (node (node (lf 13356032135) (lf 14564335817) (lf 136905574121656) (lf 16913268832)) (node (lf 119309428007061) (lf 8043744303020015894674) (lf 3309929) (lf 119309428007061)) (node (lf 15906218155) (lf 139103053717661) (lf 16644276344) (lf 15906218155)) (node (lf 136902151184567) (lf 132507057873069) (lf 131953878499386) (lf 136902151184567))) (node (node (lf 13892706439) (lf 6241787981) (lf 16980484317) (lf 136355146301546)) (node (lf 1843393) (lf 1540279456911376406) (lf 95667175669776) (lf 1843393)) (node (lf 106114751783085) (lf 8634112179769926238370) (lf 15704342563) (lf 106114751783085)) (node (lf 1531963) (lf 843823) (lf 16913006656) (lf 1531963))) (node (node (lf 99516339626131) (lf 1712209) (lf 3359031) (lf 99516339626131)) (node (lf 1482925) (lf 119311441764505) (lf 100065759117336) (lf 1482925)) (node (lf 63225878470707) (lf 127008828350631) (lf 15369355310) (lf 63225878470707)) (node (lf 1859779) (lf 1666395641519816754) (lf 16643981379) (lf 1859779)))) (node (node (node (lf 1597579) (lf 118211393151111) (lf 9298262528114529304756) (lf 16913186902)) (node (lf 12282159239) (lf 8265082710607389065360) (lf 3424599) (lf 12282159239)) (node (lf 12416589993) (lf 14698569931) (lf 12886179904) (lf 12416589993)) (node (lf 101167352135830) (lf 15906726115) (lf 136351656640566) (lf 101167352135830))) (node (node (lf 11476787339) (lf 8560262142083443769480) (lf 2072811) (lf 16108003440)) (node (lf 6107389971) (lf 14564368595) (lf 3539315) (lf 6107389971)) (node (lf 97318524510375) (lf 1843297) (lf 12215148598) (lf 97318524510375)) (node (lf 106115288703129) (lf 9298240007368016167084) (lf 12885450816) (lf 106115288703129))) (node (node (lf 1187857) (lf 14832771277) (lf 3252619) (lf 16913399920)) (node (lf 319523) (lf 118211661586583) (lf 13087408144) (lf 319523)) (node (lf 106114751783057) (lf 860261) (lf 2064419) (lf 106114751783057)) (node (lf 1581121) (lf 7584161841) (lf 14362894422) (lf 1581121))) (node (node (lf 954862087250813074) (lf 53331750395921) (lf 3350935) (lf 954862087250813074)) (node (lf 1368103) (lf 119311441666201) (lf 13087473688) (lf 1368103)) (node (lf 8929043885775664726162) (lf 127558852591782) (lf 133052584837166) (lf 8929043885775664726162)) (node (lf 1679555) (lf 134706483585203) (lf 117661569302606) (lf 1679555)))) (node (node (node (lf 2617434119) (lf 7896134315035445444742) (lf 1693419988130267192) (lf 131956025983066)) (node (lf 7896026202252887867526) (lf 63228026216531) (lf 3440987) (lf 7896026202252887867526)) (node (lf 96218878664843) (lf 53332555817037) (lf 14362574934) (lf 96218878664843)) (node (lf 35737953558553) (lf 15906726059) (lf 13087752250) (lf 35737953558553))) (node (node (lf 96216999387275) (lf 120410416455883) (lf 1990875) (lf 2064613)) (node (lf 1286297) (lf 14832836821) (lf 3449251) (lf 1286297)) (node (lf 96768768688270) (lf 193520556802136) (lf 1335363) (lf 96768768688270)) (node (lf 136902151184537) (lf 925803) (lf 119859653066816) (lf 136902151184537))) (node (node (lf 14027202705) (lf 12322785372643846045710) (lf 3375385) (lf 14027202705)) (node (lf 1859747) (lf 118211594469526) (lf 128652524994576) (lf 1859747)) (node (lf 132503030833297) (lf 1941733) (lf 105564793733166) (lf 132503030833297)) (node (lf 1597507) (lf 132507057660081) (lf 1876163) (lf 1597507))) (node (node (lf 47832446984211) (lf 132505178595533) (lf 3522881) (lf 47832446984211)) (node (lf 127005338443943) (lf 136904298930377) (lf 123155503644696) (lf 127005338443943)) (node (lf 16443154611) (lf 136905372803303) (lf 105565330604086) (lf 16443154611)) (node (lf 1876169) (lf 2007157) (lf 128656685744206) (lf 1876169)))) (node (node (node (lf 11208351879) (lf 5436416009) (lf 136905641238713) (lf 128657893703776)) (node (lf 10330573028832560988168) (lf 133605361361107) (lf 3490145) (lf 10330573028832560988168)) (node (lf 8633913991695816810658) (lf 139103322218709) (lf 15436316774) (lf 8633913991695816810658)) (node (lf 106115288719541) (lf 15772246187) (lf 123157785346106) (lf 106115288719541))) (node (node (lf 11745222795) (lf 120410416439435) (lf 1794235) (lf 136354877866086)) (node (lf 1253521) (lf 1761367) (lf 3416479) (lf 1253521)) (node (lf 35737416622097) (lf 123709823844560) (lf 14631067738) (lf 35737416622097)) (node (lf 9150449853405433594008) (lf 876647) (lf 128655746220096) (lf 9150449853405433594008))) (node (node (lf 14161207443) (lf 114363102478534) (lf 3195173) (lf 14161207443)) (node (lf 1482915) (lf 66526426882073) (lf 16912613392) (lf 1482915)) (node (lf 8855301943827497320592) (lf 7047274535) (lf 117659421818926) (lf 8855301943827497320592)) (node (lf 811075) (lf 132506990543024) (lf 15705071722) (lf 811075))) (node (node (lf 118207768879251) (lf 123709085573265) (lf 3293509) (lf 118207768879251)) (node (lf 127005338427527) (lf 8265118743802991411352) (lf 131951596797976) (lf 127005338427527)) (node (lf 1098979476296319124) (lf 136904835915945) (lf 117659958689846) (lf 1098979476296319124)) (node (lf 1026937276964864194) (lf 136905641320661) (lf 16913121358) (lf 1026937276964864194))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x50e0a181450aad 0x50c26381410995 0xee41dd85f48287 0x195e11381fe8997) (w 0x98232cc26704c1 0x15a232dc2650442 0x15b232ec63b077a 0x197632e83b9078e)) (q (w 0x11c232fc2e109f5 0x115423b46618982 0x18fc32f861c88ab 0x197e25b84b488ef) (w 0x74420b866388e6 0xbbe17781fe8ccb 0x12d4333c4b70939 0x12ca25ac4190676))) (q (q (w 0x63a334c4670982 0x4341c4466b832a 0x19be00e82628cdb 0x98c338c2490cad) (w 0x19d611d81fe8ce7 0x1184227846d0399 0x9cc19d41cd81b2 0xedc1df863a889f)) (q (w 0x11b6339826488c3 0x60a339c0930169 0xd941c346778332 0x5ec2084679844a) (w 0xf8412883dc8823 0x19f61d183da8cf7 0xddc33fc0fd06d5 0x17042ab85770b7a)))) (q (q (q (w 0x14f400a46818b8a 0x12c2be45cf8b9e 0x128424f46838aa6 0x1252342c475093f) (w 0x14fc00a44958982 0x17b400a453f8ba2 0x14d400a45d18aa2 0x175400a45358b62)) (q (w 0x14cc00a45418a82 0x83412f45338b2e 0xc8418f81fe8b2f 0xbbe17382ee8bab) (w 0x1a1e2a080410be1 0x52344c27503fd 0x119a2a1c1ff0a86 0x61c23884678982))) (q (q (w 0x114e22984688d17 0x122a25bc4b7091d 0x1a3e259868d8982 0x14be2bd852f0029) (w 0x163a348c0fd0325 0x1a4e2c1857f05b6 0x10a234ac68d0935 0x1984245469785e2)) (q (w 0x198602580b48917 0x3b234cc04b026d 0x7aa29ec6030a7a 0x1544076447b88f6) (w 0xef432745518c6e 0x1a6e1fe84288c07 0x64a34ec0410a69 0xf6a34fc0d101aa))))) (q (q (q (q (w 0xfc05a46a18752 0x1a7634e85b28d47 0x1a960f081e505ad 0x1222353c15103a9) (w 0xddc32744898982 0xff421246a98c82 0x3dc1bd836e8d57 0x1abe0f082188d5b)) (q (w 0x4ea358c0fd06dd 0x86401986b381fa 0x1ad6021826304c2 0x1ade0f081e706e1) (w 0x14b6296855b0029 0x1a7e352869f0029 0x14ee2e5853b0029 0xb4a35cc11b026d))) (q (q (w 0x34408246bb853a 0xf741148386820b 0xee432146bd87be 0xd6421346bf877e) (w 0x8ac1f046c186aa 0x92414946c3844e 0x1b161318265044e 0x1b1e32183c30ad9)) (q (w 0x1b1c1de83b70ad5 0x157c16d85708d8f 0x1b2e1e1861e8d93 0x9441da46cd8ac6) (w 0x7e414943b586ae 0x38c0df46cf83ea 0x4fc0e841bf8386 0x12a626084a88387)))) (q (q (q (w 0xeca260c10f02b9 0x12ec22646d186ae 0x113606c800108ba 0x12aa1fcc3f90831) (w 0x6642df445d897e 0x88435744ab8c8e 0x1b4e0128262897f 0x1b560c386690835)) (q (w 0x12fe13284bf04c1 0x140a36bc1250245 0x75236cc1970332 0x9ec0ff46db82b2) (w 0x1b7e03880b48dbb 0xd2606b83530691 0x17a2370c19903a1 0xfaa371c5b10332))) (q (q (w 0xae420646e582ce 0x1ba609481368dcf 0x2d2375c109026d 0x68c0ea46ed8046) (w 0x1bc61eb83b08ddf 0xf6a379c0bb0a2d 0x9f419f46f586f2 0x11c025852c8def)) (q (w 0x15b409f84d88df3 0x3bc0c341438286 0x1bee21885c68adb 0x1bb237ec19b0b89) (w 0x2f428746ed808e 0x1c0610682648dff 0x982381c2b703fd 0x81c12f47058096)))))) (q (q (q (q (q (w 0x16cc023869c8e0f 0x1c2607381628d3b 0xf6c1ef8111070d 0xb8c17481fe8e17) (w 0x1c3e10782d68e1b 0x171a388c2f703fd 0x3840e247138866 0x1c5e15881fe8e2b)) (q (w 0x1094215817b081d 0x1c6e16f84188e33 0x57e0b080e102bd 0x1a220b0c11d0275) (w 0x12c132468984f2 0x1c7e13e825e8e3b 0x138e27784e30029 0x7fa06dc0db0029))) (q (q (w 0xd6438c42898512 0xd4c1a34721884a 0x1c8e1118216868f 0xdba392c3670691) (w 0xb4a393c2290442 0x94c1d9472985d6 0x1cae1bb83e08767 0xb1c396c6950675)) (q (w 0x1cc61b983e08e5f 0x744399c41b027a 0xbcc3884735833a 0xa2614182888e23) (w 0xf841ed81290765 0x5408b80ec8e6f 0x7fa39cc0ff01ee 0x1cee36183dd075a)))) (q (q (q (w 0x4ea39ec20d05ad 0x11bc24346eb8dd6 0x8d6000823508a2 0xcda229c4530921) (w 0xdaa243c48f0cce 0x7aa247c0f906f6 0x10405a44818902 0x1cfe1e984248ccf)) (q (w 0x12423a0c0750e5d 0x11e423544918942 0xb4401282d288d7 0x984010825e8e87) (w 0x8623a3c27d0e8b 0x142210cc25f0e8a 0x8c0824745817a 0xcfa3a4c18d031e))) (q (q (w 0x1264258474b8e7e 0xfee0f583fb08fe 0x10aa258c05f031d 0x1d361bf836b0216) (w 0xdfc3a7c0f906d5 0xdac01382168ea3 0x8441b8475386d2 0xda433683708eab)) (q (w 0x1d5e1bb84248cdb 0xe123acc2390431 0x21c181475b821a 0x7aa3aec2d105ae) (w 0x834168447f88fe 0x1d861bb83da8ebf 0x1c921a4c1e70691 0x35c1a3472583c2))))) (q (q (q (q (w 0x5c606a8170868f 0xa9a081c0d10205 0xd6420642a783ca 0x103e1ac840e881b) (w 0x8521a5c0d70695 0x78410b421583c2 0x5be06a816e842f 0x47a155c1e50555)) (q (w 0x34c091411f81a6 0x48606981208247 0xab2154c1e50551 0x34408342ad83ca) (w 0x5ce06a8172820f 0x104233cc3550cf1 0x78c122441186b2 0xec61ab83b0848b))) (q (q (w 0x19c2121c1e30485 0xd541c2467183c6 0xe261aa8388870b 0xe1a1d7c357075d) (w 0x73c0a1438786aa 0x1be602086f88287 0x1b5a373c3590dcd 0x78439146d781a6)) (q (w 0xdd61a783748e47 0x812067c0cf01e5 0xd5c37840f383b2 0x58601f8160840b) (w 0x8d2378c0d30e71 0x3c35a41db83b6 0x1ad616e8740846b 0x362000c4510001)))) (q (q (q (w 0x11f40f540d988be 0x1146250845883d7 0x120a22cc47908b5 0x12ec231445b8976) (w 0x36625e80d888bf 0x11fa0f5c4bd03d5 0x11bc00044638932 0x34606880148003)) (q (w 0x5206fc0df0029 0x34c00a40d781ae 0x35606a801481a7 0x5206ec0dd0029) (w 0x151400a446f8a6e 0x11f62a6801488f3 0x5223fc54b0029 0x152400a44838a0e))) (q (q (w 0x5626280148933 0x3b2003c00701d9 0x44076400d801a 0x3b629c80ec8023) (w 0xd2a1a3c1e7068d 0x43433c434b86a6 0x35e0f380d68943 0x3b2237c1d708dd)) (q (w 0x94410240ed8bae 0x11e62ed8478840b 0x11fa23ec5e508f9 0x144c241447f8bc6) (w 0x12662ef84988907 0x8d200ac4cf0029 0x80412f42358006 0x3841c383e08977))))))) (q (q (q (q (q (q (w 0x15ca25ec6d10252 0x1c06a44c5885a 0x1a3c16244cf801a 0xc412244198832) (w 0x14de131825f0a0f 0xf6c1f081290da1 0x15161ff87568a73 0x1526047808901ad)) (q (w 0xa9a2a5c2950e79 0x165c2ae454d80be 0x106a119c2310466 0xdcc2ebc1d10cc6) (w 0x198e1ef83db027a 0x3400880070a59 0x5b4044818e8cf3 0x23404a852c8d1f))) (q (q (w 0x106603a8418812b 0x159c0d881b50cf1 0xc35782628e73 0x1d0610c82450062) (w 0x10623b1c0750589 0x12941ba44198336 0xc4296476581b2 0x1da601680ac8ecf)) (q (w 0x15ca3b5c42f0ae5 0x1dbe2b0876d8862 0x105233cc5670cf1 0x20c169477186ea) (w 0xc9c19481fe8ee7 0xca61a083ea864f 0x15aa3bac2b90895 0x17c1554777885e)))) (q (q (q (w 0xda23bcc2d505a2 0x1df6105877b86f2 0x1dda3bfc0870205 0xf6a3bbc5730782) (w 0xf723c0c2250442 0x15823c1c3df0452 0x12943b847858862 0xe8c3c041eb83d6)) (q (w 0xdc4112836a894b 0x1e1e13383da8ee3 0x19f23c4c21305a9 0x14b23c5c2270456) (w 0x15a203fc08500fe 0x8843bc408586d2 0x82c3bc478d83ea 0xc6c0ff478f83ea))) (q (q (w 0x2443c4431b863a 0x1e460d381d4863b 0xdac1b480270205 0x6440ba81708f27) (w 0x23c08087958326 0x82c17682d48203 0x19c615786708417 0x7fa3cbc38103fd)) (q (w 0xda23ccc2ed05ca 0x88c3a9479b86fa 0xbd40ff479d86d2 0xaf438c479f85f6) (w 0x195a3d0c3770eae 0x1c6232bc2b7049e 0xf6a3d1c1f50702 0x68421347a5874a))))) (q (q (q (q (w 0x8a438c47a7880e 0x684214471983ea 0x1eae0d5842a8f53 0xe0c1ee810f0855) (w 0x4940ae47ad8746 0x1e9614487a48f5f 0x1e4a3d4c4010f51 0x8c425d47b18e9a)) (q (w 0x1ece05c85088977 0x125416084bb0611 0x4441c244bb8d1a 0x1b1c1bb85688f6b) (w 0xda23dbc56b077e 0x88c10c47b9841a 0x10bc3db47bb84be 0x1b1a3dfc5730f7b))) (q (q (w 0x1b1a350c42f0d42 0x1a8413b87c1885e 0x159c2ad87990f7e 0x1a862b987770aba) (w 0x12ee25d849b066d 0xefc04247bf85b2 0x804217856b0696 0xccc24d868d0582)) (q (w 0xa5c3de87bf04ce 0x15742ad86a10abe 0xb642b785630eee 0x2162b987850ae6) (w 0x76c24281e901e5 0xc2400c80590002 0x1be202cc2c50582 0x102421441db853a)))) (q (q (q (w 0x83c33782d483d3 0xefc3dc8568853b 0x12162b5834b0f6e 0x1212337c2b303fd) (w 0x1ddc2ae876b0ab6 0x1a8620281fe890b 0x139416e84870581 0xda43d88201035a)) (q (w 0x1edc1df842b0ad2 0xa5c3b5856b0696 0x158c2ad84850abe 0x1d8a042c0850ade) (w 0x6b43d8448585ba 0x2143b744878856 0xa743b38262810b 0x3ca37cc20d0b2e))) (q (q (w 0x6616282c10032 0x83437c805f05a9 0xa5c02c40f38ebe 0x7d4103877880b3) (w 0x1d8e01782608df3 0xb8416a807f09c9 0xf3c0e8407f85b2 0x19ac20d43cf8836)) (q (w 0xc2424b865f0cd7 0x2543ae829500c2 0x914296810303f2 0xb641158031003e) (w 0x3cc2cb82630466 0xdcc2b580850ae2 0x1ee41068371021a 0x15742ad876b0696)))))) (q (q (q (q (q (w 0x1dd204ac5610eee 0x159c2ad875f0cae 0x1ddc2ae81db0467 0xc2414a823283b7) (w 0x15cc0ed82650462 0x158c199849b092a 0x7fc1e982670ac2 0x214106866d04ee)) (q (w 0xd2c3dc80950452 0x159c3bb855d0ed6 0xc3bf40958ab6 0xb8403f82d509ca) (w 0x23439e407f85b2 0x1fc3b6809483b7 0x8343dc8371021a 0xd2c04285710ac6))) (q (q (w 0x1ddc2ae855b0ed6 0x1ddc25d855c80ff 0x40a04ac561052e 0xdcc00f81650cd6) (w 0xda413283eb021a 0x1c4118838d06e2 0xb0416283090402 0x1a3424a84a90cbe)) (q (w 0x99c199849b093a 0x15ac2b08297012a 0x157c3b687770aba 0x1b242b7855b0696) (w 0x2142b8856300fe 0xefc2b4407f8ed6 0x1dac03f856b010b 0x2560fa832c80ff)))) (q (q (q (w 0x98203fc4c500fd 0x23416942318482 0x9341ed4233854a 0x9dc1bb85970613) (w 0xcce11c825e865b 0x1c1a1c6c2770db9 0x7cc3ac449784f6 0x131608783e08977)) (q (w 0x8342cb850704c5 0x7cc0fc82fc8a0f 0x12f612684bc8cd7 0x1c2a184c3090a71) (w 0x89429c44bd897a 0x7cc21b84350a6e 0x125402c46dd84f6 0x16619b849b0d1a))) (q (q (w 0x7aa24ac3770f71 0x12cc19d8415043a 0xec13141eb8936 0x1d6615782aa8e0f) (w 0xc4296801d0e7a 0x8342cb80f304c6 0x14b63e0857281e7 0x83416a805f0ebd)) (q (w 0x40c02d875c8ecf 0x3cc00f81f90162 0xdc408682630a0e 0x8342ad834b06d2) (w 0xacc15c875e81e7 0x9dc1e981ff0896 0xda424a877d01e6 0x156c296842f0696))))) (q (q (q (q (w 0x14242b983130ace 0x1ddc2ae820d00fe 0xefc2b540f38abe 0x3cc2b4842f092b) (w 0x8ac33640f38ae6 0x116c00c452d86d2 0x1244256475d88f6 0x19e43d381028edb)) (q (w 0xf841ed81090252 0x12dc24e833b04ce 0xdac10082110582 0x112a108c37706d2) (w 0x14dc20a83a907ee 0xb043ae82010436 0x126c24e868d0cbe 0x15741ad85590aca))) (q (q (w 0x10340be80b0896f 0x14dc0fc83a90896 0x1cc014809a8edf 0x4032806b09ca) (w 0xea40ff80b1015e 0x131c13884810896 0x11640f583f70f66 0x82416084930d1a)) (q (w 0x12dc19d876f0402 0x15942b384330aaa 0x1424189852b0ab2 0x1b1c10885710796) (w 0x1fc18b831506b6 0xa5c2ad876b0696 0x15cc079856f0ac2 0x63bb855d0ac6)))) (q (q (q (w 0xfdc1b483d30895 0x1d74100821b082a 0x1274346865f0582 0x1594133833b0936) (w 0x8442b8835b0ab2 0x1ddc36380010aba 0xc5418b85730626 0x3cc14b856300fe)) (q (w 0x1dac1a585610ade 0x1dac2b580850ab6 0xdfc0dc842a8003 0x121c1bb86c68053) (w 0x1ce2ad842f0696 0x1cc2b4876b0929 0xb6436482dd09ca 0x158c07982bf0002))) (q (q (w 0x62b984310ae6 0x40a039c2090f35 0x9440ff407f8212 0x15cc2168000810b) (w 0x26e14b82c48003 0x2057c2970581 0x107422540018e8a 0x1e2c29b40f387b6)) (q (w 0x10a20dcc1f30446 0x101c22541eb880e 0x86e15e81fe8423 0x1ce433c8407084d) (w 0xf6a15ec15502b2 0xda2240c1ff04a6 0xae4207448786ee 0x8c02f80d0892b)))))))) (q (q (q (q (q (q (q (w 0x131e04880b4896f 0x139a272c19d0b1d 0x163c34982e10106 0x342974509865e) (w 0x142a295c5850022 0x10b41a543238646 0x161c33e857b06d2 0x8ac33e8589077e)) (q (w 0x16222aac2270446 0x162c2c883b7085e 0x15562c885550ab7 0x1fe00f813300fd) (w 0x14dc2b0c4310b21 0xdc403f83df049a 0xf042be826304be 0xefc2c383b70b16))) (q (q (w 0x158e2bd834b0b12 0x158e2b1842d0b21 0x1642295c0070a55 0x158e2b18565885e) (w 0x4e22b3c44b0b21 0xd8e1b1856987b2 0x3322b5c149026d 0x2940a885718162)) (q (w 0x91401980b5026e 0x195c18286830e3a 0x9f414083c30aa6 0x162c13b81ff0576) (w 0x16241e0857d076e 0x16142aa85630aca 0x1ec05a43058af6 0xc142b085808ac7)))) (q (q (q (w 0x15ce0218264860b 0x7fc341c2af0621 0x98432b855504ee 0x1b262bd85850086) (w 0x162c1db843b0b11 0xd9c09d46c98d92 0x1ba41da4739860a 0x47439c83a1085e)) (q (w 0xee41db85870b12 0x2ba1dac0430b16 0x1644216858d0e5a 0xb64106857f0dd3) (w 0x99c2c083050402 0x4ea39cc27d0b06 0x4743a2c6eb020e 0x161c1df85890ebb))) (q (q (w 0xc13083b50e72 0x142a1dac6c90086 0x7fc15b82bb0162 0x16142bd83b50476) (w 0x15942c443b58aaa 0xed42a983c30d93 0x4e436b813a876b 0x1dae03f836a8e73)) (q (w 0x94c3b0832305f9 0x15ec15b865703fe 0xedc2c585550b0a 0x16241df8587041a) (w 0x142a191c3050aca 0x7e433583010196 0xefc2c3820d0aaa 0x19ae18285650b12))))) (q (q (q (q (w 0x10cc3b7c1230269 0xf841b285910756 0x162c1e18553076a 0x16241df8587076e) (w 0x1daa3bac3050aca 0x1b4421682610696 0x9143ba814907aa 0xefc2c3857b0ac2)) (q (w 0xf0c2a983b70b16 0xed61da85650b12 0x7fc15c83230ace 0x19ac2bd85850aaa) (w 0x9f437485828647 0x162c10082d904ce 0x161c106857f076e 0xc142b28589077e))) (q (q (w 0xed2182c5610b02 0xefc2c387610752 0xedc2c583050646 0xc162c885650b12) (w 0xc8e17987a50e21 0xdaa1dac1530271 0xf04364455381ee 0xc1618285558afa)) (q (w 0x1aba2b3c04b04c5 0xabc2a6457b804a 0x19ae12482448a9b 0x41a295c5850a55) (w 0x3dc09a46c9821a 0x1dae0bb816e8dd3 0x1dd616884b705a9 0xdc41b980ef0da9)))) (q (q (q (w 0x52435e477786d2 0x22c05a477f81c2 0x1a2e34581d08f0b 0x3523c5c0910a81) (w 0x19ac131479b80ba 0xb523d8c71d0cd7 0x1c74338c2630ce2 0x131a107c20f0e1e)) (q (w 0x3f40c844c7808a 0x34c068813a8e1f 0x7840f1871c8f67 0x12c048820e8f6f) (w 0x1ef60a880cc841f 0xcc083820d0e39 0x12c09c81370216 0x83401987448f7f))) (q (q (w 0x1a2a3e0c26304c2 0x434081468b832e 0x138a081c36906e2 0xdc23e1c4f30116) (w 0x83408147c5841a 0x42c0b8818e8f8f 0x1f263ca810501c6 0x18ca1f4c16707d1)) (q (w 0x50434546338d82 0x1f2e12782928283 0x18a23e6c1670305 0x1f3e1a983550f72) (w 0x83438086710e79 0x1f460aa81d48ce3 0x1e523e9c20d06dd 0xdc23eac7c9003e)))))) (q (q (q (q (q (w 0x173a3ebc01f0042 0x25a3ecc08f0112 0x146a3edc0030016 0x23c3cd47dd8176) (w 0x2c23efc191031a 0x89413147e180de 0xdaa3f1c27b0a72 0x99c39847e586ee)) (q (w 0x1f9e21786188e63 0x9123f4c2090ba9 0x89435747eb8496 0x1fbe11186ae8fdb) (w 0x11f23f8c38107b5 0x1fce318800d000e 0x1fd60a58147000d 0x1fde0a58147099d))) (q (q (w 0x1c06980d10269 0x5ba3fcc0ed001a 0x1fe20b7c1cb0872 0x4429a47f98022) (w 0x1fee2dd8007001a 0xf741f082510da1 0x1ffe05b850e8ffb 0x4d2400c771042d)) (q (w 0x171a401c10f0216 0xac41534805885e 0x20261d5877e900f 0x9ce13582730bf1) (w 0x202e29382e109c1 0x1432406c28907c1 0x2ec285480f8176 0x204e1d183dc9023)))) (q (q (q (w 0x174240ac4330a51 0x2ec40a48178866 0x20660e48192902b 0x2d240dc0210169) (w 0x24440d404d809a 0x207605d85289037 0x4e240fc4330b21 0x7fa410c7d701fe)) (q (w 0x4e2142c2850516 0xd22145c01d0046 0x1d6a1d0c3a1086a 0x208e21384290456) (w 0xae40fa875b0855 0xa3a3adc823081e 0xbc091482583f2 0x42c07088030272))) (q (q (w 0xddc1ee4803821e 0x20a61c184c4904f 0x112a415c289067d 0x112a3a5c5d50e96) (w 0xa340ff482d8752 0x44c1158388851b 0xdfc1b5482f8846 0x106616f84189063)) (q (w 0xf613f803d04c1 0x864357824b0a6d 0x20ce193844a84ff 0x1dd241ac1a70319) (w 0x8a41c44837804e 0x20ee0d3842a9073 0x20f616d82df09ed 0x20f428182dd0c49))))) (q (q (q (q (w 0x180417084f2907b 0xfbc0308170907f 0xf6409b43ef82ee 0xa42420c229070a) (w 0x1832421c1f503f2 0x63241fc83d107e 0xb7427e484582ee 0xb7431148478c3e)) (q (w 0x51c0ea48498a02 0x213601781349097 0x6440c6805d02e1 0x1f0602187c0909f) (w 0xfaa426c84d0271 0x1db614b809b0eda 0x2146088810d0271 0x214e3f6884104c5))) (q (q (w 0x196a3f1c1f30fc5 0x1ff242ac1f3048a 0xfc35c48578706 0x3443db853a8d73) (w 0x7cc0fc82fe90b3 0xd2e0f3834a90b7 0x12da102c1290409 0xb2c2a644b783ca)) (q (w 0xece1ab83b28a9b 0x133a3ecc0930fb1 0x9ec3f844cf8022 0x202607488088fe3) (w 0x1e3242ec1190ad5 0x7dc3d1478d844e 0x6e611381b88f47 0x1efa080c0050201)))) (q (q (q (w 0xc3e047bf8006 0x208e36088228f83 0x215a419c0e91065 0x3a439d485781c2) (w 0x133e07684ce8e77 0x1dfa37cc2ed0df1 0x54415e477f81d2 0x1ec602587b0857b)) (q (w 0xec2429c6eb10a5 0xd9436443b1824e 0x67c0ea4365804e 0x137a430c7f910bf) (w 0x48a431c5ff04d6 0xe640198865824e 0x4d442688648733 0x68c0cf87f890cb))) (q (q (w 0x21a604480b490cf 0x170c435c42d0b8d 0x5c4002810490db 0xd541ab83dc820b) (w 0x208e07e882290df 0x21c6044816d0325 0x12fa42ac8550d5d 0x208c0c848738066)) (q (w 0xe761ce834a90eb 0xe261b587710711 0x198243bc0bb0a45 0xfc33948798112) (w 0x22404787b290f7 0x12c3db866110fb 0x135413685f090ff 0x220602486d284db))))))) (q (q (q (q (q (q (w 0x63a441c1690319 0x1eca442c42702ee 0x1fd400688878022 0x1fd60a3814b01da) (w 0x12fa400c80106e1 0x1a92444c0030482 0x1f6600485cf0fb2 0x37a445c6cf05fd)) (q (w 0xf64382488d8112 0x1192447c36b1002 0x100c1fa40d981b2 0x119615982d28807) (w 0x98a08cc1190269 0x1bba448c1390942 0x21c0c7415982b2 0x3400880d68ddf))) (q (q (w 0xe22449c353000e 0x44068489581fa 0x2266159840e912f 0x226e15a82b302fd) (w 0x1eee3dd81e104bd 0x1c0a44ec153026d 0xb4c16b86a50446 0x227e16f809a8e07)) (q (w 0x632450c08d031d 0x125421548a381fa 0x1d436a4495884e 0x1c3a36ac19b05be) (w 0xcc44748a58126 0x12c35981390e72 0xd2c08080fd1002 0x229e0b38184911f)))) (q (q (q (w 0x22a60d081ab1125 0x1f0e15f80910f85 0x22ae044808f09c5 0x1262448c04b1121) (w 0x18b4008800d000e 0x4400380d2915b 0x34003853a915f 0x18e22f9c5f30022)) (q (w 0x4458c3c70786 0x109c1bb842f1167 0xddc3c948b58d4e 0x5541e18678916f) (w 0x22d4203842f115a 0x7540aa86db0d4e 0xff61fe84268db7 0x177c45ac3bf08f1))) (q (q (w 0x22e6004800f0026 0x108c3a588bb885e 0xd5420f838106ee 0x22fe0e983dc917b) (w 0x20aa45ec6db117a 0x1c4421284050892 0xeac07683570752 0x1b6c0d881b5117a)) (q (w 0x107c1c0874a8893 0xea407687110892 0x6c445e83570756 0x22d2224c6db036a) (w 0x34008800706ee 0xe8c1d588ad06ae 0x1d2e36d81b50362 0x34433c82bd0269))))) (q (q (q (q (w 0x3b4006800701a6 0x6c41ab83ab0022 0xf0c3a586db036a 0x6c41d183ab115a) (w 0x11e215ec6db036a 0xf1c314474b878e 0x6c43a580071057 0x323a5c6db036a)) (q (w 0x6c40da874b1056 0x20ac008474b8db6 0x1b6c0da81b10e96 0x224c0d3812b116e) (w 0x1d2e36d81b1036a 0x19e40a8886f0ff1 0x1b6c0da81b10e96 0x154025828e8cf3))) (q (q (w 0x1d2e00281070272 0x20ae06e81071099 0x20cc004800f08f1 0x1d43b648b58a3e) (w 0x59c1a185cf05ba 0x11f42a0852f05a2 0x7842ef84ef0a7e 0x41c415884d03ca)) (q (w 0x1244242851a8687 0x1d414b88a708d2 0xb7424f83348a7f 0x14fc453861108d2) (w 0x1384285851700ea 0x7fc15887430a4a 0x22d41a180091066 0xc4c133878301d2)))) (q (q (q (w 0xcd21a1c3df049e 0x1d416e809b0d2a 0x2438b8742866b 0x41c42685328a7f) (w 0x167419a859b0a7e 0x16a42cf84e90aea 0xc4c127874b0686 0x112c21784310002)) (q (w 0xddc21182670866 0xf743c183df083e 0x6d40db81a7032a 0x55407484490db6) (w 0x6d615e8679085a 0x6de2c483bf0b0d 0x10bc1ee83771161 0x6d415e867902aa))) (q (q (w 0x44003848282ab 0x1e4c45841b5801a 0x41a581b5033e 0xdac458419f8176) (w 0xd2c000819f0216 0x804057857e833f 0x15f42c383690f72 0x16242c083c1077e)) (q (w 0x1a34251846b0f9a 0x654407833b0936 0x18f43dc860a836b 0xf041df80750bf6) (w 0x16343228501030e 0xcec251846b036a 0x13ea0dac1950696 0xf041df84f10f72)))))) (q (q (q (q (q (w 0xaf61a582e109fa 0xefc2fe87b908ed 0x20da19ac83f0782 0x191a1a1c0030012) (w 0x6d441f82bd066a 0x17c20dac0ef0696 0x41c15ec7b90782 0xcd616c883f0686)) (q (w 0xc00f8123026d 0x8040578600803f 0x7c0838369057a 0x1f342348491066a) (w 0x187c31186110b06 0x3bc0d781b50b3e 0x219c40188650ff2 0xd5c0ca834b033e))) (q (q (w 0x74c1f08267018e 0x10bc0aa88bf0756 0x67e21684310866 0x34008800708f1) (w 0x4c24141af8c52 0x6d62ea8009001e 0x67c0ea42bd864a 0xcd600887f2833f)) (q (w 0x10bc1a1c3c30a41 0x2ec0cf81510002 0x104615c8410833f 0xfa2211c0710e05) (w 0xd5421243e9852e 0xf0c2fb444986b2 0x39c38a45338792 0x181c1db86088a7f)))) (q (q (q (w 0x213a2e7c42f0756 0x3fc3aa467987ca 0x5e00b80ce8db7 0x4da067c11d026d) (w 0x12439c47158086 0x12407d81388e2f 0x1d0e11f84b68093 0x109a3a5c23f04c1)) (q (w 0x3dc418475586ee 0x1e0e23587cc8edb 0x181a3f9c42d0c1d 0xee43048813077e) (w 0x203e07b810d0c0a 0xf04409c42f0c0d 0x20c61df86049057 0x1c441586610bdd))) (q (q (w 0x119c3f9860b114e 0x183c09e81d108e2 0x1cd241bc4f3032e 0x113c19d860904ce) (w 0x119c24f84710966 0x4e407787cd08d2 0x20fc41585ef0096 0x180427981970c1a)) (q (w 0x17be41585ee8c03 0x209c21785cf0245 0x1bb430487db020e 0x11c40e88145016a) (w 0x3bc40787cd08ce 0x17bc02581370272 0x2f405c84d30c02 0x13cc0cb87f30c16))))) (q (q (q (q (w 0x183c2da80b7106e 0x51628b859b0afe 0x134e32d87cb04c1 0x7fa0a2c6f30289) (w 0x94e1ef86c304a6 0x204a279c4050719 0x183c0a2855f0786 0x145e1d183de828b)) (q (w 0x1e5a129c2b704a5 0xeb61ef83e1075a 0x1e6a143c2870519 0x1c3c0c6884d0516) (w 0x21343b7428d81fa 0x1814216888e8aff 0x10bc3038145077e 0x181a2e7c6090c1e))) (q (q (w 0x173c307842f076e 0x8ac3da455f8abe 0x10a22e7c69b07fa 0x1e9c20383850456) (w 0x1806089874e8bdf 0x181a306c42f0c1d 0x157e2af860d0786 0x213a306c1770895)) (q (w 0x1afc31c469b81ea 0xf042fd446188c2 0x4fc37046bf8c8a 0x1d3e05b85288de7) (w 0x1dbe0ec81dd0591 0x2c23cbc3c30c91 0xedc30b47b580d6 0xf041db85f88f97)))) (q (q (q (w 0xb6116802c8fe7 0x9cc268826909b1 0xf241e385f4845b 0x1b6427284e684d3) (w 0x1b6437e84ea84e7 0x13c41e084fc89a3 0x1b661e485fe89cb 0x1bf6076800d115d)) (q (w 0xcd2407c1090f25 0xef42fc43358c62 0x3440c648138792 0x93e127828e9057) (w 0x1de03b80790899 0x1e62d085310399 0x1052226c0f9109d 0x10aa298c351069e))) (q (q (w 0x7841b445a186ee 0x1014214483783ce 0x20ae06a882a90cf 0x40a3c3c3730f0d) (w 0x22be0f3800903c2 0x22d62be81990bf9 0xfaa45ec3a50ec1 0x1d8245fc167052e)) (q (w 0xe3445e48c18752 0xddc21582f50f3e 0x49437e48bd835a 0x231613b83de9187) (w 0x231e27882e10bf9 0x9ac26e82e10985 0x9ae19b8339118e 0xce628282e10ca9))))))))) (q (q (q (q (q (q (q (q (w 0x183a26ec8630675 0x1372464c50505ba 0x18cc26743398672 0x23361e386409197) (w 0x141c2cb824d07bd 0x234629682d4919f 0xc42469c0b10a51 0x1f3c46848d584b2)) (q (w 0x1d0c2cb48d1841a 0x19b441c875f0f1e 0x8343e787b90a5a 0x2342296c38906b6) (w 0x38c226474386b6 0x234610682d4889b 0x340768007112d 0xb5c1118302912f))) (q (q (w 0x78c23648d785a6 0x1b9c232840c91b3 0x94166872288cb 0x236646c82648e47) (w 0x1d6e360875b109d 0x4163a48105109d 0x1d2607c811106d5 0x182246dc2b50159)) (q (w 0x181a46ec4ff05ba 0x1043384847908e 0x238602380b491bf 0x2240c586b701b9) (w 0x1b7621686dc91c7 0x22aa3e1c0830f85 0x3c3ec48ab8102 0x1e960fd87a48fb3)))) (q (q (q (w 0x221225dc1ef0975 0x21bc35e48858342 0x1c660fb87188d7b 0xeb2471c08f11c5) (w 0x4c3ec43ad81d2 0x1e960f787a48fb3 0x94a38cc2270e31 0x7d4412425390de)) (q (w 0x1bf609386fc904b 0xd0a472c12b0d8d 0xd0e40e842f0176 0xf7a473c42f1039) (w 0x10f436348e98756 0x23b63b785cc91d7 0x1902477c2db0c1d 0x167a478c64f0772))) (q (q (w 0x17e22cdc59b05b6 0x132e265863b078a 0xa3231dc3b90a3d 0x147a146c0fd0d6e) (w 0xefc31e48f3878a 0xefc32048f58c8a 0x20c430348f78c92 0x20c61e285fe8c0f)) (q (w 0x189a444c0431111 0xedc32448ef91de 0xefc2d148f98c9e 0xefc29048fb8b4a) (w 0xefc30a48fd8a3e 0x4c413048ff8c26 0x38c34d49018742 0x1d0c086852c8d37))))) (q (q (q (q (w 0x1132296c7b90f8a 0xeec2ff47438346 0x24161e085f49207 0x1a6a418c8310c81) (w 0xa940ed41a38346 0x544404886083b7 0xd0c000486182b2 0x241e21784608687)) (q (w 0x18ec2914909903a 0x166e2cd85aa9217 0xd0c0a8886f10c1 0x2252430c81d1212) (w 0x10b4219834b0346 0x2074430842f0686 0x18441288d68347 0x85c0468193018e))) (q (q (w 0x3740d2805504ba 0x4e442788e90042 0x1fe435b8371109a 0xd0c0a880fd10be) (w 0x5641a5835506f2 0x68c2168433033e 0x15640e8861085e 0x22820acc0f51099)) (q (w 0xdc06741a382da 0x64c0308794819f 0xde63db87b2834b 0x198242fc0b70a45) (w 0x197c1e7486180e2 0xf3e251849d08aa 0xcec1e883cd0bad 0x241c47843cd879e)))) (q (q (q (w 0xfd42168410879f 0x10461df85be87a3 0x194a101c2030bf5 0x10cc30745d78866) (w 0x104620885bc8c1f 0x19223b1c0330ec5 0xdc44e48e98866 0x11e41df8498806f)) (q (w 0x10f421988f6913b 0xb1c101863c920f 0x10bc32042038136 0x22cc000863d878e) (w 0x243603886a29213 0x13ea487c0b709f9 0x1cd448783bf016e 0x126c259833b04ce))) (q (q (w 0x26c249868d08aa 0x23d447e890d05b6 0x241c43d855f0822 0x243e4848055079e) (w 0x126c346890d0405 0x157c16d888909ba 0x474217803710f6 0x241c1e78909121e)) (q (w 0xdc21688f6806f 0x137621785ac8407 0x80a0acc14d02b1 0x1c2a01bc037086a) (w 0x97c0f981fb049a 0x21e42fb42038a6e 0x227448483bf078a 0x21e42fa4907806e)))))) (q (q (q (q (q (w 0x227448386390782 0x17fa2fac909006e 0x24242e883c510f2 0x17d42178641006e) (w 0x5c63068170806f 0x17d60a680f50269 0xde01b87e711fd 0x23da258c0610961)) (q (w 0xdc21880370876 0x18364828638806f 0x17da3f3c38d04bd 0x1834482c3bf078a) (w 0xf461e888a08c1b 0x10bc483c3bf0c8d 0xde01b863f0caa 0x1c5a484c2370e21))) (q (q (w 0xd2c1b840fb81f6 0xde602583788e2f 0x100a486c03104c5 0x78c12f440382d6) (w 0x784168490f83c2 0x102c225491183ca 0x244e05e85288817 0x20ac0c980810389)) (q (w 0x37c06d80d101aa 0x64e218852881b7 0xc2248ac4450849 0xf6a25ec4bd06aa) (w 0x242248bc35506ae 0x104118490983c6 0x1dd406b87c48463 0x11323b3c20d0ece)))) (q (q (q (w 0x92c283444d8c02 0x2f429145078b2e 0x246601280b48eeb 0x5123cec3770f39) (w 0x42442b41458c1e 0x183e45b837706d6 0x3ac07280e90aa1 0x1346268857690af)) (q (w 0x246e04580910ba1 0x190a121c24b0485 0x1dda48ec7f30776 0x10043ab491f8336) (w 0x16cc1e085be9243 0x1eae1c187aa9247 0x17de3f9891d0bed 0x187a377c1ad0ddd))) (q (q (w 0x2522f8c5f10782 0x9cc0e8409583e6 0x84c07f83708fe7 0x32606481c081ff) (w 0x173a109c3c10a41 0xe0c1ed491d821e 0x249e2a6818e924b 0x24a62fe83c10c8d)) (q (w 0x24ae2ff83c10c91 0x9f43dd89171211 0x5ac46547bb85d6 0x249e49383f49213) (w 0x1e7624381e10f39 0x9fc10c80030fd5 0x9fe0a887908433 0x1d5c2d0817b1131))))) (q (q (q (q (w 0x22660bd81ba8fd7 0x2302496c6850675 0x211421442838506 0x2f429248c18342) (w 0x5a60b488a0925f 0x19ba046c08d0d75 0x19be21584290702 0x1d52450c10f0d35)) (q (w 0x1d5a422c1a1108a 0x4a43954931880a 0x24b40e149338ec2 0x24d61d38826925b) (w 0x15aa41dc83b00a9 0x10c06a4937807e 0x19ae335826481ab 0xdc249cc68d058d))) (q (q (w 0x9f4499493b81fa 0x24fe02b8292927b 0x2506048808b0a69 0x1d5a4a1c491015d) (w 0x18624a2c3770646 0x1c44349478876 0x217642e8887801a 0x1ce24a4c0c30375)) (q (w 0x3324a5c7c10096 0x10b438b494d9066 0x1014212494f8266 0x1d8c219812292a3) (w 0xc021887292a7 0x14da439c11f0246 0x12ea3f4c90f0fd2 0x1fc41c681ff0ec2)))) (q (q (q (w 0xea41c087408977 0x145c1ef872b07c2 0x10bc10c4517921e 0xddc1ea841f0896) (w 0x86628b890f0702 0x15da28bc377106d 0x13423a0c4eb00ea 0x10bc2ef427384e6)) (q (w 0x1d841ac828889a3 0x1d343d6834a921f 0x243a355c3830d56 0x14ca3d6c7571262) (w 0x209c0a4855d085e 0x101c35585f30756 0x1cc2a1455d8eae 0x4400680070752))) (q (q (w 0xe3449987611126 0x1aac1ac84070aba 0x1d5c4988377106e 0xf6c22184248a87) (w 0x34003889c8abb 0x245c1d583a30022 0x2272487c55d0706 0x440068007085e)) (q (w 0x1e2ae8383122e 0x1c21781491165 0x22ca003c90f07be 0xa74083842f1296) (w 0x10c40d083830432 0x157400384070852 0x1043a540078866 0x1e2a180068433))))))) (q (q (q (q (q (q (w 0x187a279c35909e5 0x10bc458455d877e 0xd94001866a8e97 0x10941ec81390d92) (w 0x402587b709e6 0x1d2e218842f0e96 0xa04459894d0ff1 0x1124217827b04fa)) (q (w 0x10941ec873f0f56 0x1d2c21481ad0342 0x13ca224c42f1172 0x1c21784491172) (w 0x10bc30640078a86 0x150e2a180070893 0x1cfe3a9822106d1 0xf823a5c8b50b65))) (q (q (w 0x2264215475386f6 0x128409c4425884a 0x1992250c04b0f62 0xf7c1ed813d06e6) (w 0x226603f82628ccb 0x1cd2125c24b04bd 0x26a39ac4710966 0x22d616e833b0d2a)) (q (w 0x9be137827108f5 0x10c432580af0c2d 0x2a401548b9885a 0x98c08580530036) (w 0x824215822f06de 0x15200dc2f706fa 0x1f5c359402b8f22 0x2a6218864e80a7)))) (q (q (q (w 0x8be2d581990b25 0xbde29183b70a41 0x1c041ec8033026d 0xfc04987c10f72) (w 0x3841d586bc86df 0x1af622988a68b57 0x243e03a87d7858e 0x46c439494b85be)) (q (w 0xc339888910a6 0x2536073804b10fe 0xc3b186c90ad1 0x1e143f645698096) (w 0x34c09c83d90ace 0x15a402587b70d92 0x12c44080b48ad3 0xf6437681388f0b))) (q (q (w 0x15a602585690f0a 0x4ec42083650acd 0x12c1bb894d0ad2 0x1d445a456981c6) (w 0x16742cf84e90b52 0x16a63ed86608b3b 0x109c071822b0709 0xe9425d46ed8eb6)) (q (w 0x1e161db86448977 0x2420c42f11e9 0x195c12949558276 0x133e0a484ce84a7) (w 0x255e23c83bf09a1 0x1b12261c2dd0985 0x219a19ec263067a 0x9b431046c585e6))))) (q (q (q (q (w 0xb34357422d845a 0x1e460a3879084db 0x219e084891d109d 0x24760d084010ea9) (w 0x5ac20089270f51 0x145c2f147a98342 0x1b0c14482fe8bc7 0x1d542d0872b0572)) (q (w 0x1d4163428990de 0x47435942c785ba 0x1edc049887d1112 0x1c4421548898096) (w 0x1fbc15c846c924f 0x1edc4a6883b084e 0x21fc00186c10096 0x1fba236c055034e))) (q (q (w 0x212c465483b859a 0x63c43a80f502ee 0x1540d384130322 0x1e463c8805490eb) (w 0x208c2f984070bfd 0x1e4402a81a701ea 0xe7405986b28be7 0x109c115838506e2)) (q (w 0x242446081770e46 0x1b04209814b0fee 0x20d402e85cb034e 0x1e442f981d500aa) (w 0x75643a8055034e 0x3d63fc80f50afd 0x3f43ad809308d9 0x222a236c055034e)))) (q (q (q (w 0x8340698763018e 0x29409d833d004a 0x29400e80d4814b 0x109c376822b0d6e) (w 0x213c02e88c102ee 0x1540d3846d106a 0x12c05240d5829e 0x1e9c11583850d6e)) (q (w 0x20d4427805d1182 0x1fd202ec055034e 0x1744118133080e 0x1540d386c101aa) (w 0x1fd202ec14b029e 0x20d441181330802 0x52c0a3805d1212 0x104c43a81d50056))) (q (q (w 0x17602a81a70d82 0x2960f081e304c9 0x356132824904c5 0x63a02ec05d0685) (w 0x9fc1a1414b8166 0x10cc02e814f80aa 0xb6c19b405d903a 0x9261c183e083ab)) (q (w 0x1e12a8799000d 0x1e9213fc3570df9 0x5542a1433d83f2 0x6e13c801a8687) (w 0x255a13cc117126d 0x145c4a2446d8012 0xbce17989508be7 0x94a376c5170f59)))))) (q (q (q (q (q (w 0x245c39b425390de 0x1c2e48b870a8dfb 0x1cfa39bc5171179 0x3b4443473f906e) (w 0x19be0f2866e8eb7 0x252a1a7c34f0ec9 0x9441d47658336 0x11b6007846c8f23)) (q (w 0x22f7c1a10bdd 0x1eb609e87a58d32 0x21632d808504c1 0x38c02a81a710cd) (w 0xdfc1fe87428feb 0x6321bfc055034e 0x104c31988cb112e 0x1fd21fec055034e))) (q (q (w 0x1c8c38b437f86fe 0x38c0f585ef02d6 0x64441a805d04aa 0x4120c8c055034e) (w 0xdfc2f783fd1096 0x41602a81a70b9e 0x3f41fe842f0321 0xdfc02a81a71096)) (q (w 0x2015c02b020a 0x10cc02e802b0792 0xcea015c14f103a 0x145202ac2bf1192) (w 0x444374405d8426 0x8bc2ba41058aa6 0xa1c110828e829f 0x7841ee83e10752)))) (q (q (q (w 0x29e05388d28323 0x1d8a0d3c14d099d 0x10fc39c421384fa 0x62422982c88443) (w 0x8bc3ff8740845f 0x41c3dc85b5052e 0x3bc01383650e4a 0x99409d86eb0402)) (q (w 0x15dc0b385b70096 0x86c19f40278b86 0xcf42f983230036 0x1a4200dc37704fa) (w 0xd041a483eb02ca 0x195c240410787ca 0x534124421b856e 0x9261d28924845f))) (q (q (w 0x81c1c6890d092d 0xf6c22386fc856f 0x68c21083f48647 0xd1c1e8823302da) (w 0x8cc0b682a503b6 0xddc10d87a08347 0xa9614b84188467 0x148a19ec3251215)) (q (w 0x129410a4349864a 0x19f447e42158486 0x245c2ea822506ff 0xc64192821504fa) (w 0xc9429182bf03c2 0x89433e8606842b 0x9f448b85d5040e 0x10bc121420783c2))))) (q (q (q (q (w 0xc641e58215040e 0x856192863b0692 0x81c15f87ed06fd 0x854192827d0e8e) (w 0x14da103c449067a 0xc84224827d085e 0x81e19e82070632 0x85611483d90709)) (q (w 0x58a121c41f0895 0xd540768285018e 0x7ac362833f0222 0xddc1aa82bd0486) (w 0x9d42fb40ed86fa 0x20e2088c42f067e 0x3a407082290d42 0x1fcc013859283d7))) (q (q (w 0xedc2d240278186 0x1b8432342438b4e 0x148a142c5bf0b12 0xb7c45c42bd876e) (w 0x13f219ec4ff0c9a 0x1e142c486470eca 0x11c4346833d076e 0x51412180c3004e)) (q (w 0x1d7c0a3820104b2 0xbcc23086c70cda 0x4f40fa82b31086 0x10c4219812501d2) (w 0x15c216842f0696 0x112c19f811103d6 0x74c4a440278252 0x39c013840d124e)))) (q (q (q (w 0x7ac21680e901c2 0x4a4225833f0222 0x57c33f8460804f 0x4440f580270056) (w 0x10b4217834b0896 0x9e094833f00ae 0x9f4088c5330001 0xcfc21780270292)) (q (w 0x2441b889c804f 0x1fa092c013001e 0x1adc14880a50296 0x49410a83d9083e) (w 0x4c0f7840d02e2 0x15c01381ed03e2 0x10cc216842f067e 0x4a407080e70896))) (q (q (w 0x7fc1928512804f 0x9c18f832101d2 0xefc28f412586fa 0x14840138125064a) (w 0x24542178027064a 0x6643324027804e 0xc9428e81b4824b 0x51e16f87348253)) (q (w 0x165c13180310ecd 0xe741b84031853a 0x57e1f287a28297 0x5c641382510e55) (w 0x22da0dac1f90975 0x74e3f288270212 0x15ca016c1150059 0x1d9c10681158482)))))))) (q (q (q (q (q (q (q (w 0x85604788e083d7 0x21aa148c02b0a6a 0x94c225429d8056 0x7600e86d285bf) (w 0x3ea101c38d0405 0x8ec3f340fb8006 0x1b04168866f0566 0x38c38442f3801e)) (q (w 0xdac089838881c7 0x22404784828227 0xcf601d8670863f 0x1f04428836f1071) (w 0xd2604887b90f8e 0xdfe44b88930fc9 0x1ee43e283d91131 0x3540ff4385841a))) (q (q (w 0xe0c262842a87a3 0x8343e783d08707 0x9440c879487a3 0xe740a58801000a) (w 0x200401089188297 0x199a010c0fd1276 0x12841b185a90692 0x11f21b1c8910096)) (q (w 0xcea022c045007e 0x10bc329439d9092 0x27a20cc64507fb 0xb84496441f80a2) (w 0xf0c20c4421833a 0x24bc31144198ade 0x120e05b85248903 0x125e09c83b50f79)))) (q (q (q (w 0x192a252c12f0ff9 0xedc00e836d07b2 0x19141a586bf11ea 0x10641458023004a) (w 0x12ee0cd818686db 0x1402262c0750c15 0xd0c32882e10f6a 0x188c193833b05b2)) (q (w 0xf0413e827b071a 0x99c21786450d7e 0x102a267c5e50c62 0x9ee13d838d064e) (w 0xf5c13d842f0d7d 0x52419a85e50c62 0x163213dc419029a 0x5dc4518651024a))) (q (q (w 0x23d41fb817b080e 0x49620c842f0896 0x49419386f51081 0x5442e185e50c62) (w 0x10640a68149066a 0x24cc1bb873e824b 0xcd60ba869082ef 0x19aa1ebc0810e1d)) (q (w 0x98a205c2650066 0x1a2a289c13906ca 0x16341c285c3098a 0x4ec359815101de) (w 0x23d41db804b0c96 0x10641a586450d7e 0x9ec0924385827a 0x223c3ed41258746))))) (q (q (q (q (w 0x19841b78525016e 0x1afc1a584190bae 0x23d432283b70c96 0x1afc330836d08fa) (w 0xe14280427b8832 0x9ec005807b0dae 0x175c20c86bf0cc2 0x127c227864a84f7)) (q (w 0x7443298475024a 0x2ec26d85c3032e 0x9ec09e85250172 0x1634280860b1092) (w 0xcbc044807b0116 0x496092865280f7 0x17ec1dd864b0a4a 0x9ec20c807b0cc2))) (q (q (w 0xcbc09280cc80f7 0xeec325815102a6 0xe7430541258832 0x11f444084c704ce) (w 0x3bc23a8161093e 0x170c0cb868b03a2 0x22242c685250176 0x120c28081250bf6)) (q (w 0x1ec02280b500e2 0xcbc20c813d04f6 0x27c028833a808b 0x21242348451093e) (w 0x1a2c0cb860b030e 0x222423e858d0116 0x140419780710516 0x474025813901de)))) (q (q (q (w 0x170c20c80450d32 0x198405c80bb09b6 0xf82028c5250832 0x194c267807b8a26) (w 0x65c0c38469093e 0x149436f80bb0b86 0xedc07e864b0b1a 0x3bc028864511ea)) (q (w 0x11420c804b0272 0xff435f40458a02 0xda2022c483008a 0x146395837704ba) (w 0x3b2092c2750665 0xbac1318027040a 0x8343dc852d129e 0x11424040278696))) (q (q (w 0x7cc1d4870a808b 0x7ce015871281db 0xf7a13ac02b1009 0x3f4089893b04ba) (w 0x9d41a58923051a 0x1a0213dc02b0aae 0x9ec145c413076e 0xd2c2df835b0302)) (q (w 0x4c4432802b04ea 0xac2ab827501fa 0xd6c0c0828a8263 0xac13a834b0b7e) (w 0x1c14339880084f7 0x9ec1c483d90517 0x4e439c80030066 0x19fc07e844d0262)))))) (q (q (q (q (q (w 0xac2ab82750696 0x1f429f41318392 0x1f6015812301ba 0xcc1ec802f0515) (w 0x16c4089807d109a 0x228c01281f30cfe 0xd2c49d81310d22 0xac2ab80fd04ea)) (q (w 0x1fec42688e280fb 0x3f42dd81a11186 0x4c445186010d22 0xac2ab82750696) (w 0xfc359407d80fa 0x2234015855700fa 0x16c41c481490ff6 0x14c08280fd026a))) (q (q (w 0x155c03e82750696 0xeec2d940dd8056 0x1a0404485350086 0xd6c0c080dd0826) (w 0x1acc13a834b00a6 0x14e015855700fa 0x17041dd804b0b65 0x1c3c3488175034e)) (q (w 0x1f4359813500a6 0xac2ab80fd0b76 0x5ac0d34053853a 0x203ec8a3051a) (w 0x13f43e283c30266 0x8341e883330696 0x141206ec35b09de 0x10b42824105885e)))) (q (q (q (w 0x13f41df84fa8227 0x14b406e88ce8263 0xbac17483e50696 0x1a240988597046e) (w 0x13bc38684f105c6 0x44c02240dd89f2 0x13f41e0810501ba 0x7d415b40dd820a)) (q (w 0xc61068030820b 0x62c3c9827906fd 0x1d5c3f2874d02f6 0x44e16983770b42) (w 0x13c2098c0bd09c1 0x13f427d800103d6 0xedc1dc83bd0776 0x10b4022413389de))) (q (q (w 0x5ae21b8044826b 0x62e27f80750b15 0x18520e4c3190fd1 0x119c22b41eb8862) (w 0x9d621c804483e7 0x20b213dc4330bd5 0xfbc169428b8642 0xa7613e8260851b)) (q (w 0x7840f1871f0b95 0xade1f8834a83c7 0x39c07080c90fa1 0x80a064c1550056) (w 0x80e1c381f5044a 0x112112c80f06d5 0xc840e442e3886a 0x24cc490837e8393))))) (q (q (q (q (w 0x4660a4811885d3 0x11218cc4010089 0xd14022432187ea 0xdb61f2840c868b) (w 0xd2a1c2c3e5081d 0xfcc022434b87ca 0xe261f68044870f 0x112155c3e50555)) (q (w 0xa7c022429b8536 0xa8e1518044853f 0xab2154c3e50551 0xf9422042ad87ca) (w 0x5ce1f28172873b 0x1121d1c3ff0089 0xf94373416d82da 0xfbe1f2872087db))) (q (q (w 0x1121f8c3e50ef1 0x1a3c02243f38a8a 0xff61f2878e87eb 0x1c62080c3e50201) (w 0xf943c643ff87ca 0x10361f286f88803 0x1f22207c6dd0089 0xf943ca441987ca)) (q (w 0x10d61f287d4885b 0x14b221bc3e5111d 0xf94232443987ca 0x113e1f2869a8883) (w 0x11320d2c3e50349 0x100c022444d87ca 0x115e1f287ea8807 0x1daa232c3e51141)))) (q (q (q (w 0xf942ce447d87ca 0x120e48e80448903 0x1d6224ac3e50929 0x1ea402244c587ca) (w 0x76e0ed8044899f 0x8ca0d1c1a30089 0xf940a5423387ca 0x136e43880448297)) (q (w 0x112013c3e5004d 0xba4022407d80fa 0x21c178828c808b 0x21e0d686970dde) (w 0x225a146c04b0ce1 0x7f615581fd1136 0x23a2174c4c7102d 0xf042ff43e5887a))) (q (q (w 0xf9404584330cc2 0x21ec40f42e985d2 0xedc27f43e585d2 0x1a2c3f984fd0eaa) (w 0x62423384710b8e 0x59423e817507ca 0x4f407781cb02de 0x10cc35c87450276)) (q (w 0x1c40418275087a 0x46c01f86a310f6 0x131c40a82e90016 0xc01f875c82df) (w 0xeec2f185e88313 0x72e0f385cb123e 0x2c448f84870a4d 0x24ac09a82530696))))))) (q (q (q (q (q (q (w 0x72c3d9811d0bee 0xb64166809d00ca 0x79e09b80b5098e 0xb4424381bf03f9) (w 0x5fc036805c83fb 0x19ec0df844303fe 0xb3c1b2811307ba 0xd2c43786f103fa)) (q (w 0x24ac09a817307fa 0x1ecc08e81170bee 0x114409b81e71222 0x61c3458469027a) (w 0x2640b780b50dbe 0x3dc07784c7032e 0x1c416c81ca8133 0x3440f086a51222))) (q (q (w 0x2662638099007e 0x131c35286a301a1 0xde401986988227 0x2640dfc04b0e02) (w 0x44c038868b027a 0x24aa04cc4c701de 0x474495411382c2 0x11c40e8813d026e)) (q (w 0x44c077818708ce 0x1a2c0984113807e 0x15c077813d0526 0x6fc1b7823f0802) (w 0x1c042b387c501aa 0x1c40418113041a 0xfc00580030d46 0x4c61e085a48227)))) (q (q (q (w 0x11c423386df030d 0x16620e5c03f03a2 0x26427241318262 0x1a8c08e80830862) (w 0x2c0e5813d026e 0x3bc0898181007e 0x15c01382928133 0xdbc120823f0802)) (q (w 0x237c2b380d5037e 0xd6c3e7820d0e02 0x9e01f800b0006 0x4c42388467114d) (w 0x4f4351807103a2 0x9c04c8161109a 0x13fa04cc16f0226 0xb3413985a10266))) (q (q (w 0x2d40ca81810106 0xc04c8369032e 0x13c201fc1cf007e 0x3fc27180270776) (w 0x13fc28280830116 0x9cc271803f06ee 0x20c04580ff032e 0x174201fc093039e)) (q (w 0xf0424c8113885e 0xfc04c83790a76 0xfe0e7808b01fe 0x1b40be882d03fd) (w 0x3f40a54099864e 0x148405d85be8267 0x5f61cb860c8297 0x1a8c43d803f0b11))))) (q (q (q (q (w 0x49c08f817d0696 0x5fa0e5c3970866 0x1a8c3ed80a10146 0x4cc40081730de2) (w 0x5f41a583570396 0x110c00580030bbe 0xe5c0938433023e 0x28e05d85208143)) (q (w 0x19241cb80a10295 0x19c05840a1872e 0x284474812280cf 0xdaa050c397024e) (w 0xe5c4954133894a 0x72e1e085148297 0xdaa0bcc1790162 0x2c20e7c86507aa))) (q (q (w 0x1b542af41e780da 0x1a404c84f10efa 0x72c2be85fd0162 0x52c22380a10782) (w 0x73c37880fd01de 0x49c08f83570696 0x2c0be800f072e 0x1d5c3cc873e80d3)) (q (w 0x4bc03483770e56 0xd2c1ab83a9039e 0x49c08f800f02fa 0x17dc0a58443072e) (w 0x5e40504069872e 0x3c1ab86f1088e 0xd2c0be836b0016 0xdcc1cb8127023e)))) (q (q (q (w 0x64204cc14b00d2 0x72c03685f7101a 0x4bc378809902fe 0x19fc1b4836b02e6) (w 0x52c221806906e6 0xd2c0938357023e 0x3c050817d072e 0x46c08840698016)) (q (w 0x2034c39700d2 0x19c294406d8786 0x7bc1ea882101a6 0x484099837b04fe) (w 0x1b441d7817d0696 0x1a409184330766 0x133a034c127072e 0x24aa04cc483068e))) (q (q (w 0x1a61cb8069026a 0x1d8c130804b0241 0xe5c3688277049a 0x2ba050c069024e) (w 0x114c05740d38d2a 0x143c0b382db0cee 0x149c286850b0a36 0x124c3c184808237)) (q (w 0x1e7c0ca80af0a16 0x46c1a1875505b2 0x1bc42af81e70a32 0x4d412a870101fa) (w 0xea422184470862 0xd5c04282130016 0x9941008267001e 0xf4c0cf8399005e)))))) (q (q (q (q (q (w 0x1d8c102884d01de 0x10cc08f812300d2 0x46e1cb81270142 0xb8404ec1f30139) (w 0x162430f84fd030e 0x2740c341218c8e 0xefc2c384fb08ee 0xb4c13980710242)) (q (w 0x19415d82b500d6 0x23f40f380b101ea 0x3bc08d84bf000e 0xf4c102819f109a) (w 0xbc3b18213010a 0x47c1cc8003001e 0x10cc22383a90246 0x49c1cb83570142))) (q (q (w 0x9444a9400380d2 0x1a400183b1075e 0x1852001c397024e 0xedc2c5402f8f96) (w 0x10cc2bf40658b12 0x10c40174069885e 0x30c139402f885e 0x2f4285406b818e)) (q (w 0x27609a8590810b 0x105a050c1950385 0xc8c225411b87ee 0xeac419822b044e) (w 0x112a08fc0e707da 0x178c23641218252 0x4a61e581278026 0x1cec1c681490221)))) (q (q (q (w 0x1014074841d01e6 0x3ce1d5844b0252 0x3844138149116d 0xd0c12a860d0223) (w 0x604217834b01e6 0x1122079c3ab026a 0x1d5a094c34304aa 0x4a60798129088a)) (q (w 0x1832093c1270cad 0x22ec193842f0fe2 0x3cc09481271266 0x3ce1d580e90796) (w 0x22ec17e84230eed 0x17a4371844b064a 0x7940f081f103de 0xb6408f83ed03da))) (q (q (w 0xd2c1d580e901ce 0x47e07980c9085e 0x1adc08183c110b1 0x784007801309a2) (w 0x1dea004c1810012 0x2419340138f02 0x10bc1a5801301d2 0xfc00040098756)) (q (w 0xd2c49185330027 0x12d2094c2d30ebe 0x32c133859f0b36 0x164c0a784e90cca) (w 0xcec3c38414825f 0x12cc256849f05b6 0x2dc27b41338952 0x4bc1f48133017a))))) (q (q (q (q (w 0x3242198181054a 0x2422580f307ee 0x12d2097c2bf0756 0x99c05e861105b6) (w 0x4bc2db81990cca 0x112c1fb80c90862 0x512097c3ab0012 0x10bc0c0812f0252)) (q (w 0xdb4159811f0192 0x2422580f301ce 0x9e425040098756 0x1b40a483dd0193) (w 0x10c400486471252 0x26079842f0756 0x10bc00488091165 0x702004c13501e6))) (q (q (w 0x6040aa87d10182 0xb4a079c0e101ce 0x47e3c4802d11b6 0xaac02d802d0159) (w 0x20c3b9831d023e 0x12e420d8928805b 0xf7416f802c815b 0x6f421883ab0b56)) (q (w 0x110407980e10302 0x20c352813501ce 0x1c2c2838532805b 0x1da208fc0950cae) (w 0xac4155805b1036 0x25408f877305aa 0xb40a480010896 0x2fc04184410d4a)))) (q (q (q (w 0x10c41d580e90186 0x6f421781350012 0x3cc070818101ce 0x240368520805b) (w 0x11ac056405b885e 0x17c407782db0f9a 0x128440089290a1a 0xf741b980c304f2)) (q (w 0xeac0a4877f1042 0xd2c21980090862 0xb40a2842f026a 0x1d2a016c05b0302) (w 0x5241ee83c10192 0xb425583c30002 0x3cc21883ab0302 0xd8c28a402d885e))) (q (q (w 0x1b40a4877f07ba 0x2421883ab0782 0x14840c0802d085e 0x1c52016c42f0012) (w 0x24290405b822e 0x49c2254009885e 0xf2c1e08343083a 0xf7c004802d01d2)) (q (w 0x1b2016c3ab07ba 0x26004802d0292 0x5e0c280170305 0x10c4205826d0d45) (w 0x124025869910fe 0xea4462402d8d86 0x22d421886128093 0xf842b481ae812b)))))))))) (q (q (w 0x1d404a8267045e 0x4d401685870012 0x1c4427d86050c3a 0x18a4024879f0f32) (w 0xd0c306806d0bb6 0x4d2016c6390782 0x1b43068861114e 0x112a04ac5a30c72)) (q (w 0x2542c387a707aa 0x127c19b83130866 0x744238847508ce 0x4f41e0834305b2) (w 0x5240a681af080e 0x1b40aa85bd005a 0x958c72 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,1941675),(3,5132066196709630052102306700738752),(4,139104395567159),(6,1026919682631073931),(8,1026919682631073939),(9,571996610391433972016887554094),(10,657604719695413264),(11,93702598165047054264844334),(12,846849518089030855946956030024),(13,616566986015761329824378511554),(14,114363102060679),(15,70729023428980979902242951),(16,8523413693231168676015),(19,626467483683381872981596790899),(20,1121523315305160857),(21,1581239),(22,76473745654670171150090342),(23,16980508762),(24,8523368657784785199298),(27,1117019163707097185),(30,1013423729169260689),(31,571996610391542078202509271095),(34,616566985868173859837609050226),(36,1139543210769096880),(38,7600842267176534622342),(40,75264524642109966758838415),(41,127005874454574),(42,12987642818567015686224),(44,156547503123621811077211596800599509188642),(45,932341891634405515),(46,15705161884),(50,131957100298294),(51,120958427046035),(52,1139507474493440166),(53,136354542829625),(54,1425515),(57,1121523315976560841),(59,3689740664197066539031),(60,1523770),(61,72845455409661261185933454),(62,72846304054465343981478002),(63,100067437764751),(66,15100985398),(67,1121514517198987417),(70,972895731307700371),(74,626472924403058042056573984824),(76,75264524655616365983866994),(77,12618090910408166268950),(78,12214747190),(80,1441253589946589201),(81,15705055338),(82,13893132430),(83,1135028066940559513),(84,16107921520),(86,130573139157396080288268344),(87,12618090910408166268998),(103,1058442681200550027),(104,873790146729820294),(105,13023919280029776404550),(106,113813212414094),(107,124804368777350),(108,19797934114),(109,74960559017599351705911430),(110,1013429227599626264),(111,873797843311214726),(113,1080969475833340048),(118,9335169526511208890573),(122,579424854020289055635369484460),(125,8634008573885799587975),(127,1040455773166362759),(128,1040433780785995891),(129,8523413684433464967302),(130,72846193315466752160186507),(131,111834013960417611940257874),(136,75264524664630714949877933),(137,129202415288454),(138,1058459725174530187),(140,1085496714558021798),(141,1693488158186733624),(144,1139544861982859464),(145,1053944578930204810),(146,1058469621383405766),(152,128656686399546),(154,2072690),(160,34154552728566677006131222),(161,1080959577744744497),(162,14362787926),(163,124528251687765581784162329),(170,139104932995265),(172,1085468127255666827),(175,9298280541962477576307),(176,129204361674891),(180,968375087236817043),(181,1794162),(182,100617327632498),(183,14429937839),(184,1121528813870227632),(187,75264524642109967228846253),(196,1058472368484507787),(197,8855256894083166822423),(201,1794204),(209,8634044614227690414194),(210,7785363769252576936051),(211,8892357563211104788655),(215,1035926881885814886),(218,616566986015747811327707029698),(219,128658296979510),(220,9335137988668561154249),(223,69823399115038421580660870),(225,1441187618644942865),(228,626468390562272581384421376207),(230,6711361570),(231,596758736424482141547269578918),(233,75264524664630714949877934),(234,1585333595798208599),(237,8523364149785433104498),(241,132506252238926),(244,1121515068766748853),(245,139103925256282),(257,41210956509473238913669925440562151592),(259,139103657795805),(261,1121523315238314134),(263,1026938926433427591),(264,1139547610761887925),(265,1085491219147350155),(266,13893034119),(267,963883583378350214),(268,120410483581067),(269,72846340947973834647601346),(272,8634062611032872960138),(274,8560329705972183736494),(278,1080987069696835665),(279,1121528812326477993),(280,129206576603275),(281,5111783787106089120697293175537779),(282,64685206127272410331078795),(289,131957100331066),(290,1053962173263995018),(292,9187564045424129581225),(293,995409880751382726),(295,8265136755452319170704),(308,15436726319),(309,106394622638973023098249308),(311,117269494288329120636485649),(313,1116998272919207993),(314,1532018),(316,132502896615563),(317,1531971),(321,9335174030110903509197),(322,96723216208178772049739824),(323,8892357580805304238225),(324,616566985868110797346587410584),(325,1139544862318403789),(326,8523422700980246274198),(328,932345737978658880),(333,118211795902578),(334,1085491219147604110),(335,120410819158130),(337,117112149532786),(339,981902380739747986),(340,963886882650996851),(342,981902380672106611),(347,15705333971),(350,16107405419),(355,12618009843414642122777),(369,1925234),(375,8412692696941886718105),(377,5050926654774266365506549070626955),(379,16108044444),(386,14564114486),(388,9298244509318241714379),(396,136905640812658),(397,8412710713539151020189),(399,100615784161418),(400,1099002567986659442),(403,9335079443521531822237),(404,1666456664415027250),(406,9187564043225576104141),(409,1058460275534569670),(410,8523229028602338467990),(412,106394770402106484475428961),(414,8523422700980246069393),(417,1139547611097399374),(418,129208120270962),(419,15705358563),(420,5030609578316005951349353750839435),(421,15705333875),(423,504460889471647778),(442,1621357445551800392),(444,932341339932147846),(447,75264524642111064458494120),(449,1121528812863619241),(450,1135041810500321395),(451,15235178610),(452,16443531378),(454,8892357580805304344770),(462,1135035763589070963),(464,1062978720112394410),(465,136905641074802),(470,75264524556531677361733805),(474,1085463728604979342),(486,4464621025927824416824),(487,1966310),(488,571993285735001815661434486886),(491,1040432681274695833),(503,9298280537014675341427),(504,8043753311868605218931),(505,9187564043225643262066),(506,101167351881842),(508,13872496542212319518776),(509,35365286531782856464203842),(511,1135044009322422387),(513,8338887703498350567538),(517,8634058125027579355278),(518,9187460451637516640371),(519,132505044328562),(520,128658297061440),(524,569508639874179046496250413171),(527,693273021356469244245145993233),(528,36573585072016539659739153),(530,75264192533143952200892568),(534,6863013045421294633075),(538,569508639874179046496250486899),(539,596757829619360382949032058995),(540,74962256293718162583183475),(550,8523413677836462268531),(551,6863017558368448749683),(552,3514649),(553,2810167),(554,3547457),(555,76171514199764863649734771),(556,3547417),(557,3187015),(558,3416435),(559,3186983),(560,16108044518),(561,14942313105852063088706),(562,6863013051470286495859),(563,3383607),(565,3547447),(567,80273610948675),(572,1035908187906162790),(573,14315123807345938333762),(575,1080944184179867760),(578,12618009843415447429145),(579,1121528813870399686),(580,3383631),(581,2810177),(583,1085494518957400233),(584,3514711),(586,9298280537012527595635),(587,72846045561347634380341390),(588,1053922586415644778),(591,3514721),(596,3383667),(597,9150639008432972570679),(600,116010826260627),(602,4464634536726706651192),(603,116009685147786),(605,11437526291493953937430),(606,623996742093032377856596467912),(607,8486466158039661658246),(608,7084382987553988771984),(609,5608458770086332391440),(610,981904029939548275),(613,16108011726),(615,9187496482082192269426),(616,16980140138),(617,72543814313632103021019278),(621,100616455217266),(622,15772106810),(625,684627416971264024),(633,76473745672688416541237442),(644,9150404798711757217846),(651,136905372786883),(661,819754099772031030),(663,819735405792378934),(664,206716307021912),(665,15705161775),(667,8634058125577939419334),(668,9298244509318241714380),(670,963869287847886934),(672,1008886590141939808),(673,9335174030109896605774),(676,124806851911818),(677,1040449725315334227),(678,119861331779735),(680,138550546104488),(681,1044962122311000233),(682,13825916982),(685,16107618358),(686,128657893679200),(687,14362820694),(688,14698332214),(689,10268860558),(690,15772074038),(691,114363102445743),(692,9187564044324550647983),(693,1085463729074946190),(694,1396207697464320022),(696,8265132242503218659472),(701,1035945575462789271),(703,8633913992795529773222),(715,1040449725382910154),(720,1121528813870317752),(753,136904701403248),(760,128657894522976),(762,1085468127255675049),(763,16108044494),(769,16913399855),(774,15705358542),(775,623997044324487282064853745838),(798,15772467247),(811,1026942225639678146),(812,113813010628689),(813,113813011112078),(814,16108011694),(815,3449209),(816,13892968598),(817,72846488431799447537066040),(819,13892763787),(820,3088695),(821,8634058125027579117706),(823,75264524628593670587252920),(824,8523422700980246069390),(825,14429905038),(826,68916594069877852527411339),(827,11437526296992653131814),(828,6863017558368784269427),(831,1044962122311065775),(833,990912329109119178),(834,2892097),(835,8264798949191549976654),(836,8412728724089973891266),(837,2398324453952576495638),(838,3383639),(840,1040432131183337622),(841,9150593984536427307062),(842,2892119),(844,113811266068650),(846,864771402401169472),(847,7932924192900087103622),(849,11745280139),(850,14430003350),(851,132504104665263),(852,1135044010932306022),(853,9335174030110903435433),(854,1085494517078286505),(855,1035945575462789254),(856,1044962120432017583),(857,1040432130981970062),(858,3579060207452397428761),(859,15503745190),(861,972895731307430035),(862,12654984380961251581974),(865,132505715417264),(867,16108044462),(868,1049465169229701254),(869,128657893621807),(870,128657894260832),(871,1080987070167130256),(874,4464580488031405129753),(876,16913121327),(877,1040455772629491847),(882,13651108582383788974135),(886,76473745654671270729228504),(889,11806461178466844139537),(891,1085491220020134095),(893,14698414144),(895,15101067328),(896,1040449725315760270),(897,8412710711340798935190),(898,114363102478511),(899,114363102445713),(902,8412728726839155589314),(903,1040432681274695830),(904,9187505493132019597506),(909,13872496542762007986201),(910,113813011087535),(911,1085491219147604166),(915,127007620407462),(916,1121520016703504534),(917,1121528813870252208),(918,188572754444368),(919,3579064714900986707990),(920,132502963167313),(921,113647919311233919278841905),(922,124528251687765581851271193),(923,616566986015761329823170355353),(924,8633913992245169733770),(926,1040449725517127830),(927,8560329705974331482318),(928,7084369463005371957271),(930,8486322025257252274310),(932,1040455771018895529),(935,2064537),(936,1121523315976364201),(937,1085494517749383337),(938,1121530463808970936),(939,1121530463808970968),(941,8412526041763293757582),(943,1040450275608510671),(944,1121528814205984976),(945,114363102224523),(947,69823436044572409723961478),(950,1121523315976298665),(951,188022327369750),(952,127008761258150),(954,16107970672),(955,571996609764109550677930729494),(958,1085494518957662409),(965,8265109701964690702432),(968,126458401448087),(971,16913350703),(972,9187505488733838868674),(973,873796744135131270),(974,75264524642109967430238414),(975,9187505488733100589209),(978,113811266027566),(979,1139547610493149365),(981,1121528812863414441),(982,113810862383150),(983,7084346957107501006992),(984,8634058125027579388042),(985,7158124910807975280774),(987,13893132463),(988,1044962122311327951),(989,75264524637605818181296335),(991,64987400589598832329089163),(993,118207634554904),(994,1040455773166624934),(995,69823804979453883109982342),(998,11437499272096421175334),(999,125908511481958),(1001,1044962121573064870),(1003,284752808613717738307371589654),(1004,13087727702),(1005,963870386017198219),(1006,15033966688),(1007,873799495061913738),(1008,8117522254519789093010),(1009,9298244509316563935374),(1010,1121528813870399654),(1011,72846193301955953345216706),(1015,1035947225669755014),(1016,1121528814205788361),(1017,11807033199947460124720),(1020,8412526042313250930856),(1023,12886155328),(1025,1053944579802652841),(1027,995415378779332754),(1029,1116978479696191577),(1032,12953501750),(1033,16107814959),(1038,2064577),(1042,1008923428546789520),(1043,1121528814205984944),(1044,1121528812326559913),(1045,7158165463545855164550),(1047,131957033476281),(1048,16913318094),(1054,1117015863091470423),(1055,1117015867252736089),(1058,9187564043223428407462),(1059,8634085150470546735193),(1062,96768768655499),(1065,576949579437753854169768378502),(1066,4746653365566915461945481910894726),(1067,2064613),(1069,1008925627905581208),(1070,596758131740044746872449204366),(1071,16107380848),(1072,13892968471),(1073,1135020365459497041),(1074,8744810635517526139046),(1076,12282126478),(1078,12885835840),(1079,16175112368),(1081,70730646913613845308473515),(1083,16107708528),(1084,113811735830675),(1086,7158160955548516860042),(1089,828762948898177171),(1090,1121523862846480534),(1092,1058459724167897239),(1097,124806650757288),(1098,74962256293718160435437736),(1099,1026919682631073959),(1102,1053968766440915078),(1103,103367622207080622914215958),(1105,1040432681274720431),(1106,1040449723772100783),(1107,11437499272096421175318),(1108,1121521114201645228),(1109,100615448510488),(1110,1053941280395296874),(1111,127006680727726),(1112,15705358383),(1113,15705358510),(1114,34760196392146288641253398),(1115,75264524642109965081100456),(1119,111829881506892948957519927),(1121,1026919682966642856),(1123,9150512885652569923662),(1124,1135024764042879065),(1126,16913317935),(1128,1040450275608486038),(1129,16913236116),(1130,8117553796213345214663),(1131,74961665925842512922214550),(1132,8412692695292820635790),(1134,8855401009271242760281),(1138,16108044335),(1139,1925313),(1141,16107659438),(1142,188030850195478),(1143,1135030265761964121),(1144,16913400038),(1145,15436316751),(1147,16913350886),(1148,16913400042),(1149,128658297012282),(1150,15705358492),(1151,128658297274458),(1152,584378731421040985658298343599),(1153,16913121393),(1154,15705161831),(1155,136355146301543),(1159,284752808613717738307371589657),(1161,2064609),(1165,138552894742666),(1169,128656686448704),(1172,136355147006072),(1173,16913350862),(1176,9335174030110903435477),(1177,1121528813870252205),(1178,9187564045425672847533),(1180,1860035030454681622),(1181,1040455772025577647),(1182,9187564043226247192749),(1183,8855446076609772716209),(1184,968379483135492160),(1185,15827824379233628250182),(1187,16913358938),(1194,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480456,get4 s2480456 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480456 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe22583270a3d 0x161c3d383d50702 0x101c2ed8629032e 0xb40a4814d035e) (w 0x1b423081550b7a 0xa2c38840c98c72 0x18a406480950c3a 0x101c1e083430bb6)) (q (w 0xb40a4814d035e 0x25631c806d08c2 0xbec3cf83a9017d 0x6bc203809509f6) (w 0xd0c016814d0292 0xf0423085db0c52 0x1e2a016c63900da 0x54c0b840958116))) (q (q (w 0x17c416d8928817f 0x3ce26184d48193 0xdfa08fc48b0385 0x5242d0875702f6) (w 0xa5c2424127829a 0x4be35584248253 0xd640fb81210c6d 0x1b4316412186ae)) (q (w 0x10bc3164133885e 0x4cc33f81af077e 0x3a4072835301d6 0x14720a5c85706aa) (w 0x80435a84f9016e 0x18a43e783690a7a 0xa3c217862d077e 0x7dc1a9813302a6)))) (q (q (q (w 0x3a407580e503f6 0xf6c13381210c36 0x215c437835706aa 0xf32090c14b0b0a) (w 0x18b2099c19905b6 0x484317842f076e 0x3a407580e50aa2 0x3a621d82ac81cb)) (q (w 0x3ae13a843f0559 0x39408286750fcd 0x4862178528820b 0xf1c458824108f1) (w 0x53e2ae861c8297 0x19520b9c44d1129 0x1cb4162417991de 0x191c30f82db02f7))) (q (q (w 0x5fe205813a82fb 0x60e072838d0039 0xd2c3a280270739 0x1ecc38e81150066) (w 0x2440b782cf0532 0x12c0f2868900be 0x8c110402781ca 0x30c04b87db0876)) (q (w 0x17c01382ad0096 0x1c741cf866a804f 0x1f6c01180250276 0xa6c14f80c3012e) (w 0x1a2402f804b004e 0x244a013c0e503ca 0x1f1c32e4191826a 0x24416782650736))))) (q (q (q (q (w 0x9f402f843b055a 0x1b1c0598191004e 0x25a013c02704fa 0x98a0cfc05f0186) (w 0x6be01382cf0166 0x9c0d7801d033d 0x67e154816a804f 0xab40d7c1350a51)) (q (w 0x157a0c9c0bd0326 0x6f6049805f01d6 0x21ca074c0e905c5 0x70609c805b01fa) (w 0x17c01380930325 0x12c0e08698804f 0x67e0cf82a68327 0x7d40fc893f0469))) (q (q (w 0x22240758193033e 0x17c0f2804b0f66 0x1b1c049808f004e 0x3a602f809301d2) (w 0x70619d86950585 0x72e15681350c4d 0xc7a0c6c1950319 0x11540e180150172)) (q (w 0x1c410082c30926 0xb741bc8001052a 0x7943cd818d037a 0x23c25b88ab0522) (w 0xdc40a541e180be 0xde4000854903c2 0x78602f808f096e 0x80400a811f0585)))) (q (q (q (w 0x784130825f0076 0xde4000829500e2 0x1e6c0c681bd05ba 0x12dc455829103ca) (w 0x70a08fc05f011e 0xcec00a84a308aa 0x63408f82670502 0xa443cd800105ba)) (q (w 0x7941bc84b71156 0x3a40de808f00be 0x20fc2a188c8802b 0x99c1c6833b055e) (w 0x39401581e504aa 0x4d446482c2823f 0x86413182ad0402 0x11d4346849f023e))) (q (q (w 0x636020829508e2 0xa9c40382b50ae1 0x20f416241e18432 0x3940ca82950cde) (w 0x47c157849b0d1a 0x7440f0838d04ee 0x794027813f031a 0x5ea027c0e50056)) (q (w 0xa54133828101e6 0x14a405c84de81e7 0x3cc10c82ad026a 0x204013805f00e2) (w 0x5407481bd0126 0xdc15684ce81e7 0x994358823f068e 0x7043ab883e823f)))))) (q (q (q (q (q (w 0xf6408f82010d5e 0xabc159823504ce 0x64c3ad819f03ea 0x4444815904f2) (w 0x9c14a8071009e 0x3a40de808f0102 0x24c00a80eb0082 0x13e07280f300be)) (q (w 0xac11f82ad10d9 0x99c10081c081e7 0xb74079826104ca 0x54020804f09d6) (w 0xac02f829500e2 0x560de80930102 0x409e88890325 0x124c22a81c303a2))) (q (q (w 0x20f431282c3033a 0x135415782b30eae 0x98425f8281071a 0x6f414a81e500e2) (w 0x16e412a868701d2 0x3ac04084f70056 0x9c04780150a82 0x13e072805f0126)) (q (w 0xa9c0fa82350d99 0x24c12c823f0482 0x23c02f80150a82 0x13e100804f004e) (w 0x13c132823f0395 0x24c00a86870a82 0x9c02f8255011e 0x13e18782ac802b)))) (q (q (q (w 0x4d2074c30b100d 0x17c0138627009e 0xfc081404f857e 0x41414d834b029e) (w 0x90430f83b70c42 0x51404882cf012a 0x7942c185b9009e 0x1f1a027c015004e)) (q (w 0xfe00a8091007e 0xb1404ac2670e59 0x25c41f80eb803a 0x17c14a8071028a) (w 0x202a079c015004e 0x40e24d833b0162 0x61c0a580ef12a9 0x914019810308ce))) (q (q (w 0x96c15a82b10532 0x794133838d04ee 0x52c000410381ca 0xfc0818567023f) (w 0x24402f80710696 0x227201fc0f3059e 0xa6c1c681050062 0x24416582cf007e)) (q (w 0x39402f81e501e6 0x159c018811e807f 0xad415888d281e7 0xb3c1a180f3071a) (w 0x79412a80910596 0x394027803f00be 0x4058849681e7 0xad415987571162))))) (q (q (q (q (w 0x8c0238183055e 0xfc079809701d2 0x54013805f03ca 0xd0c2c84023809e) (w 0x127c19d8509007f 0x7440e187ac81d3 0xa0426480e908ea 0x104019826304ce)) (q (w 0x24416582cf0a5e 0x3a600a805f04aa 0x51404b82dd01d5 0x1c401184e701d2) (w 0x13c00a805f052a 0x3a618782448047 0x1f6c023802501aa 0x3ae00a805f012e))) (q (q (w 0xbcc297819709c5 0x24416582cf0852 0x8c0ca827301d6 0x9ca011c01500be) (w 0x3ae07281950cde 0x1042079c3430b8d 0x3cc2e282e10eee 0x41414d834b01d6)) (q (w 0xb2c167894101aa 0x1a7402781e500e2 0x15dc275805f04aa 0x72075c0150046) (w 0x25c16e8485012a 0x13ac2bb80eb028a 0x5402f82950046 0xab4171401d809e)))) (q (q (q (w 0x74011c23d00be 0x2540488112812b 0x7602f801d0482 0x11e400080f10281) (w 0x1d9c3e183790a5e 0x794038847f1282 0xb2c048801500be 0x8a449f81be812b)) (q (w 0xadc075c7b90f8e 0x17c0f284610062 0xb2c0488015004e 0x7404a82410476) (w 0x743ed80e8803b 0x8dc1534095802a 0x232416240f183f2 0x4d402a849b0d1a))) (q (q (w 0x8f413182ad04ce 0x11c01280f1012a 0x13c00e8145012e 0x5402f829500e2) (w 0x3c401180e8803b 0x8e00a805f0fb6 0xb3c1f881351039 0x74011830f0596)) (q (w 0xd241bb80ea803b 0x17c0f280310f72 0xb2c0488015004e 0x1d1408f40478082) (w 0xd2c0208033008e 0x740fc829b048a 0x24400a805f061e 0x904089401d8046))))))) (q (q (q (q (q (q (w 0x17c0118091003a 0xab405b81ae803b 0xc3c02f801d0106 0x8e0368648803b) (w 0x8c36d874f012d 0x5ac21d834b0862 0x1f1a011c05f002a 0x8c04882cf0e3a)) (q (w 0x5ac1a5801d002a 0xb3c2bd40238876 0x22cc02582650cb6 0x8e21d801d0046) (w 0x12640be80410cb1 0x11e363806d07e6 0x193a027c1350c91 0x1cba04ac1350eae))) (q (q (w 0x2dc293851b05b6 0x99c02783b7012a 0xa5403880470e0a 0x8042a6801d004e) (w 0xacc1568097028a 0x8c15381f50d5e 0x5401282cf00be 0x17c16782ad05c6)) (q (w 0x2cc13240158046 0x236200ac01d002a 0x7607282cd05ce 0xbba011c0e503fd) (w 0x394386402581ca 0x11e0728710804f 0x32008c0e50021 0x3943cc400d81ca)))) (q (q (q (w 0x17e0728656809f 0x1e7a04ac0e50635 0x39410740b381ca 0x3ae072832681d3) (w 0xe32078c0e50ce1 0x3943fc40f381ca 0x41607287028207 0x2172089c0e50e6d)) (q (w 0x394143411f81ca 0x52e072875a8283 0x3d20bdc0e51185 0x39444b40f581ca) (w 0x1e072800682fb 0x6a0c1c0e50435 0x3940d3401b81ca 0x64e07281b4831b))) (q (q (w 0xdfa0cfc0e50465 0x39419e41a781ca 0x6d60728202835f 0x11203ec0e500f9) (w 0x3940e4404581ca 0x706072828c837b 0x12ea072c0e5024d 0x1efc04b412780ea)) (q (w 0x48c00f800b0d46 0x25e02586990272 0x920e1c0bb0a21 0xc42cb83df049a) (w 0x1d7c00a88d08063 0x70404581be8393 0x72e1e085c8837f 0x786196804f0391))))) (q (q (q (q (w 0x12b424888610edd 0x7740ef816707d6 0x72c430806c83cb 0x7b605b851083cf) (w 0x13b439c81970ad9 0x11ac33081ed0fb6 0x12c0f3876f0926 0x70c2d7838b0302)) (q (w 0xafc0e5827b00da 0x7b6077868a83cf 0x1c404187d309da 0x7042b3813d07b2) (w 0x173410680e9037e 0x70c2d7806d03ce 0x10bc2f540838396 0x72e21e85948387))) (q (q (w 0x79e0ee81df0dc9 0x20c0f7c1c30bb9 0x5440e885ae8107 0x99c1b983e1027a) (w 0x126c259833b0836 0xb04249868d08aa 0x7c60ee81d905b6 0x177208dc3730235)) (q (w 0x20c2ec81c3077e 0x70e09a85ea8107 0x15620f9c0bd0a21 0x7d604185e1077a) (w 0x20c2f083b90bb1 0xedc17185dc83ef 0x12b40f380830bc2 0x17841db85dd0396)))) (q (q (q (w 0x24447641cb8106 0x1732048c66100e2 0x10c120870103ca 0xedc2ee809108de) (w 0x20c2f0827b0b2a 0x72c24881f703ea 0x7d443088ec8123 0x3c20e5c1cb0922)) (q (w 0x72e0fb81cb0116 0x72a013c125004d 0x24604881f50096 0x178404883bb0b91) (w 0x4e2041c1c30106 0x6f419f4091829a 0x12c03681ee824b 0x17241e081ee837b))) (q (q (w 0x20c2bc8673037a 0x6540f885e6837b 0x4640b087df1152 0x17742ac80fd0042) (w 0xf041e485e10bb2 0x75c12a83bb078a 0x72e2e680830af2 0x19840c780a10ab1)) (q (w 0x15e401585af0112 0x63e05c84cd0106 0xefc03686b30bb1 0x10411887630bba) (w 0x99c10a818f08de 0x126c1f5833b02ca 0x1234346845508ba 0x13b416e82c10926)))))) (q (q (q (q (q (w 0x7640e585c9016e 0x20c2bc81dd03be 0x70c2e981bd0b9a 0x242041c1f30a22) (w 0x254294409181ee 0xcac1588104812b 0xc5c18a83fa820b 0x2e402641658106)) (q (w 0x2e044800b000a 0x4ac03682e30c91 0x63e16d833a809b 0x6f6395882507dd) (w 0x19e20e1c2dd0675 0x4d432741cb9106 0x766348800083af 0x136a0eec4cb1026))) (q (q (w 0x41c01041df81fa 0x126c038818b0952 0x2e411681c3116a 0x13fc40984cb0002) (w 0x62e304832f052e 0x115422c841f03a1 0x22d42e08493032e 0x1c42c580bb0136)) (q (w 0x2a430b866110f2 0x193a0f2c85f09fe 0x7be36381e7885e 0x182446e84d903ca) (w 0x185c42f81d70316 0x18820c5c0b90152 0x62e291818b017a 0x7ba0f2c0670389)))) (q (q (q (w 0x62c04580b50096 0x95c183810683df 0xcec24d84890952 0x42fc8621045a) (w 0xb64100867f0eea 0xb5c41780350072 0x184387867305a6 0x204c26581dd0002)) (q (w 0x75c054861703de 0x17da01ac18b0116 0x19840a1406183ce 0x22c0e885230172) (w 0x162c0cb80610316 0x2a642f84ff006a 0x1cf43e382950651 0x11c425486610cba))) (q (q (w 0x22c00285c10152 0x75c0b380610316 0x1643b80350b16 0xd60c5816f11d5) (w 0x1601a80050b4d 0x11ea01ac08308c5 0x20c02c40618106 0x2a6041826e80b3)) (q (w 0x1a03bc08300ed 0x7c2bf400782aa 0x20e01580da803f 0x1cf206dc19503a1) (w 0x58a083c1c9098a 0x199a0a1c02b08ca 0x196c04a416f802a 0x1a0a04ac23f0862))))) (q (q (q (q (w 0x5bc188405f80be 0x5bc007809482df 0x2007c041047e 0x3f442240958e72) (w 0x193c354853882df 0x171a0c5c649076e 0x154422a81b103a2 0x2bc0ca88290926)) (q (w 0xb8c15c86190eaa 0x4f449982d90876 0x82401182010e56 0x10242a841b18bda) (w 0x8c0d887570706 0x6c649985ed0412 0x6c41b4839104bd 0x62c32786a90ec2))) (q (q (w 0x1a140e8418b86b6 0x6f20d8c8630676 0x193a0dec37701ca 0xcd438741d79206) (w 0x56e0ad875283bb 0x7220f7c6b10001 0x5ea00ec0f1003a 0x3c609c813b021e)) (q (w 0x2045c08b0d75 0x8043eb410f82a6 0x4ee133833104c6 0xa120c2c46b0309) (w 0x28c23884b30e66 0xd7c1ba41f18826 0x129c21985a50f9a 0x8741238649006a)))) (q (q (q (w 0x127c20d83f90676 0x11cc23a84670cbe 0x16fc1e6862b08e2 0x219400040358146) (w 0x7ce09e80ef025a 0x127c0f882670675 0x20f8c46908ce 0x1f34077812d00d2)) (q (w 0xf3432181f1027a 0x39c0c080a30b7e 0x4b421985a4825b 0x60401a82850c92) (w 0x1922096c0a30826 0xf3432188ad0012 0x4b609680a30b7e 0x22c400080690c91))) (q (q (w 0x4f41f08753021a 0x28c2098181050a 0x1f342d2406981c2 0x1924225843303e6) (w 0x1a413384b507ee 0x190c18981f1025a 0x104c0c08285079a 0xd605185bf006a)) (q (w 0xd6c10386f71209 0x4360a4800080d3 0x26a096c68d028d 0x4f40e8409b8d7a) (w 0xd741b086d4828f 0x1c6c10f81648293 0x12cc04f83370a62 0x124c34684590936)))))))) (q (q (q (q (q (q (q (w 0x59603a82c70e5e 0x1cd20f8c42f1061 0x7ce397868d04ce 0x20fac56b0001) (w 0x19a43e641f7845e 0x18fa0fdc3730836 0x3c438741fd920e 0x6b60d683d683ff)) (q (w 0x80e29181330a4d 0x206cc0d9002d 0x7740ff4137826e 0x3cc19941ff81fa) (w 0x17b428282e7004a 0x8161258536804b 0x35c021840b0d65 0x198a021c0fb1276))) (q (q (w 0x14dc37b824d05b2 0x81613e82050e3e 0x10e10681db0085 0x1ee416c80ef03f5) (w 0x157a0edc1c90f8a 0x7ee16c82db0392 0x9e0e4820d004d 0x20ffc1ff0001)) (q (w 0xb3c0d2417382e6 0x1acc0198738840f 0xc140cc81da8413 0x72c415420f8392) (w 0xedc32641cb81fa 0xa8446a42198c8e 0x18622f80608437 0xa7207dc0fb0001)))) (q (q (q (w 0x88613e87e3097a 0x1302065c0cb0a09 0x1e7439585a101ca 0x5de1bb873f02ee) (w 0x69c0a987a7116d 0xddc499872b02b6 0x1cfc172893082a7 0x145c1bb81530282)) (q (w 0x1161c180448283 0x54e18c81b3084d 0x19fa0adc4050045 0x5a2113c42f0696) (w 0x5040bb41698342 0x57a114c42f0696 0x6ac227415f85da 0x10bc1a581408457))) (q (q (w 0x209c1d5852a8283 0x168407284250366 0x8b61bb83050d56 0xd6c0e482e507a1) (w 0xc4181422f814a 0x1cf435282af01e6 0x782018c1c90d86 0x103411741e18a2e)) (q (w 0x8de36d847e8467 0x2ec47382bd0145 0x106c1af87cc847b 0x141432086550336) (w 0x127432f84a308d6 0x141409486188337 0x2b4398833a8253 0x1f34234846b093e))))) (q (q (q (q (w 0x65404b8131118e 0x5442bf80ef0d4e 0x30409a83c100da 0x2447380a30056) (w 0x2ec294823d02aa 0x474000406d8fba 0x28e09c8000812f 0x57205dc14d0001)) (q (w 0x3f400040c18256 0xe601c800081fb 0x2025c04b0001 0x45c00040f781ee) (w 0x47611a8000822f 0x2098c12b0981 0x58400041398e3a 0x5463568000829b))) (q (q (w 0x20aac12b0831 0x1ec400040e981d2 0x5863d9800082bb 0x211ac12b0869) (w 0x200c000423d8f6e 0x40e08180008497 0x201ec03d0001 0x1984000424d909a)) (q (w 0x94e43e800084a3 0x212bc5670001 0x214c000425b8d66 0x98e21b800084bf) (w 0x2136c67f0001 0x7c000426f914a 0x9d609588b6803f 0x213cc9010001)))) (q (q (q (w 0x1a8c000427b8bea 0x5660ac800084ff 0x183a067c0cf0001 0x1db400042858256) (w 0x3fe07f8000850f 0x2145c12b0f5d 0x52c000411f823e 0xa362b480008297)) (q (w 0x2147c5530001 0x228c00040f581ea 0xa4e44480008523 0x74a0c6c18d0001) (w 0x8400041d38256 0xa561da80008043 0x2112c12b0449 0x1c14000407d80fa))) (q (q (w 0x1ee03d80008533 0x208cc1190001 0x70400040e581ca 0xa6e36d80008383) (w 0x205fc0bf0001 0x73c000405b80b6 0x45608a8000839f 0x20c4c1890001)) (q (w 0x15fc000429f86f2 0x6fe0df80008543 0x2a048c0910001 0x77c000400b8256) (w 0x50e0a1800083bf 0x20dec1bd0001 0x6b4000416f82de 0x3c60788000835b)))))) (q (q (q (q (q (w 0x20eec1dd0001 0x4ac4574227844e 0x8ae11580008257 0x20bfc17f0001) (w 0x72c00042098412 0x8de11b80008397 0x2021c0430001 0x56c2144001845a)) (q (w 0x22fc1a2415b86fa 0x1b4408422d8682 0x942015c0c70056 0x149a036c8a700e2) (w 0xac2e340c7816e 0x942153c42f054b 0x4ec0ea42a99236 0x14140cd80750386))) (q (q (w 0x5140bc8529016e 0x12c0cc81810552 0x5240b2413b8b5a 0x2dc282843b0c32) (w 0xaa40a281790a52 0x66421786410276 0x23340c08189054e 0x4ee2178831085e)) (q (w 0x189a0a4c13d0361 0x10bc32a842f0276 0x195209dc42f1226 0xd341f34165885e) (w 0x10bc478419b86a2 0x70e21789128363 0x9dc11c827907bd 0x1d40c241d5874a)))) (q (q (q (w 0x4a42828493032e 0x616313874f0253 0x9e60b3802b0b8e 0x13c14f808b0045) (w 0x22e11e80e902be 0x9e60a282790b59 0x6240ea843b0116 0x4ec0d8842f0302)) (q (w 0x70c171842f119a 0x1f6c13f408b83e2 0x60410181448277 0x11ac06c41898a36) (w 0x6c635e889e81b3 0x153c19c80d90945 0x45448d40d98c6a 0xd6c06c81c1041a))) (q (q (w 0x189c05b81670332 0x10ec09440d98172 0x5143138167016e 0x4840c0842f01b2) (w 0x59415384dd0116 0x186403a81b081b3 0x70c06c40cb8196 0x66403b809a81b3)) (q (w 0x4561de81e680ef 0xef4326412181b2 0xfac48d854a8363 0x11c413384a90462) (w 0x1c1a0f3c6f30842 0x940f384df0502 0x83410783410c4e 0x960b381810392))))) (q (q (q (q (w 0x18d40bc8077128d 0x940c081450a9e 0x195406c808b0db2 0xa9c09084dd085e) (w 0x6640658528804b 0x1b64013843b028a 0x22c0c084dd085e 0x59401282a701b2)) (q (w 0x22c0c080d90256 0x9e2298186804b 0x10aa012c02505c5 0x189a03bc0b302b6) (w 0x8cc13c40cb8252 0x10bc01281810096 0x75a06cc08b0876 0x48608a80d9085e))) (q (q (w 0x6f416980cf1235 0x522067c0e508ae 0x14140b880bf032e 0x33c16c82f1009e) (w 0x51205fc6270a2e 0x59c0c080bf030a 0x48406c85c709ba 0x22c012842f0876)) (q (w 0x6cc0d340bf8056 0x145c05985a10052 0xa406585c68053 0x64c26e814502ce) (w 0x10bc0c0802b03c2 0x9409085170876 0x10bc36c40cf8116 0x2fe06780bf01cb)))) (q (q (q (w 0x36a067c11501b1 0x2cc25785a108aa 0x145c30c80cb045a 0x51426e82a502ce) (w 0x7840c98111027a 0x145c21d83a7126a 0x22c0128181019e 0x6ea065c0bf085e)) (q (w 0xfbc1c28755014e 0xffc0ab819f104a 0x145c1bb8933126a 0x60401580cb0242) (w 0x39c217808b004a 0xb8c0e180bf01c2 0x2c4071806e804b 0x1482037c6cf09a6))) (q (q (w 0x94230408b817a 0x17041db85be814f 0x187a058c0250056 0x4ea05fc3b70266) (w 0x8dc0c480cb816e 0x51410c80bf000a 0x942fb834b0872 0xbda05fc181014e)) (q (w 0x2c405f80cf817a 0x12c11740bf804a 0x3661a585f700e6 0x36e0cb80750135) (w 0xbdc05b84fd108e 0xbda070c181028a 0x1411b80cb004a 0xd2c01780e1076e))))))) (q (q (q (q (q (q (w 0x90c05f80d90bee 0x60401280a70162 0x23e2017c025019e 0x94472802f004a) (w 0xbe01288f9026a 0x76c0a287410135 0x1bec2db87ff04e6 0x604208892303f6)) (q (w 0xd2c01585c50b26 0x4d401585b9004a 0xa7a04dc02b0dfe 0x12c00785630536) (w 0x2c600981c0814f 0x3bc09b813d0d15 0x2fe01280950246 0x7c364800307b9))) (q (q (w 0x940c087a50542 0x1b2001c02f0012 0xa00fc19908ce 0x7c23881d1027a) (w 0x26c0fe860d0332 0x146a001c079004a 0x48c13380cb031e 0x74409e87a500f6)) (q (w 0x7c0a284710936 0x240c0820f0096 0x664012834b005e 0x9405b805c819f) (w 0x2b4398818e81b3 0x1f34234846b093e 0xbc00482a101de 0x26c0cc8079004a)))) (q (q (q (w 0x91c030801681c3 0xfe419b818f043a 0x197c24f80ad0336 0x11d422a84670952) (w 0x4f40e8847108e6 0xd6c0b380c901c2 0xc06785f10332 0x5e012809b00f2)) (q (w 0x9fc075806701bd 0xa8407b810300ba 0xbc3be80ff0012 0x941a580130d4a) (w 0xdac08d844a8027 0x9ac0778313039e 0x119c32f849f0cee 0x1fcc238847308ea))) (q (q (w 0x364009813d021e 0x33c2f88017028a 0x26c01781810332 0x1e40b380250696) (w 0x32c29340138006 0x31c2818075017e 0x24a402580b1028a 0x240c080030026)) (q (w 0x941a5809b005e 0x9405e88fc8007 0x1ec23881468027 0x60413e804b003e) (w 0x2f402e40178332 0xc012802f002e 0x243a00bc09b00f2 0x140c0a2820105b2))))) (q (q (q (q (w 0x2c40358257024a 0x5c494827d0186 0x26c01781810026 0xc03c80250696) (w 0x1640f54003826a 0xd2c01a820f028a 0x12ac09a85470302 0x169432381fb0c8e)) (q (w 0x14cc1e386cb0792 0x9401588b10786 0x22a009c0030136 0x9400980030786) (w 0x4e05e85268007 0x42c03b804f0511 0x9d411283a90d56 0x5e1bb836b03a6))) (q (q (w 0x101c3e681950ea9 0xa1c1b581a701de 0x7e1bb80090696 0x744133813d00f5) (w 0x119c24f84710676 0x1044025806d08d2 0x183447d88b10056 0x4d41e2834305b2)) (q (w 0xbc0018025005a 0xa3445640358302 0x12413b80bb07b6 0x65c27e80b30752) (w 0xefc1a185df006a 0xb40a7860d078a 0x9401584111162 0xd6001802f0012)))) (q (q (q (w 0x13a403a8027058d 0x250c27a40278b3e 0x9c00f890f08d2 0x8441d4804f028a) (w 0x6540d984310306 0x1d5c3aa82d90446 0x3bc10081a7080e 0xdac00b8369051e)) (q (w 0x2401281810696 0xc1bb83cb0bc6 0x5e01a8135005e 0x23fc0a280db09f9) (w 0xb643dd82eb05f2 0x23ec30683bf00d2 0x6040158411005a 0x5c001802f004a))) (q (q (w 0xa4097401f826a 0x178c1bb8283008e 0x6040158017003e 0xc01780090796) (w 0x244a004c2a50007 0xc47b40178006 0x9e08683ac803f 0x255200fc025003d)) (q (w 0x1c409e850503da 0x6fc380801d0066 0x12c15481c101d2 0xa6001874e803b) (w 0x27c0c7821f069d 0x1b542348451093e 0xb603a8199024e 0x3bc12887db0129)))))) (q (q (q (q (q (w 0x5140148505005a 0x19540fd804b003a 0x6042a786271256 0xd6c01280030796) (w 0x1e5c004802f003e 0x2600b8003004a 0x98200bc21b01e5 0xddc395830900fe)) (q (w 0x15417a83f2803b 0xf2c2f1826701e6 0x35c06887e48053 0x69c0a9885a805b) (w 0x24cc02281f70a72 0x96402f403586ee 0x29c00e842505fe 0xd2c1ce87e506d2))) (q (q (w 0xf2c2f181810056 0x7c048837703c2 0x24012804b0fc6 0x252022c003005e) (w 0x7c012815d06ce 0x5d4190813b0096 0xbd415787550376 0xd407983f30746)) (q (w 0x12c048804502d6 0x940c0802b03c2 0xbc1e585e30006 0x94495801f0012) (w 0xc01287970006 0xddc1848298806b 0xbc001803504fa 0x1340128009003e)))) (q (q (q (w 0x9f400e87e50696 0x2401280030302 0x24ac01a802f003e 0x942001c0250006) (w 0xc2c840098526 0x7e2178009003b 0x25409c823f02fd 0xbe00f8460804b)) (q (w 0x159200ec1350039 0xa4c0ff40358006 0x1161e7804b006a 0x1141a5817300c9) (w 0x274024c3cf0006 0x1bc066404d8006 0x20402ac76300ae 0x96c04a82090146))) (q (q (w 0x13407e81df03fe 0xf3c02482e30096 0x24c12840498056 0x3c1298250809b) (w 0x3d202ec23d0096 0x6840e5405b80b6 0x96c051809702f6 0x17e07e86b70456)) (q (w 0x50a030c0030ab5 0x25408b876300ae 0x3f412d805f0146 0xbc0258061042a) (w 0x7600e80578092 0x28c04a820900a9 0x12c0d681df12aa 0x15c00e80fd05c6))))) (q (q (q (q (w 0x760158049005e 0x74024c0030109 0x15e42a866a80ab 0x1d2412583870521) (w 0x45c01e814302c6 0x255404a80a30412 0x15407e80450096 0x76017801d0056)) (q (w 0x6da017c305007d 0xb2201ec003006a 0x944100807103e6 0x2dc06584e702ba) (w 0x15842c082970a16 0x7242af85830d26 0x15dc017858f060a 0xc0158255003a))) (q (q (w 0xe7201fc035007a 0xa7437b8125061a 0xc14025803f04fa 0xf40018035003a) (w 0xf60018591026a 0x57c02781e90045 0x13c0468022807f 0xae4011404582be)) (q (w 0x97c3f884270856 0xfc25f839f072a 0x854052811f0342 0x5f201fc1d5085e) (w 0x940fa825f0f4e 0x12fc02b87ef0066 0xce00e843101f6 0x52c11d81690d3d)))) (q (q (q (w 0x35401382610f22 0xcc00382e504ee 0x53a003c0fb003a 0x1bda013c0fb006e) (w 0x6d43c883db088e 0x3b412281590cce 0x9c13e829d04ae 0xf400e801f00ba)) (q (w 0x9a019c23d0096 0x74019801f0442 0xd0a013c04b007a 0x17401f839d000e) (w 0x12c11e80270456 0x1e01e801d04aa 0x564006810d00b5 0x68c0b0400d803a))) (q (q (w 0x8a013c0a500ae 0x8ec20780150806 0x3402684bf04a2 0x3ec1a3805d004e) (w 0x8f4025801d0012 0x472003c03d000e 0x252006c24d07b2 0x1f143b8800d0096)) (q (w 0x7400f834b04da 0x3601e800701fa 0x20fc0e8893908e1 0x1c4040813d0402) (w 0x28c01280950426 0x157c025895504a2 0x14c004816b0086 0x3403e819501fa))))))))) (q (q (q (q (q (q (w 0x2601e801d000e 0x7bc078825d1265 0xddc0b787e51152 0x3f4006807d0012) (w 0x1e00e803d000e 0x1c45880098c7a 0x162c1de8006801b 0x34c0c740158006)) (q (w 0x99c30b855f0402 0x104007870104ca 0x1423f82410462 0x3400381fb077a) (w 0x141de8620800b 0x5400680070202 0x1617180070362 0x2ac08281e50199))) (q (q (w 0x12c407980f90666 0xabc0d78107034a 0x72404986a50e7a 0x34217802b041a) (w 0x1a3400c40158876 0x2a4238801988b6 0x67421081d104e2 0x2dc26f8505027e)) (q (w 0xa5c18a85290172 0x153c31a861900b2 0xe2c1ad800704aa 0x542af843b085e) (w 0xd4153800d03f6 0x19542178627000a 0x1a002c2e3085e 0x1400185890786)))) (q (q (q (w 0x1c2188796802b 0x191a00fc005003b 0x239400340238786 0x16fa013c005004b) (w 0xce003802b0786 0x12c41ec81950cc5 0xb5c083803107aa 0xc610680930f72)) (q (w 0x2a413880190e69 0x135c27e842104ce 0xc5429080b9016e 0xc42af8059052e) (w 0xd2c1ad800704aa 0x54019802703f6 0x18542a3862b001a 0x1c1e1801f000a))) (q (q (w 0x1b2c00280070046 0x1e5a00ac005000e 0x540028007026a 0x9400ac1c3000b) (w 0x7600a801c8033 0x83406e819d0409 0x13f409680ae803f 0x14dc10083c30c2a)) (q (w 0x7c2af830103f2 0x30c09282d90372 0x9f4019801d073a 0x3400280070032) (w 0x4c0028191002a 0x9540174005800a 0xa12009c003000a 0x56182834b0686))))) (q (q (q (q (w 0xeac49984f30895 0xc24130401982fa 0x10bc3018006803b 0x4c00fc00711ca) (w 0xf7c14583a08027 0x8e41d282770492 0x19cc0aa803b008a 0xafc0f080930fb2)) (q (w 0x10bc10a80070056 0x1252011c00505c6 0x115444281d1032a 0x137c2518071027e) (w 0x99c140833b116a 0x186428288c90316 0x44c0c983770796 0x1c15380090a2e))) (q (q (w 0x8c2af842f0876 0x1400f801305c6 0x1a004c42f0c4e 0x62011c0091162) (w 0x1f943a887a70306 0xd2c01183770a2e 0xd0c09a84310372 0x14009801f04aa)) (q (w 0x24cc06040198012 0x21a400b803b00a2 0x121c03980d1033e 0x8c28b87e50ea2) (w 0xac1a5839d001e 0x7c0098215000e 0x3e00c8009000a 0xb200bc0190549)))) (q (q (q (w 0x115405040258a2e 0x137c1d184a30eaa 0x145c14080f30052 0x5c0128041003a) (w 0x640048215000e 0x157c1bb8013001e 0x1400f802303c2 0xfcc15d8062802f)) (q (w 0x5f449980f30546 0xfd426d816d0356 0x8c28b80170112 0x7c007816b0132) (w 0x1b2c00480050026 0x142a004c0070012 0x314060400f8006 0xac1a580150ea2))) (q (q (w 0x6c49e80070006 0x9f4395825503c6 0x7c002800d0012 0x4241c487e48027) (w 0x31409880c10eaa 0x9f449e872b0026 0xac004800d003e 0x75c002c005000e)) (q (w 0x1e00285f7085e 0x1832004c0050a29 0x464449400d83e2 0xac11380008027) (w 0x600383770006 0x3f411580130695 0x42c8826d02de 0x600383770006)))))) (q (q (q (q (w 0x1eac37683ab034d 0xddc3d38283008e 0x183400281f08027 0x8d405a4015800a) (w 0x3f42854017811e 0xc01c82950172 0x2ac0e24019800e 0x1400185548037)) (q (w 0x1c9c46b8216803b 0x123c1c983e3104a 0x9ec0a8837b0352 0x7640d28011031a) (w 0x72c041808903ba 0x1c0028119029a 0x6a008c0fd0202 0x9bc10382d303ba))) (q (q (w 0x123c1b880210126 0x7407e80110696 0x54002802b0032 0x3942994011800e) (w 0x460088005002b 0x23cc0044019817a 0x71200cc0190013 0xdec049826f03ba)) (q (w 0x14a4217822704c6 0xac00c80bd0186 0x540088049000e 0x40064011800a) (w 0x15f2000c011000a 0x400280030792 0x209412787e08007 0x3e444281a71266)))) (q (q (q (w 0x55421683770416 0x2c00380b90126 0x14134400d800a 0x209417f83ee802b) (w 0xe3c217876107fe 0xddc05c81770696 0xac05b800d002a 0xc0088007017a)) (q (w 0x5a006c001000a 0xc005800d0202 0x24000c0050002 0x2601580cc8007) (w 0x21c00481410a51 0xc0078007000a 0x14a2004c0110002 0x1c002802b0452))) (q (q (w 0x1ca417584568017 0x2c04980090026 0x4001800f000e 0xb8c49540018022) (w 0x60008135000a 0x172c2f683c109a1 0x71c000c001000a 0x621980008007)) (w 0x18d42a780030399 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h80 h95 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2480456 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1746,Z2995,Z4115⟩,⟨(R u79 Z544 79),Z2047,Z3641,(R u79 Z544 79)⟩,⟨Z963,Z2273,Z3937,Z963⟩,⟨Z1341,Z2690,Z4040,Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1826 98),Z3113,Z4137⟩,⟨(R u80 Z592 80),Z2097,Z3763,(R u80 Z592 80)⟩,⟨Z1072,Z2369,(R Z3956 u14 14),Z1072⟩,⟨Z1424,(R Z2749 u119 119),Z4057,Z1424⟩⟩,⟨⟨(R u79 Z341 79),Z1894,(R u125 Z3175 125),(R Z4157 u62 62)⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z2191 u47 47) u59 59),Z3881,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1191,Z2488,Z4000,Z1191⟩,⟨Z1444,(R u63 (R u55 Z2820 55) 63),Z4075,Z1444⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2008 u111 111) u119 119),Z3491,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),Z2242,(R Z3918 u14 14),(R u82 Z906 82)⟩,⟨Z1233,(R u55 Z2613 55),Z4024,Z1233⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z2910 u119 119) u128 128),Z4095,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1778,Z3007,Z4120⟩,⟨(R u79 Z550 79),Z2054,Z3680,(R u79 Z550 79)⟩,⟨(R u82 Z997 82),(R (R Z2297 u47 47) u61 61),(R Z3943 u14 14),(R u82 Z997 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2699,Z4045,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z146,(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),Z4142⟩,⟨(R u80 Z608 80),Z2114,Z3833,(R u80 Z608 80)⟩,⟨(R u82 Z1115 82),Z2375,(R (R Z3960 u14 14) u62 62),(R u82 Z1115 82)⟩,⟨Z1428,Z2793,Z4062,Z1428⟩⟩,⟨⟨Z345,(R u98 Z1932 98),Z3220,(R Z4161 u62 62)⟩,⟨(R u80 Z815 80),(R (R Z2196 u47 47) u59 59),Z3901,(R u80 Z815 80)⟩,⟨Z1212,Z2538,Z4008,Z1212⟩,⟨(R u125 Z1491 125),(R u63 (R u55 Z2826 55) 63),Z4079,(R u125 Z1491 125)⟩⟩,⟨⟨Z497,Z2019,Z3578,Z497⟩,⟨(R u82 Z912 82),Z2254,Z3924,(R u82 Z912 82)⟩,⟨Z1264,(R (R Z2641 u119 119) u123 123),Z4028,Z1264⟩,⟨(R u34 Z1719 34),(R (R Z2935 u59 59) u61 61),Z4100,(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1791,Z3017,Z4124⟩,⟨(R u79 Z556 79),Z2060,Z3722,(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),(R (R Z2324 u77 77) u111 111),(R Z3947 u14 14),(R u82 Z1009 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2732,(R Z4049 u62 62),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z233 65),Z1852,(R u127 (R u125 Z3153 125) 127),Z4148⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z2148 98),Z3848,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1158,Z2446,Z3985,Z1158⟩,⟨Z1433,Z2802,Z4066,Z1433⟩⟩,⟨⟨Z372,(R u98 Z1943 98),Z3327,Z4165⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2217 u111 111) u123 123),Z3906,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,(R u34 (R u18 Z2561 18) 34),(R Z4016 u62 62),Z1217⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2869 55),Z4084,(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z512,Z2029,Z3614,Z512⟩,⟨Z935,Z2259,Z3928,Z935⟩,⟨Z1286,(R (R Z2646 u119 119) u123 123),Z4032,Z1286⟩,⟨(R u98 Z1732 98),(R u125 Z2955 125),Z4105,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1796,(R (R Z3094 u59 59) u64 64),(R Z4132 u62 62)⟩,⟨Z565,Z2091,Z3756,Z565⟩,⟨Z1053,Z2358,(R Z3951 u14 14),Z1053⟩,⟨Z1401,Z2736,Z4053,Z1401⟩⟩,⟨⟨(R u79 Z334 79),Z1881,(R u127 (R u125 Z3163 125) 127),Z4153⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z2157 98),Z3864,(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3992,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1440,(R u63 (R u55 Z2811 55) 63),Z4070,Z1440⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z1985,Z3437,(R u13 (R u1 Z417 1) 13)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2223,Z3914,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1226,(R u98 (R u82 Z2587 82) 98),Z4020,Z1226⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2904,Z4091,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z532,Z2042,Z3620,Z532⟩,⟨Z952,Z2268,Z3933,Z952⟩,⟨(R u82 Z1328 82),Z2679,Z4036,(R u82 Z1328 82)⟩,⟨(R u98 Z1739 98),Z2968,Z4110,(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1763,Z3001,Z4117⟩,⟨(R u79 Z545 79),Z2051,Z3642,(R u79 Z545 79)⟩,⟨Z964,Z2275,Z3938,Z964⟩,⟨(R (R Z1363 u31 31) u59 59),Z2691,Z4041,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1827 98),Z3117,Z4138⟩,⟨(R u80 Z597 80),Z2100,Z3764,(R u80 Z597 80)⟩,⟨Z1074,Z2370,(R Z3957 u14 14),Z1074⟩,⟨Z1425,Z2781,Z4059,Z1425⟩⟩,⟨⟨Z342,Z1899,(R u125 Z3208 125),Z4158⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z2192 u47 47),Z3895,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1192,Z2499,Z4004,Z1192⟩,⟨Z1445,(R u63 (R u55 Z2821 55) 63),Z4076,Z1445⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z2009 u111 111) u119 119),Z3498,(R Z455 u77 77)⟩,⟨(R u82 Z907 82),Z2250,Z3921,(R u82 Z907 82)⟩,⟨Z1234,Z2624,Z4025,Z1234⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z2911 u128 128),Z4096,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1780,Z3010,Z4121⟩,⟨(R u79 Z551 79),Z2055,Z3716,(R u79 Z551 79)⟩,⟨(R u82 Z998 82),Z2307,(R Z3944 u14 14),(R u82 Z998 82)⟩,⟨Z1375,Z2700,Z4046,Z1375⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4143⟩,⟨(R u80 Z610 80),Z2115,Z3835,(R u80 Z610 80)⟩,⟨Z1129,Z2376,Z3981,Z1129⟩,⟨Z1429,Z2794,Z4063,Z1429⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1936 98),(R (R Z3229 u94 94) u128 128),Z4162⟩,⟨(R u80 Z816 80),Z2200,Z3903,(R u80 Z816 80)⟩,⟨Z1213,Z2539,Z4010,Z1213⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),Z2859,Z4080,(R (R (R Z1494 u77 77) u94 94) u95 95)⟩⟩,⟨⟨Z498,Z2020,Z3579,Z498⟩,⟨(R u82 Z914 82),Z2255,Z3925,(R u82 Z914 82)⟩,⟨Z1265,(R (R Z2642 u119 119) u123 123),Z4029,Z1265⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),(R Z4101 u62 62),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1792,Z3071,Z4127⟩,⟨(R u79 Z557 79),Z2063,Z3724,(R u79 Z557 79)⟩,⟨(R u82 Z1011 82),Z2329,(R Z3948 u14 14),(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2733,Z4050,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z1866,(R u127 (R u125 Z3154 125) 127),Z4150⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2151 98),Z3858,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1161,(R (R Z2456 u47 47) u64 64),Z3986,Z1161⟩,⟨Z1436,Z2804,Z4067,Z1436⟩⟩,⟨⟨(R u80 Z384 80),(R u98 Z1948 98),Z3337,(R Z4166 u62 62)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2219 u111 111) u123 123),Z3907,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,(R u98 (R u82 Z2577 82) 98),Z4017,Z1218⟩,⟨(R u80 Z1649 80),Z2897,Z4085,(R u80 Z1649 80)⟩⟩,⟨⟨Z521,Z2031,Z3616,Z521⟩,⟨(R Z940 u20 20),Z2261,Z3929,(R Z940 u20 20)⟩,⟨Z1287,Z2647,(R Z4033 u62 62),Z1287⟩,⟨(R u98 Z1735 98),(R u125 Z2956 125),Z4107,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1802 34),(R (R Z3096 u59 59) u64 64),Z4134⟩,⟨(R Z587 u16 16),Z2093,Z3758,(R Z587 u16 16)⟩,⟨Z1063,Z2362,(R Z3952 u14 14),Z1063⟩,⟨Z1404,(R u125 Z2743 125),Z4054,Z1404⟩⟩,⟨⟨(R u79 Z335 79),Z1882,(R u127 (R u125 Z3164 125) 127),Z4154⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z2158 98),Z3866,(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3994,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1441,(R u63 (R u55 Z2814 55) 63),Z4072,Z1441⟩⟩,⟨⟨(R u65 Z441 65),Z1988,Z3439,(R u65 Z441 65)⟩,⟨(R u82 Z901 82),Z2229,Z3915,(R u82 Z901 82)⟩,⟨Z1227,Z2594,Z4021,Z1227⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z4092,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z539 79),Z2043,Z3632,(R u79 Z539 79)⟩,⟨Z960,Z2269,Z3934,Z960⟩,⟨(R u82 Z1329 82),Z2680,Z4037,(R u82 Z1329 82)⟩,⟨(R u98 Z1740 98),(R (R Z2990 u26 26) u62 62),Z4111,(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1769,Z3003,Z4118⟩,⟨Z547,Z2052,Z3651,Z547⟩,⟨Z966,Z2276,(R Z3939 u62 62),Z966⟩,⟨(R (R Z1364 u31 31) u59 59),Z2696,Z4043,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z4139⟩,⟨(R u80 Z598 80),Z2106,Z3794,(R u80 Z598 80)⟩,⟨(R u82 Z1103 82),Z2371,(R Z3958 u14 14),(R u82 Z1103 82)⟩,⟨Z1426,Z2782,Z4060,Z1426⟩⟩,⟨⟨(R u79 Z343 79),Z1903,(R u125 Z3209 125),Z4159⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z2193 u47 47) u59 59),Z3899,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1202,Z2525,Z4006,Z1202⟩,⟨Z1446,(R u63 (R u55 Z2823 55) 63),Z4077,Z1446⟩⟩,⟨⟨Z459,(R (R Z2010 u111 111) u119 119),Z3500,Z459⟩,⟨(R u82 Z909 82),Z2252,Z3922,(R u82 Z909 82)⟩,⟨Z1235,Z2630,Z4026,Z1235⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2912,Z4098,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1789,Z3015,Z4122⟩,⟨Z554,Z2056,Z3718,Z554⟩,⟨(R u82 Z1000 82),(R u125 Z2310 125),(R Z3945 u14 14),(R u82 Z1000 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u55 Z2712 55),Z4047,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),(R u127 (R u125 Z3151 125) 127),Z4144⟩,⟨Z615,Z2116,Z3840,Z615⟩,⟨(R u55 Z1136 55),Z2377,Z3982,(R u55 Z1136 55)⟩,⟨Z1430,Z2795,(R Z4064 u62 62),Z1430⟩⟩,⟨⟨Z349,(R u98 Z1937 98),Z3317,Z4163⟩,⟨(R u80 Z829 80),Z2205,Z3904,(R u80 Z829 80)⟩,⟨Z1215,(R u34 (R u18 Z2551 18) 34),Z4012,Z1215⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u55 Z2865 55),Z4081,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨Z504,Z2021,Z3601,Z504⟩,⟨(R u82 (R Z916 u66 66) 82),Z2257,Z3926,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,(R Z2643 u119 119),Z4030,Z1277⟩,⟨(R u98 Z1730 98),(R u125 Z2943 125),(R Z4102 u62 62),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1793,(R (R Z3092 u59 59) u64 64),Z4128⟩,⟨Z558,Z2064,Z3733,Z558⟩,⟨(R u82 Z1012 82),Z2330,(R Z3949 u14 14),(R u82 Z1012 82)⟩,⟨Z1394,(R u125 Z2734 125),Z4051,Z1394⟩⟩,⟨⟨Z300,(R Z1875 u5 5),(R u127 (R u125 Z3161 125) 127),(R Z4151 u62 62)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z2152 98),Z3860,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2457 u16 16) u47 47),Z3988,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,Z2805,Z4068,Z1438⟩⟩,⟨⟨(R u80 Z388 80),Z1958,Z3339,(R Z4167 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2221 u111 111) u123 123),Z3909,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,(R u98 (R u82 Z2583 82) 98),Z4018,Z1223⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z2898,Z4086,(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z522,Z2039,Z3618,Z522⟩,⟨Z948,Z2265,Z3930,Z948⟩,⟨(R u82 Z1316 82),(R Z2670 u20 20),Z4034,(R u82 Z1316 82)⟩,⟨(R u98 Z1736 98),(R Z2962 u123 123),Z4108,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1811 34),Z3111,Z4135⟩,⟨(R Z588 u16 16),Z2094,Z3760,(R Z588 u16 16)⟩,⟨Z1065,Z2364,(R Z3954 u14 14),Z1065⟩,⟨Z1413,(R u125 Z2744 125),Z4055,Z1413⟩⟩,⟨⟨Z336,Z1892,(R u127 (R u125 Z3165 125) 127),Z4155⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z2160 98),Z3868,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1182,(R u80 Z2479 80),Z3996,Z1182⟩,⟨Z1442,(R u63 (R u55 Z2815 55) 63),Z4073,Z1442⟩⟩,⟨⟨(R u65 Z446 65),Z1991,Z3488,(R u65 Z446 65)⟩,⟨(R u82 Z902 82),Z2230,Z3916,(R u82 Z902 82)⟩,⟨Z1229,(R u55 Z2600 55),Z4022,Z1229⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z4093,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z541,Z2045,Z3633,Z541⟩,⟨Z961,Z2270,Z3935,Z961⟩,⟨(R u82 Z1334 82),Z2681,Z4038,(R u82 Z1334 82)⟩,⟨(R u98 Z1742 98),Z2992,Z4112,(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1777,Z3004,Z4119⟩,⟨Z548,Z2053,Z3670,Z548⟩,⟨Z967,(R u13 Z2294 13),(R Z3942 u14 14),Z967⟩,⟨(R (R Z1366 u31 31) u59 59),Z2697,Z4044,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),(R Z4140 u62 62)⟩,⟨Z607,Z2112,Z3799,Z607⟩,⟨(R u82 Z1109 82),Z2374,(R Z3959 u14 14),(R u82 Z1109 82)⟩,⟨Z1427,Z2783,Z4061,Z1427⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1916 34),(R u125 Z3211 125),Z4160⟩,⟨(R u80 (R u79 Z813 79) 80),(R (R Z2195 u47 47) u59 59),Z3900,(R u80 (R u79 Z813 79) 80)⟩,⟨Z1210,Z2537,Z4007,Z1210⟩,⟨Z1447,(R u63 (R u55 Z2824 55) 63),(R Z4078 u62 62),Z1447⟩⟩,⟨⟨Z491,Z2011,Z3572,Z491⟩,⟨(R u82 Z910 82),Z2253,Z3923,(R u82 Z910 82)⟩,⟨Z1248,Z2636,Z4027,Z1248⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z2934 u59 59) u61 61),Z4099,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1790,Z3016,(R Z4123 u62 62)⟩,⟨(R u79 Z555 79),Z2059,Z3719,(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R u125 Z2319 125),(R Z3946 u14 14),(R u82 Z1007 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u125 Z2731 125),Z4048,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),Z1850,(R u127 (R u125 Z3152 125) 127),Z4146⟩,⟨(R u13 Z637 13),(R u98 Z2145 98),Z3841,(R u13 Z637 13)⟩,⟨Z1156,Z2435,Z3984,Z1156⟩,⟨Z1432,Z2801,Z4065,Z1432⟩⟩,⟨⟨Z353,(R u98 Z1942 98),Z3322,(R Z4164 u62 62)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2211,Z3905,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1216,(R u34 (R u18 Z2557 18) 34),(R Z4015 u62 62),Z1216⟩,⟨Z1606,(R u55 Z2866 55),Z4082,Z1606⟩⟩,⟨⟨(R Z509 u66 66),Z2026,Z3613,(R Z509 u66 66)⟩,⟨Z917,Z2258,Z3927,Z917⟩,⟨Z1285,(R (R Z2645 u119 119) u123 123),Z4031,Z1285⟩,⟨(R u98 Z1731 98),Z2948,Z4103,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1794,(R (R Z3093 u59 59) u64 64),Z4129⟩,⟨Z562,Z2076,Z3737,Z562⟩,⟨Z1052,Z2331,(R Z3950 u14 14),Z1052⟩,⟨Z1400,(R u125 Z2735 125),Z4052,Z1400⟩⟩,⟨⟨Z329,Z1880,(R u127 (R u125 Z3162 125) 127),(R Z4152 u62 62)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z2154 98),Z3861,(R u80 (R u79 Z804 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3991,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1439,(R u63 (R u55 Z2808 55) 63),Z4069,Z1439⟩⟩,⟨⟨(R u80 Z399 80),(R Z1980 u47 47),Z3432,(R u80 Z399 80)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2222 u111 111) u123 123),Z3913,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1224,(R u98 (R u82 Z2586 82) 98),Z4019,Z1224⟩,⟨Z1659,Z2901,Z4090,Z1659⟩⟩,⟨⟨Z528,Z2040,Z3619,Z528⟩,⟨Z950,Z2266,Z3931,Z950⟩,⟨(R u82 Z1323 82),Z2678,Z4035,(R u82 Z1323 82)⟩,⟨(R u98 Z1737 98),Z2965,Z4109,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1812 34),Z3112,Z4136⟩,⟨(R Z590 u16 16),Z2096,Z3762,(R Z590 u16 16)⟩,⟨Z1071,Z2367,(R Z3955 u14 14),Z1071⟩,⟨Z1421,(R u125 Z2746 125),Z4056,Z1421⟩⟩,⟨⟨(R u79 Z340 79),Z1893,(R u127 (R u125 Z3166 125) 127),Z4156⟩,⟨(R u80 (R u79 Z808 79) 80),Z2170,Z3875,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1190,(R (R Z2482 u111 111) u128 128),Z3998,Z1190⟩,⟨Z1443,(R u63 (R u55 Z2817 55) 63),Z4074,Z1443⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2005 u111 111) u119 119),Z3489,(R u65 Z447 65)⟩,⟨(R u82 Z903 82),Z2233,(R Z3917 u62 62),(R u82 Z903 82)⟩,⟨Z1232,(R u55 Z2601 55),Z4023,Z1232⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4094,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z542,Z2046,Z3639,Z542⟩,⟨Z962,Z2271,Z3936,Z962⟩,⟨(R Z1337 u94 94),Z2682,Z4039,(R Z1337 u94 94)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z2994,(R Z4113 u62 62),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
