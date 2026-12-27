import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 15906611405) (lf 134706483716275)) (node (node (lf 14026924169) (lf 15704342595) (lf 14026924169) (lf 14026924169)) (lf 8929061901273685835922) (lf 47834326425623) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 136355548954736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614182553) (lf 990912328639266970) (lf 3211591)) (node (lf 17044242358287) (lf 1745097) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 4764917767) (lf 1335420) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 62128917192781) (lf 112434676557187076642734132)) (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 999917878962176150) (lf 3490079)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 121510666338508) (lf 3440987)) (node (lf 10805813401) (lf 127007083520135) (lf 129207851638955) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 118211795902611) (lf 141303956185305)) (node (node (lf 10182981059645553156114) (lf 133055537627226) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101167352135830) (lf 53332287234073) (lf 3309873)) (node (lf 102814874558603) (lf 106115557187765) (lf 1089997568963535010) (lf 3211625)) (node (lf 1384611) (lf 13490512009) (lf 1067481769849749676) (lf 128653330300956))) (node (node (node (lf 7453250302387237781643) (lf 117660629778496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92487031301390908245950482) (lf 6241853525) (lf 17249018049)) (node (node (lf 47830836371475) (lf 16108003440) (lf 47830836371475) (lf 47830836371475)) (lf 94300641436780481642561560) (lf 1558296054712647706) (lf 3506491)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 128108608643271) (lf 3252619)) (node (lf 127005875314855) (lf 128656552321162) (lf 141303419347177) (lf 15704342558)))) (node (node (node (node (lf 1204363) (lf 1876131) (lf 1204363) (lf 1204363)) (lf 1044936279962468488) (lf 5436465227) (lf 134156727763122)) (node (node (lf 936836692953890952) (lf 1015875) (lf 936836692953890952) (lf 936836692953890952)) (lf 4094107701) (lf 1540278906820018198) (lf 3326229)) (node (node (lf 119307817394327) (lf 16644014200) (lf 119307817394327) (lf 119307817394327)) (lf 9150418326558640242840) (lf 53332555817037) (lf 3211601)) (node (lf 1288047087694561294) (lf 1876181) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 10134610055) (lf 12214452278) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 16174948553) (lf 136905641074869)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 1777753) (lf 3227941)) (node (lf 17044376608779) (lf 35738222026805) (lf 14967070935) (lf 3318163)) (node (lf 1335331) (lf 126458200121478) (lf 1062978719843958954) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 119859250413626) (lf 5033287691) (lf 5033287691)) (lf 1392806) (lf 133605361377491) (lf 1153058410180968632)) (node (node (lf 117110136283283) (lf 1876064) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558581) (lf 136903762043093) (lf 3359031)) (node (lf 120409073868939) (lf 103916399599773) (lf 893029) (lf 3309933)) (node (lf 1482921) (lf 14564270217) (lf 925775) (lf 10469998620))) (node (node (node (lf 112710479093899) (lf 15369502784) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 7852433429) (lf 3187075)) (node (node (lf 100615582834835) (lf 1015909) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 122610379350219) (lf 3408193)) (node (lf 103914654638221) (lf 106115490054304) (lf 127558852821190) (lf 3449251)) (node (lf 15503515783) (lf 6241787981) (lf 1153054011597586640) (lf 1015838)))) (node (node (node (node (lf 1105927) (lf 15704809578) (lf 1105927) (lf 1105927)) (lf 11611234443) (lf 5302214727) (lf 66528306159701)) (node (node (lf 114359947853960) (lf 827470) (lf 114359947853960) (lf 114359947853960)) (lf 7852236853) (lf 122610110881991) (lf 3244315)) (node (lf 101715094446217) (lf 1414163272303001642) (lf 68725987057749) (lf 3359063)) (node (lf 35736342749213) (lf 43435608825863) (lf 7315742819) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 1396146674501730326) (lf 66526963769431) (lf 3211559)) (node (lf 32437673615379) (lf 68723570860085) (lf 1585320401323098144) (lf 3490145)) (node (lf 811043) (lf 5973352521) (lf 68727060930637) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 11409866894) (lf 981902380739747986) (lf 68727329235005)) (node (node (lf 117110136348821) (lf 16241279072) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023607) (lf 136903762043033) (lf 3522871)) (node (lf 981886983818403978) (lf 864795044787617948) (lf 1941733) (lf 3482023)) (node (lf 1876149) (lf 50033081294923) (lf 1648379043383132238) (lf 12885426206))) (node (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 14832836821) (lf 3293443)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 122610245066955) (lf 3547567)) (node (lf 121508719730829) (lf 140750441873568) (lf 1908841) (lf 3219847)) (node (lf 3288670247) (lf 7315496973) (lf 140753663492304) (lf 12483584058)))) (node (node (node (node (lf 1543626759) (lf 16241680498) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 1712209) (lf 68727597867093)) (node (node (lf 3422724115) (lf 16107044942) (lf 3422724115) (lf 3422724115)) (lf 16443154611) (lf 122609976631447) (lf 3522845)) (node (lf 6789122479188201341064) (lf 103916399648939) (lf 68725987057693) (lf 3539287)) (node (lf 53330676293663) (lf 56630687883271) (lf 7181262891) (lf 126454038577176))) (node (node (node (lf 11342651529) (lf 131953610063926) (lf 11342651529) (lf 11342651529)) (lf 12684992683) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 66526963769429) (lf 3309867)) (node (lf 50031738740763) (lf 35738221912093) (lf 63229100089443) (lf 3195235)) (node (lf 1859747) (lf 7047028745) (lf 132507057873101) (lf 10469769244))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023605) (lf 977398781112287384) (lf 3359035)) (node (lf 51131384569883) (lf 35738222010417) (lf 7047274567) (lf 3506547)) (node (lf 12282306727) (lf 129207314784459) (lf 7584194609) (lf 14630469662))) (node (node (node (lf 1171595) (lf 14362001475) (lf 1171595) (lf 1171595)) (lf 6863008549520194945170) (lf 14832803989) (lf 3514795)) (node (node (lf 963853893275631750) (lf 133056611369066) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614280857) (lf 999920078253867210) (lf 3260741)) (node (lf 8117414157133615939724) (lf 811075) (lf 136905372803303) (lf 3441021)) (node (lf 3288670217) (lf 13758980237) (lf 1666395641519816754) (lf 639011))))) (node (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 14832738445) (lf 133605898215603)) (node (node (lf 14027071631) (lf 16107044931) (lf 14027071631) (lf 14027071631)) (lf 1482805) (lf 1540279456911474758) (lf 3244303)) (node (node (lf 84122774184073) (lf 16107143280) (lf 84122774184073) (lf 84122774184073)) (lf 7084382990303170461848) (lf 999919527894007962) (lf 3342667)) (node (lf 10551681742394114621454) (lf 1876169) (lf 136905372803273) (lf 10200793112))) (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 62128917192777) (lf 136905641320661)) (node (node (lf 3422773267) (lf 14362083414) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 972895731106496662) (lf 3522847)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 121510666338460) (lf 3490139)) (node (lf 106113677893785) (lf 127008023044231) (lf 129758144512202) (lf 10201563160))) (node (node (node (lf 1006739467) (lf 12482797626) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 133605361361107) (lf 141303956185273)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 101167352037526) (lf 66526963769369) (lf 3162419)) (node (lf 120407060603019) (lf 106115557187757) (lf 1089999767986790562) (lf 3309929)) (node (lf 1417379) (lf 14564335817) (lf 1080994217999302828) (lf 131951865233436))) (node (node (node (lf 1207006484530044938) (lf 119859653066816) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 92487031319405306755432466) (lf 7852466261) (lf 17248952513)) (node (node (lf 30238650327047) (lf 16242221170) (lf 30238650327047) (lf 30238650327047)) (lf 106115288719541) (lf 1558296054712582170) (lf 3522875)) (node (lf 86322065875085) (lf 106115557171361) (lf 128108608643239) (lf 3375481)) (node (lf 127004935774343) (lf 1679437) (lf 132507057856721) (lf 16107044894)))) (node (node (node (node (lf 1335435) (lf 15435874339) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 5436465223) (lf 133605831098546)) (node (node (lf 114358739894408) (lf 14362001486) (lf 114358739894408) (lf 114358739894408)) (lf 3825639445) (lf 122610110882003) (lf 3375385)) (node (lf 101715094462601) (lf 9150449853405433495704) (lf 68725987057755) (lf 3162451)) (node (lf 1288046537603203086) (lf 125358554317000) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 3020251149) (lf 131955422757064) (lf 1103514964915290292)) (node (node (lf 10403094675) (lf 128657222615126) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 53332287348821) (lf 3309861)) (node (lf 32437673631771) (lf 35738222026797) (lf 14967062742) (lf 3375457)) (node (lf 319523) (lf 1646665) (lf 129207784521898) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 12483035194) (lf 2885902347) (lf 2885902347)) (lf 11409866894) (lf 120410953375891) (lf 1153058410180837560)) (node (node (lf 99516339658901) (lf 15435874400) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 119311441764505) (lf 3408183)) (node (lf 837755303000948874) (lf 106115557138589) (lf 958565) (lf 3342701)) (node (lf 1876137) (lf 15638012041) (lf 876647) (lf 1335326))) (node (node (node (lf 11611119757) (lf 126456722931776) (lf 11611119757) (lf 11611119757)) (lf 102816485367955) (lf 14564368595) (lf 3195139)) (node (node (lf 118207768879251) (lf 1876092) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 122610379350171) (lf 3440961)) (node (lf 121508719763613) (lf 140750441906360) (lf 127558852821158) (lf 3506553)) (node (lf 127005875298439) (lf 7315529805) (lf 140753663525096) (lf 12214255651)))) (node (node (node (node (lf 1006706695) (lf 16107044899) (lf 1006706695) (lf 1006706695)) (lf 15772000427) (lf 5302214671) (lf 66528306159669)) (node (node (lf 1204243) (lf 1876046) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 122610110881943) (lf 3375389)) (node (lf 119307280490633) (lf 1414163272303001626) (lf 53332555767837) (lf 3408215)) (node (lf 53328528793629) (lf 56630687899719) (lf 7315742795) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 15369420854) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 63228026216531) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 14362312790) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 53332287348761) (lf 3309863)) (node (lf 50029859659795) (lf 68723570860077) (lf 1585320401323032608) (lf 3514795)) (node (lf 1368227) (lf 7047094345) (lf 68727060930605) (lf 10469621788))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 62126769446957) (lf 1089988771796639890) (lf 1711436585663037532)) (node (node (lf 954862087519248530) (lf 16643981408) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136297) (lf 136903762026649) (lf 3211577)) (node (lf 981886983751221386) (lf 851282596235411612) (lf 2007269) (lf 3359091)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 1974385) (lf 548894))) (node (node (node (lf 43432789794827) (lf 136352327729216) (lf 43432789794827) (lf 43432789794827)) (lf 133603213631667) (lf 16443449557) (lf 3326211)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 122610245066907) (lf 3178821)) (node (lf 6936696433977169445004) (lf 581699) (lf 66528037642313) (lf 3375485)) (node (lf 3825541159) (lf 14027432139) (lf 1990771) (lf 12885426211)))) (node (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 12550758539) (lf 53331750412365) (lf 68727597867061)) (node (node (lf 5570207763) (lf 16241279054) (lf 5570207763) (lf 5570207763)) (lf 12685090997) (lf 118211661586583) (lf 3359007)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3211609)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 130307900334283) (lf 128653061865496))) (node (node (node (lf 13490135177) (lf 133053121708086) (lf 13490135177) (lf 13490135177)) (lf 11611234445) (lf 102158438020455122562727954) (lf 141303956283625)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 53332287332377) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3228003)) (node (lf 434217) (lf 14027399367) (lf 132507057873069) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 12483264570) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 5973385299) (lf 2105567)) (node (node (lf 47830836387863) (lf 15704342629) (lf 47830836387863) (lf 47830836387863)) (lf 35737953443865) (lf 1117012018828214424) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 7047274535) (lf 3539315)) (node (lf 11342766215) (lf 120410282221707) (lf 7584161873) (lf 786462))) (node (node (node (lf 1171591) (lf 14630469699) (lf 1171591) (lf 1171591)) (lf 8929061901273753084066) (lf 16443416725) (lf 3547567)) (node (node (lf 963870385950048390) (lf 136355146301546) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288604825) (lf 8191345281055680184474) (lf 3293509)) (node (lf 8117414155484147122316) (lf 696393) (lf 132506789404873) (lf 3506557)) (node (lf 7046832169) (lf 14832771277) (lf 1666395641519685682) (lf 1335374))))) (node (node (node (node (node (lf 1204359) (lf 786467) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 15906480269) (lf 134156727894226)) (node (node (lf 14027071629) (lf 16241279043) (lf 14027071629) (lf 14027071629)) (lf 3825639475) (lf 1540279456911474710) (lf 3178773)) (node (node (lf 101715094462613) (lf 136355683172466) (lf 101715094462613) (lf 101715094462613)) (lf 9150449853405433594024) (lf 1810525) (lf 3359055)) (node (lf 1288047087694594070) (lf 1745101) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 12396716465226540220488) (lf 136905641320629)) (node (node (lf 5570256915) (lf 14362124374) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 999917878962077846) (lf 3178789)) (node (lf 1269787) (lf 102816283967642) (lf 121510666272924) (lf 3539291)) (node (lf 12953329821) (lf 117661167575174) (lf 129758144512170) (lf 10469228572))) (node (node (node (lf 2885787659) (lf 12482887738) (lf 2885787659) (lf 2885787659)) (lf 1062952877763674252) (lf 120410819158163) (lf 136904835801273)) (node (node (lf 99516071190675) (lf 14630748250) (lf 99516071190675) (lf 99516071190675)) (lf 100617260679318) (lf 66526426767385) (lf 3309875)) (node (lf 120409073885339) (lf 106115557187741) (lf 827491) (lf 3342697)) (node (lf 1482915) (lf 15638077641) (lf 925803) (lf 133051376877596))) (node (node (node (lf 10537246859) (lf 12885688384) (lf 10537246859) (lf 10537246859)) (lf 102816619602099) (lf 5973385237) (lf 141303889133760)) (node (node (lf 47830836371463) (lf 16643981413) (lf 47830836371463) (lf 47830836371463)) (lf 101717107974297) (lf 1558295504352788506) (lf 3350935)) (node (lf 103914386186389) (lf 141300197728441) (lf 128108608413863) (lf 3408249)) (node (lf 12282290311) (lf 5436448843) (lf 141303419347153) (lf 16241279006)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 10994736873683535806474) (lf 44535523106831) (lf 2007157)) (node (node (lf 114359947870348) (lf 14630469710) (lf 114359947870348) (lf 114359947870348)) (lf 7852204085) (lf 119311441748167) (lf 3490073)) (node (lf 119307280507017) (lf 9150449853405299277976) (lf 53332555816989) (lf 3277139)) (node (lf 1318945) (lf 1630279) (lf 9150666052578913616040) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 1728595) (lf 1117027413064843444)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 66526426882133) (lf 3326245)) (node (lf 50029859676187) (lf 35738222026781) (lf 53332555800609) (lf 3408225)) (node (lf 352291) (lf 5436416071) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 12483076154) (lf 5033385995) (lf 5033385995)) (lf 1392782) (lf 133605092909203) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 15704342624) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558569) (lf 136903762043081) (lf 3424567)) (node (lf 981870491076804746) (lf 106115557073053) (lf 1876195) (lf 3244399)) (node (lf 1482925) (lf 8560262142083443769480) (lf 876623) (lf 12214255646))) (node (node (node (lf 13758603405) (lf 128655746220096) (lf 13758603405) (lf 13758603405)) (lf 133603213615283) (lf 14832804051) (lf 3227907)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 136902151184567) (lf 121510733439179) (lf 3506497)) (node (lf 103914386137229) (lf 1153027620096901280) (lf 127558852591782) (lf 3539321)) (node (lf 8486322021408760414342) (lf 5436448781) (lf 132506990739664) (lf 12215148598)))) (node (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (lf 102815948431499) (lf 5302181903) (lf 68727329415253)) (node (node (lf 1543675923) (lf 15435874382) (lf 1543675923) (lf 1543675923)) (lf 12685058227) (lf 119311441649815) (lf 3391773)) (node (lf 119309428007061) (lf 1414163272302936090) (lf 68725987057741) (lf 3424599)) (node (lf 35736342749209) (lf 56630687948871) (lf 7315742763) (lf 10201333784))) (node (node (node (lf 1188989886728839174) (lf 126456051843126) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 7315365933) (lf 63227757748243) (lf 1693419988130267192)) (node (node (lf 14161207443) (lf 14630518874) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 66526426882121) (lf 3326247)) (node (lf 32437673615371) (lf 68723570860061) (lf 1585320401054597152) (lf 3539297)) (node (lf 1400995) (lf 5436416009) (lf 68726792233005) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 1089990970819895442) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 1015904) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 136903761928345) (lf 3277113)) (node (lf 1286173) (lf 864795044384964764) (lf 1892455) (lf 3391859)) (node (lf 1368103) (lf 58829979607051) (lf 7584194665) (lf 639006))) (node (node (node (lf 43432789794823) (lf 12885917760) (lf 43432789794823) (lf 43432789794823)) (lf 133602945163411) (lf 14564368533) (lf 3350935)) (node (node (lf 118209782145159) (lf 15436054630) (lf 118209782145159) (lf 118209782145159)) (lf 106115288703129) (lf 122610245001371) (lf 3195205)) (node (lf 8117288054694580748428) (lf 614467) (lf 66528037642281) (lf 3391869)) (node (lf 7046766631) (lf 14832738507) (lf 64329148424243) (lf 12886237248)))) (node (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 15772115115) (lf 53331750412361) (lf 112434528969722038816768052)) (node (node (lf 1812127763) (lf 16643981390) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 122609976533143) (lf 3408159)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 121510733455517) (lf 3359067)) (node (lf 53330676293661) (lf 127008023060679) (lf 130307900334251) (lf 131951596797976))) (node (node (node (lf 13490266249) (lf 136351656640566) (lf 13490266249) (lf 13490266249)) (lf 15906218155) (lf 120410953392339) (lf 141303956283609)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 66526426865689) (lf 3178801)) (node (lf 102814874558611) (lf 68723839311901) (lf 133606435250403) (lf 3309923)) (node (lf 434221) (lf 14564270279) (lf 130307900154029) (lf 15369207836))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 6241820755) (lf 2097374)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023593) (lf 1794139) (lf 3440955)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 57731273252903) (lf 3309941)) (node (lf 15503532199) (lf 129207314768011) (lf 7584161841) (lf 1875998))) (node (node (node (lf 9597722761) (lf 786499) (lf 9597722761) (lf 9597722761)) (lf 8929043885775664726162) (lf 9003002018649834406036) (lf 3383707)) (node (node (lf 1253401) (lf 15704490090) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 999920078253867162) (lf 3342661)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 132506789404841) (lf 3539325)) (node (lf 7046897705) (lf 15906513101) (lf 1666395090623021106) (lf 14362001443))))) (node (node (node (node (node (lf 1335431) (lf 1335392) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 87970460827784) (lf 16643981379) (lf 87970460827784) (lf 87970460827784)) (lf 7852171315) (lf 1540279456911376406) (lf 3277077)) (node (node (lf 119307280507029) (lf 16241361010) (lf 119307280507029) (lf 119307280507029)) (lf 9150449853405433594008) (lf 53332555817045) (lf 3457359)) (node (lf 1288047087694594062) (lf 1876173) (lf 132506789159081) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 16174948557) (lf 134706483601589)) (node (node (lf 5570453523) (lf 15369683030) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 999917328870719638) (lf 3195173)) (node (lf 17044376608787) (lf 1548349) (lf 121510263619740) (lf 3244381)) (node (lf 12953329817) (lf 126457260597382) (lf 129758144315562) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 11476983951) (lf 133604958691475) (lf 1153058410180968664)) (node (node (lf 117108257235091) (lf 827488) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 103972048106303450790821912) (lf 3326259)) (node (lf 120409073868947) (lf 103916399665309) (lf 860261) (lf 3244397)) (node (lf 1417385) (lf 15638143177) (lf 925799) (lf 136349911810076))) (node (node (node (lf 95118293049483) (lf 12885729344) (lf 95118293049483) (lf 95118293049483)) (lf 100617462112403) (lf 6241820693) (lf 3162371)) (node (node (lf 47832447049751) (lf 16644874360) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297269) (lf 122610379350227) (lf 3375425)) (node (lf 103914386186381) (lf 141300197695649) (lf 127008828350631) (lf 3424633)) (node (lf 15503646887) (lf 7315497035) (lf 141303419314385) (lf 16643981342)))) (node (node (node (node (lf 89070240874630) (lf 15704342563) (lf 89070240874630) (lf 89070240874630)) (lf 12550774955) (lf 5436465167) (lf 68727597867123)) (node (node (lf 114359947870344) (lf 786510) (lf 114359947870344) (lf 114359947870344)) (lf 4094074901) (lf 119311441748119) (lf 3522841)) (node (lf 119309428007063) (lf 1531963) (lf 68725718605853) (lf 3342675)) (node (lf 18144022470681) (lf 47834058006599) (lf 1925227) (lf 10201186328))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 63227757764691) (lf 2039929)) (node (node (lf 14161191059) (lf 133055269191766) (lf 14161191059) (lf 14161191059)) (lf 1396146674501828630) (lf 53332287348809) (lf 3162407)) (node (lf 50031738724379) (lf 68723839311931) (lf 1585320401323098192) (lf 3440993)) (node (lf 417827) (lf 7047028807) (lf 68727060930667) (lf 105563585773596))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 1360014) (lf 133605361344659) (lf 1153058409375531192)) (node (node (lf 117110136316053) (lf 16107044960) (lf 117110136316053) (lf 117110136316053)) (lf 35737953558553) (lf 119311441666201) (lf 3506487)) (node (lf 981886983818403986) (lf 864795044787683500) (lf 1908965) (lf 3285391)) (node (lf 1876141) (lf 1663051) (lf 843855) (lf 12482723870))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 133602810945683) (lf 16443416787) (lf 3260675)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 101717107875993) (lf 121510733439131) (lf 3522881)) (node (lf 121508719730837) (lf 140750441906336) (lf 127008761233574) (lf 3187075)) (node (lf 1384489) (lf 7315628109) (lf 140753663525072) (lf 12482723875)))) (node (node (node (node (lf 4764803079) (lf 16241279011) (lf 4764803079) (lf 4764803079)) (lf 129205167038635) (lf 12322785372643846045710) (lf 68727329415221)) (node (node (lf 1812111379) (lf 15704342606) (lf 1812111379) (lf 1812111379)) (lf 12148170901) (lf 122609976631495) (lf 3490077)) (node (lf 119309428007049) (lf 1414162721943142426) (lf 53332555702301) (lf 3490135)) (node (lf 53328528793625) (lf 47834057990151) (lf 59930565173323) (lf 15369175064))) (node (node (node (lf 10268778631) (lf 128655075131446) (lf 10268778631) (lf 10268778631)) (lf 7315234829) (lf 102157552558725185994768402) (lf 1693419988130136120)) (node (node (lf 12013756563) (lf 14630559834) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 66526426882073) (lf 3244331)) (node (lf 50029859659787) (lf 68723839311925) (lf 1859683) (lf 3162467)) (node (lf 1466531) (lf 7047159881) (lf 110016382146554406048989228) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 1369155862660481064) (lf 1089990970954113170) (lf 1711436585662906428)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 35737953542169) (lf 1117012018962530504) (lf 3326265)) (node (lf 51129237069845) (lf 1581121) (lf 7047274595) (lf 3424627)) (node (lf 10847144904496058220550) (lf 99740291179273090748661770) (lf 7584194641) (lf 14362001438))) (node (node (node (lf 1216014781350232070) (lf 639043) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 133603213598867) (lf 16443482325) (lf 3449251)) (node (node (lf 819738705199775878) (lf 131957099724906) (lf 819738705199775878) (lf 819738705199775878)) (lf 136902151184565) (lf 120410684874907) (lf 3227973)) (node (lf 8117414157133615939732) (lf 680003) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 3825606697) (lf 15906480331) (lf 1666395641519816786) (lf 1335363)))) (node (node (node (node (lf 2617434119) (lf 1015843) (lf 2617434119) (lf 2617434119)) (lf 15771984011) (lf 62128917192783) (lf 112434676543674628493180980)) (node (node (lf 3422740499) (lf 1015886) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 999917878962176198) (lf 3440927)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 121510733389981) (lf 3391835)) (node (lf 53330676293657) (lf 118210990497927) (lf 130307900137643) (lf 133051108442136))) (node (node (node (lf 900812294652502150) (lf 12214829110) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992653) (lf 133605092925651) (lf 136905641107641)) (node (node (lf 10182981059645284720658) (lf 131956025983066) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101167352135846) (lf 66526963769417) (lf 3211569)) (node (lf 120407060603027) (lf 68723570745373) (lf 1053968771944571042) (lf 3342691)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 12885540928) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 7852433491) (lf 17249018097)) (node (node (lf 30238650327059) (lf 16107044965) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023577) (lf 1558296054712647754) (lf 3473723)) (node (lf 103914654638235) (lf 1441187618913386528) (lf 6912794663) (lf 3342709)) (node (lf 100616656707719) (lf 119860459298954) (lf 7583965233) (lf 15435874334))) (node (node (node (lf 10805698697) (lf 15435874371) (lf 10805698697) (lf 10805698697)) (lf 8929061900174174208146) (lf 1761367) (lf 3260681)) (node (node (lf 84628054252200188107210772) (lf 133057014022256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184537) (lf 999920078253801626) (lf 3162439)) (node (lf 18144022454295) (lf 1679561) (lf 136904835915977) (lf 3383707)) (node (lf 12416524455) (lf 14027432077) (lf 134706483716307) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242e2e385c91129 0x1a6a486c3c30715 0x243e373869b8efe 0x130c3cc4911830a) (w 0x233c261879c9227 0x19ec37749159202 0x232a48bc3610ddf 0x1bb2489c8f31226)) (q (w 0x246635083610cf2 0x1d9a48dc1250641 0x247e375891d8ed2 0xe2a490c53d0ad1) (w 0x1da43974923899e 0x18dc29a89258ece 0x24a60cc8534924f 0x624495c69b0e55))) (q (q (w 0x24be3bf8762925b 0x1d9e33b87670c6d 0x1b62498c77f0e55 0x24bc36446d98efe) (w 0x24ce16382c0925f 0xb1249ac2030b19 0x24de13a860b0ace 0x1692351c67b0d45)) (q (w 0x87412849398416 0x3b40f282c29277 0x22fc28687c2927b 0x250619687c2927f) (w 0x12924a1c21d0f9d 0x172c477494581de 0x4e40c349478b8a 0xafa4a5c1991293)))) (q (q (q (w 0x25360f0856d040e 0x3a4a7c1e90ad9 0x1b0a4a8c1b704ee 0x98435286c38ede) (w 0xb441564953837e 0x1284239860492ab 0x162a4abc65b087e 0xd6a4acc3bf0aca)) (q (w 0xa7c316495b865e 0x96012803e92bb 0xfe1dd83c30949 0x169a4afc3bb074d) (w 0x16ec4b0c24d00b2 0xc9c48d49638426 0x65c06c81889237 0x259e149827892cb))) (q (q (w 0xc444b4c6d90dcd 0x25ae0cc832f06ba 0xdf439387610ded 0x79c2b5451b8a36) (w 0x193a393c5790def 0x243c0c4496d89a2 0xbd40e9496f86be 0x1a1c3a786f892e3)) (q (w 0x1dd43bb872c92e7 0x25de3ff800e92eb 0x1cc24bcc67d0ee5 0x25ee37687318e66) (w 0x1c1a4bec35f0a66 0x19dc36647078ea2 0x1b3649585328cef 0x1d463ba87770dd1))))) (q (q (q (q (w 0x25fe09f8143001d 0x1cac4c0c77f0e39 0x261633c86e09307 0x1a744c3c7770db5) (w 0x26164c287229313 0x25fe3f8897f1091 0x504401c803001d 0x25fe4bf8145027a)) (q (w 0x3a4c5c9810ee5 0x1fd4007498d9042 0x201e403800e8feb 0x2fa3f8c7f1001d) (w 0x1bf24b9c37d12e6 0x1ab41be898f8cea 0x25c617d89709323 0x922491c4cb1245))) (q (q (w 0x112424f499383ce 0x544004814e932b 0x546404800e829f 0x1dfc36448098716) (w 0x266649782b0932f 0x1b9a4cdc91f0c6d 0x964189499d932e 0x268633c86ce933f)) (q (w 0x1c524d1c6a10562 0x269634f87158ed2 0x1dfc38849a7890e 0x1a7a4d4c7630e23) (w 0x268415949ab8cee 0x2c407d49ad8d42 0x1fb63f6800e935f 0x22c24d8c2110499)))) (q (q (q (w 0x26ce430882b05a2 0x20f24dac1e70589 0x26de417882b0962 0x1dd24dcc7110e55) (w 0xbfc09147758eee 0x19e633c86a09377 0x74a350c4d10c95 0xb4446949bd8406)) (q (w 0x1a9a4dfc82f10ca 0x1b4e0df86d30ee2 0x25c6475882112e1 0x1ffe45387ff03a5) (w 0x74a4e0c6f306f9 0x1f52410c8eb1042 0x217a4e1c7e30b92 0x1ab24e2c86f0b92))) (q (q (w 0x1bf433ac1bf0cea 0xdaa356c37d0516 0x18944de49c78686 0x6cc325864f0aa6) (w 0x27262a98606937b 0x16c18f49cb8a9a 0x25ec1af49cd8642 0x274610d8806939f)) (q (w 0xb124e9c44b0941 0x9224eac1b3036e 0x8742d349d7843a 0x276e4c386ca93b3) (w 0x1c124eec53d0b49 0x1ddc38f47058efe 0x182a4f0c71313bf 0x26ac0c149e38a7a)))))) (q (q (q (q (q (w 0x23d42bc89028307 0x279e21984e093cb 0x27a645685791151 0x27ae0ee857d0ad9) (w 0xa8423c816f01a5 0x27b64d3818882df 0x27be3f185c50fc1 0x9424f8c1e70ad9)) (q (w 0x173c3ea49f383ce 0x17343f049f58fbe 0xcb43e449f78faa 0xcf447e49f9865e) (w 0x24640c449fb8f82 0x27d42bc89c293fb 0x27564ea800e93ff 0x280644585cf1151))) (q (q (w 0x34a3fdc7fb001d 0x147c0ba4a03852e 0x1ee409688b4940b 0x15342a98604940f) (w 0x282e22084a09413 0xf142c54a0d8996 0x23da507c5ef0bd6 0x1efa508c5cb0b8e)) (q (w 0x284e42887df0256 0x28562a785530c91 0x285e07482710581 0x28661e183c70be1) (w 0x286e02e85a70a85 0x1ee446a850f1169 0x287e2bd83cc943b 0x288611c82410b4d)))) (q (q (q (w 0x288e2a883fd0b85 0xc1e18581c9060d 0xc2e0e381cd0611 0x1b743abc7690ead) (w 0x14402b80868ed3 0x1dfe3bf8752944b 0x289e0e381cd0609 0x1b2a514c75106b9)) (q (w 0x28b63aa8a2b8eee 0xf323a9c9790ea5 0xa6c1a94979840e 0x28c62a885c0945f) (w 0x28ce149829b0641 0x1dca51ac7750ec9 0x1b9c1ae4a37932e 0xd744b483129473))) (q (q (w 0x28f63b786669477 0x28fe0df80010d4a 0x18da520c5710c69 0x130c31b46118c22) (w 0x291630787e69487 0x1d8a3aac7770ea9 0x28b41594a478efe 0x29143f44a498bf2)) (q (w 0xaf612c82bc948b 0x199e33486670001 0x17ea334c7670ef1 0x276c15947678c1e) (w 0x24bc31c4a4b8622 0x11b42934a4d8562 0xb3c16887a0949f 0x294e4b4831494a3))))) (q (q (q (q (w 0x290a33dc67b0dc5 0x15342a046e385aa 0x1b643b945418372 0x974192884a9487) (w 0x1742d54a5584b2 0x1642d54a5780b6 0x249431c4a5980ae 0x2976019824e94b7)) (q (w 0xab252fc21d0499 0xb443e84a6193b6 0x299612e85fc94c7 0xb5406c8183055d) (w 0x299e0a384fc8307 0xc4a534c2390499 0x11bc2294a6b84ba 0x29be2d685e894db))) (q (q (w 0x1bcc385c76f0e15 0x29ce307889e94e3 0x21ca53ac5af0cb1 0x11242814a7785aa) (w 0x29ee19a87ae94f3 0x129a4ccc9990c69 0xe2a53ec02f0066 0xf241c54a7f88e2)) (q (w 0xb0c4124a8188e6 0x1c7a541c2c705aa 0x71c1864a2b9456 0x193c14f862a950b) (w 0x1ddc3894a878c8e 0x12dc31b46db8db6 0x2a2e12c83249513 0x3a546c60d0c69)))) (q (q (q (w 0xa6c1b747858f0a 0x1dcc32c4a8f86e2 0x28f4379467d8cfa 0x18b2379c37d0002) (w 0xd340b94a3d8546 0x704007406780ce 0x191c2a98a868383 0x2a4e13982c49523)) (q (w 0x6fa54ac2730649 0x153429f49919322 0x72c01e838a8a7f 0x2a5e1de83a4807b) (w 0x14924e7c9cf0a61 0x1282291c523070a 0x248c4a245258892 0x2a6e23b86049533))) (q (q (w 0x192a54ec44309fa 0x128254fc647040e 0x2642550c4a7077a 0xb7423483f1046e) (w 0x57432b865905b2 0x1a4c3b9835d02b6 0x24ac29842378dce 0x13f2551c1850d27)) (q (w 0x612552c50307ea 0x9cc3054aa781b6 0x2aae2b385409553 0x1a72556c2670581) (w 0x28ac1574aaf8eee 0x28ae219825d09c2 0x2ac61e283bb0ad9 0x2a9c559c9890629))))))) (q (q (q (q (q (q (w 0x26ac0c44ab58256 0xcf41ae4ab7855e 0x266e4cd835c9573 0x1c722e0c4010b81) (w 0x17aa33ec4df0cfa 0x15e42f8471d8cc6 0x14d255ec65b1577 0x61255fc4871372)) (q (w 0x68c1b64ac18272 0x1c7e557871e9587 0xb7c31c85710be1 0xf4c09684e2955f) (w 0x17ac2df838a958b 0xa8c18f4ac79432 0x24ac29a4ac98532 0x612566c1871597))) (q (q (w 0x12cc4d34acf8256 0xf7a568caa701b6 0x138a569c38b087a 0x260c2984ad58a16) (w 0x1c0a56cc4e115af 0x41eb86730dca 0x1c0e139860687af 0x181430582990c59)) (q (w 0x2b7612c860895b7 0x2b724d0c9a10e2d 0x26ac1574add8c1a 0x12144d2818895bf) (w 0x2b2e565818495c3 0x39c4d3c9a70309 0x2b96032806095c7 0x15aa573c2211529)))) (q (q (q (w 0x2bae0f08ae98afa 0x14aa576c41d0a69 0x1cb42984aef89ba 0x2bce1d384a295e3) (w 0x2bd60ef82ef0585 0xf7a37ec6fd06f9 0x78c5744af7870a 0x1b22574c1d30b86)) (q (w 0x1d4432c46c99262 0x24c620c85328ea3 0x2be629789750ca5 0x2afa57dc6630cb9) (w 0x192257ec0dd033e 0x1ccc38b4aff8b0a 0x2c0611089508e2f 0x1962581c3a7093d))) (q (q (w 0x1bbc55c4b059486 0x1bc43684b078e6a 0x127c01884a08da3 0x2c1e58385309613) (w 0x2c0a585c3350625 0x24ac0c34b039612 0x2c141884b0d8a66 0x39c0c24b05865e)) (q (w 0x1bec394875c961f 0x121230fc37d0c3e 0xb02588c72f0e2a 0xc41624b13816a) (w 0x7fc3274b158ade 0x15aa58bc5810ad6 0x2c6e2c08b1983c2 0x2c7631282690c0d))))) (q (q (q (q (w 0x2c7e2b580330749 0x24d42b74b218ad2 0x197c32349358ad2 0x80c2c44b238af2) (w 0x2c9e3068656964b 0x2ca631282690c11 0xdf2595c13909c5 0x263c35a46fb8df6)) (q (w 0x109c2f746b586fa 0x29c6538837c931f 0x140a391c7330e45 0x39c1574b2d8292) (w 0x2cc6066847c965f 0x16942d1805f07bd 0x2cd6193836a9667 0x18ca59bc3450641))) (q (q (w 0x290c32b4b398ae2 0x2cf632f865c9677 0xafa59fc5790bd1 0xf7a5a0c2c1005e) (w 0xbb43254b4380ba 0x961008024968b 0x14fa501c0ad1405 0x6dc13f453f8372)) (q (w 0x18ae2a9862a84ff 0x9f22a1c1b90a85 0x6d4111427d836e 0x7b60d981ec8447) (w 0x2562140c1b70501 0x6dc13d49598a9e 0x9e60db827884f7 0x18b24aec55312b9)))) (q (q (q (w 0x153c2c4462d8aa6 0x16362a7858c8b13 0x162a2e1c5510b85 0x6dc4b3458b8a9e) (w 0x29e62948a7892cf 0x28f2540c5531501 0x6b41064a3d88ee 0x15de2a38576841b)) (q (w 0x1872310c54b0c41 0x6bc131461d8a96 0x9860d7826084c7 0x10ea2dbc5490b6d) (w 0xddc21b443b86ee 0x10e61bb8438886f 0xe6a0ebc1ab03ad 0x6c429d439b86e6))) (q (q (w 0x14ee0758a0c8363 0x254a506c0ed15e9 0xb7c5414953835e 0xf5e1ba83d69507) (w 0x2bf250dc1b91435 0x1c5744af58966 0x19c6338800095d3 0x2339c6730001)) (q (w 0x19b4000466b8cd6 0x633780008cdb 0x6fa337c6a5037d 0x1aa40df46a58d4e) (w 0x6fe35581be8d4f 0xdf2354c6f506f9 0x1d342e8437d8df2 0x1a563bb86948ba3)))))) (q (q (q (q (q (w 0x1a5a346c7330d19 0x1bc434746978e66 0x1a6637886988d1f 0x1bfa355c76f0e6d) (w 0x1dbc35746f18ede 0x1bd63b887388d5f 0x1a92335c7710cd5 0x1dc435446a58ee2)) (q (w 0x1be63b0873a8d53 0x1a9a336c7610cd9 0x1d3c33f46a78ec2 0x63a780008cff) (w 0x19c21bec74f06f9 0x1ca437d46718e52 0x1a0637286808df7 0x1aea344c6e50d11))) (q (q (w 0x1b9436346bb8dca 0x1b5e37286d68d8f 0x3a339c6e50ce5 0x71400741b38366) (w 0x6e60dc800e838b 0x3a0d4c1a9001d 0x6dc00741b5836a 0x70e0e1800e836f)) (q (w 0x3a372c7f7001d 0x203400746ff8f96 0x1cce40c800e8e53 0x3a39bc815001d) (w 0x207400747398f52 0x3e408800e8e77 0x74a003c00703a5 0x340e9400b8016)))) (q (q (q (w 0x15141bc81b0801b 0x74e2a685428363 0x28f22a1c20312b1 0x16c50d45458aa6) (w 0x1d3e0c78ab48e9b 0x2ba23b0c19715a1 0x12b437d476f8aa2 0xe8c22844ad896a)) (q (w 0x2c2a25ac0bb036e 0xadc4b34771825e 0x2c00381b68eef 0x1f2e196835c8f53) (w 0x61a3fbc4010bdd 0x19c4362480d8e3e 0x18dc4d484848d8b 0x20560968b0e9023))) (q (q (w 0x182a40cc46d1535 0x19ca40ec60708de 0x25660c480e501c2 0x138a4d4c33b0ce9) (w 0x143c09786591316 0x188c591498b866a 0x28f61a6836e9437 0x114254dc0b508a1)) (q (w 0x247c31c4ab58176 0x10b43044ad186c2 0x19242b182be95d3 0x2c2e12c893295fb) (w 0x129a59ac2c71669 0x3744084b478746 0x16bc1e9867c9023 0x2d2638f84e08cfb))))) (q (q (q (q (w 0x137c2fb85970ca5 0x8f42e145978eea 0x12125a6c5ab1697 0xac0d94b4f81ba) (w 0x204616a881096a3 0x2d4e2db86fb0e91 0x1d042bb4b55846a 0x24745574b578d4a)) (q (w 0x16c44c84b598d3e 0xcbc4cd45b18b66 0x2d6e1a1836e8b67 0x17aa5aec5791641) (w 0x143c2704b5f8b76 0x9641904b61825a 0x2d963ab872096c7 0x10e25b3c02d094d))) (q (q (w 0x102c297443994e2 0x277c38a872d0906 0x26e42414b698e42 0x137c20484110a5e) (w 0x7f42bb4b6996d2 0x2da62198b6896d7 0xd725b6c5370bf9 0x1d1c2db4b6f833e)) (q (w 0xe742bd85688e8f 0x194c2b88a6e96e3 0xe742b44a6f8c66 0x2dd6213838a96e7) (w 0x2dde2f783c50bd5 0x17c24a2c3a31289 0x14f456d4b798cc6 0x2df629e85a296f7)))) (q (q (q (w 0x10ea5bfc39d0ad9 0x28624184870142 0x18da5c0c3f707c1 0xdba5b5c63316d6) (w 0x1d045b54b83834a 0x29c21b4b858d52 0x168a5c3c5f90bee 0x2a5c4c5b907b2)) (q (w 0x3d45a34b8b8696 0x2e3e4ba8530971b 0x25ec2984b918cae 0x29c45c34b9386ba) (w 0x2e5601c820894e3 0x75a5cbc59d0ad1 0xefc2b54b998d66 0x2c442984b9b8ade))) (q (q (w 0x2e76151862c9623 0x14f45be83f51665 0x2e861d184a4973f 0xc94191829504f9) (w 0x2e9636681849747 0x2e9e11081410645 0x114a5d4c0c30179 0x267a5d5c4ff0172)) (q (w 0x2eb627e8609024a 0x2ebe1ef800908a1 0x16ac2d182170b85 0xd0c10b83229763) (w 0x1dd448e8a6e9767 0x2ed61f084fe94df 0xd725dbc273057d 0x14741c54bb9858e)))))))) (q (q (q (q (q (q (q (w 0x10045a54bbb8a3e 0x19225a5c5a30b56 0xd7432b82c70c1a 0x1cd439686ef0eea) (w 0x2ef655d84190a66 0x1ade35386b70419 0x2ef632f85791779 0x2efe176866106d5)) (q (w 0x2f0629989750cb1 0x9fa5e1c519066a 0x2f1616282c30526 0x192a55dc65f1575) (w 0x160c1c54bc78952 0x1334264838a9793 0x2dce2bf8b728993 0x2f2e2b483bd1641))) (q (q (w 0x2f3626a84d30715 0x2a1a5e7c2ff06e1 0x15e432f8b2308ee 0x11c41fd890c97a3) (w 0xe042c18a86921b 0x16e42f44bd38cbe 0x2eae5d584f897ab 0x13f25ebc32f06b9)) (q (w 0xcbc1af4bd9827e 0xc8c05b827c97b7 0x36c55f4bdd863e 0xf145434bdf832e) (w 0x15c42b443c58702 0x2f8613882c4950f 0x18a45f1c2e70c95 0xa8c3154be58cb6)))) (q (q (q (w 0x2fa6178864e97cf 0x273a5f5c0390241 0xc454b4bed865e 0x2f8e3128be297df) (w 0x182a514ca290cad 0xcbc5de4bf1889e 0x2fd606c818497e7 0x2fde20083f709f1)) (q (w 0xc825fcc3fb0715 0x9b43044bfb84e6 0x1ac0434bfd8c4a 0x181455a860697ff) (w 0x300629e8b72956b 0x1afa601c5b90715 0x5ca35fc2570d4a 0x12cc5a74c0580d6))) (q (q (w 0x301e0598320969f 0x13fa604c2a30641 0x841cd4c0b9776 0x194a010c4850906) (w 0x303630786330baa 0x14c43968a6f0e5d 0x1dd448e8c0c94df 0x3036297872d0e5e)) (q (w 0x177631c85dd06c1 0x303e2fc82590581 0x195a063c0c70179 0x24942984c118c1e) (w 0x25fe4bf84fc9827 0x95612982550ce9 0x176c3298a350c65 0x30363078c0d0bae))))) (q (q (q (q (w 0xaba60ac125030d 0x39c0c44c178bea 0x1bec3ae861c9833 0xa4614884631837) (w 0x128260ec14915cd 0x181260fc44d01e6 0xa443294c218c46 0x245c39a42918cb2)) (q (w 0xdfc1c284d6922f 0x30960738ac09847 0x309e32c85ad0bd9 0xdba614c29504f1) (w 0x1c72615c5ef0482 0x9dc1924c2d8afa 0x18cc1d98b84985f 0x2e1639587630a6a))) (q (q (w 0x1152618c44f17b1 0x1c5c3ac4c3388d6 0x1604180864e986b 0x30e62198484986f) (w 0x266a61dc4330905 0x25441904c3d8c1e 0x31064c28314987f 0x17a2621c0d9156d)) (q (w 0x2f9a622c38b0802 0x11cc3154be788ee 0x312628c8b90988f 0x195a625cb8f0ca5) (w 0x4bc27046698cd2 0x24d629e8934989b 0x313e31681cd0b85 0x314601780b50365)))) (q (q (q (w 0x87412781e90a7d 0x273c285883e98a7 0x20a262ac323064e 0xf7462bc8370b9a) (w 0x316e10f824c98b3 0x2fb262ec5cd106e 0x87c2d34bed8a16 0x318610d832298bf)) (q (w 0x8c41f684650d59 0x8c60ae815b03ee 0x20b2232c1990f99 0x1ab6282850b09fe) (w 0x20ea583c519160d 0x14644e74c638c12 0xb7c41e4c65867a 0x31a610e832498cf))) (q (q (w 0x1962635c53d0b55 0x82c1264c6d866a 0x15cc2ba85b098df 0x15d63a88bda8ae7) (w 0x1d46306860f18c5 0x3182356c65b0d59 0x1eac4118c638282 0x31c6193833d065e)) (q (w 0x196441b85ad18bd 0x1cb43ba8c710b9a 0x317e41484650a66 0x4ac18a86d9046d) (w 0xf2c51885ec846f 0x1eac0d0802506fe 0x2340458823046e 0x14410d8211043e)))))) (q (q (q (q (q (w 0x934127883d0416 0x107441c80790cbe 0x1fac4138829083e 0x31c423287cd1062) (w 0x2e4a012cc5f0832 0x92108c4c305be 0x17c12642378d5a 0x8de11b83cb80b2)) (q (w 0x142c3d581431059 0x8dc02e80250a32 0x4c409a8672804b 0xb6419b835c846f) (w 0x2e4e146865685b3 0x254262fc33706ba 0x19bc41d86670022 0x19640fb860f0466))) (q (q (w 0xc94193835d0cae 0x20c43f588270646 0x1bbc396877518be 0x16841284c5f8e6a) (w 0xd72638c1e90ade 0xc9216bc32905ae 0x1fb2639c323052a 0x31d6419800d0016)) (q (w 0x20ba63bc60f0bed 0x20e263cc83f0a16 0x19d263dc5c91432 0x18dc19d874505ba) (w 0x247416c865716d6 0x1cb439786ef0eea 0x20940cc85310e6a 0x183c63d86630f9a)))) (q (q (q (w 0xeac25488310fd6 0x173c41a89211076 0x172441c883f077a 0x20bc1e385cd106e) (w 0x20f432f8a1898f7 0x31ee2e4883918f6 0x1eac02a813f0389 0x146412686ad18ea)) (q (w 0x20bc2ce859b03ba 0x253c2dd85690ada 0x31e441685f10bda 0x20d441c883f18f6) (w 0x17342e785c9106e 0x20a41e183bd078e 0x183c2858a6e8d5b 0x31e60038c7494df))) (q (q (w 0x17bc1b8824105f6 0x20943d5836f0696 0x65c0cc81930f0e 0x1f3463dc18d1066) (w 0x14dc5434a6f94de 0x20ba543c5f70c66 0x29be254883d14de 0x20ac2bc8bd50991)) (q (w 0x20cc2e78b69106a 0x20bc28588290952 0x29be41d8c5714de 0x20a42e78abd1069) (w 0x208c2cf8a8a957b 0x4d428085ef0bf2 0x1aac4ac81250362 0x103c4e086fd030e))))) (q (q (q (q (w 0x14c429a8515083a 0x1dac351877f0e62 0x15c4319876d0ec6 0x1164238846b0be2) (w 0x2af441e84d70c1e 0x20ac3e685cf18f6 0x20b42948829105e 0x20c43f5882714de)) (q (w 0x315c2c786ad0952 0x20a24acc83f1076 0x256432e4a6f8b9e 0x11cc235860492b3) (w 0x14f45c4838b1517 0x29be5378834957b 0x17ba5eac2030491 0x2a2c1c58c7b8b72))) (q (q (w 0x20cc4ac8a6f0a7a 0x20a24accc570d5a 0x256463ec8390b92 0x317603c8c5c92b3) (w 0x4dc10e8c5f18a9 0x61c41181250266 0x197c41e87cd1292 0x142c29887350d46)) (q (w 0x198c4128465107e 0x4ce2e48839105e 0x934595821d1045 0x317409980710826) (w 0x142c298872b1302 0x20bc232883f0f9a 0x172441c8663104a 0x14641638a2898ab)))) (q (q (q (w 0x1eac1a889f9054e 0x4fc05b8c751046 0x1fb4109821d03ba 0x20fc638824d049e) (w 0x317662c882508ca 0x1cac5c285150a61 0x317403881870d36 0x13f441d81250c1e)) (q (w 0x31544168abd09f2 0x12a441888271066 0x1f3432d8c570d5a 0x11cc23a847108b2) (w 0x20f42e7883508d6 0x20bc232883f0cbe 0x172441c8663104a 0x1fb25c2c9591052))) (q (q (w 0x317607580ef004a 0x1fb462fc07b049d 0x2e242258563004a 0x129c62a85ed105a) (w 0x12a426b84db18ba 0x16e432f85cf106a 0x20e43318825107e 0x2e141c588290b92)) (q (w 0x315c32d88330d5a 0x182012c82f12b2 0x109c0124061843e 0xdba4acc5c91072) (w 0x146441287ab0696 0x31d4398852f1252 0x1ec041876b0f9a 0x158c307824f0c66))))))) (q (q (q (q (q (q (w 0x17ac41d85710afa 0x20d420c85a316fa 0x2e162e488390b9e 0x84c5c285e3172d) (w 0x172441c85cf106a 0x1eac09f85008bc7 0x2e162858519105a 0x20ec3f6860f15f2)) (q (w 0x16b429e807900f6 0x178c2d385ab049a 0x178e2e788350832 0x6644118b8517e5) (w 0x209418f87ed0f9a 0xbdc14d829300f2 0x16ec2ce8c75049a 0x15b42f581dd03d2))) (q (q (w 0x20f42bc86490ad2 0x12a4417883f0bc6 0x173c41a8025121a 0x11ac23985c91072) (w 0x20cc35689590716 0x2be61978c108bc7 0x20b25b4c50b16d1 0x178c32d84f918aa)) (q (w 0x11ac012890d0952 0x20cc35689590716 0x13f40388c148bc7 0x1cd4416824d0d46) (w 0x6644948c550b42 0x1f3441788250ad2 0x12a432d86630bce 0x20d4012890d0832)))) (q (q (q (w 0x11ac2e488390b9e 0x20cc35689590716 0x183c59c4b858bc6 0x167c41e85eb1673) (w 0x1c43c3824d09a6 0x2e5e2548187154e 0x305620a8181157d 0x134c41e860f150d)) (q (w 0x105c06d84810f0e 0x24745cb8c150312 0x1cbc35187050efe 0xf3c29a87350e56) (w 0x19743e685291056 0x2af441d883f105e 0x172441c85cf106a 0x25641c585e3170a))) (q (q (w 0x9420c88330d5a 0xd3463c44818952 0x1eac41281770696 0x12040c681930332) (w 0x197427a89eb0f9a 0x20d42f18475105e 0x172441c8b850b9e 0x243435689590716)) (q (w 0x316a012c833004a 0x256401283df00b2 0x87419140258bc6 0x178e29e8a8a8903) (w 0x9662b80251051 0x24a22f4c5610bd1 0x17cc55549599372 0x2af62ca8654950f))))) (q (q (q (q (w 0x13e25c2c29b0231 0x2cfa5cbc4ff0172 0x36c4f64b3f8cbe 0x16e42138b3e93db) (w 0x172441c85cf106a 0x305641485cd106e 0x20bc20c8bdf0f99 0x13243c3882b0be2)) (q (w 0x197c2bc8c15179a 0x941c684a91066 0x172441c85cf106a 0xd441534c159052) (w 0xc1c09f8147016e 0x248c0ee87ed18ea 0x166c590856b0746 0x20b427c84fd18b2))) (q (q (w 0x196c33185bb18aa 0x9425485f10bda 0x173c41a85cd106e 0x305441485c91072) (w 0x11ac239847508e2 0xd4641986ad0716 0x248c1d2802d14b9 0x183c31b82df0f0e)) (q (w 0x9425485e31076 0x173c41a85cd106e 0x1ab41c58c15107a 0x24a449288291066) (w 0x315620c883f0952 0xc9c62cc18d06dd 0x1dd439886550a6a 0x195262ec7650ed6)))) (q (q (q (w 0x634193853512ea 0x18dc163837106d6 0x198c2f585ad18ba 0x20ec3078c55104a) (w 0x173c41a84a90bc6 0xe2c41f8c15107a 0x10642e688371066 0x172441c86ad06a2)) (q (w 0x7742b543519052 0xd461a887cc98ab 0x65c62ec32f1879 0x1f344128a831076) (w 0x1e1c32e866312ae 0x208c4918491092a 0x924016821d152e 0xd442b28561049e))) (q (q (w 0x12a4419838b107e 0x173441b80250d5a 0x172441c85cf106a 0xd4660a883d1052) (w 0x20b410f80710265 0x15845c485a5049e 0x20d42f685ef0aca 0x172441c85b90b9e)) (q (w 0xd4421385cd106e 0x172441c80250952 0x2a6a012c82f1052 0x260c26f413388d6) (w 0x9b418f43518a62 0x16941fb83de8d5b 0x20cc63c49838b56 0x1f340cb882e9537)))))) (q (q (q (q (q (w 0x31d617d8370982b 0xc8263cc2f506d9 0xd2c1b64c7f84ee 0xd341a58a9a9903) (w 0x5e4055817c9907 0x321610181ec8157 0x2d365be853d1699 0x178c5e583c70715)) (q (w 0x25445f84c878a7a 0x18943034c898fda 0x7741244c8b84da 0xd0c1a08a9a991b) (w 0xc8c05b831e991f 0xbd417d8a9a9923 0x325609681869927 0x193264bc25d0bf1))) (q (q (w 0x31442524c998c1a 0x7545264c9b893e 0x32762b4856f0ae2 0x94264fc1c7141d) (w 0x291c2fb4ca183aa 0xe2c23884fc948f 0x329614a83549947 0x6da619cc330949)) (q (w 0x11b45fc4ca78166 0x9e25fcc50309fe 0x32a630586050532 0x129c25083bd074d) (w 0x182a656c44b1957 0xa643054caf8892 0x182a658c4490c0a 0x32c62248cb104f2)))) (q (q (q (w 0x328a659c21b1745 0x79c1614cb5954a 0x6d40d98250996f 0x32ee11e85ea9973) (w 0x2112530ca610625 0x32f612c825d064a 0xe2a65fc3c70ad9 0x1da42fd4cc1873a)) (q (w 0x331612e85fa9987 0x331e1e785ad0b4d 0xab2664ca1511cd 0xefc2524ccb84ba) (w 0x265c1564ccd878e 0x9042e14ccf8dce 0xac016856e99a3 0x2474307863499a7))) (q (q (w 0x12841ce8cb499ab 0xe742524cb5894e 0x336625484a499af 0x2cb4229846d09fd) (w 0x28d651a865499b7 0x15aa66ec0b50c11 0x130c3344cdf8af2 0x286460146698c1e)) (q (w 0x3386278865c9807 0xfde2d283f70b55 0x338e32e848b1569 0x16240e4821d04f1) (w 0x181c30280bb078e 0xf1c1fb838a99cb 0x1212673c54f1516 0x33946734ce981ce))))) (q (q (q (q (w 0x339e19e87b899cb 0x16a2675c06d0121 0xc043d485bd042e 0xdfc1c383d909b2) (w 0x65c3eb45a98526 0x16a46708bb099db 0x19244b38a8b0892 0x181c30280bb19ca)) (q (w 0x16a6545860519c6 0x1c442e484831115 0x4ac3d94bb18e56 0x1f0a671c8450faa) (w 0x339642a87e30256 0x223a677cce30b92 0x33ce4678cf18b92 0x2ec467ac5190a61))) (q (q (w 0x2ec62e4889f0f66 0x1f8c67489a5161d 0x33bc6798bb113d2 0x33be2e488389763) (w 0x4640c68bb118f9 0x15bc1c68031004e 0x5ec10f81b703d2 0x1ea414a826d052e)) (q (w 0xdfc322858109b2 0x2f2c2a884050b7a 0x139c5be8b4d0b56 0x122c55a84f109e6) (w 0x2ec21685550cba 0x2a2c25486070c0a 0x28641c544058b52 0x2e2427885a30aa2)))) (q (q (q (w 0x101459e848b156a 0x1692202c6051516 0x2d0c19144e78b76 0x169412085ab0b53) (w 0x85c1fb838b0886 0x259c54f82930f52 0x153c30380bb0c96 0x16f630284050c8e)) (q (w 0x2ad2322c0e7156d 0x16a25a1c60519c2 0x16f41c08b430892 0xfdc2d585a50482) (w 0xa4c3d48967042e 0x191c2a78a9f0c96 0x181c30280bb080a 0x16946688322880b))) (q (q (w 0x1c39945a987ee 0x1fc22dec8e30016 0x2d0e427800b000e 0x1c0da81b30491) (w 0x1f740054bb18016 0x33863ee800699a3 0x33466708cd10dfd 0x2d423acc7310eb1)) (q (w 0x2d46126824900aa 0x2d0a670c1a706dd 0x32445a84b43801a 0x2ec60068bb099ef) (w 0x83c67bccf70645 0x33ee3ee8bb119f3 0x33f6277846d08a9 0x33463ee800d19a1))))))))) (q (q (q (q (q (q (q (q (w 0x1fd251aca350c69 0x21a4003800b001a 0x79407682c499ff 0x181c40e895c9a03) (w 0x34161fe8a309a07 0x18da683c5eb0be2 0x8e41904d099826 0xad41824d0b864a)) (q (w 0xe92686c1ff0526 0x14f42b74d0f9736 0x344e29e856a9a23 0x92268ac29b063d) (w 0x11b42284d1783fe 0x83c53483229a33 0x34561498d149a37 0x3476285850d0f91))) (q (q (w 0x347e3e384c30f01 0x348646184c30f25 0xf82691c44d1955 0x3422692c503154a) (w 0x7941624d278c1e 0x34ae2858ad89a53 0x34743db85191189 0x34b6539889a9a3b)) (q (w 0x86c697c0790499 0x34ce10e89829a63 0x2ba269ac21d0b55 0x345c5d84d378c1a) (w 0x2c8269cc3430682 0x287269dc3830a9e 0x87468b4a1d9a3a 0x198417e83709a7b)))) (q (q (q (w 0x31fc05c86089a7f 0x92410e8d0698ff 0x334c0f4824e9a83 0x35160ed8c5e9a87) (w 0x83c10d81b519a2 0x352603c81b29a8f 0x352e126824900f6 0x1e437f4d479a8e)) (q (w 0x333c1ad4d4d80f6 0xa4017824e9a9f 0xafc6a9cca71aa3 0x73467d4d558586) (w 0x139a6abc241038e 0x142c3ed4d598426 0x192c1e38b249ab7 0x2c943274d5d8c92))) (q (q (w 0x357431584730702 0x357e0a184fe964b 0x1f643d28d6187ba 0x196c282850b0a32) (w 0x169402f85a29ac7 0x359e11e82489acb 0x46a6b4c41f0a65 0x35b60d38d6b8076)) (q (w 0x1e0a6b7c5790bd5 0xf4c2714af595ea 0x35ce214838a9ae3 0x1f626bac14509f9) (w 0xef44904d778a16 0x15f462a4d79878e 0x2d3411e8cd11af7 0x35f629e8b7d0b56))))) (q (q (q (q (w 0x90c120817b0f49 0x1fa42d685c31316 0x32d62948cb49aff 0x7742b5857d1385) (w 0x9bc109853d19a2 0x360e10382c29b03 0xf7c1c284b515b5 0x14f402f87dd1b0b)) (q (w 0x36261098cd09b0f 0x181431382791b06 0x361c1ec838b0886 0xe8401980311642) (w 0x1f746c086ff0746 0x2bd26c0c05f0a7a 0x1f6c08f87d1083e 0x181432d847b06d6))) (q (q (w 0xe2c6438443153a 0xe3429e87dd07b2 0x1f8c6c287d70faa 0x3344590857d040e) (w 0xe8c1d080270062 0x254418e82170f9a 0x360413682730632 0x2bd602f853d0fba)) (q (w 0x36061d2800508a1 0x360e1d1844d0dfd 0x36061c583d91b01 0xe84599844f0dfd) (w 0x20746c18d8106fe 0x167c02f8af50c16 0x1bfa57ac53d0fba 0x2ebc6c0c44f07ba)))) (q (q (q (w 0xe741d08adb175f 0x2bd41fb87dd0702 0x32d41d24d858a7a 0x361e00280b70166) (w 0x2c840e384e70b19 0x361c37f83a30ede 0xf7422186050c4e 0x36141c5881d0b4a)) (q (w 0x14f43ee8af507ee 0x35fc6ab87ce8edf 0x20642d28cd109ce 0x14f43ee83f70716) (w 0x71c6bd85c29aff 0x1814313847b1afe 0xc02e83a5087e 0xe2c3b787d907be))) (q (q (w 0x2bd42d283f71b0a 0x1dbe29e87dd079e 0x10fc30286271af9 0xb0257ac53d070a) (w 0x87c2d54d7d9a06 0x361629e876f1aff 0x1f746c18af515b5 0x93a3b7c76f0a7a)) (q (w 0x159429e8af599a6 0x36143b78b21074a 0x113c56d476f8a7a 0x204416087cc9b0f) (w 0x2bc08f8783096e 0x257421680bb18a2 0x361c55a860d15b6 0x2e6c3eb8d850dfe)))))) (q (q (q (q (q (w 0xef41ce83a10782 0x1f743f3876f0702 0x160462a43c18a7a 0xf0429e8cd10edf) (w 0x14f46ac89c29023 0x20461e086251022 0x2c8255ac6430585 0x2ec37f83a113fe)) (q (w 0x204430286071b06 0x270a408c3c10a7a 0x14f4408821909ce 0x9a458d8cd11b07) (w 0x16a26c2c53d0782 0x355c66845a98cbe 0xe2c1de85a9162e 0x16ac2d283f700ba))) (q (q (w 0x188c31282791602 0x24001853d0fba 0x16a66c283c11022 0x82c5808b050f9d) (w 0x1f442d683f71ac6 0x19846b285c30fb6 0x16a46c184050cbe 0x1fa429e82591b0a)) (q (w 0x16a61e088110006 0x334451182010115 0x2eba511c23d00a2 0x16ac1fb838b073a) (w 0x182c40880030fba 0x2c0629e85a9103a 0x17c5be8a591445 0x86466885810ad6)))) (q (q (q (w 0x181c31288111602 0x288e29e83c10b52 0x197c1c58a19162d 0x2df46688a230b72) (w 0x1894580805f0432 0x20442d48607103a 0x86629e87dd0782 0xf062dc857b0715)) (q (w 0xf042c6837f1699 0x2ec0f486fe8b53 0x1894408c6050c0e 0x204431385a89447) (w 0x8f42cf8cd11446 0x14f42b782030fba 0x16a610f82191242 0x1f6a580cd5b09bd))) (q (q (w 0x1c8448e86330962 0x11343ec87d71602 0x10b40f486ff1b02 0x18343138adb0fd2) (w 0x1f7451188110fce 0x24842b8853d0ade 0x2df41e7821f0432 0x15bc1018d890b52)) (q (w 0x16a610c89210a7a 0x7340f38d5704f1 0xe0431686071023 0x24842b782030b1a) (w 0xfdc2e181cd0432 0x288e29e85a90b4a 0x15fc1c588111039 0x24843ee85c31446))))) (q (q (q (q (w 0xfdc2d282190ade 0x5ea408c53d0b52 0x7a437f805300ba 0x110c3ec898b0f4a) (w 0xa5414b86050f9e 0x206440e862704da 0x204427383c119a2 0x15bc10187dd0fd2)) (q (w 0x16ac1e782191242 0x14f42d485a50b5a 0x3344137881c80a7 0x80c3ee84e70782) (w 0x169410c89210ade 0x2046029853d0b52 0x24d61c086231269 0x24d456d857f0715))) (q (q (w 0x24843ee80bb0c0a 0x14f42d483f70432 0x313a029c81100a6 0x181c40e838b0afe) (w 0x16941fb881100a6 0x14f410c89210b52 0xd0c19140538fba 0x12c425b87948433)) (q (w 0x1e8425988d28b53 0x130c3c845a98b52 0x130c3c147dd9146 0x24d617483709023) (w 0x1f762d487dd1161 0x222a4c5c3d311f9 0xafa511c78f0966 0x1d4c32a4b018532)))) (q (q (q (w 0x2334259879a960b 0x1e7c25988d0969b 0x313e02b8248975f 0xb0c15f80b304fd) (w 0xd341a58cd084ff 0x258610f89609aaf 0x3342627cc4f049d 0x1f926adc2fd05ee)) (q (w 0x11cc6014d6380a6 0x300e3278d070c92 0x2fd26c0c203049d 0x34ec5d84bf5831e) (w 0x2ec26c2c1dd1b07 0x361e2a6853f03ba 0xc84191821b194d 0x141427e8a1c9b13))) (q (q (w 0xd14330836c9b17 0x32c0914d8d85fe 0x11d406584da9b1f 0xcb40ce897c88eb) (w 0xdfc1c284d892fb 0x4ce24781329b23 0x1702247c0b919f9 0x14a44ca45c18aa2)) (q (w 0x324e1758c92932b 0x2d6a67ec1a31b19 0x19845e74d8d8cc6 0x1ea600687a8979f) (w 0x34a26c9c66306d5 0x15343a64d2981ea 0x2f4e1c18bd28e9b 0x2b6a1e0c5510781))))))) (q (q (q (q (q (q (w 0xddc21c4adb9412 0x306e2a58c1a8873 0x35725efc4b317bd 0x6746324d5d942a) (w 0x2b1e0e78ac698cb 0x15ca2d8c5490b61 0x19845a245738a8e 0x31fe13b8c7e968b)) (q (w 0x32ca64fc1cf193d 0x67c1084cb38012 0x328e65183de8423 0x1de336868300ed) (w 0x1f22341c29f06d5 0x2d0a6cac8d50326 0x18b43034b43909e 0xa45b34d97903a))) (q (q (w 0x36660f28bc496cf 0x366e00180050295 0x13f26cec33d1451 0x14f458f4d9f8a0a) (w 0xc2c1b54b1f9242 0xcc2b28c849b43 0x17c11e82229b47 0xb8c1b54da58b3e)) (q (w 0x2ec26d4cbb11b4f 0x28c26d5c2e905c6 0xfcc1ef4dad86fe 0x36c62a88b329b5f) (w 0x36d62a68db3870e 0x36de2a785510bd5 0x36e644f839511e9 0x283a6ddc0830bdd)))) (q (q (q (w 0x162a6dec1e703b2 0x2e6c2c64dad9b5a 0x180c2a0458d8ad6 0x370615186489b7f) (w 0xb026e1c031194d 0x30426e2c6490532 0xfdc2e14dc7866a 0x3465c4dc98b4a)) (q (w 0x2c006873a9b97 0x15ba6e6c8e7000e 0x30e44514d0f9a1e 0x22ca6e7c8d1116a) (w 0x17c26e8c8af0c1e 0x87467b4dd38106 0x375e041824c9bab 0x532609cc130c71))) (q (q (w 0x84c1244dd98162 0x377622285009bb7 0x377e1a183411761 0x17aa6f0c0f10581) (w 0x9cc6814de38b3a 0x379e28c87da9bcb 0x36aa6f4c5290cb9 0x183c4754dab8a9a)) (q (w 0x16f26f5c8e711c6 0x3439d898d0c1e 0x1cee6f580070016 0x1c005800d0371) (w 0x9943d44deb8a9a 0x37be00681b29bdb 0x23fa237c46f0c55 0x230a315c9030c1e))))) (q (q (q (q (w 0x20f26f8c7c70a1e 0x11245844df38c1e 0x4a409386729beb 0x6741b887d0824f) (w 0x69c1b64129831a 0x37e61ee8b2c9bef 0xc7a6fdc07b04a1 0xbc1604dfd84e6)) (q (w 0xb026ffc273176e 0x380601781df1bda 0xa405880550dfd 0x129c1de8a7e9c07) (w 0xef426d4e058942 0xac01482c289b7 0x382661a85fa9c0f 0x942705c07904a1))) (q (q (w 0x36b46834e0d83ca 0x383e07982c09b5b 0x367a708c1e7057d 0x7846f64e13885a) (w 0x304270ac2c10586 0x34dc32b4e178ea6 0x25d46084d3789c2 0x32343ef4e198a62)) (q (w 0x1f8c4f785c71286 0x1e0a70dc6631287 0x1e940cd812905f6 0xd0c1a08cd1068a) (w 0x38762e387de8253 0x1f7c2e589d70fc1 0x2f0270fc2030afa 0x17ac5bc85ad0832)))) (q (q (q (w 0x386c09489431c3e 0xd046688327061e 0x1fa43ed85190686 0x2d42094c3450f4a) (w 0x14c3f04943828e 0x311c3274e1b8fca 0x1604710c6491c3f 0x8746464e2385fa)) (q (w 0x12dc06e8a4c9c4b 0x9741574a4d85aa 0x2c1658285f89c4f 0x38a668a8d171bd5) (w 0x38ae17382f11bd5 0x1c0a6e1cdc3057d 0x14a41d247039812 0x16c02f8a789813))) (q (q (w 0x2c00687849c5b 0x1e5e3cb80070f2e 0x4942168cc3062d 0x3a661c4ff09f2) (w 0x2374006800b000e 0xbbc0ec82c29c5f 0x38ce1078c909c63 0x38d600680070369)) (q (w 0xba471bcdeb1b2d 0x14a44464e3985da 0x2c00387fa9c77 0xafa71ec893001a) (w 0x4ac3db4e3f84ce 0x390e3ab869e9c83 0x2ec2720c1391c81 0x82c1244e459b6e)))))) (q (q (q (q (q (w 0x1e42724c1d51c8f 0x201a725c0e701b2 0x3936005800d000e 0xc01582230499) (w 0x4bc09c87a49c9f 0x394e09687ac9ca3 0x1e243e780db108d 0x1e1c06d882a9cab)) (q (w 0x23247264e4b9c96 0x3400387289193 0x16f2726c8d90016 0x381427e45bd801a) (w 0x395e2948449154a 0x2fd272cc0e70561 0x39c4d64e5b8256 0x397e65384a09cbb))) (q (q (w 0x8842d58dbf0649 0x2cb632d8b2d0292 0xd726dfc2171bf9 0x832730c2cf032a) (w 0x398e18883130096 0x399613a8cdd0581 0xafa66ecca719b9 0x197c6b74e6785da)) (q (w 0x3ac07781b49adf 0x5cc03685209cd3 0x10cc6624e6b82ee 0x19545218e62998b) (w 0xcbc2e285d904a6 0x1874363875e84a7 0x2f1a130c28704c2 0x2f1e32b85310c1a)))) (q (q (q (w 0x922731c00904f1 0x1822736c31f056a 0x2cc2504e6f84e6 0x2a12738c65b0176) (w 0x31042714a85839a 0x39d60f38d669ce7 0x228c73bc1990fad 0x15545004e7990c2)) (q (w 0xcbc6ea88469cf7 0x21844598e7d864e 0x144437d4e7f8cc6 0x2dbe16f8b6e9d03) (w 0x98c4cb809f0561 0xd6e1ad8d4f0dce 0xd6c12c82831b2d 0xcdc4d4435b9a9e))) (q (q (w 0x353e1208cf69353 0x3a0e10e85a51b92 0x2fc2742ce7706c1 0x39dc5ed4e8784ee) (w 0x145428886fc9d13 0x3a361ee85aa9d17 0x22b4747c5c91115 0x2bb2749c65f1d23)) (q (w 0x14547404aed897e 0xfac30c86fa9d03 0x3a0429986590cae 0x21e42e88e7715da) (w 0x174c19788a3114a 0x1cc474988b10cca 0xd5c37486ed0eea 0x39ec0d886f90e7a))))) (q (q (q (q (w 0x211c4518e891d27 0x3744307835a9d13 0x79c32a882b1366 0x92445885ad03aa) (w 0x3a0c10e8b3d0b4a 0xd5c45485370cb6 0x6c439f86c71156 0x1dd4744830f1cf6)) (q (w 0x39f4455435b8dd2 0x3b4161435b86b6 0x285c4bb86c783d6 0xb3416d882b0f22) (w 0xcec3da8675174e 0xd7c1938337067a 0x1ff44528e85058e 0x228c744835b1cee))) (q (q (w 0x6c439f88ab1152 0x2bb4740435b9cf6 0x16942d685d10cb2 0x14dc4528879043a) (w 0x6c437c873d1156 0x1ba43ba88b11cf6 0x2cf42e986ed0e62 0x22ac74188a31cee)) (q (w 0x196c74988470a6e 0x3a4c4238e831cfe 0x94a2e8c8ab0a6e 0x39dc1ae828d050a) (w 0x197c45188ad04aa 0xcbc35d87fd114a 0x15bc6278dc284a7 0xb1c4d981e7196e)))) (q (q (q (w 0x14dc4518e7706ba 0x94c19783571152 0x6c439f835b0ba2 0x79c4d942539cf6) (w 0x87473f824906ba 0x3a0c59e88a31cee 0x196c2e88253108e 0x22ac1ab88a90a6e)) (q (w 0x17cc13f42539cf6 0xa362e6888a850b 0x38444d9425384a6 0xd5c73b835d058e) (w 0x3544627897686b7 0xc822e8ccb703ce 0x1be609e86bb84d6 0x22ca6e1c01f03ad))) (q (q (w 0x36042c6425384a6 0x198c7484e7d8ad6 0x19d2129c25310c2 0x329a742c2d30596) (w 0x313c65b82bf005a 0x15bc2c682071b02 0x5ca744c6f703ce 0x374464b4e9380ca)) (q (w 0x296462d4c97915e 0x15bc66983a49d2b 0x30c43da4e979736 0x141428585191142) (w 0x1e403280609d33 0x25da030c14307ba 0x1e44d84e9b83d2 0x1d663ac85f89d3b)))))))) (q (q (q (q (q (q (q (w 0x3a2a74fc5c71151 0x14643da4ea18ce6 0x3a960e68d969d47 0x1c344458aed06f9) (w 0x142c28a8511086e 0x17dc2fc8657014e 0x229443c88af1ba2 0x22c445988a304a6)) (q (w 0xe841c540a78cbe 0x25dc5c48cd318e2 0x195c2858e991142 0x96440e86070c1a) (w 0x168c6b2820b0622 0x228c32d88a713ba 0x22cc3318861065e 0x3a6a129ce8f115a))) (q (q (w 0x196474a856b1d32 0x196c12985ad0bc2 0x198c430832f1146 0x94e74788ad1166) (w 0x2cb22f0c53d1401 0x1cc405345f787ba 0x1ba4376877f0eea 0xa3445540a78dce)) (q (w 0x22ac2e588a8965b 0x3a6e0f2824e9d33 0x1ba436c877504a5 0x26ca129c53d0dce) (w 0x94c1ae835b04d2 0x14f46ac8d7b0ffe 0x222c50085cd1156 0x22cc423832f0cbe)))) (q (q (q (w 0x198c43088a31cee 0x3a6a129ce8f115a 0xcbc0534ea79c0e 0x3aa6459866310c2) (w 0xd6c65b80b30ba1 0xd7416389b31402 0x22cc197865f1d52 0x198c43088a31cee)) (q (w 0x211c1298e8f115a 0x34cc743897684a7 0xac500853d1d2a 0x22ac10e8249049a) (w 0x28021adc28d04a6 0xb1c4d98a170ba2 0x29c5b7879106ba 0x228c1298e7706b6))) (q (q (w 0x197c458866310c2 0x22ac73f8e8f115a 0x29c2053ce8f115a 0x12fc28585150efe) (w 0x30f451486e70972 0xa34053425386ba 0xd6e12c896a814f 0x199a2e8c5e10c0d)) (q (w 0x14f474f45e1826a 0x39fe2bc864894e3 0x10642ef8c7b1159 0x192c2548bcd1252) (w 0x6644b5835f1366 0x1b8439880a7114e 0x1b643738e610f22 0x20ac430832f0622))))) (q (q (q (q (w 0x17462e888aa98f7 0x38c158801b0311 0x265c36c8315046e 0x12fc3738e8b0d36) (w 0x26cc4cd835d1452 0x1ff445288791162 0x21840cc832f1056 0x3a7e29e876e9d0f)) (q (w 0x3a1c31287ff1402 0x84c10585d10c1a 0x1a9c3a345d19156 0x8cc2ec85150d4f) (w 0xd7c30686550cae 0xb24373877318f6 0x25ac36c82c7059a 0x1744457825d0622))) (q (q (w 0x20ac3fe88a50332 0x22ac1058861065e 0x341a2e8c7d71146 0x17423a3cd6f047a) (w 0x17c22e8c847051a 0xf044908e878776 0x14f42dc881d0716 0x229c0538a0113ba)) (q (w 0x29c47528dc89d53 0x3a42538cea9115a 0x101431287ff0b76 0x28044ee853d1d3e) (w 0x29c645580a714e2 0x7c0d882370e7d 0x25547138313192e 0x21e44cb86d90efe)))) (q (q (q (w 0x22bc12e832f0ffa 0xfbc2ec8b52992f 0x19541198461076e 0x256c31b86351822) (w 0x325c37387630ee6 0x21e445889b31ba2 0x22bc430832f114a 0x10dc2fe4c979056)) (q (w 0x8dc29b870f086f 0x75400f80df0ad6 0x1dfc1568e270626 0x142c37389970db2) (w 0x6645de835d0a22 0x228c2bc825d065e 0x3a4445787fd10f2 0xf642d34ea59402))) (q (q (w 0x2f344508ea98b72 0x15e45de864f0a16 0x66474880a7114e 0xb3c3c888a3065e) (w 0x155464b8ea5058e 0x20ac45588611402 0x29c65388c978fae 0x29c2752c1250a01)) (q (w 0x174642385d1051a 0x1142538c1991145 0xaca755c60b103a 0x29c32e4ead83aa) (w 0x13c46bf89769d5f 0x182c6a1844f1aff 0x28042e688ab0a7a 0x3ac6757852b1116)))))) (q (q (q (q (q (w 0x34de3ba89df1a6d 0x31ba759c34d0ffd 0x31be0c3831500e2 0xdc41a682fb0ffd) (w 0x1c41274eb586de 0xd2c17a8ac29d6f 0x29c0d18eb51d73 0xd340ff87fe9d6b)) (q (w 0x6941b78371151e 0x3aee0538071049e 0x31ba75ec0a71705 0xf5a637c6a30cf6) (w 0x104c02483e50b26 0x14cc32c80df01c6 0x1dcc560894915aa 0x1b6433c87230e62))) (q (q (w 0x142c09c83130dc2 0xfac04a897287af 0x6141d886150c2e 0x14c432b865902b6) (w 0x1df434b86790a66 0xc4c63786e10e6a 0x3ad43da812b0a32 0x185e452887901fa)) (q (w 0x2b3c4b28ebb0f69 0xc4472482b292e7 0x1a7434f89870cee 0x185c3c88e4b12e6) (w 0x211c451882b04ba 0x3af43da4617915e 0x211c30b8327066a 0x75452546178fae)))) (q (q (q (w 0x25ce126824f0416 0x185a525c34b1d65 0x1e42758c5d11d62 0x64c0cb87b51d6a) (w 0x3aee4c4818a9d67 0x1f5c7588eb31145 0xbdc32545d18ba2 0x143c4504eb18c4a)) (q (w 0x3afe16782ae9d7b 0x36141378d7f1951 0x14f46ac8d431a1e 0x17342e488ab115a) (w 0x2284757888b1402 0x96441587fd07ae 0x211c430832f0ba2 0x29c443043d79146))) (q (q (w 0x22aa1ebc7d707ae 0x325c10588a318f6 0x9ec14682990526 0x211c2e8825907ae) (w 0x38c33343d78fae 0x31ee105824a94e3 0x25400c83b10de5 0x195c1f6804308d2)) (q (w 0x61c0c285310a66 0x1cc43b9815d02b6 0x1b8436c86970cf2 0xcd409585190626) (w 0x22ac74f8a4a812b 0xb542e6836b1162 0x2adc4458a01058e 0x20ac053897300e2))))) (q (q (q (q (w 0x1ed475a8e4b0f22 0x22943fe8eb3012a 0xc9c5c143ed90f2 0x2543da80a707da) (w 0x21e445287fd1d66 0x211c2e882590fae 0xf5c759861707ae 0x364a1ebc8a30fae)) (q (w 0x29021f6c2950526 0x30c07d45d18c1a 0x1a5e0158c848c2f 0x31323fec07118f5) (w 0x117c310482b8a1a 0x1abe357866e8c43 0x29aa4b9cbcd0c9d 0x17ba520c6e70db2))) (q (q (w 0xf5c45949319262 0x18342548b2287af 0x16b420c86551252 0x22b44f48d6f0be2) (w 0x2b1a626c8a9014e 0x39fc601864f08e6 0x229c45689e91ade 0xe2a4f4c8a9014e)) (q (w 0x2b1e2f78a190802 0x178263dc6a31291 0x37c53845e18262 0x321625f852e94e3) (w 0x195a64bc2f706d9 0x18842fe4d7f8a16 0x18863af81b10bf2 0x14f430385d10ad5)))) (q (q (q (w 0x6c430985f88ba3 0x16aa3afc73d037e 0x2ec13c44f789ee 0x188639f86209b0b) (w 0x2b1a757ce4b0fad 0x4e469b4ac788e2 0x79c2e84eb38a16 0x27ca2e8c3d71402)) (q (w 0x28040f3853d1d2e 0x174412c896b0416 0x6641ae86eb123a 0xf5c42388a3065e) (w 0x22cc3eb88b1165a 0x16442ab81b08ba3 0x3a0432a86350e7a 0x1bac25f8775123a))) (q (q (w 0x28a461e82530dd2 0x37443eb819906ba 0x229443c85d1115e 0x211c459832f1146) (w 0x14f468742539162 0x32dc45580ed0b23 0x222c50085cd03ce 0xb7c3c882c707ae)) (q (w 0x1df22e8c2531162 0x142c09c8c1118de 0x2c12452c199065e 0x87c29b85a70b5a) (w 0x96465383dd1a1e 0x32dc70888ab01da 0x222c50085cd03ce 0x228c1eb88a51142))))))) (q (q (q (q (q (q (w 0x22c44578847065e 0x1e442e88dd10fae 0x22c412982c705be 0x267c75942539166) (w 0x84c2d345d18272 0x1aa438d84c6914b 0x17c42df8bc8898f 0x109c6b945bf8bde)) (q (w 0x31322dfc5bf0e37 0x1bb43ba87311cf6 0x174c19788a30dd2 0xb1c73d89e89793) (w 0x22cc1978bc906ba 0x1f5c2e98253108e 0x1ac04642539d22 0xafc6278d5293d3))) (q (q (w 0x21825e4c1e7196e 0xa64592425384a6 0x39dc1294b259aba 0x3552129c8a310c2) (w 0x88c1244c4d989e 0x3a44bb4c6f989e 0x2c661038b189aa7 0x35562bd84290be1)) (q (w 0x17aa6aec0cb02ed 0x76413f4d73840e 0x363e1728d8e9cef 0xdba601cc030bd5) (w 0x94c05382e91496 0x94c053837107ae 0x1f1430787c89497 0x23ec2e6889c9cf7)))) (q (q (q (w 0x251c50888ec9d23 0x3ace168835c928f 0x3ad647c85cd1135 0x98a760c2d10f55) (w 0x142c46146c58d8a 0x194431b4ec39212 0x3b1e3b1835d1d8b 0x3a764c20f1a0d)) (q (w 0x14c2765c7290b96 0x6cc1624ecd8ca2 0x37b400680070016 0x19b4348813a9d9f) (w 0x19b62e387c28277 0x1a46120823d0645 0x1a743ba865b178d 0x12225e3c69b0e56))) (q (q (w 0x93a768c37306ee 0x1b12769c07103aa 0x17c20d7c1af0146 0x14c70e46c58b0a) (w 0x2c3a70ec9ef0fc6 0x1eca56fc0e715be 0x14f43e04ed5867a 0x1ecc2e785cd0f7e)) (q (w 0x3b662c28c029daf 0x3b6e2e6821d11f9 0x14e4fb805313e9 0x3b7603980750275) (w 0x1efa76fc40f0a69 0x8746fd4ee18ade 0x3b960ea893a9dc7 0x2afa773c2411add))))) (q (q (q (q (w 0x3ba61c784af083a 0x3ab2775c5cd10d9 0x3062756c69f0cee 0x171444c4eed80e2) (w 0x196c4e34eef8b9a 0x2c842e788d89de3 0x15341c1854f1126 0x2a8e0968aa29de7)) (q (w 0x15b276cc65b1db1 0x5841904ef58b02 0xf1c26c4ef782d6 0x3be6325864908e2) (w 0x1e1a77dc20f0499 0x1e2a633ca5118ce 0x1e0a528ca5114ee 0x29de23f8e4b01ba))) (q (q (w 0x1e3c77ec5cd0f35 0x38d60058e349dff 0x1a4a780c0b3023d 0x532349c8150a1a) (w 0x1092781c00d0016 0xb9476744258e12 0x2a8a384c2c105de 0x28244714aa38a1a)) (q (w 0x3c164d28c189d9f 0x1692783c8e30b79 0x2e02784cdeb1c6a 0x169a5c0c05f0b3e) (w 0x6cc15f4f0b87ba 0x3c3e003800b1e1b 0x1fa2501c47b1405 0x38d41924d779aee)))) (q (q (q (w 0x144c37e4f118f52 0x37b438445138a2e 0x1c260f0827e8a2f 0x3c4e2a585470c65) (w 0x20b278ac5790c9d 0x2d52450c8a101ce 0xfae329865707d6 0x39625aac6771cb1)) (q (w 0x1ac0bc4f17933a 0xc002814c9e33 0x1a4410b85a49e37 0xc8c11d81728d23) (w 0xa643d44f1d8692 0x3c8619382449e3f 0x3ea791c1391045 0x1b40ba4f258052))) (q (q (w 0x3ca62c2864e9e4f 0x3cae28e80cd02e9 0x1fea787c7a91e1d 0x3c32796c143027e) (w 0xcbc44f4f0d836e 0x3cc61a487a89e5f 0x227a5f5c2ef17d5 0x9a46f04f338a16)) (q (w 0xcbc4624f3585ca 0x50409e88069e6f 0x3cee19788d49e73 0x15aa79ec5cd1199) (w 0x321279fc20703fe 0xc047944c85883a 0x18943254f298cb6 0x16e44c74f4185f2)))))) (q (q (q (q (q (w 0x12c431c4f438cb6 0x9b41904f4585a2 0xd241a38cd09e8f 0x1ecc1a38e3c9e93) (w 0x3d361a387fe9e97 0x2272760cec10f8d 0x37327a7c82905a2 0x1ce27a8ca9b05a2)) (q (w 0x3d4e0058007001a 0x2c003800d0e6d 0x97421985fc9eab 0x237c44189909eaf) (w 0x90468349919026 0x142c45e4f598bd6 0x8fc0ba4f5b91fa 0x2ec4b34f5d869e))) (q (q (w 0x181a7afc6050c0e 0x1a827b0c6051b0a 0x9042d24f638cb6 0x1b4e36982e09ecb) (w 0x19227b3c2590565 0x10b42804f698c4a 0x3db60c987ae9ed7 0x17aa562c50d1589)) (q (w 0x5fc2704f6f8482 0x21ba0bfc4331872 0x5043fa4f718b92 0x3dd60c987ac9ee7) (w 0x61a6fbc3271bed 0x1b3464a4f778256 0x196c63a46cd8a1a 0x3dee3d48eaa9ef3)))) (q (q (q (w 0x3df614a82a30c0d 0x1fa27bfc46b09ad 0x1ea471b4f819b2a 0x196c1a08c789c6f) (w 0x3c3e0068f0e98f3 0x196c7c1c1a706e1 0x3e1e0c98ace9f0b 0x3e2639485c70e6d)) (q (w 0x37ac4c18db31c69 0x3e2e0d38f789b67 0xafc5a080e90365 0x64c3494f8d8582) (w 0x3e3e6ab836c8d27 0x3e463ce819f10dd 0x3e4e0cc81970f15 0x3e560cc819f0f05))) (q (q (w 0x3dee0068deb1ef5 0x3400580071005 0x65c0c987809f2f 0x1e0c0cd87a49f33) (w 0x23847aa4f999f32 0x1e3c261889c9eab 0x3e7632d8b829f37 0x216245cc8b91f2d)) (q (w 0x8f45be4f978986 0x130c4844f9f98d6 0x3e5c3c44fa18f46 0x3e8e71d888a9f2f) (w 0x3e963ee85291a41 0x28742948ea31165 0x1e3c6718aa69d47 0x1ecc28c889e9f4f))))) (q (q (q (q (w 0xb045a080f89f53 0x3eb60d28d3e9f57 0x16f27d7c4b30f31 0x198466445bd9c6e) (w 0xda271bc7a91b9a 0x6941b84fb1834a 0x198c1b74fb38cc6 0xd341a588b89f6b)) (q (w 0x3ee60d28fb49f6f 0x2b6a7ddc0291525 0x6945254fbd9516 0xb8c3d48e389497) (w 0x3ec61a68fb09c73 0x23127dfc567094d 0x28f27e0c85b0272 0xd345c54fc3834a))) (q (q (w 0x23ec2e289009717 0x1c260e487089f8b 0x37be00580071bdd 0x136e25084db094d) (w 0x3f1e0e3857d1a0d 0x14fc6f24fc98cc6 0x69c5e74fcb9b7e 0xc424a8a969f9b)) (q (w 0x3f3e0968848892b 0x3a45564fd18f5a 0x3f4e19a8e18955b 0x198c7c14fd58a32) (w 0x2b3c56087b69f07 0x8540a082189faf 0x1ef63de8f528433 0xe141ec8b4b1755)))) (q (q (q (w 0x3f660d183689ea7 0x12cc4564fdb868a 0x29d445f4fdd8f3a 0x2d365a688aa94eb) (w 0x3dbe3318f6f06dd 0x54417481c31c71 0x38e63318a3c82a3 0x1be26fac5291be9)) (q (w 0x197c73f46f9868e 0x29de1548a769cff 0x94a7cec34d1f39 0xb9c6e24a4b9496) (w 0x388e0e48e229b8b 0x3372381c2650e05 0x36dc5074cdd800a 0xf161c183c4941f))) (q (q (w 0x1a9a5a9c54916a5 0x64c04a45498a92 0x16fe0e785be812b 0x300a353ca151649) (w 0x14f43024a159b6e 0x300e3308e22964b 0x2b1a1e2c3c30789 0x64c5514ac79b6e)) (q (w 0x2c1e0ce8b069547 0x3b62366c1930d99 0x2e247a94e238396 0x285632f8a149db3) (w 0x114c23683851769 0x18ac54444539a4a 0x2ed63ce8901115a 0x30ce5b3802d1865)))))))))) (q (q (q (q (q (q (w 0x223a7a9c23d1c69 0x8b41884fdf8b9e 0x277c3aa85969fc3 0x3f8e06d8ace8b2f) (w 0x3f963f1818f0f85 0x3f9e1a183411b99 0x21e27f4c34b1191 0x6cc6874feb9da2)) (q (w 0x3fb6003800b001a 0x275a7efcfdf1195 0x9c40db4fef83b2 0x3fce0f3858c9fe3) (w 0x3fd646785c71195 0x211e42384b11095 0x242c47785cf1131 0x3fe605980f89fef))) (q (q (w 0x1e743f18fe30f85 0x23e42e588f09ff7 0x23f42e588f491f3 0x36b66d68a0e9ffb) (w 0xdc27ffc5cf113d 0xd141b7500185d6 0x3fcc2e38e4ca007 0x2a3c72250059eaa)) (q (w 0x3f8c3ef4e45926a 0x22a442887990f7e 0x22b47fd8854a00f 0x235425888b29ff7) (w 0x402e2858530a013 0x21427f2cfe50f39 0x1f02806c8530b96 0x22f2807c7bf0b96)))) (q (q (q (w 0x212a808c8bb0b96 0x1ee2609c8591826 0x14e45825013831e 0x142c45d50158c1e) (w 0x406668f87b8a02f 0x39da80dc2130499 0xd341b54e778392 0x407e22484f8a03b)) (q (w 0xcd4810c12b0625 0x32061718c80a047 0x28ba6e3c50f1b8d 0x173444a4a2f8482) (w 0x173c47650258b96 0x23d2812d025112e 0x82c18850279ffe 0x12c44645029864e))) (q (q (w 0x233a815c7ff1b9a 0x40b648088ad0962 0x1f62423c84710b1 0x1efa728ce511c82) (w 0x383a817c7df159e 0x2c46c4503184e2 0x3fda07ccd5101f2 0x40ce32e8d898cc6)) (q (w 0x383a81ac1d9189d 0x1e462d503784ea 0x40e65e4903298b7 0x136a81dc1b51b91) (w 0x9d4079860908e6 0x274a26dc44d183e 0x362c68449d381e6 0x33740b9860d1f32))))) (q (q (q (q (w 0x1f7405a80b10152 0xb1c13a84db058a 0x313c1b282eb06ce 0x36ac10981d30476) (w 0x40cc7f981e70492 0x1974331903905d2 0x2a403d81508153 0x84c0e9824f189e)) (q (w 0x3fcc0f382491b56 0x198c81c82e92066 0x36ac1098fc50cba 0x40cc0f38ff30492) (w 0x40e4174865d0cc6 0x84c2e288cc8153 0x232481981e70492 0xb8c17480a9119e))) (q (q (w 0x2a632e86632072 0x5467c98f950fa1 0x5a604781690115 0x8ee29f87031b2d) (w 0x1f8a1b3c27315ce 0x3c44ea44db8332 0x6e46f28f0c8e07 0x142c5c78d7e95cf)) (q (w 0xb1405d8bc4971f 0x1ebc09e8f72978b 0x6d27b9c7d10326 0x3f16191832104e2) (w 0x2c426a9c0f11aa5 0x140c27f842d0a0a 0x30c0d081189623 0x3db67b687d0a067)))) (q (q (q (w 0x12a425884a104a5 0x2c46a98784a073 0x40fe10f8e8ca07b 0x1e125f0c0f317c1) (w 0x6840b947038e06 0x8741388324a083 0x1bbc48e85dca087 0x2b422eec7350e5e)) (q (w 0x177429a85df0bb6 0x71407e830c8bbb 0x2b463818f0d0382 0x3db40ce81990f49) (w 0x217c0cc87d4833b 0x21ac0cc87de9edb 0x411e0cc86fea08b 0x4f482350498fea))) (q (q (w 0x40ca7b9c19d1ee6 0x9d45f850478072 0xa7408a830c97e3 0x307c16280bd03b2) (w 0x3cc13a844d206e 0x412e0cc87e6a06f 0x413643585cb10d9 0x104444b85cb1129)) (q (w 0x1c444c08c3b09be 0x413e21985310e56 0x12c4827850b1ff9 0x2232827c8f91d32) (w 0xc92828c8bb0b9e 0x414e821821d036e 0x349a82acd31209e 0x349e7fe88f90a16)))))) (q (q (w 0x415e1ae83271f89 0x14cc46d888107d5 0x23e4285860f0b2e 0x1bb43ba87311ffa) (w 0x10b482690570dd2 0x12a425c84bf0942 0xb1c07985d31a4e 0x414c82a8ad12062)) (w 0x165e6988ff70152 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(16,846849518089030855946956030024),(18,14564114486),(30,116561924137097),(31,999917328803635350),(41,1990686),(48,129207314391179),(51,58337054090517623562469515),(59,23576488605835282509545478),(74,2535548817783202240660741470543901),(80,846853145309220565352855535686),(83,17248731222),(84,136354341593271),(85,8117414157133615882380),(99,64383048328715367900954771),(124,963873686900899991),(147,123615100178952994481725446),(148,106115557187614),(153,119861331779735),(157,1825580289944514897476308764278790),(167,119859250954395),(168,105563317608481),(180,936852636879143048),(183,121508719665298),(191,7018560508610361091499881717309471),(193,299598114081900267279946555406),(206,105563586043937),(212,80273610948643),(215,282270278373146871828672757766),(216,194620672491619),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,16242262243),(235,1324114368224616454),(246,1035927981128999046),(262,1342130966025822218),(264,4464548965583463874585),(268,869297544030822539),(273,1053944578930204810),(280,212523165492200682788326650029407069528578917757329434),(283,123615100291544634567647238),(285,614091710363202362299313963162),(297,117660630597718),(298,123616834470152191827386402),(304,36272091640008663909163026),(305,11289920815357093109778),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,8929061902373466046630),(320,1089973376620322962),(322,6863017558368784269427),(326,14362173526),(328,517249969341432039186687935647780430217282),(350,828762947891413043),(363,11806208973589042167833),(364,11806479223652350337056),(387,1116998273120780440),(389,1116994424628682904),(424,29319845736440270149992480),(429,443220316574990212290379595807),(435,74962366969657562588463243),(446,14794739153262386675778),(461,12027736546106405347334),(480,8892398125847945208020),(482,1153058410046562505),(485,1663115),(491,117660227911766),(501,517249969260297448407461202620828797698114),(502,132504104640691),(507,129207784546474),(514,77380440032896890051510454),(530,14462751801482010001480),(539,7505328435577908255056601729613842),(540,282280555275775397087943393298),(541,12470512453668838203410),(553,599233709365912283561411625098),(562,819708462857895969),(567,134706416476340),(570,9150562451642387767445),(576,129205234262170),(583,133055739748507),(586,14564253847),(598,122408203798455938494070850),(602,69823509818040105039192202),(611,2434136767347830231678982132613144),(612,1121521666105204940),(621,1080925489730166817),(627,1085496717980573866),(635,8670987648569959596187),(649,123314123386407213708361757),(651,68915671624570731414888598),(653,2028478672963555933725056765018140),(657,14832844956),(658,8966117539351138853014),(669,999917329071677587),(671,15705358563),(672,16242229475),(673,136355079839911),(674,136355885326525),(676,277331515939561726010775109666),(697,2535600816102142132265419658395682),(698,309517654212968340240143351840),(699,13282160193960348811304),(708,1080992019110232232),(709,1117020816129196200),(710,9150666051479267508390),(712,8966176092743229816966),(715,2765621836168784774776292360427275727804260384),(724,136349643120727),(728,2535581007851665260734022372622370),(729,309521584107429388863228280864),(731,13429734148749316948012),(734,9150611980242568675442),(735,1153058409979478189),(736,130307833176236),(737,131957301805228),(744,8458542304514273450104985848602655),(750,36574175444400737622622240),(752,117570471193471488694116358),(753,1094503917571219669),(756,77380144848956316072935623),(763,9482684926257677164683),(776,13872496542212319518776),(779,64684246671374755394920582),(782,13724918087124272185396),(783,2515308503280075497729613917339700),(784,8276139231400080858977336694308914),(789,1090003059340124272),(790,136355885252788),(802,26296202859679909463449614),(819,14351864145614343323654),(820,309521584070576447955929595929),(821,14499438098204019736582),(822,131951865159708),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,3514655),(829,3547451),(830,309519165923766794971811274812),(831,3285257),(832,3350797),(833,1153056207734800565),(836,3350805),(838,3514649),(839,3547417),(840,1058470169796780186),(841,29319808829440772280672285),(842,3416349),(843,1049465169229701263),(844,3547421),(845,3383583),(848,9445854496201354182809),(849,3547423),(850,14499591230488700059682),(851,633900564675690833456655655079),(852,14499591248083033849922),(853,3187043),(854,1094478076094881962),(855,10884029392041627942946),(858,10884029409635961733186),(859,262473513392650549699564290058),(861,846779546430816403),(863,33853612532238480413360162),(865,3186995),(866,1153058409979445417),(867,1040432681274515591),(868,2892087),(870,3579078221848289452046),(872,3547447),(873,2434136759790973803798492227059736),(875,3350841),(876,3383611),(877,2810171),(881,13872496542762679066649),(882,80273610948675),(887,3547457),(888,3187015),(889,2028448957264014187361744988487686),(890,3219811),(891,127558852821175),(892,102816485187731),(893,14942313105852063088706),(894,15052993570294320398402),(895,80273610948638),(897,7932924190700526944280),(898,3383631),(899,3481935),(900,8929264565456276480169),(901,3187027),(904,3383639),(906,3449175),(907,3514711),(909,132506453704913),(910,132506990739649),(911,2842911),(913,3514715),(915,1121528813870399671),(916,1035908187906162790),(920,3514721),(921,1089951383434608754),(923,1080944184179867760),(924,702641815480746012),(925,9150675030637351862389),(931,77380440019381143165788331),(934,1090000867430719627),(935,26296350451642499535708185),(936,63475320946320323218677814),(937,3121523),(938,3416435),(939,3449203),(940,1589834447854518322),(943,549957784193497929607120731413282958934050),(944,3579060201952221806617),(947,13651153631026661179442),(948,3039547),(951,136904701657257),(952,11585118278274758623261),(954,3416445),(955,837771247530205330),(959,3383667),(962,684627416971264024),(971,810742502202212376),(980,1026919683100868776),(990,810742502202245148),(997,11806208973589243494429),(1006,136353804386393),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,1153054010590757069),(1021,80273610948686),(1022,11140423695),(1023,963869287847886934),(1025,981864992377716826),(1027,80273610948704),(1028,7822338331537795268742),(1030,1562766664964194318),(1032,684613670324084766),(1034,86441553801710807428620317),(1036,133605831188693),(1038,133605831123122),(1040,98967590600828),(1045,12765583798204147130397),(1059,1117010367815032890),(1104,8043744286519219970071),(1106,129758144315565),(1116,981883686357368922),(1124,98967590600800),(1148,133056612319346),(1157,1884273),(1158,125359158403281),(1159,2629919),(1160,1445673074652561430),(1161,1117019161626460249),(1162,1117024659184681049),(1163,1589806406348177440),(1164,1292568830941724704),(1165,102816283074587),(1166,3449209),(1167,3088705),(1168,1094503917638443206),(1169,1026940026482163865),(1170,3088737),(1171,36574286124865180886564896),(1172,12986944725439260139551),(1173,2892063),(1174,1589788262728384526),(1175,3088695),(1176,106394917944550365743251488),(1177,100617260548153),(1178,1153027619761234080),(1179,73450766883216111613165715),(1180,129758144512043),(1181,129205166981262),(1182,101167351931015),(1183,8855419025868775497821),(1184,8855139778499468304443),(1185,120409073991835),(1186,8523395679932774555783),(1187,16108044518),(1188,10551947470165694996494),(1189,86441775180659589822799886),(1190,1040440377856114857),(1191,127558852591751),(1192,1094477525801844870),(1193,282280554095039643588122443794),(1194,11437526296992653131814),(1195,9482720952855404650646),(1196,12654903332112488210463),(1197,11806479192865622130736),(1198,136355885252793),(1199,126457864577158),(1200,15839617163),(1201,132506923147403),(1202,10551974489564368805902),(1203,837771247731761298),(1204,2629947),(1205,309514328670813196232205615135),(1206,9445854489604284416153),(1207,19647258394216945615552526),(1208,869296444452053116),(1209,77380439978845446105137305),(1210,3121505),(1211,963850593868234838),(1212,65289669010057027776749704),(1213,2892097),(1214,29319845686888028321480733),(1215,549711876443407393187007512634),(1216,3383643),(1217,1058470171877130378),(1218,2842939),(1219,3416379),(1220,2580767),(1221,1053910488633172043),(1222,80273610948732),(1223,140753663525069),(1224,594245071879327059109264850984),(1225,15503646890),(1226,1094495120471548102),(1227,3383607),(1228,36574286156372784414244886),(1229,36574286084320138514333728),(1230,2629943),(1231,1414228693312036890),(1232,2810167),(1233,1292563883072208918),(1234,2810143),(1235,26599578080260235488083990),(1236,123617277192009961460531234),(1237,2547999),(1238,1292563332980850710),(1239,963870386218524806),(1240,11610996875),(1241,9150548936445525671993),(1242,127005875388566),(1243,1117010367546597430),(1244,2892119),(1245,75263602133733207933354120),(1246,77380440028378443594170535),(1247,1116998272918749241),(1248,14315123807345938333762),(1249,1966110),(1250,16107700288),(1251,1153027620029792429),(1252,133606032556210),(1253,16309330098),(1254,103366643826827),(1255,29319845722916825407553568),(1256,842267148361449568),(1257,8191340775807120760979),(1258,824241204979908742),(1259,15772115110),(1260,129758144315579),(1261,2580791),(1262,1094504467595583658),(1263,3416411),(1264,2842967),(1265,1094503917571162290),(1266,1121524408642306150),(1267,12765664863547799822362),(1268,936843840987570318),(1269,132506654916777),(1270,26599578080260235488075790),(1271,16108044318),(1272,127558852591799),(1273,127005875323022),(1274,1884190),(1275,1916958),(1276,85766269542459),(1277,1053928081825734717),(1278,19647110820264355939139598),(1279,16712015902),(1280,15436791894),(1281,134702188167317),(1282,66196252509633430609363084),(1283,981870487116439579),(1284,16309330130),(1285,8191327264458348347539),(1286,100616656593031),(1287,9445849990953869033640),(1288,16108044391),(1289,1035930179346415643),(1290,1121528813937164460),(1291,842274297670213779),(1292,140753663369417),(1293,9187573055923462799573),(1294,14631010397),(1295,72846304000435343800713352),(1296,129206173802669),(1297,963853889651286094),(1298,94018982731912),(1299,1116998273120780461),(1300,37783211921949166198521888),(1301,2332704912893443004169322554933270),(1302,3039543),(1303,1067457028019396764),(1304,130307833036972),(1305,102816753819802),(1306,37783396497499936803749944),(1307,3121463),(1308,1855518784631537696),(1309,19647258443769736931311642),(1310,1153027619090071709),(1311,2028404384168011861222355525255174),(1312,11843327642267988451354),(1313,3121467),(1314,136347294523422),(1315,1697920838911410258),(1316,35063091961344202671177750),(1317,117660227706966),(1318,4464580488031405129753),(1319,121510196510876),(1320,1116998270905163831),(1321,1445688469694529562),(1322,6272586602632224104499),(1323,129207784136843),(1324,129207784038539),(1325,1589837195895308344),(1326,13355827335),(1327,15772115086),(1328,18136064262251954405949466),(1329,864757652734271518),(1330,13651108582383788974135),(1331,8191345281055680061587),(1332,12684992654),(1333,11585073225236054728730),(1334,1103514963975757970),(1335,15436529718),(1336,117570471175457090184601610),(1337,66528306159694),(1338,940906973449409311594649436220),(1339,83568722632727),(1340,1094495120404332698),(1341,7084252354570109820987),(1342,999917328870465671),(1343,1026942225639637192),(1344,134704738697353),(1345,7084297404314104045593),(1346,1116998273120706712),(1347,124807925784691),(1348,13872496542762007986201),(1349,133605831155925),(1350,1693488158186733624),(1351,140750441848992),(1352,9445854495102983667924),(1353,1094477526070509718),(1354,1094477526070542490),(1355,119311374540934),(1356,68916963040788673358667911),(1357,819754099772031030),(1358,8966135555399117086874),(1359,1153058410180837545),(1360,999917328870744214),(1361,3579078226246335963158),(1362,999919527894032538),(1363,10551929440923711389721),(1364,1094498968359362743),(1365,133056142303399),(1366,828762948898070675),(1367,931008289687328761768179146777),(1368,127007620407462),(1369,1292566082363932698),(1370,9482747978299311702166),(1371,16926990841650492131688462),(1372,11806479192865420607517),(1373,136905372786896),(1374,14020088509751536091179),(1375,29319698144468883111936022),(1376,10551947470165694996502),(1377,9445602263833815261337),(1378,104576031436796394391986205),(1379,1153054010590830800),(1380,134702725243050),(1381,29319698112917294823981078),(1382,29319698112917294823981070),(1383,10551803340134145040406),(1384,74961333780850447507079302),(1385,68916704768357243251392650),(1386,12765709902292852490266),(1387,1562802403186245664),(1388,29319845736440270149648410),(1389,1117026313418997970),(1390,133604756594739),(1391,26296202859679909463449626),(1392,26599578134303431016497166),(1393,26599578080272879938953242),(1394,7453250304037310546059),(1395,74962366776000577105117318),(1396,134156727500883),(1397,1085494518957400233),(1398,12987052816778052313120),(1399,14967029851),(1400,1873550777474809888),(1401,69521204589670402100478086),(1402,127008760971399),(1403,119861063278730),(1404,114852565094406981989965883),(1405,16175055041),(1406,633900564749437275705580118194),(1407,9445854496203099013289),(1408,1103483076057931942),(1409,8486502191785355919560),(1410,37783212025555599678210098),(1411,4612122915974116999197),(1412,999917878962176135),(1413,100615380738099),(1414,29319845686869884500393998),(1415,10551929453568162258970),(1416,4503237210804313755287719671758870),(1417,950360688727310483),(1418,8523413676186859257991),(1419,9445854489055267061929),(1420,1040455771153162409),(1421,1121523315976364201),(1422,1121529913046130869),(1423,8966176093294126874824),(1424,1044962122311319752),(1425,1121530463808970968),(1426,1099011915513651410),(1427,1711502556964552764),(1428,1121529911972389045),(1429,12765561280205473407007),(1430,15705227350),(1431,11437373169657520209951),(1432,73752592536779443454320793),(1433,1062978719844090060),(1434,140750440865849),(1435,869297544366366874),(1436,13873000950870357991512),(1437,1418702609883824188),(1438,16712081630),(1439,1121528814205984976),(1440,101167352135815),(1441,837768498281513018),(1442,1121530462130938039),(1443,8523395679382683172999),(1444,1292583676697788442),(1445,1080993118353596618),(1446,1053959970750283865),(1447,12618009843415447429145),(1448,11409776786),(1449,277331515939597768003812868140),(1450,15532550354021040570399),(1451,2271889873848535090615370251567138),(1452,710654962694531072836135034905),(1453,1153027620029702304),(1454,9187564043226314358984),(1455,1153054011530477741),(1456,12765709898993713274909),(1457,103366643630131),(1458,3039579),(1459,999917328870269063),(1460,37783175050993312446734415),(1461,931039717331005828323848421448),(1462,1666456664415027250),(1463,11806461196059701379097),(1464,1085494518957662409),(1465,1121523315976626377),(1466,1085492868750647496),(1467,140753663525065),(1468,132506722107585),(1469,74962366992199753001500882),(1470,1094504467595583690),(1471,1044962121573015718),(1472,15906463915),(1473,140750441906333),(1474,57128423418805974448898184),(1475,916177787583101432530488442964),(1476,1085496717980950733),(1477,8412584596254762442891),(1478,8523395679382683443335),(1479,37783211944481459865616416),(1480,37783211944482009621430304),(1481,14020088496554242416693),(1482,1044936279962468505),(1483,999920078253801619),(1484,1819510327235371014),(1485,127008761258150),(1486,136355885252797),(1487,8966180598543021744346),(1488,8523395679932774531207),(1489,8929066404872709161106),(1490,29319845686869884500394006),(1491,1058449279075721355),(1492,63475173277808086433841299),(1493,73148203431966121018425546),(1494,6369280803736230665563365718851643),(1495,1089954680358510679),(1496,125356406571176),(1497,1058452027854921882),(1498,931005871872727186976910737464),(1499,1094477526137757862),(1500,1441253589946695712),(1501,1026942225773822109),(1502,5050916748228279694518374927663136),(1503,136902151209143),(1504,37782916796576829731733536),(1505,37782916796570231252451357),(1506,8929174493463661822102),(1507,5821668117791996939387748397580320),(1508,15503655095),(1509,1044962122311344342),(1510,1121521666105114777),(1511,136902150979737),(1512,75264561580636860640370904),(1513,1121529364297220297),(1514,15637758121),(1515,11806479192865622130720),(1516,8191345281055679815827),(1517,11806479192865622065184),(1518,8929070911221921120426),(1519,3579060207452397232153),(1520,968376736504135827),(1521,9445854495651665469621),(1522,9187482970185811812533),(1523,134706416558269),(1524,9445854489604351516841),(1525,7969817691493806317718),(1526,309514329630174497402702397472),(1527,119311374540951),(1528,1094498968963309715),(1529,5050916748228279694518374927654944),(1530,10551785325185745502233),(1531,1067475172176052429),(1532,68916963058805820916039834),(1533,1094478076094898330),(1534,1121529911972421813),(1535,779210707002572936),(1536,9187573052624927908041),(1537,1121529363625943209),(1538,6936754982421794078868),(1539,846779544618852499),(1540,1004423126850265222),(1541,68916963058801972490772634),(1542,37783396492999085485949016),(1543,111832427540413526741770338),(1544,14020088512500852293692),(1545,614074478373497843486298669088),(1546,100059182276633),(1547,93696068076206599713513494),(1548,10551929453568162258958),(1549,297140974714950986839901093940),(1550,8966176086144348250251),(1551,8966117537701804040339),(1552,1121529913046376658),(1553,136354006221005),(1554,86441553801713007995387935),(1555,114856845238982770749571132),(1556,851282596369686674),(1557,9445818447611649433760),(1558,1085497268072095913),(1559,1094477525197996179),(1560,8966117539901095518355),(1561,599230082440861437500792627335),(1562,3039575),(1563,9445854489054595588249),(1564,12618090910408166268950),(1565,12618090910408166268998),(1566,309521584070535900715876286496),(1567,8965964399367460831366),(1568,1562782060006162458),(1569,16926990841650492131713038),(1570,633898146455062674582663725256),(1571,134706416525492),(1572,37783211944479808718897181),(1573,37783211994024354570240032),(1574,12349530278),(1575,1360011),(1576,116009685147786),(1577,1022419931227078791),(1578,127558852821161),(1579,15704965174),(1580,140750441906209),(1581,1925259),(1582,309521584070535900715809177632),(1583,1360007),(1584,103366643630219),(1585,103366643654795),(1586,4612122915974116933661),(1587,1116992773347090489),(1588,129205167079578),(1589,1094503917571096746),(1590,14020088505352482938909),(1591,128655344107686),(1592,8671010157771130781831),(1593,102816485294234),(1594,1153027618821636249),(1595,13651153631026661310546),(1596,8228117154419027738777),(1597,15975290227836303171598),(1598,16107618358),(1599,1099011912359174291),(1600,9445602261084834889885),(1601,7121294492848293650486),(1602,12987052816778924777545),(1603,73450914551760238665187532),(1604,601707171482019217629267410998),(1605,1121529913046163637),(1606,15503540393),(1607,7121294495598012334134),(1608,103366643761299),(1609,869296444452053046),(1610,10551947455322220896270),(1611,9445854468161995710624),(1612,1121523865061097589),(1613,8191327264457341853834),(1614,571996609764109550677930729494),(1615,9445849990953869033645),(1616,11409670183),(1617,4624939100601997830952557080690826),(1618,864795044317855900),(1619,98416425255046),(1620,8966135548799832473746),(1621,8486502191235264069766),(1622,69521425968616430548181126),(1623,1094498968963571890),(1624,73450582456316567458594962),(1625,1089973926375932043),(1626,69823878784448976383066262),(1627,127005942538390),(1628,80273879416966),(1629,1153054011328667819),(1630,6272586602631016144947),(1631,1040450824424702118),(1632,8523422700980582056135),(1633,4503239691824098032424754027577386),(1634,111829918476942290041921591),(1635,129204025663563),(1636,140752857792632),(1637,11437499272096421175334),(1638,1049460773398061206),(1639,1445686270402904102),(1640,98967590600734),(1641,127008760782983),(1642,15532721526545035624504),(1643,8523395679932774949014),(1644,999917328065019993),(1645,4908892835657731691631724427624587),(1646,1099011909875818634),(1647,1121528813870399654),(1648,140750441906329),(1649,102265051004955),(1650,1080966175620202523),(1651,702630267789516861),(1652,12617969311018801094687),(1653,936861433173614728),(1654,963823652342865945),(1655,131953609793590),(1656,925792),(1657,1966176),(1658,12987070831177165439005),(1659,12617998506),(1660,12617998509),(1661,846779546363822110),(1662,1121502422637977753),(1663,864790096045736000),(1664,100617260572807),(1665,1117026313418776754),(1666,130307833077932),(1667,1153054011463368876),(1668,36574286124867380446691360),(1669,102816283992218),(1670,1116998273120755879),(1671,1040455773099180166),(1672,1094503917571063974),(1673,1094503917638443174),(1674,102816753819818),(1675,12416532649),(1676,995415378779332754),(1677,102815948292238),(1678,119857237205085),(1679,9150287705671201398812),(1680,9150566928848098377817),(1681,73450730043779953600913542),(1682,8634076146023963771018),(1683,4908922549539788977370100398489632),(1684,118209782366343),(1685,37782510941183411468107802),(1686,133049028091982),(1687,1392779),(1688,1532043),(1689,1058470171877269642),(1690,129207784521915),(1691,1032515441575152628765896966170),(1692,8412584596256037740714),(1693,127008962789590),(1694,129205167136937),(1695,136902151053472),(1696,9445818460805386305702),(1697,15503999111),(1698,1384583),(1699,102816417988638),(1700,91819019985030),(1701,1392786),(1702,9799065630),(1703,130304678666410),(1704,1237127),(1705,6752197464743073595478),(1706,140753663484105),(1707,869298643206905886),(1708,132506923581613),(1709,1121502422503882782),(1710,66497856869815823421882521),(1711,8191345281055142944907),(1712,8670969634721742692491),(1713,129208119345182),(1714,129758144512139),(1715,15906218150),(1716,12987016787981905813536),(1717,7969898751338826875028),(1718,7969898769480768733332),(1719,136905372827879),(1720,12765628834750780792858),(1721,1153054011597201577),(1722,8191345281055680061597),(1723,119853277749278),(1724,1094503917571219657),(1725,132506655146153),(1726,9150679559526484951190),(1727,14020088509750865256508),(1728,15637749902),(1729,8523413693229423755432),(1730,950361788171845811),(1731,1053967119455453351),(1732,17248862401),(1733,999914576467411037),(1734,1085473625619144864),(1735,65288746582760457151651976),(1736,119311374590104),(1737,132504104698040),(1738,85770228736031),(1739,1117026313418735794),(1740,8929061901821495361671),(1741,102265051635847),(1742,37783211921949165929889821),(1743,999919527893614685),(1744,77380402909694921509544088),(1745,128106460790951),(1746,130305752514731),(1747,1153027620096893109),(1748,77379665039931973194580136),(1749,1022423230701822124),(1750,77380403125892995611984040),(1751,119860794843274),(1752,1058471821681836236),(1753,8670951598329846628490),(1754,15772459226),(1755,17181843685),(1756,126452159406151),(1757,1153054011597004943),(1758,77380403125894094989484199),(1759,8966176069101918019757),(1760,9445854489602539585717),(1761,1324114368224616471),(1762,9445854489602136907926),(1763,114852565094406981922807837),(1764,1080993118353195178),(1765,68915413320611902811881606),(1766,1116991675178483832),(1767,103372086783084842814472214),(1768,1089988765688963158),(1769,1153054011328569487),(1770,15772123323),(1771,14027145377),(1772,981870491076845706),(1773,15772000422),(1774,8117553797862142460051),(1775,1026926830597660840),(1776,968375087236792473),(1777,9445818462457674096811),(1778,9150679559526753444023),(1779,68725718106141),(1780,17181663447),(1781,124806650757288),(1782,8412557571359201657000),(1783,1026919682631073959),(1784,9150566931049000927325),(1785,9150404784419448447030),(1786,1094495120471548039),(1787,1153027619828211773),(1788,8670969634171383144587),(1789,11409866887),(1790,1094478076094898346),(1791,1094477526137757831),(1792,68915671629080378624761991),(1793,85222285762590),(1794,68916963067816319242567830),(1795,101167351849095),(1796,1544798451580682290),(1797,11409866891),(1798,100616723611783),(1799,968375087236792467),(1800,127005942538418),(1801,999919524135018579),(1802,69823878640316744065187990),(1803,13688047119174080364604),(1804,309521584070576447957808676896),(1805,127001244287006),(1806,16309420062),(1807,77380440037399939721396404),(1808,9445854495102983405748),(1809,9187564038825448931497),(1810,129208119943337),(1811,11437499272096421175318),(1812,1022419932166848682),(1813,1121521114201645228),(1814,1094495120404078731),(1815,1053941280395296874),(1816,100616656593046),(1817,103366643785875),(1818,1026919682631098536),(1819,58337460008971333556043896),(1820,1085473624679514269),(1821,122609975640142),(1822,98967590600782),(1823,828762948898177171),(1824,981870484633411611),(1825,3039519),(1826,9445818439364641128608),(1827,1359915),(1828,352295),(1829,963870386016215063),(1830,1035926881885814886),(1831,1053944578930172039),(1832,119857236893723),(1833,6862891406993494630427),(1834,963872585039691799),(1835,8966144560948835467414),(1836,11437373169657520111647),(1837,10551803352778528759833),(1838,10588822941716789379103),(1839,67103352950441142341681286),(1840,11806208974138932191257),(1841,837769598330101899),(1842,1099011912090706067),(1843,1121502422369714342),(1844,968367938397724810),(1845,65894279435249244284600468),(1846,846779546699489450),(1847,1099011913835569335),(1848,1157543865919889555),(1849,27808651491857247890653210),(1850,130307631538349),(1851,1089973376754573481),(1852,117660629778465),(1853,1089956879851757596),(1854,9150666051479267491982),(1855,1121530463808970936),(1856,122408351372412926619615298),(1857,131957167767739),(1858,123617129618052973334986786),(1859,1153054011328897223),(1860,1117024664487215287),(1861,123315045737123898500644930),(1862,1058470171944239243),(1863,14362222678),(1864,16644915320),(1865,6936696433977169445003),(1866,15772434571),(1867,1040455773099180175),(1868,128658297241686),(1869,12282085511),(1870,1417355),(1871,1121529913650503849),(1872,20771215915288153484462596383238602758),(1873,1004388485320908886),(1874,990912328639266843),(1875,12349530247),(1876,1085496717511073962),(1877,8966135553199758000274),(1878,1292624905967648790),(1879,963870386016665623),(1880,9445854495651665551541),(1881,11806461178467179749408),(1882,16242262130),(1883,1359887),(1884,1153027619626918041),(1885,1418650926796947470),(1886,8043744255183340355613),(1887,11437274089915626496022),(1888,9150404801458388541468),(1889,1117012562409168989),(1890,113643639274780257918885944),(1891,8357145076113027251948350610014240),(1892,9445818461907917955243),(1893,1053968766440915078),(1894,106390084339080283384422432),(1895,15369650290),(1896,188022327369750),(1897,319503),(1898,702630266581557309),(1899,133605897764892),(1900,73148683074335284833992909),(1901,102815813828687),(1902,14955417426364607916704153666395979791),(1903,12986944725439192760335),(1904,8338820125312871612444),(1905,129205166981255),(1906,129205166784551),(1907,1121528813870096557),(1908,3579060206902842753046),(1909,128655745998912),(1910,10552181672741024563231),(1911,1966187),(1912,1004408832326566061),(1913,1876182),(1914,1121523314097201318),(1915,995398333932773533),(1916,77380440032884794013974680),(1917,12550774926),(1918,128653061644312),(1919,15704719384),(1920,65288783467237556421288072),(1921,68916815309192502525001883),(1922,12654858277971051143182),(1923,1089970077414260850),(1924,8707921674059747000488),(1925,1062978719373934731),(1926,828762946549137542),(1927,8412544060560386654376),(1928,8412557569709464420506),(1929,206716307021912),(1930,9445854494553160745144),(1931,11843201539279130247199),(1932,8117414164280642871450),(1933,119857237680263),(1934,6899861494274374975636),(1935,1103507265045233832),(1936,1062944631224893501),(1937,6863008500583537827867),(1938,963870385950048399),(1939,8117490718327281238164),(1940,9187564038827596390553),(1941,66196547657538609962229900),(1942,986374640459890766),(1943,42885316059195),(1944,68915745429565823547408541),(1945,53332555817038),(1946,1094492919233421465),(1947,981834201152593979),(1948,842259452384034912),(1949,52780920709179),(1950,15704260687),(1951,127008761127081),(1952,9445854495651665453209),(1953,132506923557069),(1954,113643491624268673533354039),(1955,1094478076094881946),(1956,851283145185796126),(1957,6973711527561803710492),(1958,64684505060910222651138134),(1959,1116992768381034553),(1960,74960116241692341310070841),(1961,1067478468093370536),(1962,1080962878159519856),(1963,111829881506892948957519927),(1964,1153054011463368893),(1965,1053962166686457949),(1966,4462605538907061055616509398958228),(1967,9003105606937009922230),(1968,9003105606937009897652),(1969,9187577549626411516057),(1970,1058470169930997930),(1971,1396214294466838550),(1972,9445854495652739219637),(1973,990912328102002771),(1974,105559626465313),(1975,1085495066498539680),(1976,131954280882240),(1977,58035339121919585296326689),(1978,6862891410292029530143),(1979,10551803340134145040398),(1980,1004408831118409881),(1981,73450656238788712510881960),(1982,133605830926517),(1983,1117012018962522312),(1984,10469998625),(1985,132504104665241),(1986,122608500015257),(1987,10551974491763392094230),(1988,1080990364205138054),(1989,122608499892377),(1990,828762948696744074),(1991,77378373727303420219727902),(1992,8855301930079440609313),(1993,864774697848676383),(1994,83569393803297),(1995,9150422813660022513722),(1996,85772108308513),(1997,1116976276981882958),(1998,122608499925149),(1999,1094503917571096749),(2000,1116976278793887833),(2001,122601586999374),(2002,9150589446846235230297),(2003,708157923277918343473653874719),(2004,85768417288270),(2005,7896035226496384827538),(2006,136902151053469),(2007,8486186877131357364311),(2008,106115221528733),(2009,132504104665245),(2010,132504104698016),(2011,8043649714780571410522),(2012,132504104698013),(2013,8965959893569615552647),(2014,1117026313419038930),(2015,69823841904471627846181014),(2016,981886981669904411),(2017,140750441783453),(2018,6936818045460759527558),(2019,1153054011463360681),(2020,1085496168560468137),(2021,614091710215439258525422248109),(2022,16711688345),(2023,8043618117555973234715),(2024,8043618171433854951451),(2025,2535600816706162261670368614023197),(2026,309521584070576445756839034909),(2027,86446239585456102966550550),(2028,869298094524833945),(2029,869297544769020057),(2030,8855401009271242760281),(2031,1884256),(2032,11585046203638290464813),(2033,86441406101644783734988825),(2034,1080949682677350433),(2035,9150454359204419666040),(2036,7121294487350735511648),(2037,188030850195478),(2038,69823878815973622005727400),(2039,129205167120553),(2040,842273747645841542),(2041,9150666051479267631272),(2042,16108011616),(2043,1966310),(2044,963868736749756550),(2045,708174245916458613843268861984),(2046,15705358460),(2047,1015911),(2048,1153027619761160345),(2049,1153027620029595805),(2050,74962256271176522597236904),(2051,708171223601909577270332014624),(2052,117656066662489),(2053,12987070831177367224352),(2054,128658297012282),(2055,128658296766492),(2056,128658297274458),(2057,702614320642777113),(2058,309521584070625995801053593650),(2059,8486484127351483146333),(2060,1116978479696125980),(2061,15772000398),(2062,1153027619828375709),(2063,8966117539901095993546),(2064,11584825526706189361181),(2065,11585118260681968443421),(2066,1917158),(2067,1884284),(2068,1414234198319259698),(2069,9150548929847785488473),(2070,1117024663345430617),(2071,86446682307337513307734038),(2072,968376736571383955),(2073,6789108968389319221384),(2074,12282306699),(2075,614091709920412953284653039763),(2076,549708853132626086393535012953),(2077,72544220164500477556375686),(2078,55314075418151553732362264),(2079,129207784661131),(2080,6936682921528952782988),(2081,1058448729051447443),(2082,1035933474257379361),(2083,6789163013784072274067),(2084,7084207325725359611937),(2085,1116958684795641889),(2086,128658297061440),(2087,599233709661037619611511250976),(2088,15436824666),(2089,8670811988389457379462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc192821d0475 0x414c808423b8b2e 0x409211dc23b1a62 0x172c3cd459798b6) (w 0xcbc5c749139226 0x23d482bc60f20ab 0x7140db8d96a0b3 0x415c4c6505b8372)) (q (w 0x415e3fa87f10e66 0x247461d85590c65 0x14c4395872f0e22 0x215c42d860f0a16) (w 0x217a61dc4b110a2 0x173c44f8d2d20aa 0x94c61d84b120ab 0x21aa82ec23b0152))) (q (q (w 0x30ec258905d20b2 0x416611d80a904a6 0x23c482ec5cf1135 0x303a82cd05920bf) (w 0x18cc31b8557058e 0x1cac397877f123a 0x216c285860f0a62 0x23d2607c85110ae)) (q (w 0x1dd482a886b15f2 0x3cc60785310e5a 0x415682a88f495f3 0x2a46078af90a16) (w 0x2b4411d905f01e6 0x2be682c80a90b2e 0x214c5a185bb0bd9 0x3e5c4af85cb05ca)))) (q (q (q (w 0xcbc5144c0f90a2 0x418e285860f20c3 0x4196163885f113e 0x173c435906311e9) (w 0x418e16380a920ca 0xd743748775184d 0x241c4af850b065e 0x3fdc054906310e2)) (q (w 0xb1c07984a9094a 0x383c0ec8543181e 0x40e425280bb178a 0x2b440798af90952) (w 0x165c11d80a920b2 0xb7c544495f9fee 0x3a466e87890c1a 0x1834574848295f3))) (q (q (w 0xb1c60986370ab2 0x1c4448e8af90582 0x94c298872b0e5e 0x216c13a90370a16) (w 0x2a442088510fe2 0x303e2e7885e95f3 0x2ee47324c1390d6 0x2e3c39a860d0dde)) (q (w 0x2ee6285832f0a62 0x416c60985cf113e 0x257c11d859715f2 0x2ee447a4c278152) (w 0x2a482d8c13184e 0x8ec2cb895f15f2 0x2ee681b8ad095f3 0x2ee412984b115f1))))) (q (q (q (q (w 0x8ec054859712be 0x165e0ec82488477 0x41424afc5bb193d 0x31847e2423b8476) (w 0x309e054904c95f3 0x410c82983dd19b5 0x40de2fb905298c3 0x8ec6138c611bd2)) (q (w 0xc947798dec984f 0x16402f90351a36 0x30f266dc00919b6 0x23e413880b51266) (w 0xc9c61384fd1d96 0x23e2613c23b15f2 0x309c2828b910c1e 0x336c7fe8af9064e))) (q (q (w 0x2e4611d8c610476 0x346c71785cb1c99 0x23e470c8ffc984f 0xc941328c2698c3) (w 0x2b4481a821b00b2 0x141427e84ff0896 0x2a457c832718c2 0x197257ccb910476)) (q (w 0x2be611d8af9206e 0x3a644e98d3115a1 0x12c4254823b0152 0x8747464af995f2) (w 0x8ec2a08af920a6 0x3c41ee878495f3 0x274c26190390a06 0x2e4625484b104a6)))) (q (q (q (w 0x13fc2d685051895 0x173c4224c278b46 0x68408e4c4b90a2 0x2c4e05d8b1298c3) (w 0x2daa66dc5cf0ff6 0x1cf43a181b1148e 0x11141c583ab1d02 0x21fc46b88d90e52)) (q (w 0x183c2e9842d19b6 0x367c625832f1c32 0xcbc70c8c3d058e 0x183c61383dd1896) (w 0x150482f8b890b1e 0x2be48138c13204a 0x291e0548ff70476 0x274c568903f2049))) (q (q (w 0x291c25484b104a6 0x2be42a0823b0152 0x2be61968314948f 0x416a1b3c36715cd) (w 0x13f427f844f0796 0x39ba613c23b148e 0xd9c190844f0a8a 0x105444a436784e6)) (q (w 0x121c5004cdb8ab2 0x3540c48cdb1772 0x18cc4ae82c100a6 0x9d4304860d08ee) (w 0x1c4448e83cb20b6 0x1cd4395872f0d46 0x140c05485050a62 0x3c448943cb8476)))))) (q (q (q (q (q (w 0x130c5c8903904a6 0xd9c05483cb0962 0xcbc3c543cb8476 0xb042d682e50cb2) (w 0x87c6f586030b4e 0x36c81289631d2a 0x120c62580531b72 0x1cac39687110eea)) (q (w 0x12c4588853101aa 0x13b482d8253206a 0xf2c216844f0892 0x2a4613850506ce) (w 0x8ee11d8a471fee 0xf62c3803d0799 0x8ec1b3c05b1a5d 0x244e82790108797))) (q (q (w 0x40c41638d272021 0x2a41e5891315a2 0x244c81e84a0948f 0x12c4254823b0796) (w 0x1c0a489ca470986 0x244c05c845706ce 0x115e11d8a470986 0x383a401d0571005)) (q (w 0x4044693904f058e 0x8ec0548803016e 0x40e2489c3cb08ae 0x94c381903d0172) (w 0xf2c48984b10986 0x115e11d80a908ae 0x1c0e0a381491d95 0x244e43a85190f5d)))) (q (q (q (w 0x403c30789f91891 0x23e47fe900d209a 0x1c0c1b38ecb027e 0x274c1b38eca91f3) (w 0x23e425484b104a6 0x8ec05484570e06 0x1c0e52b8d3288af 0x115a47cc4331a55)) (q (w 0x1c0e11d85410e06 0x1464523c4b11c31 0x26343fa8977067a 0x51c39c8ad10e66) (w 0x2a452b8703028a 0x1c0e22b85410476 0x23e643888f910e9 0xc5416e822712a5))) (q (q (w 0x1bbc33d835d0626 0x38642a5861b0e6a 0xcbc2858b8f0a62 0x30ec47c905517da) (w 0x41441298093024a 0x1c0c1e588030552 0x2c4655823b0152 0x1c0c1e588030172)) (q (w 0x54a401c23b0152 0x130c81e90390172 0x2a41e588030962 0x1fea1e5c7030476) (w 0x3f4a394c7290b9e 0x21c443a87af1226 0xcf462448039082 0x1efc2e787b291f3))))) (q (q (q (q (w 0xc5247cc8f915a3 0x25433d8953044e 0x1f9442b873505ba 0x31945838885102e) (w 0x186c307833d19ea 0x409c47c854b1cf6 0x1ca4049813f1006 0xb762a08a57024a)) (q (w 0x274c81c81b509ed 0x12c42618253207a 0xf2c52b82dd0952 0x2a415484570e06) (w 0x416a16ec5410476 0x2c46be43cb86ce 0xb7411d83cb016e 0x2e430543cb8a7e))) (q (q (w 0xf7c2d34457816e 0xe146f585bb0426 0x182414f895d03b2 0x2e422b82c1058a) (w 0xd9c82d80b70162 0xb741e58ff70476 0x152e2388b0289ef 0x16ec49384190bd9)) (q (w 0x7641c08deb0b16 0x1834163829f12ba 0x182416082c52072 0x2c405c814708ae) (w 0x13dc1b3905b016e 0x2a411d82dd0796 0x664609423b9fee 0x5047b942dd93ea)))) (q (q (q (w 0x206429043cb833a 0x8ec607904489ef 0x6644fa458b8152 0x2dd211dc23b0b16) (w 0x2894795808d0076 0x162e697806500f2 0x1c0e4c3832f0ba1 0x1b841ae8b0b0625)) (q (w 0x37946ff47298dda 0x205e0028c329007 0x2a442c21b0649 0x113430548f99362) (w 0x26c60798cac92a7 0xc521dfc3bf074d 0x112c5334a258cf6 0x1c2658c87089617))) (q (q (w 0x1da653587690bf9 0x3aba5a3c0d5168d 0x70c81d4a7794ee 0xcf43078a2896eb) (w 0x2dd60dc8b749723 0x28a24caccc11329 0x15e45e54bb98c1a 0x303e0ea8cca97db)) (q (w 0x309e71389db14d5 0x2092619ca8f0611 0x35c44624c3b94a2 0x23da624c8fd113e) (w 0x28e2632ceef0b92 0x22f251cc3150db2 0x277c62484e114ea 0x368c64d4a758eea))))))) (q (q (q (q (q (q (w 0xb401484a49893 0x330609c84e0995b 0x8423fbc3fb0fed 0x31241244cdb865e) (w 0x349e7b6888e9893 0x35f6466819910d9 0x35f26cfc19910c5 0x3bbc44b4da38b9a)) (q (w 0x367c3ec4e8d98ca 0x3abe6be87e09b3f 0x3b2e47e85cd113d 0x214a64bc34b192d) (w 0x223a7b6c8450b9a 0x172442a4f7398ca 0x398406c89109fa7 0x36c62a68db09ffb))) (q (q (w 0x40361bf83810a41 0x2232775ceeb10bd 0x2f5a818c8bd0b9a 0x40de38190358dd2) (w 0x148281dc88f1e9e 0x17bc30483fb08da 0x196412c860d0b5a 0x19ec3b983130cae)) (q (w 0x4e46b887251302 0x341a81ec5051afa 0x41362bc8a1b0b7e 0x40d2827cd9f1169) (w 0x20dc47d870305a2 0x40d681d85cd119a 0xb1c124820b1471 0x409481a8bc903ce)))) (q (q (q (w 0x349a51cc139065e 0xcbc0298a39207a 0x409482690311dd6 0x14f420084f6a06b) (w 0x267c30444f7973e 0x1df423684770cf6 0x16b420086590a42 0x1cb4498499f8a0a)) (q (w 0x14141978703133e 0x304c82881990272 0x40d427b89f51fbe 0x4e46208cc0a06b) (w 0x28e46d18d269883 0x169a51cc0531dd6 0x14844cf820b07ea 0x10b4236832f1882))) (q (q (w 0x28e427b8b031826 0x403428280530272 0x267e81a865f0cb6 0x173c45e84f71175) (w 0x267e4cf888d0b9a 0x23226d1cc831f71 0x36ac6c95035951e 0x3914290816b1032)) (q (w 0x198c291895f0fee 0x40ee64b88c89b57 0x40f63318d3f1c72 0x18241f68fc31bd5) (w 0x148423684771032 0x148c8128fc90fee 0x2cc579504d8cc6 0x2d146d54af3800a))))) (q (q (q (q (w 0x18241f68af304f2 0x1fdc290846d08ee 0x198c806904d09ee 0x413633187f69b57) (w 0x267e1878dab133d 0x23d25f4c58517d1 0x3b2c6d5c4f70b9e 0x225a4cfc99f113e)) (q (w 0x267c746505598ca 0x41663968d68a0af 0x267c82b84f71fed 0x22fc2e4888c933f) (w 0x1dde0598776a0af 0x1df2831c2f31bc1 0x261c2e84a25944a 0x1812832c69d0ba3))) (q (q (w 0x2082833c6470ac2 0x41a67ce8f8b1d72 0x227c835c5c91205 0x41be2f78ff6a0db) (w 0x13dc81884f71471 0x28e455d8e8c9473 0x11c429083fb09ee 0x1c0c5784a39933e)) (q (w 0x217c3ea8d270e07 0x1c0a578c505111e 0x173c7ef89f5208a 0x12a42828af11826) (w 0x1c0e51c899f20a2 0x3a3251ccf3d111d 0x3cf63818af195f6 0x17ba6c4cd8920dd)))) (q (q (q (w 0x198432e506f8cc6 0x3cf427b8d88a0e3 0x14841fd84010e06 0x3a326c4c99f08e2) (w 0x2824486865b158e 0x28264cf8d890916 0x3ae451e8c751bd5 0x41347fb4d898346)) (q (w 0x148450484f70e06 0x2caa381c99f08e2 0xf4c3f4819915ae 0x2354462889f11fa) (w 0x12a42828dab10ea 0x2826381899f113e 0x227c2e4906f1205 0x100438188eb121a))) (q (q (w 0x28244cf84710a42 0x23ae1cf8a988e07 0x21943dc81910fb5 0x2cc305499f833a) (w 0x612504c4a11952 0x3ac08d49a39346 0x107c3f14ad78186 0x1e48244dab8faa)) (q (w 0x25064a0886e9e7b 0x227a7c8c41f1f21 0x83c3d44ed59daa 0x3bdc191904d84da) (w 0x2e820b0c16102d6 0x318c61f4ef79aa2 0x41be0cc87ce987f 0xc82839c7031ed9)))))) (q (q (q (q (q (w 0x317a826c323209a 0x6d45a8507583d2 0x182283bc141027a 0x313c18c81b5089a) (w 0x38ba83cc1dd191a 0x41e47a5907b8b9a 0xd241a381550a8a 0x17046b79077187e)) (q (w 0x41d483b8c3f0692 0x6d22a2c52320e6 0x37f45fd805b027a 0x81610280868b83) (w 0x41ce420906f1095 0x40925f4c65f17d1 0x4f40dc45458a8a 0x41f601c8122a0f3))) (q (q (w 0x3bd24a7c3a3129d 0x7a42b74ef583ba 0x6d418f507f8746 0x318c61f8951027a) (w 0x41e60a09078987f 0x42060a0813d0ff5 0x3f6a2a2c5451d19 0x86c0da508385f6)) (q (w 0x421e0b58090a10b 0x1c0c2a284f71895 0xd741938cf6a113 0x10041fa89d8a117) (w 0x9340ed8d48a11b 0x3fdc4af87a90492 0x2c0c13682770cb6 0x11b423b84710c12)))) (q (q (q (w 0x13dc84685211b62 0x42242a2821d201a 0x152e236854a9607 0xe1e1c383890a41) (w 0x152c290908d2111 0xe26806854509ee 0x5846f58b511e39 0x2ff43048a9f04ee)) (q (w 0x11b423c84771032 0x87484685210992 0x312c291865b070e 0x151458184f70712) (w 0x412c46941618e06 0xe26232882e870f 0x1dc2232cd2d1139 0x304227bcdc71486))) (q (q (w 0x2c32291c3131486 0x14ca2a2c4130812 0x1a8c3958187081e 0x151427187251302) (w 0x34a407981b48a8b 0x96451d454b858a 0x79c65b82c5058e 0x197c2bc8e1e8e07)) (q (w 0xa412847719cfe 0x28ee13882bb036e 0x1f32521c0291c19 0x17ba53bce4b14ee) (w 0x26942444b038b76 0x20a432287d4961b 0xac0f64d2d9116 0xbf417b8bb09a93))))) (q (q (q (q (w 0x92434b824c9b63 0x6145608e528d2f 0x38367818f109b8f 0x3c5240bc029102d) (w 0xa7c2374e1f8cbe 0x5d2725cb231c3e 0xa7c1814e5380ca 0x25244878bd69e07)) (q (w 0xd741638bc89e23 0xb9c580864a9e2b 0x343c10981d29e3b 0x383a806d0750492) (w 0x282a707c1b304ce 0x14242994a0b81e6 0x90c0bd504b8836 0x26c629489b0a113))) (q (q (w 0x1f92847c7310a69 0x2c0473f50918332 0x2943794b0185ce 0x25c379509388ba) (w 0xbbc5ca446788ce 0x35ba379c1e10afa 0x25c0c24b958b76 0x22204bc0d701fe)) (q (w 0x35e08180cd0e36 0x226a84ac2f51e0d 0x425284bc8ff0b92 0x2434091509585f6) (w 0x3ecc84b509982ea 0x2434048509ba12a 0x38e484b509d8236 0x6340c987c52136)))) (q (q (q (w 0x42463f2909110e2 0x42443cf81970fc9 0x426e092818aa123 0x24284fc3fd0b4d) (w 0x2342089c1750226 0xb947835091a122 0x428e1138674a143 0x26a25aacb550d3d)) (q (w 0x26a61b0835d03e2 0x218a852c50b09bd 0x1e477d50a79872 0x9c40588324a153) (w 0x42b611d8872a157 0xb040f282710365 0x12cc43250af8586 0x42ce0f3856ea163))) (q (q (w 0x14aa85ac60f1511 0x7ac58a50b7828e 0x42e6586818a962b 0xe341ca856d1195) (w 0x9740958adea177 0x42fe4d08486a17b 0x1222860cbcd1e51 0x1c7c2724c35986a)) (q (w 0x430e1fa83de8e3f 0x372e00580071b95 0x32ec12650c5a036 0x431e4d58e269977) (w 0x432618082f91c69 0x2052865cd1517b9 0x192240ac12d0e3e 0x8b418a50cd878e)))))))) (q (q (q (q (q (q (q (w 0x319c61d4235846a 0x14402f84069877 0x101e12e8a6080bf 0x185a530c5830be1) (w 0x8240918121005e 0x2fa4180803912da 0x1c7c4a4402f8b0a 0x111423e46178272)) (q (w 0x2122150c2a1038a 0x2cca633cfd71b8e 0x40926e3c5a307e6 0x34543254fd79ab2) (w 0x3ff60ca8ffca19f 0xbc4868c1d91899 0x2c841dd8568a1a7 0x435e7a7885ea1ab))) (q (q (w 0x436625b80db0909 0x163474b8d810ad5 0x3a3429e8ff6a1b7 0x437e2878d36a1bb) (w 0x246c870c195154d 0x65437786a306ba 0x2e6c15a864e9237 0x1822871c65b0afe)) (q (w 0x3d92872c2a3052a 0x196c1b54f658426 0x2e0a874c34121cf 0x2fbc32750eb868a) (w 0x34e41b84bef8586 0x92269cc21d19ee 0x2d7c3ff50ed8ac6 0x8741248c8d0ac6)))) (q (q (q (w 0xdc0474b5f814e 0x31d46ef50ef80f6 0x1e440cd88a2a1e3 0x228a0cdc7b505f6) (w 0x292c3eb87b50326 0x1e4467688a29497 0x29c1a0836d05ea 0x66a451ca4b031a)) (q (w 0x1ffc1b78371068a 0x29c5258b5b1146 0x46a0cdce79031a 0x23c0b188a38052) (w 0x3d32525c0370122 0x87474c4ced8692 0x3a662be85f09cf3 0x3d3603684270121))) (q (q (w 0xc8a879c0c302e9 0xa6c6e050f5868a 0x83c1a18cf69b83 0x3da617b8f68a1ef) (w 0x1ffa87cc02d0749 0x2c5a3ffc3410686 0x3c0c32750fb9796 0x3b9c67c4f038c8e)) (q (w 0x2e42798450a1fb 0x3df4190860b103a 0x9046ea50ff84da 0x9346a48248a203) (w 0x440e05d827c9a93 0x2d6a882c323052a 0x422a4b8c971034e 0x7ec5ab5107843a))))) (q (q (q (q (w 0x15e45e58b2296af 0x2f4c5ae51099162 0x387a31fc8b10c7e 0x15e4884863f1796) (w 0x18fe74788ad1162 0x3a3c45680a70be1 0x1ffc4d98a34a213 0xf5c2b88cf7064e)) (q (w 0x442251ac5ad0c5e 0x16946468a3521aa 0x341a51ac3d7043a 0x17c26a7c5eb1a9e) (w 0x28d45965109a1aa 0x18fe31f8dd11166 0x280251ac21d1a91 0x250c75e463f8c7e))) (q (q (w 0x26cc3da8c691452 0x1ffc676829510c2 0x22cc6e88cf7064e 0x39fc45881c90336) (w 0x15045af8d151592 0x74c10e8e8f115a 0x140231fc3d70c7e 0x2e422849b3828a)) (q (w 0x1a5a277c46d09de 0x22b43ff857d1cf2 0x138a3ffc3d71d1e 0x22aa5afc6590b26) (w 0x37461eb828d146a 0x14f47b28f7d06a9 0xf5c31f8ced1ba2 0x2f5414688ab0ffe)))) (q (q (q (w 0xf5c14688ab043a 0x1ffe52d8cf4851b 0xf5c67b821d1659 0x3b246a7428d851a) (w 0xc9409e835497ab 0x7244a889771a72 0x316c6a481db0106 0x17c44538429163e)) (q (w 0x9242f585bb1baa 0xa345ea821d049a 0x3a3c45680a70c7e 0x2ac487c428d87ae) (w 0x2ec46c389eb049e 0x18fe17a8d9287af 0x229e1a483471761 0x33a471386311989))) (q (q (w 0x1c5439286d101ce 0x18c621987210eae 0x1c8625584af0df9 0x28fa557c763155d) (w 0x7e4009822f051e 0x4041b0809701fe 0x14f44c1428f8312 0x1f0c875886e947f)) (q (w 0x233c32d81930332 0x1f2e0c887ca99db 0x382c6a7c1e71fed 0x86c7054d878436) (w 0x1cdc6a78c5e9ba3 0x353c1628d8704e2 0xb941778f549b0f 0xa3e147835c9cf3)))))) (q (q (q (q (q (w 0xe3445684b713d9 0x345c2b680710a96 0x6546278947049e 0x81c4378fef0fc6) (w 0xadc15c8f5505d2 0x240473c879d1b0e 0x9442a580f89d1f 0x3af66c382b70572)) (q (w 0xa439b8be101f1 0x361c15c8dd11d7a 0x3e6747829b1cf2 0x3e417382f11ea9) (w 0x2446488835c81f3 0x83c6c382b90491 0x2d4419240f981f2 0x2f866c382b9a156))) (q (q (w 0xaec12880791475 0x233a128cd8717c2 0x3a244a34a3b8332 0x2f86128821d03a6) (w 0x79c628853f1551 0x3a3e10d821d176e 0x9446c380f917c2 0x3cc07a873681f3)) (q (w 0x42ac521873684a3 0x2f867468d87043a 0x86c1264d8780f2 0x39ca5f0cd8717c2) (w 0x143c3e04d87865e 0xb444204ebd91fa 0x4b43e04ec990b2 0x21cc0c887c6a1f3)))) (q (q (q (w 0x1f948488c188323 0x4e442a510b9076 0x1984054510d917e 0x3e4c43240a98cb6) (w 0x1dd455e83109f27 0xdac4df4abd930e 0x2624811510f858e 0x444e12e8e5b2223)) (q (w 0x36a201ac1f90069 0x43a20fcc65b1bbe 0xd0c7364da985c6 0x39b632d89c7041e) (w 0x43a624389a11c4d 0x445e25b911581ba 0x3aee811812b1d75 0x408e713899d17ad))) (q (q (w 0x10ea88cc42d09c9 0x116e243848908b6 0x121a88dc3d91815 0x2f3470f511d882a) (w 0xb3c168879f120a 0x301a88fc8e3058e 0x6846b54c078162 0x354e0768d529ad7)) (q (w 0x34ca890c7310a65 0x87403c8c8d0a82 0x654621512394be 0xf2453f5125859e) (w 0x4721e4c119023a 0x36ba03fc11f00fe 0x4f40b9411f80b2 0xbbc17288b894ff))))) (q (q (q (q (w 0x44a63888b4ea24f 0x3062895c1a70121 0x140a896c0e7161a 0x2b1a527c4ff149e) (w 0x38242424ac7921a 0xadc7538ff09c13 0x232c0cb8798856f 0x6547c9512f8fbe)) (q (w 0x44c63ca87db1f27 0x24ec746513382a2 0x21c48538860a26b 0x427e1f9909ea14f) (w 0x1f6a89bcfdd119d 0xaec6e851399aee 0x142c44642b7856e 0x219215dc89f111e))) (q (q (w 0x6340434ce799ce 0x44ee1108e8c9ba3 0x44f60a481411439 0x388617885851c41) (w 0x38841618e150d4d 0x99413987a905e2 0x36dc6ef46a7856e 0x385618c865b0b2e)) (q (w 0x236471785af2029 0x37ac71b8ff31b92 0x9643d488211e0e 0x99413980f90b2e) (w 0x439c19383191c2a 0x8742d240f99cda 0x17e429c88dd0b5f 0x236431b87630efe)))) (q (q (q (w 0x153c2a8856b0986 0x23246e6873b0f2e 0xba43d48f071bd6 0x3e416382b505d6) (w 0x39b4132827304b2 0xbb466486a681f3 0x196c73680f90c5e 0x36a40ec8f0e81f3)) (q (w 0x18bc6648539938e 0xbb407c8e670cb6 0xafc32d85388d4f 0x36b44a3453981f2) (w 0x72c32d80b12086 0x86c1b383249b53 0xb0415f8da90366 0x384432d89c71682))) (q (q (w 0x3e635380f90a72 0x238229cc65b1b6d 0x1bdc46c85390b8e 0x7e2353c54d0a9e) (w 0x3e435382e91cda 0x7641748c4c81f3 0x21542e4884483f3 0x3f8c4958cf485d3)) (q (w 0x14a445887a11f4a 0x1a9e46187e70326 0x1a9c5a0c1a72001 0x28f46e646a78cb6) (w 0x69432d8c81126a 0x1a9e35387c71b53 0x142c3f385451139 0x21643e3812f1212))))))) (q (q (q (q (q (q (w 0x64c3f3412f81f2 0x1a9c6d487c7025e 0x4be07c88591212 0x3e640c6865b2001) (w 0x39146f590048d4f 0x1a9c640cc81147a 0x36a632d818d126a 0x24d632d89351901)) (q (w 0x38f429c85c911c1 0xdaa29cc1f91762 0xb8c32d8de1052a 0x3fda577caef1903) (w 0x3541608cb707da 0x1cd435182e31582 0xfb47084e158a62 0x385417189c313ea))) (q (q (w 0x4e42a28f9a9c2b 0x4bc70a84c30f06 0x2bbe6d4853915de 0x287449ac1a51269) (w 0xdaa577c4dd15de 0x3856171865b21ca 0xf9c2b98d710a91 0x194c19f884503fa)) (q (w 0x38642188d090c66 0x138c70a88570c1e 0x1eb45b0812d085a 0x210c29c8283126a) (w 0x1dd439589810fde 0x14c4397891d0e5a 0x36a4577885b0a16 0x2bbc3e780f9025e)))) (q (q (q (w 0x320442341fd81f2 0x14e457781fd1f2e 0x2d047cb41fd81f2 0xba219fc0f90cb6) (w 0xf3c10985a70b76 0x4b456284e310a6 0xf9c7e187ac87cf 0x260432d88450f9e)) (q (w 0x142c19f85310e56 0x3e46d481fd10b6 0x84c6de8946867f 0x93c12681e7047a) (w 0x3a321f3c1cf0cb6 0x14e66a782490426 0x27d44fb81e71bb5 0x17bc73a90248ae7))) (q (q (w 0x1cac29984191606 0x196c2b989490d36 0xf9e1f3853900e2 0xf9c29ccfc31439) (w 0x7f419f84dd0cb6 0x84c81841fd9b52 0x404219fc1e70492 0x196c2e388bf12be)) (q (w 0x3fda19fc33f1176 0xdac12083e7941e 0x401a2b9c1f90cb6 0x1cd435185cf1f86) (w 0x1a9a49ac65b0a62 0x1a9e32d818d147a 0xf9e32d8d6707cd 0x1e3c2328ae921b1))))) (q (q (q (q (w 0x342449a860d0faa 0x15cc16382b505d6 0x14c4395871107ce 0x14a435381f90962) (w 0x280407c812f067e 0x3a3219fc33f0a52 0x247431c85710bd6 0xbac7d285310e5e)) (q (w 0x9246268213058e 0x196c19f8e7503ce 0xf82175c6a7025e 0x2c44ae8501070a) (w 0x113c13a82c50c12 0x3f0c68e8529201a 0x313c282807b0386 0x196c1248213189a))) (q (q (w 0x3fda19fc1e7049e 0x84c12481e712be 0x15ce51c83e78cb6 0xbac19f83e72049) (w 0x196c6dd42eb83fa 0x196c1b88d4f0482 0x8e41248a6905da 0xbae175833f977e)) (q (w 0x196c20c85ef1b55 0x14e632d853887cf 0xbae19f82eb0ae5 0xb8c14a8e111fbd) (w 0x369c17581f91192 0xbac32d81f91192 0xb0414a8da6867f 0x33d22b9c2e30cb6)))) (q (q (q (w 0x1cac09786a78962 0x22a428c869b178e 0x214447a87bf205e 0x61249ac33f01f2) (w 0x33d43d9494799c6 0x1f544a3869b0e56 0x28047ff84b10b9e 0xcfc07c812f031a)) (q (w 0xdac193834b126a 0x6342b980d50cb6 0x3ea45e3494785c6 0x173c3ea8fa7113e) (w 0x251c5a281091402 0x35419f80f9126a 0xd2c193818d0ae6 0x196c171836b0546))) (q (q (w 0x23047d28e1881f3 0x2d1409781fd118a 0x124c0788ea321ca 0x3e423f85290932) (w 0xdac193834b0546 0x15cc171833f0cb6 0xdc41718bc9031a 0x3c3a07cc65b05c6)) (q (w 0x18bc1768cc903f2 0x7e445c41098cb6 0xbac294810903fa 0x2ec2084c0f9067e) (w 0x3e417581f91de6 0x63454740f98212 0xc0a097c65b0213 0x188c50d8e7f09a6)))))) (q (q (q (q (q (w 0x71c0e6865f0b7e 0x7fc5198e3483f3 0xb9c3128e7e83fb 0x79c57a8d0e85c7) (w 0x11cc50c84d885d7 0xbb632f8e7f1c3e 0xcfe25980dd090d 0x377c1078db106d5)) (q (w 0x11dc2934493849a 0x2ec40ec8c6e8933 0x24d68888ace8ae7 0xc4c66085f51afd) (w 0x1a744c389df0eea 0x251e28589490272 0x1b32054c0a90cb9 0x1ecc2f780710832))) (q (q (w 0x2a607c80a8958b 0x17ba07cc2b70585 0xd247e542b7847a 0x2c1c6f581eb0f66) (w 0x3b416382e5058a 0x9cc5068dff1006 0x283644f80a910be 0x37ac3d983490b81)) (q (w 0x217c16382ef160e 0x79c5db4ae98152 0x9cc6cb8ae915df 0x222c2588a0d113e) (w 0x2bba57ac88f113a 0x283411d8af505ca 0x2274447888b0962 0x120a506c65d0cbe)))) (q (q (q (w 0x39bc577c38d085a 0x1b9c306894d0e22 0xd1c5b7899b1c7a 0x8ec2e083270692) (w 0x2c1c3d9819f04e6 0x12c4506878f05be 0x197c44e888f1116 0x2a442f865d113e)) (q (w 0x77c6a88a92929b 0x10b4695888c95eb 0x28cc7378125028a 0x37fc57a830d053e) (w 0xb7c58387b3129a 0x12c4506878f033e 0x2a442f888f1116 0x197432f889d113e))) (q (q (w 0x67c1398d28833f 0x22342248d74861b 0xc9c10885050a16 0xb7c58387b30b82) (w 0x1706054885f0986 0xb14574856719b1 0x3cd46f080f11b2e 0xc3411d85c10f1e)) (q (w 0x223c44f889d033e 0x67e32e865f04e6 0x337473281fd0589 0x2fec54a823904e6) (w 0x2a4a186ce6f0172 0x3eea2e0c0330062 0x283689a894d8056 0x67c50681eb1fed))))) (q (q (q (q (w 0xae613982b8941b 0x1fea574c19f1a9d 0x266a4e6c9cd180e 0x18344458195096e) (w 0x1fec18680f30faa 0xc9c054885f1126 0x44ec44e8273139a 0x38f417782f10f1e)) (q (w 0x273414d82b90472 0x2ba45498bb7058e 0x67e506819f04e6 0x8e40fe8deb1391) (w 0xa6c0ff8273152a 0x1e9486f87e883fb 0x1ba434d81870fb2 0x437c34e42b98dce))) (q (q (w 0x1ebc4318875030e 0xae615c835d0fa2 0xb0416281fd17f5 0xc6c4a141fd84e6) (w 0x27260f48b9a861b 0xafa4e6c4b10a61 0x77c17880f981f2 0x28362a88f5283bf)) (q (w 0x32bc2248fbf0a7d 0x1c64351818a95d3 0x2c0e17d836895eb 0x2d0643a819911a9) (w 0x274a5a2c00919b9 0x14a480f49d38a52 0x2efe3308eb096df 0x3e4a585c5291615)))) (q (q (q (w 0x85c2734c0781fa 0x2c0e0d38b0289cf 0x2ab20c7c18f1fc5 0x144d84aad85ca) (w 0x32063308f689363 0x23aa2dfc65f0b7d 0x72c86048eb86fe 0x33667eb8ff69993)) (q (w 0x313a66ed1010b5d 0x36dc5634d1d83fe 0xbf617e8e22958f 0x1ada695cfe51ff5) (w 0x2ec57946b7835a 0x2d5e2a38b5695e7 0x445a525c1a11495 0xe0401e4d4f85aa))) (q (q (w 0xbe0d0802e807b 0x424a150c2a30541 0x6842c54d6786ee 0x35e0d080d68b17) (w 0x8ea4d4c1ab1351 0xe0c475423b8c5e 0xbf60e382fc8707 0xf23b8c1cd0ee1)) (q (w 0x197c017403d8852 0x23ae3318d38805f 0x124a2c5c1430b15 0xe5444b44938cc2) (w 0xbec17a80069a73 0x4ec0238c189ae3 0x369e2bc8a149aeb 0x35bc55d81f91a09))))))))) (q (q (q (q (q (q (q (q (w 0x28c61208a3083f3 0x2212682c4b11a11 0x298c3e648858292 0x36a64bd89cc94c7) (w 0x36ae3e887db06ba 0x34226ddced31cb1 0x1c480d4e1585aa 0x388e534836e9c43)) (q (w 0x36ce6d98db50015 0x369a71bce411f9d 0x188c8334da79dce 0x3e6480987949c8b) (w 0x15142e690f89ccb 0x4b42a24e67a062 0x36cc10983f69cdb 0x300429e8e9f0716))) (q (q (w 0x188c31285291b6a 0x34cc52c8a5e9803 0x312c63486011ceb 0x2bfa751c5291802) (w 0xd2420287a91c52 0x31a42408a95052a 0x3fdc3df8c4b043a 0x42cc2024aff8b9e)) (q (w 0x2bfc592853d092e 0x14a46da865b1d46 0x41fc74a81b695ff 0x2c9429e844d0c0e) (w 0x312c09c85449d47 0x14c1f6826d208a 0x44ba758cff70b9e 0x232c0c6904518ea)))) (q (q (q (w 0x25544ce91069de7 0x20d460981d505a2 0x9cc87a824904b2 0x1efc625821d18d2) (w 0x151473681250272 0x173c46580531de6 0x4e46348c4a9e6b 0xbd41b84f53824a)) (q (w 0x15140c69045225e 0x3cd47268eb11ea6 0x232c4af88f50a16 0x3a8c4798ff71176) (w 0x173c02985290cb6 0x41141518fb49ed3 0x3cd42a28e4d031a 0x173c4658ff700a6))) (q (q (w 0x393414c8f529f27 0x23d42858f351f26 0x3fdc45d88cb12be 0x14c294865b11e6) (w 0x372279acf690b9e 0x248410f89dd0782 0x2dec2268497038a 0x14a46da81cd0c4e)) (q (w 0x36ca6dac53d20fe 0x310a7c9cd591af6 0x9643ce819705aa 0x1cdc30580ad00fe) (w 0x20e424e8491092e 0x31342b78c4f00e2 0x31540ee8f3f1b02 0x15be2e4907f00a6))))) (q (q (q (q (w 0x337451f8e631b2d 0x3e4c6d98ff30426 0x15bc4674e638a7a 0x36d47c989011cc6) (w 0x14a47b48f350a7a 0x3004751456f8b92 0x122c54f8db29803 0x14a432d86051ab2)) (q (w 0x17ac2ce8d16953f 0x398e32d85850c92 0x258c2f78daf0b4d 0x36ca79ac5bb0426) (w 0x14a479a8a9f1cc6 0x2efc8224a9f8cb6 0x18247a9848b0a8a 0x23d42858a9f1d62))) (q (q (w 0x14a445d8ff700a6 0x173c2b78c011196 0x49409c8afe8917 0x3bcc28585451cda) (w 0x122c3128db311ea 0x3fdc45d88cb1e6a 0x14a432d856f1802 0x1f02245c5cf00a6)) (q (w 0x6346be8193147a 0x214c1a48cf88adf 0x40c42a28e670272 0x17342b78f5b0b9a) (w 0x196c7e3456f9472 0x214c1a3904c953f 0x151473381250272 0x2bfe2e688dd2062)))) (q (q (q (w 0x3d6c57f812f1af9 0x28e42b78a9f1c5e 0x17342458e8d204a 0x122e02985290cb6) (w 0x310257fc12f1a4d 0x211421685631c8e 0xc9c1a090e51efa 0x296e52d900a9803)) (q (w 0x18fc1b58f9b058e 0x15c42bc8e911802 0x4094746865b1a0e 0x1382600cecb0a16) (w 0x28cc092880d901a 0x313c127822300e2 0x181c21685630492 0x35f614f82930c12))) (q (q (w 0x4940968f4b2099 0x2a343044e479126 0x203434f842d123a 0x254c0d94a8d830e) (w 0x93c10d856303d2 0x391c5468071049a 0x14a4446805304da 0x122c54f8e3d15fe)) (q (w 0x3a342bc8e910ae2 0x40dc4224953a04a 0x35f45e48f4f12a6 0x142c32d8d070af2) (w 0x2bfc600885f1d96 0x3a348128a9f1c7a 0x14c294888d111e 0xadc12649538916)))))) (q (q (q (q (q (w 0x252429980710832 0xade32d869d0e5a 0x164c18b8add0ca5 0x3304595842d0b32) (w 0xadc4c389df0eea 0x2b1215bc50b0272 0x33e412683490482 0x38e43d94599841e)) (q (w 0xadc0c68d270326 0x254c7658599108a 0x14c32d8e8d112e 0x122c4478529111a) (w 0x1e3c7be863e856f 0x396c1018a0d0b3a 0x9341278b790bde 0x166632d80a91052))) (q (q (w 0xb1c15582c11051 0x10642cc885f06ba 0x2b04299807101aa 0x1ba434e872d1292) (w 0x25419a82590ba2 0x14343fc889110ee 0xaae446889f0326 0x166619790651295)) (q (w 0x1cac1938c590a65 0x196c34e869b0ba2 0x31d46d949538a16 0x25940c68aff0f1e) (w 0x20a44a98a8d9292 0x227c2cc885f0152 0x3cd4447888d0832 0x22324a9c0710cb6)))) (q (q (q (w 0x196c79a888f151a 0x1ea2546c0a91052 0xdac304820707da 0x194c193842d0c1a) (w 0x277c3ba85d11982 0x17bc2d68a8d0d3a 0x142c2cc885f16f2 0x3cd4449888f111a)) (q (w 0x1c44a9889f0cb6 0xe045458af28b33 0x28540d9862d1b2e 0x7740ff81db1ec2) (w 0x17ac10f859d03b2 0x36cc6c0824d049e 0x21142cc865b1e6a 0x14a4029848b056e))) (q (q (w 0x217c341860892a7 0xc9c1978259085a 0x26042e883171982 0x1cd4395872d0cf6) (w 0x3e6a341c50b0272 0x2a362548eb9177e 0x217c1978a250cb1 0x10642f785ad151a)) (q (w 0x82c34185332016 0x227c2858139049a 0x1ecc2cc895315fe 0x14c32d88450556) (w 0x122c4478529111a 0x11345a842ab856e 0x9b45648c690c12 0x166615b82ab043a))))) (q (q (q (q (w 0xd143bd8d272241 0x1b3428587b30cb2 0x17c42d68419113e 0x1a5c03883270bd6) (w 0x3fbc52f8c8d1baa 0xaac10e85991b66 0x2234029865b1e6a 0xadc245888f0a52)) (q (w 0xe142e18b328557 0x38d42268e9f15b6 0x14a451f87fb0426 0x14f483f848b1126) (w 0x3a5415b82ab1fee 0xadc1558ff70a7a 0x122c3128db48917 0xadc1558ff71d46))) (q (q (w 0x16e46e385ee8557 0x1e4c06c882c856f 0x53c027817c8917 0x3d740bb459982a6) (w 0x254e0d3811c8d07 0x2112512c1a31479 0x28fe3ea888d0272 0x542546c1a10d05)) (q (w 0x44c254fc18d1a7e 0x2a7e0c68a9f1a7e 0x54a562c2131a91 0x196c65d4add80aa) (w 0x262e4c588c495e7 0x38c257fcced0fc5 0x5e44cf4c0181e2 0xe1c4394cbb831a)))) (q (q (q (w 0x33b653187e6870f 0x24026becec91045 0x36d641c886f05a2 0x18b2723c5c91201) (w 0xb445eb447388e6 0x152c163835a9cb7 0x3ac819435b8416 0x399e4918ad69cc7)) (q (w 0x165c626859d1ae5 0x25926b9c65b03b2 0x3ac05e4ea380e2 0x1eb419e885a9d63) (w 0x16640bb4ec993f2 0x3bce799888c8b33 0x23ce44e85cf11e5 0x1d022bac32f0ae9))) (q (q (w 0x28342d546f58dea 0x268424447418b46 0x9644da49a18566 0x2ab449e8f0c9e67) (w 0x9744834f4f85ca 0x3d7618a8317065e 0x1f7a104c1dd0411 0x31127b4c83501ce)) (q (w 0xa32622c471121a 0x14ba129c2530152 0x1d027c8c5311f22 0x101258bc53d162e) (w 0x182a7c9c625163a 0x13f465380b10372 0x112458483dd0942 0x1d027d3c2ab16de))))))) (q (q (q (q (q (q (w 0x87c7054fbb9f26 0x14d420e8e8a9c17 0x89c35b4fbf8a62 0x1ade18983110096) (w 0x3f1e3c182df0fcd 0x462118c3b10461 0x2cc05683191a2e 0x3f3e0948b029f97)) (q (w 0x351c09e8c6913ed 0x267c01c8d471f96 0x1f8a6a3c18d1f9e 0x37544fb4fcb8b8e) (w 0x27ba6a3cd471faf 0x6346ea91331f6a 0xd147cc49ef9a8e 0x146a7f1c7db2266))) (q (q (w 0x7244f7451b87de 0x44cc7da8fca93df 0x3f2e3ef8fe3031a 0xda433086f90611) (w 0x1bfc89980a906de 0x6347e590751a62 0x1f6a37ccfe313de 0x1be637c89ef9f32)) (q (w 0x33ee1b482f519f5 0x33ec1a0834319a1 0x7246a34cfb9f9e 0x33ec4cf4d478df2) (w 0x29fa67dc18d0df2 0x3d247eb4fcb8186 0x2ffa67dcd4719f6 0x3d2603d8d47806e)))) (q (q (q (w 0x31162bc8c4517a1 0x1f3a27bc25d09ed 0x1e3a7e7c7d1065e 0xa7408d4fd78b9e) (w 0x17343e0429d8242 0x3f467208fd09fc7 0x1eca5a4cb490309 0x1c41264fe39fc6)) (q (w 0x31541eb85f09fcb 0x71c0e490250afa 0x12de25b8aae87af 0x29aa7f7c1dd21b5) (w 0x1a744c38e27166a 0x3a3259ac69f0cee 0x36cc83d43d787ae 0x3c8c4164ff39c7a))) (q (q (w 0x17062e083a49e47 0x7845db82070ad9 0x1eac05487ae9ff7 0x1b1a7ffc2d505be) (w 0x391c44e46c785e6 0x121c2058928a003 0x1a6c395869f0e2a 0x17ac87685a49253)) (q (w 0x8c429850058cb6 0x1cac1af835d0a66 0x1a7434d86950dce 0xaac6914231865a) (w 0x38c428b4d23800a 0x3ffe7ff87808a2f 0x2aea5e9c5f317a5 0x26d2803cd6f07fa))))) (q (q (q (q (w 0x115a808c2750162 0x294c3e550138a7a 0x132c2504a53865a 0x397a80ac2ab087e) (w 0x10fc155881d1516 0xade5c482b69517 0x397e0388ee51081 0x1b444b28ac10562)) (q (w 0x402c43a4ee58d46 0x130c7728735203f 0x3646038c3b10e6 0x4ea772c78b104a) (w 0xac4713801b008e 0x1b444b28185012e 0x18dc3b686a30d1e 0x217443a860f19ea))) (q (q (w 0x36460384c30fe6 0xac47138e5e980f 0x36435186d112ca 0x397c39a8c069cbf) (w 0x30ec41288731dca 0xed42334c078f16 0x1fd410f8ea89cbf 0x10f4225839d0716)) (q (w 0x21a425084a51742 0x3ac07787f49dcb 0x2cee59d8314a05f 0x2d9a81bca9d15b5) (w 0x31a2832c5290892 0xd1c798506792a2 0x1204634821d191a 0x3112798c8691826)))) (q (q (q (w 0xd047a34c458cbe 0x1ab61a086ac9e8f 0xe2a83dc60f1989 0x42b2849c5e31af2) (w 0x209412781e503ce 0x1a8c5668b0f00e2 0x21cc25885350e6a 0x430683a8c12a15b)) (q (w 0x2104307825d1491 0x3bac29e8a5f10e2 0x79c29b882501ce 0x93c0ea8c1321aa) (w 0x21d443987d10bce 0x2f62524c47f0cbe 0x2f6632d84451776 0x3bac2b682470b4d))) (q (q (w 0x29245ec811f1826 0x43041d285e70bca 0x11fc434871b133e 0x2584775411f8852) (w 0x47c524c7f50bcf 0x210208fc5e52182 0x218c09c8eeb1e62 0x3cc6092886917b2)) (q (w 0x21c46038d0d1e01 0x31a423c80810492 0x297c10e90672086 0x11141f08ca309fa) (w 0x4ac4318841149e 0x1fd479887af025a 0x109c434871b0852 0x196c3e890ad024a)))))) (q (q (q (q (q (w 0x219432f811f0bce 0x47e86084190bca 0x1f444f18c0710e1 0x293e3fa8ca701e6) (w 0x1f4443889b5180d 0x3b9465a9093016e 0x196c4348eeb149e 0x328e3fa865f10ca)) (q (w 0x183c2b38a83124d 0x2df45278871094e 0x328c6d78eeb0b46 0x14ec220878b1826) (w 0x10642f390c10fea 0x21cc43285e50cb6 0x47c43088750cbe 0x179e21388690e36))) (q (q (w 0x293e03d8a5d1531 0x130c3c5853b1492 0x21a438d84270bce 0x21cc43285e50cb6) (w 0x179e08f88610cbe 0xc9c28283d31ce5 0x5cc0ba88630272 0x162c420886d0416)) (q (w 0x25841b38d2f00ca 0x14ec52787f51a62 0x1f444cf9133019a 0x63438d842710be) (w 0x21a408f88610bce 0x93a08fc5e50cb6 0x47c32e43d39b7a 0x12c4241411f8152)))) (q (q (q (w 0xb141038dec884f 0x1f8a162c54f0586 0x243c56045e59476 0x146cc45e797ae) (w 0x28ee790835c90db 0x1bc122840102f1 0x9166b98f0880df 0x3aac05c80b503f9)) (q (w 0x1eca524c2731552 0x29763e18a4f8b92 0x32942404a838cbe 0x2c3c3d24a9998d2) (w 0xd5c4cf4ca3824a 0x34c62e687b2994b 0x1f026b9c4a1014d 0x173403c824d043e))) (q (q (w 0x2c240534d998f66 0x14c44e6842d0952 0x34dc39884e112a2 0x1b9c37486ed1302) (w 0x196c3dc8ca506ba 0x4946cc8a830f8e 0x3f8a0a7c7b7029e 0x137a652cd9920ce)) (q (w 0x2c2421687b30812 0x273429984a9014e 0x1bb44c087310a62 0x32944cf835d0dce) (w 0x2a0c3e3865b0f72 0x17443d2440986ae 0x1ee44cf835d0dd2 0x53c20487ad06ae))))) (q (q (q (q (w 0x28a20a7c7b70f92 0x2a0c3e38e7b133e 0x1822204c7c906ae 0x113c05b899f1772) (w 0x37d40534bb986ae 0x1cc429889cd0952 0xd5c4cf835d0dda 0x113c5dc8502994b)) (q (w 0x196c3dc8ca50e72 0x53c6cc8a830f8e 0x182a0a7c4090f92 0x40da204c44f04de) (w 0x2ee622b865b089e 0x2c4e1638b131d81 0x1e9467489e11981 0x1ee47a384b10f5a))) (q (q (w 0x2a43d58d97143a 0x2ee43db84570f8e 0x11343da842d1506 0x2a0c58949e18176) (w 0x1ee44cf8d049627 0x2a0c22687b50f8e 0x2c4c05d86070c1a 0x2ee450e89e10f5e)) (q (w 0x3b245c749e19506 0x1ee44cf87af0962 0x2a2c3da8a5d0cc6 0x9dc13787c90c5a) (w 0x2784302860b0c1a 0x1f1c0028bb90f6e 0x3a2a3dacd991506 0x120c4aa83ad1352)))) (q (q (q (w 0x362c190842d04b2 0x1f2432d87b10f76 0x2a0c3e387b90962 0x1a8c36887111946) (w 0x1db43b183270dde 0x341431b899b124e 0x267c40187ab1d82 0x36643da87390f5e)) (q (w 0x1f1c3dc84b10cc6 0x24f476049a99506 0x3b244cd82c71ffe 0x1ce43d7899f1352) (w 0x12c43318d990f6a 0x26a654187c70f72 0x1f1c163893d1ffd 0x27475049e19506))) (q (q (w 0x273429a804b075a 0xc4c1888483090a 0x1bb436c87110e62 0x3b02651c4b10dce) (w 0x328c5eb89e193c2 0x1e9c3dd87ad1d92 0x267c3e480110f62 0x1ed439c87af0f72)) (q (w 0x2a0c3e386631b32 0x1814216860704b2 0x3b823d6c9a90c1a 0x3d140ea855d071a) (w 0x1c4448e89550906 0x1ebc37386eb132e 0x1f1c3dc84b10cc6 0xebc5ab4ca39506)))))))) (q (q (q (q (q (q (q (w 0x25542418f450aba 0x1cbc3688711123a 0x194429887350e56 0x328c1ae83610676) (w 0x1eb440187ab1d82 0x181c3028259085a 0x12c44d4860d0c36 0x174c54187c70f4e)) (q (w 0x1ebc3dc899f0f92 0x198c6cc87b50e72 0x27402686668abb 0x1edc50e8ad906a2) (w 0x19bc4ab8adb0892 0x255415781f101aa 0x1f1c3d887a70f76 0x29c3dc899f0022))) (q (q (w 0x1f2419d83370aba 0x3b244018ec10f56 0x2a0c6cc87b50e72 0x14c204ec6630f5e) (w 0x265c39887631d8a 0x1f243e3809d0d9e 0x200c76087b9133e 0x36643da87391d92)) (q (w 0x27633187af1506 0x3bc328cba115a1 0x2a0c32d84a92032 0x1e9e7de8b088cdf) (w 0x1f2404e89172015 0x1edc21687b9133e 0x29c32d87a70892 0x3b244018ec10aba)))) (q (q (q (w 0x2a0c6cc87b50e72 0x6ba04ec6630f5e 0x2b641a8809d009a 0x1ec44fc83370cde) (w 0x1ee44cf80110be6 0x287421686630f5e 0x1ce43d384490f6e 0x196c5418d990f6a)) (q (w 0x463e4855d014e 0x260426f83cf029d 0x44216835d0dce 0x11243db899f143a) (w 0x36643da87390f4e 0x1ebc2ae80a70cb6 0x1ebc4f08a830cc6 0x1ed439c8a830cc6))) (q (q (w 0x13633680119b32 0x39f204ece590f55 0x1343df814f83d2 0x36643da873900f6) (w 0x53a008ca830022 0x81c2c6404d99a6 0x3b5c008414f8ad6 0x1b446dd8c188023)) (q (w 0x3b439c43518d46 0x113449b84a689bf 0x12c46b9455d8cb6 0x3b1a2c6c65b0952) (w 0x19b638c87110dde 0x19be07580ef0e71 0x28a419383211d91 0x39ec50e87af1626))))) (q (q (q (q (w 0x2a0c3e386630f92 0x2974008844b0172 0x19446cc87391ce2 0x347c053866f0b1a) (w 0x1f1c6cc865b0962 0xd42328c4a91506 0xd4654187ab1d82 0xd5c4cf86510f71)) (q (w 0x19be3318a5c8ca3 0x29a328c6510f5e 0x79c39c83511616 0x74c807824f1a86) (w 0x141450e86ef220e 0x18dc6848ec90eda 0x1ee43e48e7b187a 0x1f1c00887c51b32))) (q (q (w 0x1e943d786511506 0x285c26f90ae814f 0x3b443643519b32 0x1e9e11d87b889bf) (w 0x137c39c80e9196e 0xb1c7ff8ec106a2 0x2a0c3e3865b014e 0x29e3d780111b32)) (q (w 0x1db437791071fc5 0x39ec61e86371d92 0x1f1c00887c50f92 0xd463d786511506) (w 0x285c13f81e70f4d 0x3b047038739155a 0x29c1a882c71ffe 0x366454187c70cb6)))) (q (q (q (w 0x19bc4cf87af0022 0x17642ef8bc08023 0x9fe4bd8bd6814f 0xd4632e863d1649) (w 0x17666f78deb19bd 0x2b022efc6610d41 0xd34006463d81b2 0x3ebc46546518696)) (q (w 0x83c6eb8d8c8cdf 0x1a8633185f11a0e 0x36dc6ef863f1761 0x43c41b747398cc6) (w 0x1eb62618a5a8f4f 0x2a3c6c682071761 0x1ed63318db706e2 0x31fc34f8cd511a1))) (q (q (w 0x234c50389d117ea 0x1f6c3dc882f0f2a 0x1ffc2e68f9a8f77 0x3a443d6879b0f02) (w 0x9240ea89a28f5b 0x1e5450387bb01b2 0x41d43d687db105e 0x36c45d88dad053e)) (q (w 0x6342b88db70152 0xb1c0d3866321d6 0x1a8410387b506c6 0x15e434b436389ba) (w 0x2a41b1820f0616 0xd8e35087b5034e 0x364c6ef8fc92049 0xd8e3318db706c6)))))) (q (q (q (q (q (w 0x3b8a350c5792049 0xd147dc47ad83d2 0x1ffe0a28b368f77 0x2412401d09506e1) (w 0x142c48349178962 0x44e0d08112926f 0xac24abcf451075 0xbe44b9497b85aa)) (q (w 0x2b2432449738cb6 0x26a632d821d1a2a 0xcbc6c582110f3d 0x112c4688bd90a76) (w 0x1ccc1c58871120a 0x19745b88afb167a 0x241c47188f120fe 0x8465c4903f0a52))) (q (q (w 0x2746457885720ba 0x26d406a81890fc9 0x1a6c36c831104b2 0x1c4105835d0dce) (w 0x2f241278249058e 0x14ca4f0c54103ce 0x226c20788d10a32 0x1b8433c87311eee)) (q (w 0x634126820b062a 0x1f143f2812b066a 0x23424fcc857120e 0x285e3e289070a32) (w 0x18c2db86810e95 0x1964115804507e2 0x17242e68a1702ba 0xc543ba86951136)))) (q (q (q (w 0xcd4095869d130e 0x6340388f77120e 0x215c4fc87c50fca 0x18e10e8ac8808b) (w 0x234437184c31d99 0x36c484a89050f3e 0x21c40548d931076 0x1cac18a8327065e)) (q (w 0x1a7c34d8987123a 0x1f92115c8e30d3a 0x8ae038822b030e 0x447c16890071209) (w 0xd741638bc91076 0x173c37388ff11e2 0xcbc18a86d90b92 0x1160d2804487e3))) (q (q (w 0x19440ff822b049d 0xdc41b788e31c72 0x904498422b8cc6 0x8ac3e283530a32) (w 0x2a3c62d90750e66 0x23c4331804506de 0x17242e7873111fe 0xc3c18a86e11d6a)) (q (w 0x226c1f8887111a2 0x198c2e488fe808b 0xc9c19a87c51706 0x226c1f88871008a) (w 0xbcc1604045920e 0xcd6314847c8457 0x200a1f8c04510ad 0x1e7c43887c5144a))))) (q (q (q (q (w 0x6340cb81990326 0x1d2e17790a08d03 0x4e43e288a710ad 0x4012401c8e3025a) (w 0x23fc47889318b76 0x3ad42e485cf0426 0x323440149f99136 0x173c240821d11e2)) (q (w 0x4e442b889b1d6a 0xa547834803824a 0x285e10e8c69191a 0x369c43889171251) (w 0xa6c1a580e71832 0x3f940f38f071076 0x196c3408249191a 0x173c47885c911fe))) (q (q (w 0x1bb4207908e922f 0xb44494835d0312 0x20ec48280e70962 0xd2c5e48da710e2) (w 0x23c42e488ff0536 0xd3a52dc3270b9e 0x35ec2be859d0e3a 0x1f1448b8a5b1e0e)) (q (w 0x49450b88570256 0x14a44578eb513f2 0x23fc32d88d10d02 0x226c2e788f10b92) (w 0x378a48bc8031182 0x196c6bd8c8d0afa 0x2f244ab887094b7 0x247431c82c706d6)))) (q (q (q (w 0x241425885350e5e 0x17ac6b784190ae2 0x37724abc65b0bde 0x44242bd83c11776) (w 0x2e042ce8d430e66 0x14a432d88e3043e 0x447c1b588709507 0x1a7c33b82b1058e)) (q (w 0x79c41d80e71832 0x2a0c1248fe503aa 0x4ac3e289570b72 0x23c448b8dd510ae) (w 0x17242e7868111fe 0x226c75a88d1115e 0x196c40188c10a52 0x1d2c65b4803824a))) (q (q (w 0x36c073879f1076 0xbe470f474b81aa 0x12a45d784b1120a 0x245e2058aca91e3) (w 0x296c78388f1134e 0x3ad482f88030e96 0x226c2e488ff13f2 0x15124abc65b0d02)) (q (w 0x22bc29488c1126e 0x200c32d868112ae 0x4352340c8d11136 0x26d2401cabb0af2) (w 0x1a043f249378526 0x441c5eb88568d03 0x3a9c11d4957a122 0xb1c168883b1792))))))) (q (q (w 0x1a0457d887112ae 0x197c2bc8746934f 0x27e623d90888e8f 0x2a0e33181a318e9) (w 0x2ab60f281e70475 0x2afa564cb3d1209 0x105420788ff11e2 0x84c783889b0b92)) (w 0x1c4127824d03ba 0x1f9484880e72216 0x478c83b1d6a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,17248256028),(16,846849518089030855946956030024),(18,14564114486),(23,9187564034976151478425),(26,1188989887332818950),(30,8892303533211192443049),(31,999917328803635350),(34,8928737574471355072538),(38,1117024664487215239),(41,1990686),(47,8707854109071897878667),(48,129207314391179),(49,134705946517685),(51,58337054090517623562469515),(55,61964385010237664757260442),(59,23576488605835282509545478),(63,7969822186296669536399),(74,2535548817783202240660741470543901),(75,708186330525489717430808944659),(78,767577836237504231018743455772),(80,846853145309220565352855535686),(83,37783101264017565484982304),(84,1581239),(85,8117414157133615882380),(99,64383048328715367900954771),(107,596756013500238099275251302540),(124,102816686727334),(132,140750441848865),(137,66498926902567639046103180),(143,1085489570014224448),(147,123615100178952994481725446),(148,106115557187614),(151,122608499990561),(153,119861331779735),(157,1825580289944514897476308764278790),(167,9150666051479267647654),(168,105563317608481),(176,133605495619799),(180,936852636879143048),(183,121508719665298),(191,7018560508610361091499881717309471),(193,299598114081900267279946555406),(199,10551929455767118389273),(200,9150449837458353037343),(205,14362001441),(206,105563586043937),(207,1094496767792570446),(212,80273610948643),(215,282270278373146871828672757766),(216,194620672491619),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(233,16242262243),(235,1324114368224616454),(239,1121499123834757255),(246,1035927981128999046),(252,75264598474126657528004790),(254,1094477526070411414),(258,833258850534670476),(260,1044962119492378760),(262,1342130966025822218),(264,40214035515108316061491553486714486843),(268,869297544030822539),(273,1053944578930204810),(277,1121496924475826326),(280,390660774542806199975480254115423709274138),(282,1414190210337841178),(283,123615100291544634567647238),(285,8486502173637977514081),(290,4888645093211399911757838758084780),(296,8855405529915917942896),(297,14362820694),(298,123616834470152191827386402),(304,36272091640008663909163026),(305,11289920815357093109778),(316,837769598330101906),(317,1089973376620331187),(318,1089971177462849682),(319,13023964301730452537376),(320,1089973376620322962),(322,6863017558368784269427),(326,14362787926),(327,239478555724302879372056982676053456799775627191435274),(328,517249969341432039186687935647780430217282),(334,7969808679346279465096),(336,544759813944144032382082695302),(341,16309280983),(347,1153054011530428621),(348,40379722412683193743818834279829553166),(349,14630494286),(350,828762947891413043),(354,8597025012095827361942),(363,11806208973589042167833),(364,11806479223652350337056),(366,126456722890785),(369,9187573055923462529205),(372,16107651130),(373,127008761364663),(374,9187564043225508806808),(382,1121528813333258409),(387,1116998273120780440),(389,1116994424628682904),(390,120409208348827),(410,75263749811297729922900116),(415,12618009843414642122777),(424,75264598447103409892565202),(429,292673577661513987895267728940690815016991),(433,8892384591956231037019),(435,1269899),(446,14794739153262386675778),(449,999917328266371207),(451,136352327729185),(452,100059920646177),(461,12027736546106405347334),(479,128108541304966),(480,8892398125847945208020),(482,1153058410046562505),(484,564567458592767445992035500180),(485,7084391982655930638369),(489,77380403125894094989484174),(491,1153050162769871017),(499,1062972114116157470),(501,517249969260297448407461202620828797698114),(502,132504104640691),(504,8929061863881095512090),(507,129207784546474),(514,77380440032896890051510454),(515,34758831188952601950732314),(516,1094498968963293331),(530,14462751801482010001480),(531,12618117935304398225478),(539,7505328435577908255056601729613842),(540,282280555275775397087943393298),(541,12470512453668838203410),(553,599233709365912283561411625098),(555,133605830647955),(557,846853145309220564801958363154),(562,136355683147854),(563,16617236399593237087901235419493253126),(567,134706416476340),(569,136355885293748),(570,9150562451642387767445),(576,129205234262170),(581,8043600154838469697559),(583,133055739748507),(585,9187505475537819992206),(586,14564253847),(588,134705007132828),(598,122408203798455938494070850),(602,69823509818040105039192202),(603,1020139972515876141560848982041),(611,2434136767347830231678982132613144),(612,1121521666105204940),(621,1080925489730166817),(623,1089973376687218823),(627,1085496717980688557),(631,121510397894811),(635,37783396492986988307603485),(649,123314123386407213708361757),(651,8412557571358731739286),(653,2211030263823540322784191168659484),(657,309521584070553912365539541018),(658,8966117539351138853014),(668,1004422576624476253),(669,999917329071677587),(671,15705358563),(672,16242229475),(673,136355079839911),(674,29319845736435318991872026),(676,277331515939561726010775109666),(677,7932924208294927843466),(686,77682450068309471021678739),(695,9445786927910473031711),(697,8634103149477974409388),(698,37782916774043986778521632),(699,13282160193960348811304),(708,1080992019110232232),(709,8892357584650104938635),(710,9482572292279950385241),(712,8966176092743229816966),(715,12282314921),(716,544759510679549847462585991314),(724,136349643120727),(727,129758144512187),(728,2535581007851665260734022372622370),(729,309521584107429388863228280864),(731,13429734148749316948012),(734,9150611980242568675442),(735,136905372631213),(736,8966081500107618345143),(737,131957301805228),(744,1032515439619671655611281924127),(748,75264524642111064458494120),(750,36574175444400737622622240),(751,9187577545226888609945),(752,117570471193471488694116358),(753,1094503917571219669),(754,131948912058401),(755,309512515282083774287235506198),(756,77380144848956316072935623),(763,9482684926257677164683),(776,13872496542212319518776),(779,27506087995559712257204238),(782,13724918087124272185396),(783,2515308503280075497729613917339700),(784,8276139231400080858977336694308914),(789,1090003059340124272),(790,136355885252788),(792,859166961513258265664530341919),(798,86441553675610017862246425),(799,1085473625686319257),(802,26296202859679909463449614),(808,8412584596254762442899),(819,14351864145614343323654),(820,309521584070576447955929595929),(821,14499438098204019736582),(822,849264650346164774728439889952),(823,1035911484024758359),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,3449143),(828,3514655),(829,3547451),(830,309519165923766794971811274812),(831,3285257),(832,16242172018),(833,544751652587908354480348020884),(836,3350805),(838,3514649),(839,3547417),(840,1058470169796780186),(841,29319808829440772280672285),(842,3416349),(843,128108541165738),(844,3547421),(845,3383583),(848,136905372811497),(849,3547423),(850,14499591230488700059682),(851,106390084357094681826557981),(852,14499591248083033849922),(853,3187043),(854,1094480824873951402),(855,10884029392041627942946),(858,10884029409635961733186),(859,6368939089060312379133258705018920),(861,846779546430816403),(863,33853612532238480413360162),(865,3186995),(866,1153058409979445417),(867,1121523313090437255),(868,2892087),(870,3579078221848289452046),(872,3547447),(873,2434136759790973803798492227059736),(875,3350841),(876,3383611),(877,2810171),(881,13872496542762679066649),(882,80273610948675),(887,3547457),(888,3187015),(889,1085494516071604377),(890,2957667),(891,127558852821175),(892,102814538014750),(893,14942313105852063088706),(894,15052993570294320398402),(895,80273610948638),(897,571983612040409045366091284506),(898,3383631),(899,3481935),(900,8929264587446643253417),(901,3187027),(904,3383639),(906,3449175),(907,3514711),(909,132506453704913),(910,132506990739649),(911,1292583126337929242),(912,123314123386405015691821122),(913,3514715),(915,1121528813870399671),(916,1059731987518848873676346228762),(920,3514721),(921,1089951383434608754),(923,1080944184179867760),(924,8892199941071967682713),(925,9150675030637351862389),(928,1058470170803470504),(931,1121528814071767211),(933,73148535257128932791803927),(934,1090000867430719627),(935,26296350451642499535708185),(936,63475320946320323218677814),(937,3121523),(938,3416435),(939,3449203),(940,1589834447854518322),(943,549957784193497929607120731413282958934050),(944,3579060201952221806617),(947,13651153631026661179442),(948,284755830743754298146871984154),(951,136904701657257),(952,9187568552323835166893),(954,3416445),(955,102266997989527),(959,3383667),(962,684627416971264024),(971,810742502202212376),(979,9445759892569753649305),(980,1026919683100868776),(982,129208119943303),(986,1085495616254468256),(989,132504104689821),(990,810742502202245148),(997,11806208973589243486237),(1006,136353804386393),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,140753663402189),(1021,80273610948686),(1022,11140423695),(1023,986394433817034909),(1025,1121528813870399702),(1027,80273610948704),(1028,7822338331537795268742),(1030,27808651527870649867649038),(1032,684613670324084766),(1034,225331384312115152915699851293),(1035,8929224050653896237191),(1036,133605831188693),(1038,133605831123122),(1040,98967590600828),(1045,12765583798204147130397),(1059,1117010367815032890),(1078,1089973376687194247),(1090,120409074057355),(1104,8043744286519219970071),(1105,65287897906425678936473735),(1106,129758144315565),(1107,1026924631440031901),(1116,981883686357368922),(1124,98967590600800),(1141,8892389114797715054752),(1144,86447125367009238546391127),(1145,16644882552),(1148,1026919682362425483),(1157,1884273),(1158,125359158403281),(1159,2629919),(1160,19647258430245742634549270),(1161,864776896872423488),(1162,1117024659184681049),(1163,240186966904300631986192728086),(1164,1292568830941724704),(1165,1072112597870639041122626953241),(1166,3449209),(1167,3088705),(1168,1094503917638443206),(1169,1026940026482163865),(1170,3088737),(1171,36574286124865180886564896),(1172,710606902247952746125117874198),(1173,2892063),(1174,1589788262728384526),(1175,3088695),(1176,8892389116448995647658),(1177,100617260548153),(1178,37781108803955435071840278),(1179,1040433231030558870),(1180,129758144512043),(1181,129205166981262),(1182,101167351931015),(1183,8855419025868775497821),(1184,8855301932278463569979),(1185,120409073991835),(1186,8523395679932774555783),(1187,2535585955985303143781221217329166),(1188,10551947470165694996494),(1189,86441775180659589822799886),(1190,1094477526070321287),(1191,127558852731015),(1192,1094477525801844870),(1193,7969862735735947444372),(1194,11437526296992653131814),(1195,96722994851716648959221816),(1196,12654903332112488210463),(1197,11806479192865622130736),(1198,136355885252793),(1199,9445849990953801924781),(1200,15839617163),(1201,132506923147403),(1202,10551974489564368805902),(1203,837771247731761298),(1204,2629947),(1205,309514328670813196232205615135),(1206,9445854489604284416153),(1207,19647258394216945615552526),(1208,9445602263284126523516),(1209,75264192587204191636070553),(1210,3121505),(1211,963850593868234838),(1212,65289669010057027776749704),(1213,11437526291493953937430),(1214,29319845686888028321480733),(1215,549711876443407393187007512634),(1216,3383643),(1217,1058470171877130378),(1218,2842939),(1219,3416379),(1220,2580767),(1221,1053962167894270027),(1222,80273610948732),(1223,140753663525069),(1224,594245071879327059109264850984),(1225,15503646890),(1226,601708682971479263127449272524),(1227,3383607),(1228,36574286156372784414244886),(1229,36574286084320138514333728),(1230,2629943),(1231,12886179873),(1232,26297162157928486757777430),(1233,16926990787607296603275286),(1234,2810143),(1235,792354774047119119168543015009),(1236,9187537022178104402101),(1237,2547999),(1238,1292563332980850710),(1239,963870386218524806),(1240,1035948325248360595),(1241,8117553796212875288733),(1242,127005875388566),(1243,1117010367546597430),(1244,2892119),(1245,75263602133733207933354120),(1246,77380440028378443594170535),(1247,1116998272918749241),(1248,14315123807345938333762),(1249,1966110),(1250,16107700288),(1251,1153027620029792429),(1252,127008761258119),(1253,16309330098),(1254,12987052816778924843040),(1255,29319845722916825407553568),(1256,4908939882215370612959100231630934),(1257,986407080079843475),(1258,824241204979908742),(1259,15772115110),(1260,129758144315579),(1261,2580791),(1262,1094504467595583658),(1263,3416411),(1264,599231592306408960330211745824),(1265,1094503917571162290),(1266,1121524408642306150),(1267,12765664863547799822362),(1268,936843840987570318),(1269,132506654916777),(1270,26599578080260235488075790),(1271,85772107784222),(1272,127558852591799),(1273,127005875323022),(1274,1884190),(1275,1916958),(1276,606662256222175263997708968090),(1277,1053928081825734717),(1278,19647110820264355939139598),(1279,16712015902),(1280,15436791894),(1281,134702188167317),(1282,66196252509633430609363084),(1283,981870487116439579),(1284,601707171592830304607492587702),(1285,8191327264458348617875),(1286,130304208887976),(1287,9445849990953869033640),(1288,16108044391),(1289,1035930179346415643),(1290,1121528813937164460),(1291,599234011929273457714457165938),(1292,140753663369417),(1293,9187573055923462799573),(1294,14631010397),(1295,72846304000435343800713352),(1296,129206173802669),(1297,963853889651286094),(1298,1153027619090047129),(1299,1116998273120780461),(1300,37783211921949166198521888),(1301,2332704912893443004169322554933270),(1302,3039543),(1303,1067457028019396764),(1304,130307833036989),(1305,102816753819802),(1306,1058472368820109480),(1307,3121463),(1308,1917024),(1309,792352958149339777467081490464),(1310,1153027619090071709),(1311,119859250315291),(1312,11843327642267988451354),(1313,100616723685511),(1314,136347294523422),(1315,309521584070576447957741568032),(1316,8966135553199758074039),(1317,7969930274887085269127),(1318,4464580488031405129753),(1319,10469908508),(1320,1116998270905163831),(1321,19647221536763092773609498),(1322,6272586602632224104499),(1323,129207784136843),(1324,129207784038539),(1325,1085496718316527785),(1326,16107405340),(1327,15772115086),(1328,1153058409979445449),(1329,864791192133902366),(1330,13651108582383788974135),(1331,8191345281055680061587),(1332,12684992654),(1333,11585073225236054728730),(1334,1103514963975757970),(1335,15436529718),(1336,117570471175457090184601610),(1337,66528306159694),(1338,1032514536947242088814227193882),(1339,117659959230487),(1340,1094495120404332698),(1341,7084252354570109820987),(1342,999917328870465671),(1343,56826413324833400558870668),(1344,134704738697353),(1345,1085473624411054233),(1346,1116998273120706712),(1347,124807925784691),(1348,13872496542762007986201),(1349,8966135551550423122054),(1350,544751652587908352830879244436),(1351,140750441848992),(1352,9445854495102983667924),(1353,1094477526070509718),(1354,1094477526070542490),(1355,119311374540934),(1356,8670834508587825594522),(1357,819754099772031030),(1358,8966135555399117086874),(1359,136900540301345),(1360,999917328870744214),(1361,3579078226246335963158),(1362,999919527894032538),(1363,10551929440923711389721),(1364,1094498968359362743),(1365,133056142303399),(1366,999899733798363233),(1367,1020139972515876141560916090905),(1368,127007620407462),(1369,1292566082363932698),(1370,9482747978299311702166),(1371,16926990841650492131688462),(1372,11806479192865420607517),(1373,136905372786896),(1374,126035128903319903525101618),(1375,29319698144468883111936022),(1376,10551947470165694996502),(1377,9445602263833815261337),(1378,1058472368484491432),(1379,140753663402201),(1380,1090003615873958002),(1381,29319698112917294823981078),(1382,29319698112917294823981070),(1383,10551803340134145040406),(1385,68916704768357243251392650),(1386,12765709902292852490266),(1387,65289927079803932852248712),(1388,29319845736440270149648410),(1389,1117026313418997970),(1390,981886983751221391),(1391,26296202859679909463449626),(1392,26599578134303431016497166),(1393,26599578080272879938953242),(1394,7453250304037310546059),(1395,74962366776000577105117318),(1396,601709589444483044662576472214),(1397,1085494518957400233),(1398,12987052816778052313120),(1399,1540347084392824919),(1400,15705292993),(1401,1085495068511805582),(1402,1544751716363321358),(1403,119861063278730),(1404,11584848044703789326362),(1405,16175055041),(1406,633900564749437275705580118194),(1407,1080986518665691169),(1408,9187564043223428407462),(1409,106115489931417),(1410,37783212025555599678210098),(1411,4612122915974116999197),(1412,999917878962176135),(1413,990912328974688403),(1414,1292580927314640918),(1415,10551929453568162258970),(1416,4503237210804313755287719671758870),(1418,1040455771018903687),(1419,633900564712561804157841391796),(1420,1040455771153162409),(1421,1121523315976364201),(1422,1121529913046130869),(1423,8966176093294126874824),(1424,1044962122311319752),(1425,1121530463808970968),(1426,1099011915513651410),(1427,1711502556964552764),(1428,1121529911972389045),(1429,12765561280205473407007),(1430,15705227350),(1431,11437373169657520209951),(1432,73752592536779443454320793),(1433,1062978719844090060),(1434,710654960923224772907597250582),(1436,13873000950870357991512),(1437,37783211921946417352228890),(1438,16712081630),(1439,1121528814205984976),(1440,105561438035999),(1441,837768498281513018),(1442,134156727279763),(1443,8523395679382683050007),(1444,27808651527870649867649046),(1445,1080993118353596618),(1446,1053959970750283865),(1447,12618009843415447429145),(1448,11409776786),(1449,277331515939597768003812868140),(1450,10588822942266880737311),(1451,277330306866150144393750085666),(1452,710654962694531072836135034905),(1453,1153027620029702304),(1454,9187564043226314358984),(1455,940939006552453628518105317402),(1456,12765709898993713274909),(1457,103366643630131),(1458,3039579),(1459,999917328870269063),(1460,37783175050993312446734415),(1461,931039717331005828323848421448),(1462,1666456664415027250),(1463,1094495670428688586),(1464,1085494518957662409),(1465,1121523315976626377),(1466,1080993112984207494),(1467,140753663525065),(1468,132506722107585),(1469,74962366992199753001500882),(1470,1094504467595583690),(1471,1044962121573015718),(1473,140750441906333),(1474,57128423418805974448898184),(1475,916177787583101432530488442964),(1476,1085496717980950733),(1477,8412584596254762442891),(1478,8523395679382683443335),(1479,37783211944481459865616416),(1480,309521584070553915114117136413),(1481,14020088496554242416693),(1482,1121528814138876077),(1483,999920078253801619),(1484,1819510327235371014),(1485,127008761258150),(1486,136355885252797),(1487,8966180598543021744346),(1488,8523395679932774531207),(1489,8929066404872709161106),(1490,29319845686869884500394006),(1491,1058449279075721355),(1492,63475173277808086433841299),(1493,73148203431966121018425546),(1494,6369280803736230665563365718851643),(1496,125356406571176),(1497,1058452027854921882),(1498,931005871872727186976910737464),(1499,1094477526137757862),(1500,9482743480200128585875),(1501,1026942225773822109),(1502,5050916748228279694518374927663136),(1503,1121529912375124149),(1505,37782916796570231252451357),(1506,8929174493463661822102),(1507,5821668117791996939387748397580320),(1508,15503655095),(1509,1044962122311344342),(1510,1121521666105114777),(1511,136902150979737),(1512,75264561580636860640370904),(1513,1121528812863561843),(1514,1153054011463368891),(1515,11806479192865622130720),(1516,77681896611942965835964563),(1517,11806479192865622065184),(1518,8929070911221921120426),(1519,3579060207452397232153),(1520,131953946189936),(1521,9445854495651665469621),(1522,9187482970185811812533),(1523,134706416558269),(1524,1121528812863414441),(1525,7969817691493806317718),(1526,9187564043226314383574),(1527,633900564306638841349722792102),(1528,1094498968963309715),(1529,5050916748228279694518374927654944),(1531,1067475172176052429),(1532,68916963058805820916039834),(1533,1094478076094898330),(1534,1121529911972421813),(1535,779210707002572936),(1536,118209782292633),(1537,1121529363625943209),(1538,6936754982421794078868),(1539,5030619471559233034823523358998559),(1540,1004423126850265222),(1541,68916963058801972490772634),(1542,37783396492999085485949016),(1543,11437733490063571353655),(1544,14020088512500852293692),(1545,15436611648),(1546,100059182276633),(1547,93696068076206599713513494),(1548,10551929453568162258958),(1549,297140974714950986839901093940),(1550,8966176086144348250251),(1551,8966117537701804040339),(1552,1121529913046376658),(1553,136354006221005),(1554,86441553801713007995387935),(1555,34758831188952601950634006),(1556,851282596369686674),(1557,9445818447611649433760),(1558,1085497268072095913),(1559,1094477525197996179),(1560,8966117539901095518355),(1561,633900260636207286206967578776),(1562,1670883296013762582),(1563,9445854489054595588249),(1564,12618090910408166268950),(1565,1116998272919207993),(1566,309521584070535900715876286496),(1567,1094478076094685318),(1568,27808651527886044909617183),(1569,16926990841650492131713038),(1570,75264561580636860640370888),(1571,134706416525492),(1572,70428120319816605694771338),(1573,15436562490),(1574,12349530278),(1575,1360011),(1576,116009685147786),(1577,1022419931227078791),(1578,127558852821161),(1579,15704965174),(1580,140750441906209),(1581,1925259),(1582,309521584070535900715809177632),(1583,1360007),(1584,7969822188495894134932),(1585,103366643654795),(1586,16108044367),(1587,86446239720617418101612566),(1588,129205167079578),(1589,1094503917571096746),(1590,14020088505352482938909),(1591,128655344107686),(1592,8671010157771130781831),(1593,102816485294234),(1594,1153027618821636249),(1595,13651153631026661310546),(1596,8228117154419027738777),(1597,15975290227836303171598),(1598,16107618358),(1599,1099011912359174291),(1600,1121529913448865973),(1601,7121294492848293650486),(1602,12987052816778924777545),(1603,73450914551760238665187532),(1604,601707171482019217629267410998),(1605,1121529913046163637),(1606,15503540393),(1607,7121294495598012334134),(1608,103366643761299),(1609,869296444452053046),(1610,10551947455322220896270),(1611,9445854468161525776541),(1612,1121523865061097589),(1613,8191327264457341853834),(1614,571996609764109550677930729494),(1615,9445849990953869033645),(1616,11409670183),(1619,98416425255046),(1620,8966135548799832473746),(1621,8486502191235264069766),(1622,999917878961627271),(1623,1094498968963571890),(1624,73450582456316567458594962),(1625,1089973926375932043),(1626,69823878784448976383066262),(1627,127005942538390),(1628,80273879416966),(1629,8117432186925086769185),(1630,6272586602631016144947),(1631,1040450824424702118),(1632,12765561280206010277919),(1633,4503239691824098032424754027577386),(1634,111829918476942290041921591),(1635,129204025663563),(1636,9187564038826791084185),(1637,11437499272096421175334),(1638,1049460773398061206),(1639,1445686270402904102),(1640,98967590600734),(1641,127008760782983),(1643,8523395679932774949014),(1644,15436890285),(1645,37783396411922745173434393),(1646,129207784399021),(1648,140750441906329),(1649,102265051004955),(1650,1080966175620202523),(1651,864776898751496253),(1652,12617969311018801094687),(1653,936861433173614728),(1654,1116998272918429726),(1655,131953609793590),(1656,925792),(1657,1966176),(1658,12987070831177165439005),(1659,12617998506),(1660,12617998509),(1661,12549627934),(1662,1121502422637977753),(1663,864790096045736000),(1664,100617260572807),(1665,1117026313418776754),(1666,36574286124867380379582496),(1667,1153054011463368876),(1668,36574286124867380446691360),(1669,102816283992218),(1670,1116998273120755879),(1671,1040455773099180166),(1672,1094503917571063974),(1673,1094503917638443174),(1675,12416532649),(1676,995415378779332754),(1677,102815948292238),(1678,12416524427),(1680,9150566928848098377817),(1681,1094501167717859475),(1682,8634076146023963771018),(1683,12885540897),(1684,118209782366343),(1685,86447051503473951885164656),(1686,64684246315537051739750414),(1687,1392779),(1688,10469859356),(1689,1058470171877269642),(1690,129207784521915),(1692,1053900593833893959),(1693,127008962789590),(1694,129205167136937),(1695,136902151053472),(1696,9445818460805386305702),(1697,15503999111),(1698,1384583),(1699,6383294111765815738503),(1700,126456052400296),(1701,1392786),(1702,9799065630),(1703,36574249186331140179812377),(1704,1237127),(1705,824242854582894678),(1706,140753663484105),(1707,869298643206905886),(1708,132506923581613),(1709,1121502422503882782),(1710,66497856869815823421882521),(1711,8191345281055142944907),(1712,8670969634721742692491),(1713,129208119345182),(1714,129758144512139),(1715,2028471242300489109506482273075206),(1716,12987016787981905813536),(1717,7969898749689559433364),(1718,7969898769480768733332),(1719,136905372827879),(1720,8412584594056007590023),(1722,26125345419253054536899987026500122338348511674374),(1723,119853277749278),(1724,1094503917571219657),(1725,132506655146153),(1726,9150449853955188408377),(1727,14020088509750865256508),(1728,15637749902),(1729,8523413693229423755432),(1730,950361788171845811),(1731,309512818472836928721450778650),(1732,1153046312129896601),(1733,999914576467411037),(1735,65288746582760457151651976),(1736,119311374590104),(1737,132504104698040),(1738,85770228736031),(1739,1117026313418735794),(1741,102265051635847),(1742,37783211921949165929889821),(1743,981890278393331745),(1744,77380402909694921509544088),(1745,8892199938322920087606),(1746,130305752514731),(1747,1121528813870096568),(1748,11843354684208932642848),(1749,475405548486222123813044486174),(1751,119860794843274),(1752,1121521664494346412),(1753,1058465771280498856),(1754,9150666030035837517881),(1755,17181843685),(1756,126452159406151),(1759,8966176069101918019757),(1760,1153058409375310005),(1761,1324114368224616471),(1762,9445854489602136907926),(1763,1062978719844090065),(1764,1080993118353195178),(1765,1026919682631073934),(1766,1116991675178483832),(1767,103372086783084842814472214),(1768,78074721927201),(1769,1153054011328569487),(1770,15772123323),(1772,981870491076845706),(1773,15772000422),(1774,8117553797862142460051),(1775,1026926830597660840),(1776,968375087236792473),(1777,9445818462457674096811),(1778,9150679559526753444023),(1779,68725718106141),(1780,17181663447),(1781,124806650757288),(1782,8412557571359201657000),(1783,1026919682631073959),(1784,9150566931049000927325),(1785,9150404784419448447030),(1786,1094495120471548039),(1787,1153027619828211773),(1788,8670969634171383144587),(1789,11409866887),(1790,1094478076094898346),(1791,1094477526137757831),(1792,68915671629080378624761991),(1793,85222285762590),(1794,68916963067816319242567830),(1796,35063091916325800731099158),(1797,15771943051),(1798,68916815340722098231640220),(1799,64986552030363692074877062),(1800,127005942538418),(1801,999919524135018579),(1802,299616551934913580619228512281),(1803,13688047119174080364604),(1804,309521584070576447957808676896),(1805,127001244287006),(1806,16309420062),(1807,1121528813870317752),(1808,15772000271),(1809,1153027619090071694),(1810,129208119943337),(1811,11437499272096421175318),(1812,1022419932166848682),(1813,1121521114201645228),(1814,1094495120404078731),(1815,1053941280395296874),(1816,100616656593046),(1817,103366643785875),(1818,1026919682631098536),(1819,8043618171432042995739),(1821,122609975640142),(1822,98967590600782),(1823,828762948898177171),(1824,981870484633411611),(1825,3039519),(1826,633900564712543781512793440455),(1827,136355548954703),(1828,352295),(1829,9187568552323835429075),(1830,1035926881885814886),(1831,1053944578930172039),(1832,119857236893723),(1833,8117288054694580748427),(1834,963872585039691799),(1835,8966144560948835467414),(1836,11437373169657520111647),(1837,96718677800160054364004384),(1838,10588822941716789379103),(1839,136128400686889749762659555718424179056646),(1840,11806208974138932191257),(1841,7932928700348475007112),(1842,85772107784223),(1843,564565645203929936007949082760),(1844,968367938397724810),(1845,65894279435249244284600468),(1846,29319845736435318991872029),(1847,1099011913835569335),(1848,1157543865919889555),(1850,129207784652987),(1851,1089973376754573481),(1852,8855270421928506237040),(1855,1121530463808970936),(1856,122408351372412926619615298),(1857,131957167767739),(1858,123617129618052973334986786),(1859,1153054011328897223),(1860,1117024664487215287),(1861,123315045737123898500644930),(1862,1966314),(1863,8965959894120512446615),(1864,16644915320),(1865,6936696433977169445003),(1866,15772434571),(1867,1040455773099180175),(1868,1153054011261845673),(1869,12282085511),(1870,1417355),(1871,1121529913650503849),(1873,10552181678238582693913),(1874,990912328639266843),(1875,12349530247),(1876,1085496717511073962),(1877,8966135553199758000274),(1878,1292624905967648790),(1879,128655746220065),(1880,64987511238522682488291475),(1881,11806461178467179749408),(1882,16242262130),(1883,1359887),(1884,1153027619626918041),(1885,37781108803954885181751310),(1886,1053928081825964123),(1887,11437274089915626496022),(1889,1117012562409168989),(1892,102265050898493),(1893,1917052),(1895,15369650290),(1896,188022327369750),(1897,319503),(1898,85767141990461),(1900,73148683074335284833992909),(1901,102815813828687),(1902,14955417426364607916704153666395979791),(1903,12986944725439192760335),(1907,1121528813870096557),(1908,3579060206902842753046),(1909,15705047104),(1910,10552181672741024563231),(1911,1966187),(1912,1004408832326566061),(1913,119853277749326),(1914,136904701427881),(1915,1040453574210543751),(1916,77380440032884794013974680),(1917,12550774926),(1918,128653061644312),(1919,15704719384),(1921,633900564306647844700552495256),(1922,12654858277971051143182),(1925,1062978719373934731),(1926,828762946549137542),(1927,8412544060560386654376),(1928,309512515282083774287235506190),(1929,206716307021912),(1930,11806956639297712128032),(1931,11843201539279130247199),(1932,8117414164280642871450),(1933,119857237680263),(1934,9445854480806043885734),(1935,1103507265045233832),(1937,8043618185727237677083),(1938,963870385950048399),(1939,8117490718327281238164),(1940,9187564038827596390553),(1941,66196547657538609962229900),(1942,986374640459890766),(1943,42885316059195),(1945,127005875159091),(1946,1153054011530363053),(1947,981834201152593979),(1948,842259452384034912),(1949,52780920709179),(1950,7084207328474138681377),(1951,127008761127081),(1952,9445854495651665453209),(1953,132506923557069),(1956,779210707002663047),(1957,6973711527561803710492),(1958,1085480220876841096),(1959,100617461899402),(1960,74960116241692341310070841),(1961,8671005640420426506267),(1962,1080962878159519856),(1963,111829881506892948957519927),(1964,1153054011463368893),(1965,1053962166686457949),(1966,94909605356646480700850202),(1967,9003105606937009922230),(1968,9003105606937009897652),(1969,9187577549626411516057),(1970,129207784415405),(1971,1396214294466838550),(1972,1035927976699158551),(1973,990912328102002771),(1974,15704997946),(1975,1085495066498539680),(1976,131954280882240),(1977,16108044384),(1978,6862891410292029530143),(1979,10551803340134145040398),(1980,1004408831118409881),(1981,73450656238788712510881960),(1982,133605830926517),(1983,1117012018962522312),(1984,10469998625),(1985,132504104665241),(1986,122608500015257),(1987,10551974491763392094230),(1988,1080990364205138054),(1989,122608499892377),(1990,828762948696744074),(1991,77378373727303420219727902),(1992,871582330290318916059782643791),(1993,9445854495652940890293),(1994,83569393803297),(1995,9150422813660022513722),(1996,85772108308513),(1997,1116976276981882958),(1998,122608499925149),(1999,1094503917571096749),(2000,1116976278793887833),(2001,122601586999374),(2002,9150589446846235230297),(2003,8966176086696251818199),(2004,85768417288270),(2005,7896035226496384827538),(2006,136902151053469),(2008,106115221528733),(2009,132504104665245),(2010,132504104698016),(2011,8043649714780571410522),(2012,132504104698013),(2013,77380440028388891773452456),(2015,8276094665860160089353458796740640),(2016,981886981669904411),(2017,140750441783453),(2018,6936818045460759527558),(2019,1116976274834137118),(2020,1085496168560468137),(2021,56826413324833400894414988),(2022,16711688345),(2023,864793391425626142),(2024,981886983817388059),(2025,131953878229050),(2026,309521584070576445756839034909),(2027,10201391128),(2028,869298094524833945),(2029,869297544769020057),(2030,8855401009271242760281),(2031,1884256),(2032,11585046203638290464813),(2033,15704752156),(2034,1392655),(2035,9150454359204419666040),(2036,7121294487350735511648),(2037,188030850195478),(2038,69823878815973622005727400),(2039,9150666051479267885225),(2040,842273747645841542),(2041,119858848432296),(2042,16108011616),(2043,1966310),(2044,963868736749756550),(2045,8966158060200966676649),(2046,2398346975798534291481),(2048,16644964472),(2049,1153027620029595805),(2050,8892393622248183554218),(2051,136905372786893),(2052,117656066662489),(2053,12987070831177367224352),(2054,1089998117779382438),(2056,1094501715326230675),(2057,1094503917570711699),(2058,1094492921246458006),(2059,8486484127351483146333),(2061,15772000398),(2062,1153027619828375709),(2063,106392556112710869382070304),(2064,11584825526706189361181),(2065,309519768837001462063827255318),(2066,1917158),(2067,1884284),(2068,1414234198319259698),(2069,9150548929847785488473),(2070,1117024663345430617),(2071,7932964726946336424000),(2072,15705260122),(2073,6789108968389319221384),(2074,9445602255036648521824),(2076,549708853132626086393535012953),(2077,633900562867603635371987148896),(2078,9187564022331163779168),(2079,129207784661131),(2080,6936682921528952782988),(2081,1058448729051447443),(2082,1035933474257379361),(2083,6789163013784072274067),(2084,7084207325725359611937),(2085,12986944727088460570656),(2086,8966144543904526303386),(2087,119859653066785),(2088,15436824666),(2089,8670811988389457379462),(2090,16108044394),(2091,16107913306),(2092,15348200029416728420384),(2093,1117026308049682566),(2095,16242229362),(2096,37783211921949166131413024),(2097,1121514516997619865),(2098,1094495120403849351),(2099,8966176068549947244678),(2100,9445737374569603473532),(2101,16107143247),(2102,1966204),(2103,837722861367410721),(2104,16711925953),(2105,105565598990369),(2106,1892487),(2107,102814874558598),(2108,1022419930287661190),(2109,916113412467674390415538610231),(2110,7969822195093433688212),(2111,127008761372807),(2112,842259452384034894),(2113,869297543762387097),(2114,102815814008966),(2115,8154397733216500940936),(2116,71636972226331059042861204),(2117,11806758473767282212896),(2118,129207449002171),(2120,16241279009),(2121,8966176092744169758924),(2123,16242311282),(2124,37887237359087562859652910133361606792),(2125,1288114707659669518),(2126,564567456969314350419252707464),(2127,129206643695786),(2129,123616354638624696568184866),(2130,12765709902292852555850),(2131,846824134927031085112714854422),(2132,12550774923),(2133,842273747041968275),(2136,864740062561566745),(2137,127008761233591),(2138,113643639274792352479641625),(2139,1004420377198420115),(2140,26297162157915291007500302),(2141,8560036900521772703815),(2142,284752505349182113926925770781),(2143,1400667868462891030),(2145,121510666264714),(2146,1058471268838604942),(2147,10588949044705781800982),(2148,9187505471138766872729),(2149,8929070911222122463402),(2150,9445854496201488539832),(2151,77380440032882043422941354),(2152,12349530281),(2153,16711606441),(2154,1044962122311319761),(2155,1116998272918601785),(2156,12618117929806504124441),(2157,9150666051479267885222),(2158,16309420259),(2159,1032515441575152628214060523546),(2160,10551929459065653248025),(2161,616563963369134864528970277043),(2162,133604757184693),(2163,122608500048056),(2164,284752808613717738307371589654),(2167,114359947960455),(2169,66496823744058005826723980),(2171,12953542829),(2173,77380439978847096849219753),(2174,1121528813870080173),(2175,8966135555948537143477),(2177,1089987120515678387),(2178,73147797454957368390795418),(2179,11806974655895244832800),(2182,8855419042361449373723),(2183,9445849961813185921081),(2185,37783174879836731571675161),(2186,284752808613717738307371589657),(2188,1558361475654434842),(2189,581900735427187532824346599578),(2190,12617969311018599497743),(2193,1090000317071188137),(2194,2398324455051618361358),(2195,8043613682685285965914),(2196,15237447501882203758617),(2197,936854835633946760),(2198,26297162157928485549760526),(2199,126454038577185),(2201,12886147105),(2203,1080981568514555993),(2204,14630494238),(2206,102814740209757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aac09c82111181 0x297c62d8c9b10ae 0x6240c28071049e 0x23fc2aa87e52122) (w 0x3ad4340889b0b92 0x297c10583f08423 0x1c40c083f1849a 0x1cca0c0c7e52122)) (q (w 0x23045dd844b1ac2 0x238c09581390f8a 0x441463447338d02 0x61c3998857043a) (w 0x1294250839d0302 0x424477b821101aa 0x22bc75a87e50d02 0x17b4332418191e2))) (q (q (w 0x427c87b82410ac6 0x285c12483f70cba 0x3ad43408dd5043a 0x1f1488d88c08423) (w 0x84442b812b0272 0x1e7c49184cf09a2 0x4244471818712ca 0x20ec75a87e50d02)) (q (w 0x8460c088f1115e 0x1cd448386ef134d 0x172420788ff0a6a 0x23fc3408ac92122) (w 0x12a4108889b0b92 0x24120c0ceb50302 0x1a044838b3d134e 0x226c2e488ff0423)))) (q (q (q (w 0x3ad40c0869b0dce 0x27443a581888303 0x230437389e10d36 0x241c09c8957065e) (w 0x21c43f29091008a 0x1c45e482c70152 0x215c109820b049e 0x6040f38249043a)) (q (w 0x11682f90971d6a 0x8420c0c40b15c5 0x8460c3869b0dce 0x8421f8d09107e1) (w 0x172447f83f100e2 0x114092889b1d6a 0x116a022c7e52122 0x11446842118e1e))) (q (q (w 0x41d41d289f0808b 0x1a0610e899287e3 0x218c853813915e9 0x44cc49689cc8e67) (w 0x21cc280850510ca 0x38446878e2b0b42 0x152c430821301aa 0x3a405880b503ce)) (q (w 0x264c10f87d10fea 0x21823a5c0a9136a 0x1cca3cfc0a92162 0x21043a5879f13c6) (w 0x79c2a580d50d02 0x3a43c587d1016a 0x26d44c9821f0fea 0x79c12780710152))))) (q (q (q (q (w 0x17b2399c9b51aa2 0x17244378245023e 0x2c64103885f0b3a 0x92414982130f52) (w 0x79c43487331792 0x2a4775811f8152 0x70c0748a84848b 0x612111c0a90446)) (q (w 0x17243ce47339aea 0x2eb23cfc78f0e97 0x1f16022860d0892 0x2a47ac8da11a0d) (w 0x20ee12c8e108fcb 0x215e29e8b89190d 0x19ec6658e490621 0x112434c25d0da2))) (q (q (w 0x142c6c348719a22 0x141c28489c09137 0x23067ca8794915f 0x1e62468ccaf0089) (w 0x325c3cb48e39fae 0x23c63308fad1f86 0x223a2e8c5d10089 0x396247fc7d5159a)) (q (w 0x37441c4905858e 0x3746e749078f3a 0x154c78f492d8f2a 0x182e30580448aa7) (w 0x1124abcb350309 0x390c0c549a7973e 0x62e07381391eae 0x30624e8c3bd0ad9)))) (q (q (q (w 0x15fc4e849ad935a 0x2056219881493a3 0x3d624f0c12b0f8d 0x17b23dac36f0f6a) (w 0x25842d78daf0ac6 0x172474889011442 0x227419182410492 0x285e2e4889c92c3)) (q (w 0xa0c32c82330d7d 0x7dc48483550a1e 0x1dd4373908b06be 0x3cd4193869d0d36) (w 0x250c6ea81871186 0x285c480824d00e2 0x206c47288730322 0x4943f387c7043a))) (q (q (w 0x3f9c71288f2942f 0x306250bca171baa 0x32d40c888b11cba 0x329c41e91030fce) (w 0x27740ea802b03ce 0xd244b080590492 0x37347f38a210482 0x31cc19188f311ce)) (q (w 0x1c410e832504b2 0x323447948e794be 0x234a473c21d11ce 0x198c6f881910a8a) (w 0x41dc4618a171212 0x2274092807b1286 0x400447387e7043a 0x1124b0ce910323)))))) (q (q (q (q (q (w 0x348c0224a17985e 0x2b262c685309557 0x30dc67f8d591389 0x12cc439878b1f26) (w 0xaac430865b0962 0x447460c4acd8a7a 0x1cd439586a30e22 0x244c2984ad181ce)) (q (w 0x304a57ac85f15a2 0x209457a84a9159a 0x2b36155886510c2 0x2b3457ac11f1825) (w 0x2c4e57a8eea959b 0x1f444cf8acd1dd5 0x277c3ba8b5e959b 0x2cd610f8f4e9633))) (q (q (w 0x1c474b8ead1831 0x23043c54b3781ce 0x65c6ad8f8e96bf 0x3e647ce8fad11e2) (w 0x74a478c18d0cb6 0x2e065ae8d6f0b76 0x20a442291130f65 0x2e7e3ea889f0f1e)) (q (w 0x2ebe09c832f0625 0x2c925e0c3471bd5 0x37525facb7b0c4e 0x3da41594c2f864e) (w 0x410c5008259106a 0x6cc1868b0b18d2 0xac52c81d507be 0x14146ea8a5f0492)))) (q (q (q (w 0xfdc81385ad0cb2 0x1b3c2a085af1a6a 0x23b4617821d0ef6 0x419a585c5cf0b9a) (w 0xfdc52c83df061a 0x297c0158dd51a6a 0x23ca52cc21d0492 0x20d434b8955142a)) (q (w 0x3fdc6348a9504b2 0x2964714824903aa 0x17342e788ed043a 0x18c7378d48985f) (w 0x2d4405c83550392 0x37541ab8c2f20ee 0x8741248a5f0056 0x30be2e685cf11da))) (q (q (w 0x6e44a890ab1265 0x258c6a4899f1476 0x71c1208349047e 0x9240158a59185e) (w 0x1bb47fb8dd514be 0x23b410e83570d9e 0x8fe58585cd0b9e 0x7dc12e82c90d6d)) (q (w 0x151428590269267 0x99c7a98fdf1477 0x3fdc45d8f351c9a 0x6cc0ec85cd11da) (w 0x296632d85cf03ca 0x62420a840f157d 0x36c2598abf9252 0x150413a822a9617))))) (q (q (q (q (w 0x39346ac85bb193e 0x2c2c3cc80e91e9e 0x29644d88a011fbe 0x17344768ff70cb6) (w 0x6cc0ec80a910d6 0x23ca0ecc5cf03ca 0x7940ec823b167a 0xbbc86841d99fee)) (q (w 0x376c7a78e4d0457 0x1e642e688ed03b2 0x173c5008fdf1616 0x17342e788ed18b6) (w 0x21ae03c8ae483b3 0x3e4a476c9dd0089 0x3bcc68449dd8a7a 0x276c18b4a5988ca))) (q (q (w 0x11947d48d0893b7 0x204640887e695cb 0x112224c4490089 0x9b4022426984d2) (w 0x9be137804484db 0x112312c6250089 0x181c02246278c4e 0x181630280448c0f)) (q (w 0x112304c6090089 0x2544022453d8a7a 0x74e2f981d292a3 0x112300c6010089) (w 0x17fc02246038c06 0x9f62f9827c8bff 0x11222ac5f308a9 0x110c022443f887e)))) (q (q (q (w 0x111e22380448887 0x112227c44f0089 0x17cc140444d889a 0x9ce13980448503) (w 0x11213dc5f304f5 0x9dc02246238c46 0x9d613a804484ef 0x1d324dec9bd0089)) (q (w 0x29e4022474d8be6 0x29b62f98a6c94f3 0x2a422a0c5f30a81 0x2aa40224a918be6) (w 0x2a7654e80449553 0x11256dcadb0089 0x2ca40224a939526 0x2dee5bd80449653))) (q (q (w 0x11250dca1b0089 0x206402249219242 0x207640e80449033 0x1125e8c5f317a1) (w 0x2eb40224b7d96fa 0x2eae2f98baa975b 0x1121e2c5f30789 0x2f8c0224c1f983e)) (q (w 0x178e2f1804497c7 0x112617cc310089 0x10140224c319962 0x321e6458044880b) (w 0x112645c5f31965 0x17cc5f34c899912 0x123e2f9848e97cf 0x11263fcc7f0089))))))) (q (q (q (q (q (q (w 0x340c0224c979af2 0x327e6f280449937 0x112651cd970089 0x37d40224b1f963e) (w 0x18ae2f9862a994b 0x1cea657cdff0089 0x37f4022473b8be6 0x2ede5db80449963)) (q (w 0x112601c5f31805 0x2ff40224cb39cde 0x32a6654804497fb 0x11266ace2d0089) (w 0x395c0224cdf9b7e 0x311e2f98c469a07 0x1125a2cb450089 0x3aac0224b1d963a))) (q (q (w 0x31ae63580449a23 0x11268ace9f0089 0x3874022405380a6 0x348e7af80449a3f) (w 0x11269bcf610089 0x3e7c0224d5b9efa 0x2ed62f98bb49ae7 0x3b62592cb250089)) (q (w 0x17cc73b4d758be6 0x2fc65f880449af3 0x2f1240bc5f3102d 0x416c0224bc58be6) (w 0x2b9e57380449b0f 0x112384c5f30e11 0x584022445788ae 0x30fe61f804482c3)))) (q (q (q (w 0x112504ca090089 0x41340224b6f96de 0x26564ca80449b1b 0x392a232c5f308c9) (w 0x17cc3b84d978be6 0x2a5654a80448ee3 0x112229c5f308a5 0x17cc8654d999ef6)) (q (w 0x2f762f98bdc9b43 0x40325dfcbbf0089 0x17cc2374dad8be6 0x36be87f804488df) (w 0x1126ddc5f32245 0x344c0224dbd9d1e 0x320664080449a27 0x1125fdcbfb0089))) (q (q (w 0x67c0224dbfa1ca 0xb8e1718044833f 0x1120fcc1f90089 0x7f40224dcfa1be) (w 0x2e8e2f98ba283fb 0x112574cae90089 0x253402242b98572 0x272e4e58044929b)) (q (w 0x1126ebce450089 0x3fec0224c219842 0x37c67d380449bcb 0x11258bcb170089) (w 0x17cc7ae4df59f26 0xaae15580449bfb 0x1122e0c5c10089 0x17cc6224dff9f76))))) (q (q (q (q (w 0x1ab63568044988b 0x112204c4090089 0x15740224e07a026 0x387684980448abb) (w 0x137a436c5f310d9 0x419c02244df8be6 0x2a2e54580449c5b 0x11260ecc1d0089)) (q (w 0x405402245258a4a 0x390e80880449c73 0x112722c5f32205 0x2ee40224a499492) (w 0xd461a880449773 0x112725d0650089 0x278c02245918b22 0x215e42b804493c7))) (q (q (w 0x112496c5f31259 0x2b340224e579e82 0x2e062f98b80959b 0x112737d0dd0089) (w 0x27740224bf597ea 0x27762f98a58808b 0xafa2f9c5f315c9 0x7340e4829f0aa6)) (q (w 0x25064a0885494b3 0x364a502c1a11409 0x198c3da4ae59b4e 0x39ce2248d248f6b) (w 0x39de10e8ba31c59 0x128c1d383bf1d0d 0x2e461688b90877f 0x93a350c6a11d19)))) (q (q (q (w 0x247485a4e7b83ce 0x143c6988ebc9cfb 0x2ac0a981789d0f 0x1f040c987e082a7) (w 0x3a7e2d686549d1f 0x78e1d181e30ad9 0x1952750c1930f99 0x146e3078c110a36)) (q (w 0x209433082ff06d9 0x3aae0cb81990f0e 0x3ab632a82330ce9 0x20ba75ac18d179d) (w 0x3832750c7ab1d42 0x38367c58b5b18f2 0x11e61c284790791 0xda4760c3891049))) (q (q (w 0x3b16750818d02da 0x3b14763c0250245 0x6340438ecd831a 0x3b6638d8c7c9daf) (w 0x3b864198ea1019a 0x15405880290fd9 0x3b8484c81190053 0x3a840c688331d9a)) (q (w 0x6347634ecd9dae 0x63476280909d8f 0x5f2762cec71d9a 0x20cc17d8c83213a) (w 0x4540878ea1031a 0x3a847608c9300d6 0x324c7604ec79d8a 0x3b367628ea100d6)))))) (q (q (q (q (q (w 0x320c043802902e5 0x414750818d05f6 0xa67628ecd1d82 0x46c0668ed90121) (w 0x20cc7638ecd0052 0x1ba014cea1031a 0x30c1c587ed00ae 0x6344198173019a)) (q (w 0x320c760406f9d42 0x1be750806f1d8b 0x32c820834b1d81 0x1be750806f1536) (w 0x3b1e30484770c59 0x1d8c388898102fe 0x1d4414689b70c6e 0x45c17a85050942))) (q (q (w 0xda40be882d058e 0x2e409f80b71906 0x1fb441280c30162 0x1bc02a87cd0712) (w 0x3a8441f818d107a 0x1f401c80370076 0x3ad4760406f8052 0xa6c182406f80de)) (q (w 0xe47628ea082ff 0x42c1b443058052 0xc140c68389104a 0x249431b47518052) (w 0x128420c89b70a5e 0x37cc08e82c7011a 0x1bc41f8025091e 0x20bc3e68eab107a)))) (q (q (q (w 0x3a840b987510a0a 0x259a247c18d060a 0x20643049079016e 0x2341fd838b08ee) (w 0x2496750818d1066 0x24944a9847909ad 0x3a840b9883309de 0xdc2478161031a)) (q (w 0x20bc3e68eab00de 0xe244128305031a 0xec4198ea11776 0xf22037c7510052) (w 0x1bc036806b1926 0x2094750818d1066 0xda2037c7510712 0xda223cc18d0222))) (q (q (w 0x1bc0be806b1926 0xc141c4882508f2 0xa6750818d0052 0x3ae451e8c751535) (w 0xa432d8ea1031a 0x1812037cec10053 0x30543c34305885a 0x14f4741406f80de)) (q (w 0x40c42868fe28713 0x123e0928f6a88f3 0x1f9c42c90bd0f8d 0x1db431c8e908ea3) (w 0x71c1078d48924b 0x18d448f835c982b 0x435c44e885f123f 0x247e168891e9927))))) (q (q (q (q (w 0xccc2dac5b50cb1 0xe6c38086a90d4a 0x7d60fa83af0046 0xebe1578dc30559) (w 0x370e17a82fb0015 0x32fa750cc7519a1 0x2bc30543bd877a 0x11ec1528a0301a6)) (q (w 0x115c0598d0281a7 0x20d2152cc3111a2 0x1fb46fc88370b96 0x2a942648ca5132a) (w 0x234413b84490556 0x22a2e5c833054a 0x35403884a7004e 0x1f340378185030e))) (q (q (w 0x12a4298872b0d36 0x32241fd8403194a 0x4940a281490a4e 0xaac0378adb0b96) (w 0x141441982a50892 0x3292201c82f1032 0x13f40a48c89004a 0xaac41982a50806)) (q (w 0x173c41a44038892 0x100c29e8a6e8b97 0x100c2e688368807 0x26940c344039052) (w 0x19cc38580730142 0x39437e89c1046e 0x144441f40a181c2 0x2bb429a83e90142)))) (q (q (q (w 0x209c3f58831139a 0x100c14684dd00de 0x15c41c08b1e8143 0x2c94306863315b6) (w 0x1c4448e8483085a 0x26dc050872b0e5e 0xa3429e8803107a 0xb1c5eb40a18806)) (q (w 0x20e405085ca81c3 0x28641788230b92 0x20745928d590aa5 0x2e242bd838b0886) (w 0x21c4490820319de 0xe341ca88350a7a 0x100c14688330142 0x37cc3a18b6a8143))) (q (q (w 0x20f441388311d02 0xa5c056827c8407 0x9ea14bc32102ee 0x387c7e9481d852a) (w 0xb1c6be8c4b108a 0x269615982b104ba 0x41ea2f9c5f31139 0x36b45d84a039c2e)) (q (w 0x2dae1778adb83ce 0x10644f285f11205 0x30c60e98d7a93cb 0x153469d4ca594b6) (w 0x28e42588e90997f 0x135c803838a99df 0x288e511888e89af 0x3a5a56dccbf15b5)))))))) (q (q (q (q (q (q (q (w 0x924127821d03a6 0x1b2636485349a77 0x37ce3d681b91a65 0x1c5c39885311259) (w 0x37e676188d2925b 0xbc41738e2b1fd9 0x36841b44cbf997e 0x3a1c7654e178152)) (q (w 0x27ec2e68ed49d0f 0x2d745f68bd293f7 0xe042bf8a9097db 0x3b2453d88749d2f) (w 0x36a66d48eb294f7 0x224a755c5cf1125 0x224a470c8e10b92 0x15342d788dd0b9a))) (q (q (w 0x361476748938aa2 0xc424e5c1d11396 0x2af44c388dd1272 0x1cec12e8ccb0d96) (w 0x1bdc4198f511396 0x3aac46c856b03aa 0x15442a7854d0cbe 0x33fc449884f065e)) (q (w 0x7440e781cb1042 0x12c42ee41cb9b6e 0x3d443641cf85a2 0x72e0e588e083a3) (w 0x72c47086631b6d 0x35484d8e028397 0x4124403454d80e2 0x2b0409c871e8a9f)))) (q (q (q (w 0x1c7e0d08e528aa3 0x2102419d0091211 0x1212427ca7b1d92 0xb3c811486d92b2) (w 0x1f3c0cb87889127 0x29ac4c284e491b3 0xb1c15f48dd8272 0x154034808691c3)) (q (w 0x24e60e589230346 0x1a449c90992255 0x41c087810d1246 0xc07b81a301f6) (w 0xdc2034c1cb0152 0xe407b41078cb6 0x2e2a086c0a90006 0x11540b049398396))) (q (q (w 0x43449c8e9292b3 0x2a400180f70346 0x48c0338dc2821b 0xc07b81a3021a) (w 0x19e0e580690152 0x4147d88b030015 0xc07b80670196 0x21a086c1cb0152)) (q (w 0x40c086816d00f2 0xc07b81a300ce 0x370c83e40678152 0x68c1a6893902ca) (w 0x42c043410d8396 0x13c02a81a31fb2 0x3dc0348067021a 0x2ec2001c0a90006))))) (q (q (q (q (w 0x13e0e58663144a 0x18d431c860f1065 0xe141ec8baa80cf 0x16e4331898e80d3) (w 0x42e0e5838a81ef 0x2b4a086c1cb1245 0x72c5bd438b8396 0x360e5800c9247)) (q (w 0x1a005c1cb0015 0x72c5e840078396 0x13260e584c8930b 0x2eea486c1cb1219) (w 0x72c5e6498f8396 0x29ee0e58bf89397 0x32d23d4c1cb0f51 0x72c5d84ad38396))) (q (q (w 0x2e2e0e58dec96f7 0x377a5d5c1cb1c01 0x72c7024bb18396 0x2f360e58d029777) (w 0x16f25e8c1cb1c69 0x72c78745bd8396 0x302e0e58c0a97f3 0x23e22c5c1cb0b15)) (q (w 0x72c6c648f98396 0x26560e58994996b 0x432267fc1cb2189 0x72c38d4d038396) (w 0x36160e5909c8e37 0x36626c6c1cb1b95 0x72c06b4d998396 0x36c60e58db081af)))) (q (q (q (w 0x229a6dbc1cb2131 0x72c47548a78396 0xf260e583c891d7 0x15ca249c1cb0925) (w 0x72c6f745738396 0x35c60e58d709b97 0xf5a28bc1cb0a2d 0x72c62243d78396)) (q (w 0x377e0e58e1c988b 0x17623d3c1cb0f4d 0x72c32845d98396 0xf4e0e583d28ca3) (w 0x2f624b9c1cb12e5 0x72c5fa4bd98396 0x215e0e5885697eb 0x399a6f6c1cb1c19))) (q (q (w 0x72c6e14def8396 0xa960e582a49b87 0x135a5b5c1cb16d5 0xa4c64d41cb8396) (w 0x3a44677863889af 0x25ea700c72f123a 0x397c08040dd81ba 0x5da4bdc3e901fe)) (q (w 0x380e09f844f1b7e 0x68c5128eb91d41 0xb9c5d580f89c0b 0xde463b4bab839a) (w 0x173443b4c7786ee 0x3ae463a804e9c1b 0x65c42e878d1c3b 0x38d632d818d0332)))))) (q (q (q (q (q (w 0x13e5418eb9009d 0xc2c80e4a838cb6 0x3cfa72fcb951ca7 0x15f438e8c8d0b3a) (w 0x3ecc1a58b7b0e3b 0xaa45418e5f1f72 0x397e32d8e0d1102 0x3faa733c8a71ba9)) (q (w 0x1b9c43d87110a52 0x3647fe8e610272 0x3a4c19788889d27 0x220452d8e671086) (w 0x3a4e72f885d1c1a 0x44b443d852910f1 0xddc1ba83730c2e 0x263c09f81768c2f))) (q (q (w 0x3aae09c889a9d43 0x3aac0618ea110f5 0x7a40d08d550dca 0x3f94127820b043e) (w 0x196c1ba861700e2 0x1e3472f885d1c6a 0x383444088891d26 0x185c6ea88428c2f)) (q (w 0x36ca30bce0d1102 0x3cd410e8347191a 0x23744214db38cb6 0x137429582ab1b66) (w 0x3834440837706ea 0x237643e8617064e 0xa6c7598da7110d 0x1c438c8cff0dde)))) (q (q (q (w 0x296c073912d1da2 0x237443d852910f2 0x397c42e8617064e 0x22041bb83731c6a) (w 0x210a30bc87d1c1a 0x1c643518acf14be 0x39c8968ed100e2 0x39b246ec37706e6)) (q (w 0x21e4294887b0a1a 0x185c3d8819311ba 0x21f443b8e0d1102 0x248a6d3c65d0c2f) (w 0x112429e8df11032 0x1dd45b08c1110f6 0x12a437386e91302 0xcf428c8b071572))) (q (q (w 0x2174443888905a2 0x21e46d386630cbe 0xddc3d8819311ba 0x1ec643e8e0d1102) (w 0x278c6ac8d7b0aa5 0x2376224853d164a 0x278e8838bd71085 0x31dc46e90a510f5)) (q (w 0x278c37389810efe 0x2174443888905a2 0xddc1ba86630cbe 0x36c21bace0d1102) (w 0x2f6a55ccae5172a 0x2d861978bd71266 0x185c43e83750cb9 0x1e343318e1c86eb))))) (q (q (q (q (w 0x6340cc819710ba 0xddc1bc8a6498ef 0x2aec4434a659086 0x222442e871b1cb6) (w 0x299429e8afb153a 0x297c4218c2510f6 0x1a8c3aa8b0f024a 0x1c6438980710dde)) (q (w 0x21e40738ed1225a 0x21f43d88c7706ea 0x3834440837706e6 0x2ec46ea43758c2e) (w 0xdd61ba87d28c2f 0x1c4e43f85cf10ed 0x173c43f437586ea 0xddc1b984268f63))) (q (q (w 0x210e2e48882884f 0x21da1bac87706ea 0x220243dc8830b92 0x173c2e6887f18d6) (w 0x1734440405d80ba 0x335402e8a7907ba 0x2374389405d90ee 0xfe4045487f90f6)) (q (w 0x129c1f0802707e6 0xdd44138e4b01ea 0xaac2248b6f00ba 0xfcc2f4408b90fe) (w 0xf842ae84a717ee 0x1b940798bf11362 0x209c5b7887f0116 0x1124155887b06ea)))) (q (q (q (w 0x1574563408b80ba 0x209c60f80f31362 0xf86155887b06ea 0x2a4c5dd851f0295) (w 0x1b9453e80f5179a 0x11241558375104e 0x22c1f0808b00ba 0x109c4dc89cc80bb)) (q (w 0x52e2dd88a48117 0x52c2d585971bd5 0x1ec429e872687c3 0x21ec1ba882710ee) (w 0x17a6706888087f3 0x19b444443f987f2 0xdd441380a910ba 0x22e213808b0962))) (q (q (w 0x22c1638bc90e25 0x1f4c02e88790332 0x209c054885d10fa 0xfe4443405d86ea) (w 0x16fc2ec405d80ba 0x209c1718a1b17d2 0x9a45bd408b86ea 0x2f246ac8aeb1936)) (q (w 0x209c2e688810a7a 0x22e045887706ea 0xb8e1348c9b0581 0x12d437281eb10e1) (w 0x4cc1718ca304ea 0x269c02f8b3f1246 0x178c2dc83f70e36 0xdd4413853d1bbe))))))) (q (q (q (q (q (q (w 0x1762f4808b00ba 0x14ba02fce29193d 0x174389408b8a0a 0x32da02ec8771086) (w 0x12cc443878d05e6 0x3fac241842701aa 0x209c1bb837310f2 0xcb4810413386ea)) (q (w 0xf641c584fc85c7 0xdce5d38fc4865b 0x1c4c1ba8bc9104d 0xb1c4f1888887f3) (w 0x21743e9819907f2 0x21f41ba88270152 0x1d6c3778e0d1102 0xddc1bc82590bfa))) (q (q (w 0x3adc0c4405d80ba 0x313c37243778d46 0x1c640998d2901e6 0x1744da80d506ee) (w 0x2a442e87d30332 0xdd441381e710fa 0x354799405d8e26 0x414c0a381b28267)) (q (w 0x2f421bac1e5207e 0x8420efcbab03be 0x1d40d580a30ce6 0x39c671841500e6) (w 0x2c3c60c8e59165e 0x982051c05d00a6 0x3674567809f0956 0x1eac04a8cf50a32)))) (q (q (q (w 0x1fac41f8823105e 0x17402980a31062 0x1a6c4cb87110e62 0x267c1ae86e70dda) (w 0x27e129884f159a 0x356464d85531a45 0x20dc55c8a5b0a7a 0x173c2e68839106a)) (q (w 0x28e05488290b92 0x3524476824119c1 0x2a40e3830b0426 0x16c02890408423) (w 0x2184259901e80a3 0x1cac159825d0556 0x18f434f869b0cee 0x21943c5882501b2))) (q (q (w 0x21044318b132266 0x1cc09b818684c3 0xde61a386ba8617 0x32d21fcc1dd049d) (w 0xaac29544279782 0x12d61728bd08907 0x1c4a68205195d 0x238406a8910840b)) (q (w 0x1e140d989d5032a 0x1fd45738d1120c6 0x4f409290790dfe 0x9cc0548141028a) (w 0x59c1a38349040a 0x57e658832702be 0x2152102c919030d 0x184c5ab45bf97c2))))) (q (q (q (q (w 0x42a2f1c6390c6e 0x15ec2b645e98c52 0xe8c5d08c510716 0x65c46a438b9612) (w 0xefe56383be8747 0x6d2309c3830215 0x110406346bb889a 0x14842368bba818f)) (q (w 0x6345e788f08dcb 0x32e41a5800c8e27 0x2e0c7d68c5b20ea 0x62467280711c42) (w 0x1c9e2e48661030a 0x7541b590290491 0x19dc71382b3058e 0x1c9c34e869f130e))) (q (q (w 0x20e412e830f0cc2 0x15123c2c0a90b92 0x443445f81a3127e 0x94c3ce8de9179e) (w 0x20e433080e701b2 0x182a3c6c0a90b92 0x164427881d51ece 0xaac33b8d430e82)) (q (w 0x39bc2418d15008a 0x1e3439387850d3e 0x172446788390e26 0x3fdc18786610152) (w 0x96459b47139386 0x13c4109860b049a 0x1d0471e828d0e4f 0x120c68a80450556)))) (q (q (q (w 0x1e164148ff71cde 0x9340ea80711359 0x38f23c6c2131b5a 0x36c41b5834b1806) (w 0x1e347d147b18cc2 0x338c3d881391c76 0x20a43c2825d12ae 0x19840548ff70e26)) (q (w 0x71c5624713861e 0x1ec655981848f0b 0x1f4e32d853d21f5 0xc9c46a8c3f19cd) (w 0x7845f7856c904f 0x7862c0865b05e2 0x922362c6c51fed 0x196c69e821d137a))) (q (q (w 0x141c30f4843838e 0x1fa2283c05d0a12 0x377c66b43a38746 0x1aea30fc2ab0216) (w 0x1aee15584a11742 0x248a42ec53d20fd 0x14f4004844d1516 0x187c21f84a090c3)) (q (w 0x6d230fc2ab1bbe 0x21744308877843e 0x21e629e861f07ee 0x14f430f821f07ed) (w 0x1aec226835090f7 0xaac43c887b036a 0x14f430f83f710ba 0x12ac30e83ea86a3)))))) (q (q (q (q (q (w 0x1cac299900b0762 0x142c34e869b0eea 0xde43d443eb80ba 0xc841918d1b210a) (w 0x18764218b7a86f3 0x2b42d29089013d 0x70c1098f65058e 0x27242a9864f12a2)) (q (w 0x188c085860b0afe 0xf6427484f109ea 0x14f458b8405207e 0x22a204fc2ab0cb6) (w 0x196c79a45538cde 0x42c31186088c3f 0x283c5bb854104ea 0x13c40f381e50366))) (q (q (w 0x35646ed861f07b2 0x71c32d89630296 0x2543df461f8b76 0x23d446b880b0fbe) (w 0x14d2337c05d1196 0x2dac6bc46bb8962 0x2dea421c1c90a52 0x409c70f82f9172a)) (q (w 0x14d243ccf291d96 0xb6c85144b38966 0x2aec47a487b86be 0x1f2c16b887a90fb) (w 0x1c54205833e85af 0xb5c3a747cb8d3e 0x20e405482451282 0x23bc40988df0a26)))) (q (q (q (w 0x107c20c85cf10fa 0x33d429886e7083a 0x94c3e5869b0e56 0x1fa442d805d0a52) (w 0xb5e34d872b19ea 0x2a9c2e78abb1425 0xf9a289c2530f9e 0x1cb43ba8c6d0b5a)) (q (w 0x63c3f4851919ea 0x94c16b8d2b0a26 0xb5e20f84190a52 0x1f0c2e78abb0f7d) (w 0xb5e20f841905ae 0x2aec3a7c5cf0f31 0x106420f82d70f3a 0x82c57c878a85af))) (q (q (w 0x3ddc53b8fe50152 0x1e043c1812b159e 0x1fa23dfc5290f12 0x27d46b785ad1786) (w 0x14d439a86a3031e 0x7544828822831f 0x15e412783f105da 0x6242148a1300e2)) (q (w 0x39542898acb0b9e 0x1b4429482530f9e 0x1cd4351867b0f7e 0x2721f8c2d70a6a) (w 0xbb40ea81e7058e 0x6245098071049e 0x1e9406d8acb0b9e 0x94c3df83f1031e))))) (q (q (q (q (w 0x19ec36886a30a52 0x27616b85350e6a 0x1a8c04e85c91a55 0x14a416b85350e6a) (w 0x14d456889c2813b 0x34cc52b8c8a831f 0xfc62a0902505af 0x15148978a832089)) (q (w 0x142c33787df0272 0xfc4428825d204e 0xfc645d88351fee 0x32244688bf112ed) (w 0x38fc142451392a2 0x19be0388a5e850b 0x26ac0c247bf9832 0x33345bf47df855e))) (q (q (w 0x1cac805890290a3 0x1794437487b8d36 0xd2410b8bdc90fb 0x1f8c889890290ff) (w 0x233a440c8550f86 0x237c4098903012a 0x215412e87c30fc6 0x20e402e8147027e)) (q (w 0x1f8c0c988ce9107 0x381c74648878f86 0x26d444148899fee 0x22247fb80b70162) (w 0x22262948e729107 0x233c16a81971a11 0x141425484cd1202 0x1f8c0cb88ce914b)))) (q (q (q (w 0x22944ca8ff69153 0x182430684770216 0x3ac05987e30f3a 0x220c27e8aa5179a) (w 0x2b4444c4477889e 0x14147ee85310fc6 0x22b4227888309fa 0x2262468c83908ee)) (q (w 0x23863f18c19081e 0xbfc33084990c95 0x1f0c672823110de 0x215428288df1026) (w 0x126602e89cb119e 0xb1c17f8bd710dd 0x240c01d812311eb 0x12644c780c30342))) (q (q (w 0x215427e869b0dce 0x113c4418aa51396 0x48c37788f48933 0x68439a89030076) (w 0x3394299898f0186 0x141424c8b0f11c2 0x233c3f189cb10aa 0x2a9427e8477115a)) (q (w 0x233c468844f1106 0xec4dd44999072 0x272c061819910de 0x22a44c7879d119e) (w 0x12640c687e3110e 0x113c44184fd154a 0x2cc4ae86088933 0x30c0d28d6b0246))))))))) (q (q (q (q (q (q (q (q (w 0x1ac6c248d18076 0xbd417d810f1eaa 0x11cc304410f834a 0x23841a5836891c3) (w 0x234408783c90166 0x43e0d280c30076 0x121c31c855f03e9 0x1c443ba891d01ba)) (q (w 0x2b4430c861b0da2 0x1cd4395872d0e5e 0x22a416a89cd1a0a 0x39c28288df1026) (w 0x1e7206ec05d0fc6 0x263c48180dd021e 0x220c27e8aa50a3a 0x22b44808855089e))) (q (q (w 0x37623b902d119e 0x221c567892b1399 0x141446780dd0f86 0x2154227888309fa) (w 0x22b43f180e71202 0xcbc48140dd88ee 0x37443781991b52 0x13f428287e3119e)) (q (w 0x22b442a844f1106 0x2fc206ec90108ee 0x126406e410f9cde 0x38b206ec10f1072) (w 0x2444180dd000a 0x113c44180091a4a 0x43e737860a81bb 0x113c004800512a2)))) (q (q (q (w 0x43e227810e83eb 0x13a40bd82430b49 0x3d546ff8f650426 0x1f0c6328ff71a2a) (w 0x204c3008903012a 0x226432d888311be 0x215406e87e3119e 0x2b4137825903ea)) (q (w 0x1812121c05d021e 0x90e22782431cde 0xe3c16987450aed 0x121c31b86331d0a) (w 0x3d5438b8763044a 0xacc0ee86cf132e 0x34dc687860d03aa 0x40b42e788ef1cde))) (q (q (w 0x20e407382431202 0x43c12c827504de 0x226446f8813000a 0x3743f18529115a) (w 0x20741b540dd83ea 0x38947aa410f8cb6 0x1504087826b1de2 0xf5a0fac0dd03a6)) (q (w 0x9ac7788f551d06 0x7d408785290cb6 0xaa406e82c71b6a 0x1d8c3158636821f) (w 0x40b40878b2f132e 0x1f8c12c80dd1202 0x12ca087c529115a 0x23c44b2833f081a))))) (q (q (q (q (w 0x1c5c33c87e30f3a 0x25ac42a41f58e62 0x31942e68a5f0c42 0x7bc0dd81ed0aaa) (w 0x93c10586bd04ae 0x1d47f286670ce6 0xd74117804700e2 0x6641b08adf0c8a)) (q (w 0x3744098093000a 0x1d5415488cf1132 0x2cbc4cb86e70d96 0x17429488ad0fc6) (w 0x21bc7e681f48377 0x226459786cf0376 0x14a445687e3119e 0x124c40e41bb8c5e))) (q (q (w 0x30640388d8106d6 0x1ad40eb41ed8552 0xe5c1ca842f07d2 0x33a4298853503e6) (w 0x1c5439582b3090e 0x7b434f869b0cee 0x39c12c88df1dd2 0x3a820f6c05d058e)) (q (w 0x63457f8887103a 0x22b20fac0ad01ba 0x158c59b41ed83da 0x16047aa8efb1b5a) (w 0x22b413585cf11de 0x37429488990fc6 0x4102117c259021e 0x240c04a87c300da)))) (q (q (q (w 0x272c1178855103a 0x7b443782cf0f3a 0x192425483c703ea 0x43c0dd82c70c96) (w 0x220c46f88130552 0x196c056825901ba 0x1f8c46785291132 0x2c2c3ce410f80ba)) (q (w 0x7b64678199115a 0x7b47188adb1fed 0x20e4054826710de 0x14a444c87e3021e) (w 0x140048ca701ba 0x33943818ff6821f 0x21bc42a88871282 0x36b47fb41f58152))) (q (q (w 0x147c1e482b51cf2 0x2b406e81a10d06 0x2a40028009194e 0x329c0fa888304ce) (w 0x1f0a0fac0050012 0x8be0c681a1126a 0x90e3e188871269 0x8bc08c803b1d42)) (q (w 0x2465380ad04b2 0x39c48187e3000a 0x207413d82930fc6 0x37442a81f51072) (w 0x1d8c5da41f5915a 0x240416a82af132e 0x3e42117c79d20e2 0x1cc428288cf226e)))))) (q (q (q (q (q (w 0xb3c15786cf09fa 0x20e4483822f10de 0x37405d82591106 0x7d43ce88ad1132) (w 0x1684124422f821e 0x3fdc0f385031a1e 0x14441889918ca 0x8be117810f0176)) (q (w 0x246538ad31361 0x99e44180bb000a 0x246538ad31fed 0x8bc15ac0bb000a) (w 0x90c3f1422f9106 0xe3e44182b48487 0x2ec004821d1a49 0x38942a043959106))) (q (q (w 0x3d542e183950b4a 0x2a9413580dd1766 0x220c05d80091a4a 0xb1c667835c872b) (w 0x158c29384710c9a 0x2e44124890103aa 0x20e428282590f86 0x1504193886f1206)) (q (w 0xf240f687e2872f 0xe5c43f816b1c52 0x179455284811d06 0x299c05680dd10de) (w 0x349444c827104d6 0x43c117838f072a 0x140048ca70176 0x24692821d1106)))) (q (q (q (w 0x8bc08788830176 0x5ae6348c64821f 0x408a138c62b1201 0x9ea0cac0d9032a) (w 0x8be06e822f0532 0x19420cac2cf0329 0x9ee0d18ac318ea 0x32aa14cc0eb1775)) (q (w 0x24653852915a6 0x3a321c7c0bb000a 0x22621cac8830902 0x2cda1cbc88302d6) (w 0x1d5452f85f90a6e 0x306434e8ff71d1a 0x2bfc45687e31fca 0x2f9c1c7883909fa))) (q (q (w 0x43c7f883190c1a 0xe541cb82590176 0x3744418009000a 0x21bc0fa81ec821f) (w 0x226411780a904ce 0x3fda0fac7e3021e 0x103c4b2422f936a 0x2a441c818f0f96)) (q (w 0x7b489b819710de 0x22b43f188990f3a 0x262460c41ed919e 0x7cc1648ed30d6e) (w 0x240c5eb832f17b6 0x1114085426791be 0xe3e4c784fd00d2 0xe567c3898905c5))))) (q (q (q (q (w 0x1dfc1638c990bf1 0x99c48186e72046 0xe543e1838f0afe 0x14dc838886f0332) (w 0x14254902d1a1e 0x215412e88cf1106 0x22b407380dd021e 0x7547468eef1fee)) (q (w 0x624207818e84cf 0xe5e07389290332 0x102c2078f05090d 0x63e073818f08ef) (w 0x124e17d82f51ea9 0x68c01d83bd0245 0x124c44380c3071e 0x21bc0c782490426))) (q (q (w 0x220c0ea8267072e 0x233c45687e31132 0x3a347fb80dd03da 0x102c04584fc84cf) (w 0x22e2428487085a 0x21bc481819916c1 0x1b9c045902d20e2 0x265c38b8731130e)) (q (w 0x99c15986cf0d96 0x237c12e80e71dde 0x1f8c42a88991106 0x37408788cf115a) (w 0x20e4074822e84cf 0x7d40f68267077b 0x133413888a484cf 0x22044c7839d093e)))) (q (q (q (w 0xa64128879d1072 0x3fdc27e8aa515a6 0x220c00482670896 0x9463f1810f01ba) (w 0x21bc7ce849304f5 0x196c3f18899072e 0x14a40f688cf115a 0x196c74b426784a2)) (q (w 0x42c19a8a8c8533 0xa644c7850107b2 0xe5c05a8c60872f 0x40b40dd82c704f6) (w 0x220c06182670952 0x3a347fb81ed0cb6 0x374087885504ba 0x240a0ddc2510a52))) (q (q (w 0x97407381bb0486 0x14a445687e310aa 0xef412880dd021e 0x94429481ed03ea) (w 0x3acc4878c18821f 0x7d650881d68377 0x9460748275045d 0x99e13a80f3045d)) (q (w 0x22b489b887b21c1 0x664128879d04ce 0x43c45f80a910de 0x240a128c8cf0fc6) (w 0xef645f82678a16 0x1d742db81bd07d5 0xa4437d85930e92 0x12ac4818ad507ca))))))) (q (q (q (q (q (q (w 0xef42988ba5095e 0x1a6c4ef87750e56 0x22fc46f8b0f0d3a 0x18bc45680e7119e) (w 0xbfc13d41bd80ba 0x21bc3ce87c30cc2 0x6f40cc81970326 0x94441c88cf021e)) (q (w 0x2cc47041bd8fc6 0xe48198123016a 0x9ee0e481a30186 0x40cc08e8c231501) (w 0xa9c3138e6b0162 0x9ec3288f5504de 0x1a4c3e181a30186 0x22fc46781bd205a))) (q (q (w 0x22b41288839021e 0x1a4c3e18fb10fc6 0x22fc46781bd205a 0x22b41288839021e) (w 0xa1c28342918fc6 0x1cac31b85312016 0x1a7c34d83ad123a 0x2c3c5718acb15be)) (q (w 0x2e476343bd81ce 0x1ac0be8173016e 0xbec17a84930ca2 0x1f0c06181a30522) (w 0x233c0de902d0d26 0x94441c810f117e 0xef2148c7e3115a 0x237c4378db50332)))) (q (q (q (w 0xef21f5c9011072 0xa443ce819705aa 0x6f4480902d07d6 0x43c45f88df115a) (w 0x94441c88cf0fc6 0xa1c1d98506837b 0x18dc31c85312016 0x1a7c34d891d0e56)) (q (w 0xa460c28acb0fbe 0x43c45f8267119d 0x22fc2a2889884cf 0x99c08788cf0fc6) (w 0x43c0b080aa84cf 0x3ac250810d00da 0x1e740de82ab089a 0x1f8c0c987c3032e))) (q (q (w 0xef6133818d119e 0xd34328849304f5 0x21bc3ce87c3077a 0x99c0cc81970326) (w 0x1282133c8cf0fc6 0xf94271427b81d6 0x2e9434e843913be 0x130428581851692)) (q (w 0x1e7448181970976 0x12a425080d501d6 0x1f8c45f88df0126 0x1134155847f119e) (w 0x6121dec10f037a 0xfae0cb80d910f6 0xfac3ce84d104f5 0xaac2268267077a))))) (q (q (q (q (w 0x22fc1288839037a 0x6f646787e3021e 0x12b2128c44d1d61 0x174000426780ba) (w 0xef602e86708003 0xdf21f5c05d0ce5 0x17437d437d80ba 0x124e02e89c08873)) (q (w 0x1aa224cc05d0df9 0x17433344ad80ba 0x130602e866a8977 0x16c2283c05d1835) (w 0x17411b459380ba 0x49e02e8126846f 0x3a022d8c05d16a5 0x17474545b780ba))) (q (q (w 0x25602e80948bcb 0x1782300c05d14e1 0x17409d45e180ba 0x6be02e81ae8277) (w 0x119a302c05d1db9 0x174147446780ba 0x131e02e84c6851f 0x1da30dc05d0e41)) (q (w 0x1747df407780ba 0x8c602e82308c4f 0x22ba315c05d0e65 0x17428d466780ba) (w 0x17602e897a8a37 0x19ae7fb83891d19 0x2a5226dc4db10dd 0x964157415f82be)))) (q (q (q (w 0x19ce18782528ce3 0x323a349c0a91905 0xaac6d746a98152 0x1ade0aa8e368d6b) (w 0x149235ec6631d31 0x2400145258a52 0x1bee73289ee8007 0x34622aec0f30ab9)) (q (w 0x2a46d146fd92b2 0x1cce0c98e6c8e43 0x21fa3a2c1971615 0x393c6374749839a) (w 0x1f2e05490388ebb 0x2ba243dc2ab1411 0x11fc496487f8a52 0x39c5868b0e9103))) (q (q (w 0x33b46d587e69107 0x1c442068486914b 0x24245ac84b70312 0x1e8a454c41901b6) (w 0xc3c129889f0e8a 0x2f22456c0a910ea 0x2b4441f48af85e6 0x22bc81348d19166)) (q (w 0x14a444f853511a2 0x21e425488d50fd2 0x2ae443a87450f46 0x1724765890313ca) (w 0x1fa429488b30cb6 0x21e62aa88d5113e 0x6643d18fcd10e9 0x21e481348e1832e)))))) (q (q (q (q (q (w 0x21e63f488d511c2 0x36e439a81e706ed 0x21d40cc8bdf0966 0x16fa470c0db0152) (w 0x22b4470841f1152 0x227c459865b0f46 0x16fe05488750332 0x2632454c07307d5)) (q (w 0x22b607480ed189e 0xa4c4108ddb1d95 0x22b44da8cb71c62 0x1fa42df902703ce) (w 0x14a443c883311aa 0x24a42078c188b7f 0x22cc07388d10a6a 0x235444f883f0332))) (q (q (w 0x1fa42df88791066 0x234429a48ad8a52 0x3ed44b88a2e91a3 0x10642f78f83034e) (w 0x196c5418d9511a2 0x93a470c8d5113e 0x1db40ea86a31dda 0x2de42b88639149a)) (q (w 0x65c16a88d10832 0x22b443a88e10f46 0x235444f87e91166 0x14a443c88331212) (w 0x21d2456c5bf107e 0x6647c087a320d2 0x23543f4865b032e 0x240c20f88d091c3)))) (q (q (q (w 0x235444f87e9115a 0x16fc29488791066 0x112427e441f91c2 0x20ce16a805c8b7f) (w 0x97c43cc4bb0925 0x41aa308c2af0c22 0x23540cc887501ee 0x3de44f8ecb0fd2)) (q (w 0x2bc085839f1319 0x14ec4c640af819a 0x35ac08d810b004e 0x238425284a1015e) (w 0x3dc086818d1f02 0x2c02013c3a30f46 0x2a45a040af83ce 0x29a403882b881ef))) (q (q (w 0x17c193830d024a 0x87418f8c6902be 0xb1c42d82730152 0x19bc0c3405f9d96) (w 0xd74373869b0fd2 0x337c54a8327024a 0x85e0548875042e 0x14fc4c591190c15)) (q (w 0x1a7446289df14be 0x26340c2888500aa 0x36f454a90ab024a 0x32bc1608e1101aa) (w 0x262c88c42b984e6 0xaac43f8cab118a 0x2a4c4da88b303ca 0x1b9c06a80db1302))))) (q (q (q (q (w 0xc9c092835d1222 0x83c10b831f152a 0xbcc17888210f46 0xae4163805f05ce) (w 0x2a443a8273061e 0x1fa202fc7e9113e 0x18da02fc05f01ee 0x181207bc2d1182e)) (q (w 0x61403a85e1024e 0x126424989290312 0x23541f181991dd2 0x12a440f88e91396) (w 0x49e2198435085e 0x1e8c46a8745113d 0x6642078ae083cb 0x79409388d510da))) (q (q (w 0x17a2093c4a9113e 0x272c17c864b0532 0x4f41b941e58cb6 0xcac19c885b0f92) (w 0x85e19380a910ea 0xd7418982c70579 0x1a7434d89870dce 0x18341824299830e)) (q (w 0xc4402583128557 0xae6520835e8097 0xfac310889b19e5 0x9742e7830b0826) (w 0x61406f81870032 0x22fc40982271132 0xb2475986dd0eae 0x19e436c86e706ba)))) (q (q (q (w 0x215415c8a6b0dc2 0xb3416486bf221a 0xae436c86e706ba 0x215440988df14d6) (w 0x8d432c4019a21a 0x384c29842358666 0x1bb43888731090a 0x5c31542bd8dce)) (q (w 0x1c5c0808097090e 0x2cbc367868d0cf2 0x4c09d430581b2 0x25e0238101012e) (w 0xed4009850908cd 0x40407f85310a6a 0x11c367868d0e62 0x65c62182af0fbe))) (q (q (w 0x4dc02e431381b2 0x259429885350026 0x19e43988101030a 0x4e06c81970d1a) (w 0x4dc28485f515b1 0x1b0c25d837d04c6 0x11a406086850d0e 0x3fc1dc80150132)) (q (w 0x26614381970202 0x14241d98611035d 0x14c429a81370036 0x1a6c39a818512ca) (w 0xa1c04c868b0d1e 0x1b3c37186390562 0x36418980130ed6 0xd2009c4c3032e)))))))) (q (q (q (q (q (q (w 0xb543c74035876a 0x1c741844099913a 0x1e6c3cc8371151e 0x6be33185cd0b9e) (w 0x2a3c5bc82070611 0x326a131c66306e2 0x369466142878a7a 0x30b452285052272)) (q (w 0xb1c3f3866914b6 0x2ae419386510fd2 0x27dc12e8fb91f66 0x82c02989c313ea) (w 0xc2612782491a9a 0x27d47dc81dd1aad 0x2a403783091386 0x44cc37c86fb11b2))) (q (q (w 0x1e5a184c19701fa 0x198c0274313951e 0x9340f48876809f 0x172439b4339849e) (w 0x10cc61a43738ff6 0xe8e29b853d1eae 0x3cf21dac53d1951 0x10540c543b980f6)) (q (w 0x14f429b80e70746 0x41d462d90488317 0x119e83788408747 0x11a63f4819910e9) (w 0x48a25dc4b116d1 0x32180c3011396 0x9be13780b7180a 0x130e2d585670491)))) (q (q (q (w 0x321432983d10b61 0x1c8c398877315aa 0x82c18b86e10db2 0xbe41c3860f0986) (w 0xe412e814b001a 0x37bc2518e39023a 0x63407584cb0882 0x5440668459070a)) (q (w 0x142c26d8eaf033a 0x20645fa868287a3 0xe1c25d84471c0e 0xf440cd818b16ba) (w 0x1f4408f813900de 0x3abc2348333065e 0x17242e6904509b6 0x241ef8d9f0b9e))) (q (q (w 0xc9c7508467070a 0x5440668381031a 0x18a46f5411f833a 0x272c5918b5d1dea) (w 0x41220c5c3850702 0x23487783d180ca 0xee40ce8151031a 0xbc31485d8888f)) (q (w 0x37ac3a0402f9646 0x49408f8b3a88b3 0xa4c23e8eb10a0a 0x474220860f053e) (w 0x87c73481b510c2 0x16ac83f84690416 0xe1c69380cd031a 0x119c0a884cb005e))))) (q (q (q (q (w 0x52c22c819d1cce 0x15846f184c28977 0x110429d84a30cb6 0x932261c4cb01d6) (w 0xdc14d81c500a2 0x132c066811b023a 0x3bc62d81c480a3 0x12ec26183b900a2)) (q (w 0x6740a5818d08b2 0x87c125405182a2 0x37bc0f183b90382 0x14401c81dd0afa) (w 0xe140ce8151031a 0x4fc4c78ddc80a3 0xe8c6938b691b3e 0x66c2348d130962))) (q (q (w 0xe0402881dd0afa 0x3d340668301070e 0x6340a8819d0072 0x31a4341414b85ba) (w 0x11c407489af0166 0x12ee06681232066 0xd3a284c57d05b9 0x7247508bd91a82)) (q (w 0x52a1a7c381038e 0x12ec0ff834f07be 0x72403d80790772 0x67401c8f4d019a) (w 0x52e284818d02a2 0x52e0a583f905b9 0xee407783d1010d 0x52c2658def0236)))) (q (q (q (w 0x54401c8f4d019a 0x111a0a5c18d033a 0x16746bd41ff8e36 0xf3409183a91a2e) (w 0x41121a7c5870bda 0xd3c54b89eb0b9e 0x37bc38d810b1a4e 0x52c0ff80050186)) (q (w 0x5440ce80391e9a 0x24bc319414b831a 0x87c78541518566 0x11942e48270833b) (w 0x27dc79a89c284e3 0x87c149854a869f 0xea64c981e71792 0x2c8a1e8c9f513ee))) (q (q (w 0x1f4225dd0070992 0x1e94408804f20c2 0x1f9c52284f71a12 0xa7c6ea87cf0976) (w 0x35dc3ec82c70536 0x120c3e687e90fb6 0x3e0c3e845098a52 0x1df440886ef1d66)) (q (w 0x15863f38d7f171e 0xc9c1b58dd51f9d 0x1fa452285608b0f 0x15844ff8a148ac3) (w 0xf4428487cd0b0e 0x270c1a78a5b19a2 0x1f6c3f489f513ee 0x14a4241865b0fb2)))))) (q (q (q (q (q (w 0x15e43b88a14869f 0x754197826087a3 0x15b45c7836b05d2 0x183462382a300c6) (w 0x19244b684a90922 0xf441a7865b0c9e 0x217a130c5290906 0x124619781390a8a)) (q (w 0xc9c1b58dd505d2 0x275a284ce8d0cb6 0x322b0c2d70ac6 0x13444a98213018a) (w 0x6d415c878f10be 0x29c31e81e9043e 0x2264414824f049a 0x2b042a2807101aa))) (q (q (w 0x15841748139128e 0x9842c08509178e 0x120c1e88e8d1792 0x131a130c34f0a52) (w 0x14c421883e50762 0x18f45958cc10a66 0x1b8433c87230e62 0x20a4105825d062e)) (q (w 0xec644881390d2e 0x3fcc6268ea71c1d 0x151450a85850762 0x3a546998c4b0272) (w 0x40942a08ff71e6a 0x120c32d847f04c2 0x986317834f0a52 0x173c45f83d11175)))) (q (q (q (w 0x120c130888d0b92 0x132470f42618a52 0x98483643b1a00e 0x98613090270762) (w 0x25ac2fa8c4120a1 0x82c625832f1452 0x36c44c18d331826 0x3fdc8138f351d2a)) (q (w 0xb1c32d90250a82 0x2e5452d85d887a3 0x1cb43ba86531d96 0x16b4306829f0a66) (w 0x2aec6b784bb0832 0x120c1a7826107a2 0x3643ef44c78a52 0x20a43c7825d0a13))) (q (q (w 0x375417481390a8a 0xb1c173829b05f2 0x131c83645619d1a 0x1f0c733910c8b0f) (w 0x16ae2e487330a8a 0x217c053812d0409 0x1d2487b83270f66 0x84c12680711baa)) (q (w 0x25244d58cca8beb 0x226441485f505d2 0x9340ea80710b56 0x71c10982491326) (w 0x251a2fad0571d1a 0x93c17480710922 0x36c47f981dd1a7a 0x415c2b085870bea))))) (q (q (q (q (w 0xb1c1e884c71d1a 0xd3c294848304c2 0x41ac2948ef284c3 0x98429490570a16) (w 0x131e2a08e7487a3 0x3154812456194b6 0x173c80b458783a6 0x296c2facef3204e)) (q (w 0x12ea2c2c5850b0e 0x17d41d8c3b1053e 0x120c1e885851fe6 0x3bca1e8c2610a52) (w 0x3bca25dcf350ade 0x161682b850b20d6 0x196c13083d10976 0x2322130c34f0a52))) (q (q (w 0x233c79a83b114b6 0x28e44478fdf0b92 0x986294865b04c2 0x17e47f28c7b0eb5) (w 0x332a1d8c5370b3a 0xa8c36e910f0cee 0x324105847d062e 0x125c0ea88071306)) (q (w 0x15ac74a907f0216 0x17ac1d88b710ad2 0x98446988d50c1e 0x9741a788b50272) (w 0x141450e8e671096 0x3fcc1d4882f0906 0x14a432d8f3514b6 0x223c7ef85c9119e)))) (q (w 0x60c3ca40c99472 0x93c14f807100fe 0x127424b856508fa 0x60e1d4882f069e) (w 0x3ac4ab8a510fbd 0x196c22084a301aa 0x120c12e8261069e 0x3b18a52)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,106113409409163),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,17248256028),(9,164713282907300581937537245383196120678425),(12,326707297479799010224456539914513796038687),(16,846849518089030855946956030024),(18,14564114486),(19,968356392518778913),(20,869294793908731937),(23,616566985868119814990397153433),(26,1188994835135143942),(30,8892303533211192443049),(31,999917328803635350),(34,9445854491254625575026),(37,1414163272303001611),(38,1117024664487215239),(39,132504104444057),(40,4888642616121915842974804284809249),(41,933918),(46,25577393817150391245278141298661327990851740188678),(47,102816619135090),(48,129207314391179),(49,134705946517685),(51,113648177592672550789120056),(52,71032583247640519962632307),(55,12214255649),(59,2877845207782632013830),(63,7969822186296669536399),(69,58492968948332319092419315865548873750),(74,309515236545769524621889232925),(75,214036185039945389884543622185169514101459907418177551),(76,1116976275706552375),(78,41376744888421078880312927123663347744),(79,22747239882980967720476171758001395773166618296410),(80,4766908530817115286564888622915607),(81,8228117153869539983414),(83,37783101264017565484982304),(84,1581239),(85,8117414157133615882380),(87,1121528813870047413),(99,64987621918987124745617555),(100,574471583812821789048723709984),(105,1103506163989913714),(107,72843573598554318691221644),(110,1080984316958097520),(112,11806749441829015871520),(123,7626953570371634206016490975977494),(124,102816686727334),(131,122608500015264),(132,140750441848865),(133,14228750536),(134,119311441690777),(135,131956093378672),(137,66498926902567639046103180),(143,527420492037764377204205527073),(147,616559728365143962602726219798),(148,106115557187614),(151,122608499990561),(153,127005874348055),(157,222846737750257574251306500102),(165,8892389095004894404641),(167,9150666051479267647654),(168,299616552193149965110375399446),(169,544759510679549847462585925770),(175,842273747042017394),(176,121510666362994),(180,936852636879143048),(181,1080966726852755535),(183,121508719665298),(191,9150449855604658192552),(192,217903744039531901117022855194),(193,11802379721246140627274135026979662464206014838189024094715930),(197,616566985868110807792887365785),(199,594240538555127000283929116703),(200,1117021912754675832),(202,37783174906860529969782809),(205,14362001441),(206,129758144454795),(207,999901933895303246),(212,80273610948643),(215,614091104387443353312941432856),(216,194620672491619),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,299607786041985620508739362830),(222,1080944732324888602),(223,14905419600110310195234),(224,92918531571846),(225,95117554827398),(226,99515601338502),(229,8892371094353301110984),(231,36574175444400187866800160),(232,968376186748067955),(233,15705333875),(235,1324114368224616454),(236,69521130658506892114133023),(239,9187320822454533054599),(240,9187519002831188582569),(241,1044962121572753543),(242,75264155671187599175917683),(246,131955757875312),(250,10847766507897330393094),(252,75264524655623513413435506),(254,842273745968218226),(255,8892285512211921379361),(257,4192877687674215211631825992392432482469347382),(258,19647110820264355939172366),(260,1044962119492378760),(262,1342130966025822218),(264,77380403098848854839500914),(267,71031144072793262534402093),(268,869297544030822539),(273,5030616993865876554747850454548614),(277,12282306713),(279,131953677713558),(280,47688082829932397421023843468236267546),(282,114859537981668596111482906),(283,15089702383366206349318),(285,8486502173637977514081),(287,1927667096901771329),(289,72541305124040277894774806),(290,15503646784),(296,64986330538815023928729714),(297,14362820694),(298,123616834470152191827386402),(304,136904164696096),(305,74962293083605374415929496),(307,14942407690241203429452),(308,100617462112370),(310,102816485367922),(311,465519560400557409046023528562),(312,136355548930163),(313,102816619585650),(314,100617327632498),(315,102816350888050),(316,837769598330101906),(317,8191327264458147045523),(318,819754100241612915),(319,13023964301730452537376),(320,837769598262722675),(322,6863017558367844589683),(323,9150643533478379274354),(326,14362787926),(327,29233222134314316329594321042099601097795785900042),(328,1349350269887736214376938461898709597021224982),(331,544750443698991235197847158899),(332,30409457654975815814022800758880288782),(334,7969808679346279465096),(336,544759813944144032382082695302),(338,8338914727845095194738),(341,124252666609747),(346,8855423561908492648595),(347,1153054011530428621),(348,284745856294081232413839851546),(349,14630494286),(350,6511203194343999572902320936321046),(354,8597025012095827361942),(363,8670987648018593267827),(364,11806479223652350337056),(366,126456722890785),(369,11584848044704326213661),(372,16107651130),(373,127008761364663),(374,9187564043225508806808),(382,1121528813333258409),(384,75263159303789047847223432),(386,1003653327783565184292127319654322263709417497),(387,1116998273120780440),(388,6509830169),(389,10551947481160811274251),(390,120409208348827),(393,77378373673260224691240984),(406,4766915968734585979564082393727114),(410,75263749811297729922900116),(412,129208119607438),(415,12618009843414642122777),(423,122609975164958),(424,1058472920454709362),(429,292673577661513987895267728940690815016991),(433,8892384591956231037019),(435,1269899),(441,131951194357894),(442,8670987648568349089959),(443,1950149900264267798),(444,56826413360862197980446854),(446,1805998431794724936),(449,999917328266371207),(451,136352327729185),(452,1080993118688862322),(453,4888632709881555368296136372732039),(455,4766915968432169989640401739473011),(458,29318849468124207614500886),(459,186345389121380087566140843610411384307915389318365299),(461,12027736546106405347334),(465,8671010151720326799393),(468,1058472920454979765),(471,93702598165047054264844328),(472,37056611915357518216185906395259076634),(474,71032915243979706371031154),(476,864771402401325089),(478,1823976541990764550),(479,633898146381244169791764349062),(480,8892398125847945208020),(482,1153058407831904371),(484,66800678634040638034854036),(485,7084391982655930638369),(489,9445849990953868648590),(491,140753193582761),(496,8892389100503392747690),(499,1062972114116157470),(501,1841990940500246534),(502,132504104640691),(504,569519823729318576528397443151),(507,129207784546474),(508,15503532174),(513,986406528108871734),(514,77380440032892491400659058),(515,34758831188952601950732314),(516,1017933924456882290),(527,14967070844),(530,14462751801482010001480),(531,68613440120125278458691698),(539,7505328435577908255056601729613842),(540,1824012830304206920),(541,12470512453668838203410),(543,118211795902578),(545,120410819158130),(547,936854285408018465),(548,120410953375858),(550,118211661160562),(551,120410684416114),(553,579423041849184339849221587059),(554,981901281160478835),(555,124255217016946),(556,1058456975187476648),(557,846853145309220564801958363154),(562,136347294523470),(563,864793389546553377),(564,105561438560289),(567,134704335847539),(569,136355885293748),(570,9150562451642387767445),(571,217903744039531901117022855190),(572,1053962170041901149),(576,129205234262170),(577,14967062642),(581,8043600154838469697559),(583,990912328101421083),(584,3894532158230787802892022227140639),(585,1747451636638908488),(586,14564253847),(588,1837523629186318408),(598,1769969634775760968),(601,12986944724889504055321),(602,6826119560573819879577),(603,1020139972515876141560848982041),(608,1769933346462318598),(609,4888642616122358573845820554289299),(611,1058472370900525171),(612,136903762043084),(619,1117016964818444402),(621,1080969471202172961),(623,837770146273615987),(627,1085496717980688557),(631,121510397894811),(635,37783396492986988307603485),(643,36272091640008665385730100),(644,16926990841650492131721241),(649,559615093345319639192598921270),(651,842273747176202390),(653,517249969361716922252418954640481151582236),(657,309521584070553912365539541018),(658,986407080079573106),(668,1004422576624476253),(669,999917329071677587),(670,129208120270962),(671,15705358563),(672,15436898419),(673,136355079839911),(674,29319845736435318991872026),(676,277331515939561726010775109666),(677,7932924208294927843466),(678,157240565883023),(679,864771402066083873),(680,27506087995559712257204246),(681,1035945572240769113),(686,9482666903610414227570),(688,72846451605918627487096947),(695,9445786927910473031711),(697,1053944579668476076),(698,37782916774043986778521632),(699,13282160193960348811304),(706,131956025860189),(708,1080992019110232232),(709,1085487917256876171),(710,9482572292279950385241),(712,8671010163816297185394),(713,309519165997517732022256468002),(715,12282314921),(716,544759510679549847462585991314),(724,136349643120727),(725,39881606779596969921596185192270397471),(727,129758144512187),(728,33853944816845430664527916),(729,309521584107429388863228280864),(730,14020088496555383291949),(731,14942425704640249831496),(734,1116991675178483826),(735,8191345281056015335538),(736,7896107292887120011378),(737,131957301805228),(741,126456051654710),(744,1032479775902164654429017956383),(748,9187564043223227007144),(750,36574175444400737622622240),(751,9187577545226888609945),(752,14351832620417824284678),(753,511804786755282129721090455014657052999714),(754,15053106169082507141192),(755,309512515282083774287235506198),(756,1121531011081502901),(761,614065411835701621388577538080),(762,126458467721309),(763,9482684926257677164683),(767,134705409843314),(768,14351814606019314769930),(769,124808731189362),(771,134155586650226),(772,134154512908402),(773,124258908258418),(777,8191322759208849580167),(779,129205569806504),(781,15052993577442018517068),(782,616565172184242473574168100978),(783,1085496717779329197),(785,136905641074802),(786,136905640812658),(787,1010265462141132823407404638240),(790,136355885252788),(792,859166961513258265664530341919),(799,1085473625686319257),(802,26296202859679909463449614),(808,869298643206906003),(819,14315123814493904920648),(821,16107659378),(822,849264650346164774728439889952),(824,1396214294534086678),(825,14362001467),(826,15089887040847405711394),(827,3449143),(828,3514655),(829,3547451),(830,309519165923766794971811274812),(831,3285257),(832,129208119943351),(833,544751652587908354480348020884),(836,3350805),(838,3514649),(839,3547417),(840,1058470169796780186),(841,869298643206905910),(842,3416349),(843,128108541165738),(844,3547421),(845,3383583),(848,16712024297),(849,3547423),(850,14499591230488700059682),(851,106390084357094681826557981),(852,869298644482064438),(853,3187043),(854,869297544567799922),(855,10884029392041627942946),(858,1017936123883069554),(859,981886975428763675),(861,12987052816778589241376),(862,1085494517749522601),(863,33853612532238480413360162),(866,1153058409241247913),(867,1121523313090437255),(868,1400672816332406816),(870,3579078221848289452046),(872,3547447),(873,2434136759790973803798492227059736),(875,3350841),(876,3383611),(877,2810171),(882,8191349784105887301782),(887,3547457),(888,3187015),(889,1085494516071604377),(890,2957667),(891,127558852821175),(893,10470228001),(894,995415378645115026),(895,80273610948638),(897,571983612040409045366091284506),(898,3383631),(899,3481935),(900,8523413677836462268531),(901,3187027),(904,3383639),(905,5050914273560742937538321447116822),(906,3449175),(907,3514711),(909,16174973137),(911,8117274542246364086411),(912,1085473624343945270),(913,3514715),(915,21468381342020383267377946752727134429303173021727),(916,1059731987518848873676346228762),(920,3514721),(921,3579082731498452017181),(923,1080944184179867760),(924,8892199941071967682713),(925,9150395803062139527283),(928,1058470170803470504),(930,3579060206902305873945),(931,1121528814071767211),(932,8670811987840976789619),(933,131951596527640),(934,1062974317032202355),(935,126454038388760),(936,5030498142552763128111198561034272),(937,3121523),(938,3416435),(939,3449203),(940,1589834447854518322),(942,128655344107655),(943,549957784193497929607120731413282958934050),(944,3579060201952221806617),(947,13651153631026661179442),(948,284755830743754298146871984154),(951,136904701657257),(954,3416445),(955,102266997989527),(959,3383667),(962,129208052793517),(966,319903810704924462296279735829438264500246),(971,810742502202212376),(975,16107372568),(979,1153027620029595801),(980,98968060395688),(982,129208119943303),(984,18136064199188913963876374),(986,1085496166010282144),(989,132504104689821),(990,810742502202245148),(991,86446866914381592246091807),(994,6369226327423067943008630473195579),(997,549708852911251646710138282073),(1001,616565172516351440688841564274),(1006,136353804386393),(1007,16926990841650492131721238),(1010,77380403125892995746373784),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,140753663402189),(1021,80273610948686),(1022,11140423695),(1023,986394433817034909),(1025,1121528813870399702),(1027,80273610948704),(1028,7822338331537795268742),(1030,27808651527870649867649038),(1032,1116976276981882910),(1034,284753715308100461477128036381),(1035,8191336271652905345139),(1038,851282596369686643),(1040,98967590600828),(1043,7084391971109716361277),(1045,12765583798204147130397),(1049,209531928449054416897175884165599798392596960473333766),(1053,127005942538291),(1057,571995703844800877012016373875),(1059,1117010367815032890),(1063,105565599793213),(1064,8523395679382079324310),(1067,72846451641947976275509362),(1070,1058472920454586482),(1072,74962071826271373609713778),(1076,15975398314778928021559),(1077,909820593754554507),(1078,240186967199498103152007438358),(1080,1058472919313989746),(1084,247613398103517339262421909510),(1085,68312278770055771986509938),(1086,131954281152545),(1088,8701693507767119348545638724198432),(1089,26297162157928485549760538),(1090,120409074057355),(1091,131951865233441),(1092,8634062633022300176498),(1097,309519768837001461512527880214),(1104,8043744286519219970071),(1105,65287897906425678936473735),(1106,614076294639919340379128987678),(1107,103916399558813),(1108,123615579794298910191771654),(1111,136904701304985),(1116,981883686357368922),(1120,83567246057496),(1124,98967590600800),(1132,837753100084658209),(1134,8892389116448727556210),(1136,14966292513),(1137,15436283928),(1139,1117021912754765944),(1141,1085496715766096032),(1142,1062978720179241074),(1144,9187482957537333747745),(1145,16644882552),(1148,98967321952395),(1151,3246987287826171904014),(1157,1884273),(1158,14832836817),(1159,2629919),(1160,19647258430245742634549270),(1161,864776896872423488),(1162,1117024659184681049),(1163,240186966904300631986192728086),(1165,1072112597870639041122626953241),(1166,3449209),(1167,36574286156377732552253472),(1168,1058473471284658290),(1169,9150643533480191475826),(1170,15939103901042480971832),(1171,36574286124865180886564896),(1172,710606902247952746125117874198),(1176,8892389116448995647658),(1177,52174531574135881825911143057186021425),(1178,37781108803955435071840278),(1179,1040433231030558870),(1180,869298643206905995),(1181,129205166981262),(1182,101167351931015),(1185,120409073991835),(1186,8523395679932774555783),(1189,86441775180659589822799886),(1190,842273745229897842),(1191,127558852731015),(1192,842271545871089778),(1193,7969862735735947444372),(1194,11437526296992653131814),(1195,5192774738148786062753467663073302),(1197,11806479192865622130736),(1198,136355885252793),(1199,9445849990953801924781),(1200,136351992373368),(1201,132506923147403),(1203,837771247731761298),(1204,2629947),(1205,309514328670813196232205615135),(1206,9445854489604284416153),(1207,19647258394216945615552526),(1209,9187523506430144848025),(1210,3121505),(1212,65289669010057027776749704),(1214,29319845686888028321480733),(1215,549711876443407393187007512634),(1216,3383643),(1218,9187564043225978830963),(1219,3416379),(1220,2580767),(1223,121510733349021),(1224,594245071879327059109264850984),(1225,15503646890),(1227,3383607),(1228,36574286156372784414244886),(1229,36574286084320138514333728),(1230,2629943),(1231,12886179873),(1232,26297162157928486757777430),(1233,16926990787607296603275286),(1234,6288081825264291465718382450753558),(1236,9187537022178104402101),(1241,8117553796212875288733),(1242,127005875388566),(1243,1117010367546597430),(1247,1116998272918749241),(1249,1966110),(1250,16107700288),(1251,1153027620029792429),(1252,127008761258119),(1253,136903761952921),(1254,12987052816778924843040),(1255,29319845722916825407553568),(1256,1121523315372531878),(1257,986407080079843475),(1259,15772115110),(1260,129758144315579),(1261,1400651923061030938),(1262,5030577360136991922315807670337568),(1263,3416411),(1264,9150287688076464742427),(1267,12765664863547799822362),(1268,936843840987570318),(1269,132506654916777),(1270,26599578080260235488075790),(1272,127558852591799),(1273,127005875323022),(1274,1884190),(1275,1916958),(1276,606662256222175263997708968090),(1277,128653329965117),(1278,19647110820264355939139598),(1280,15436791894),(1281,2535600816705977789725482202652727),(1282,66196252496120982392701068),(1283,981870487116439579),(1285,8191327264458348617875),(1286,130304208887976),(1287,9445849990953869033640),(1290,1121528813937164460),(1291,842266599142613106),(1292,140753663369417),(1294,14631010397),(1295,72846304000435343800713352),(1296,129206173802669),(1297,117657945448526),(1298,1153027619090047129),(1299,1116998273120780461),(1300,37783211921949166198521888),(1301,2332704912893443004169322554933270),(1302,3039543),(1304,130307833036989),(1305,102816753819802),(1306,1058472368820109480),(1307,3121463),(1308,1917024),(1309,69516813706062476146368538),(1310,1153027619090071709),(1311,119859250315291),(1313,100616723685511),(1314,136347294523422),(1315,309521584070576447957741568032),(1316,8338910223695779127410),(1317,7969930274887085269127),(1318,4464580488031405129753),(1319,10469908508),(1321,19647221536763092773609498),(1322,6272586602632224104499),(1323,129207784136843),(1324,134702456807590),(1325,1085496718316527785),(1326,16107405340),(1327,15772115086),(1328,1153058409979445449),(1329,864791192133902366),(1331,8191345281055680061587),(1332,12684992654),(1333,11585073225236054728730),(1334,1103499570611110003),(1335,15436529718),(1337,66528306159694),(1338,1032514536947242088814227193882),(1339,117659959230487),(1340,986406529451376754),(1341,8191340771957957787802),(1343,56826413324833400558870668),(1346,1116998273120706712),(1347,124807925784691),(1348,13872496542762007986201),(1351,140750441848992),(1352,9445854489604351754355),(1353,842273746773524594),(1354,842273747041992818),(1356,8670834508587825594522),(1357,819754099772031030),(1358,8338928240844812271730),(1359,136900540301345),(1360,999917328870744214),(1361,3579078226246335963158),(1362,999919527894032538),(1363,10551929440923711389721),(1364,1017928977057505394),(1365,1035946121862733938),(1366,999899733798363233),(1367,1020139972515876141560916090905),(1368,127007620407462),(1370,9482747978299311702166),(1371,16926990841650492131688462),(1372,1121528814138876097),(1373,136905372786896),(1374,126035128903319903525101618),(1375,240186967199484584104573526038),(1376,10551947470165694996502),(1379,140753663402201),(1380,871587468889126070882539372576),(1381,29319698112917294823981078),(1382,1004408280489803840),(1383,10551803340134145040406),(1384,106690950599804599530684447),(1385,8523382168583801094294),(1387,65289927079803932852248712),(1389,8523359632991465046131),(1390,981886983751221391),(1391,26296202859679909463449626),(1392,26599578134303431016497166),(1393,26599578080272879938953242),(1394,1121528813870129336),(1397,1085494518957400233),(1398,12987052816778052313120),(1399,1540347084392824919),(1400,15705292993),(1401,1085495068511805582),(1402,129205502664768),(1403,119861063278730),(1405,16175055041),(1406,633900564749437275705580118194),(1407,1080986518665691169),(1409,106115489931417),(1410,37783212025555599678210098),(1411,4612122915974116999197),(1412,999917878962176135),(1415,10551929453568162258970),(1416,4503237210804313755287719671758870),(1417,12886401088),(1418,1040455771018903687),(1420,126035128862779262621941786),(1421,1121523315976364201),(1422,1121520564311597170),(1423,8671014676764995158130),(1424,1044962122311319752),(1425,1121530463808970968),(1426,1099007517198532722),(1427,1711502556964552764),(1428,1121511768218574962),(1429,12765561280205473407007),(1430,15705227350),(1431,11437373169657520209951),(1432,73752592536779443454320793),(1433,1062978719844090060),(1434,1058446529894113433),(1436,13873000950870357991512),(1438,16712081630),(1441,837768498281513018),(1442,134150553231474),(1443,8523395679382683050007),(1445,1080993118353596618),(1446,1053959970750283865),(1447,12618009843415447429145),(1448,11409776786),(1450,10588822942266880737311),(1451,277330306866150144393750085666),(1452,710654962694531072836135034905),(1453,1153027620029702304),(1454,9187564043226314358984),(1455,105563317084184),(1457,103366643630131),(1458,3039579),(1459,999917328870269063),(1460,37783175050993312446734415),(1462,1666456664415027250),(1464,1085494518957662409),(1465,1121523315976626377),(1466,1080993112984207494),(1468,132506722107585),(1469,12081004712),(1470,1062978720179503218),(1472,75264524642103369219285107),(1473,140750441906333),(1474,57128423418805974448898184),(1475,916177787583101432530488442964),(1476,1085496717980950733),(1477,842273747646120104),(1478,8523395679382683443335),(1479,37783211944481459865616416),(1480,309521584070553915114050027549),(1481,14020088496554242416693),(1482,1121528814138876077),(1483,999920078253801619),(1484,1819510327235371014),(1485,127008761258150),(1486,136355885252797),(1487,6863008536324243087438),(1488,8523395679932774531207),(1489,6899902032168378056819),(1490,29319845686869884500394006),(1492,63475173277808086433841299),(1494,6369280797389296321101713841291323),(1495,94905288935630121780789279),(1496,106115557187752),(1499,842274297670320242),(1500,9482743470853809397874),(1502,5050916748228279694518374927663136),(1503,1121515067424546930),(1506,7785363769252576936051),(1507,5821668117791996939387748397580320),(1508,15503655095),(1509,1044962122311344342),(1510,986406526230118514),(1511,136902150979737),(1512,98967590625448),(1513,1121528812863561843),(1514,1153054011463368891),(1515,11806479192865622130720),(1516,9482612859316515086483),(1517,11806479192865622065184),(1518,6936818044912748806259),(1519,3579060207452397232153),(1520,131953946189936),(1521,9445854480806043885682),(1522,9187482970185811812533),(1523,134705007009907),(1525,7969817691493806317718),(1526,9187564043226314358899),(1528,1017933924591100018),(1529,5050916748228279694518374927654944),(1530,9150643533480057020530),(1531,1067475172176052429),(1532,828762948831117480),(1533,846779546565034098),(1534,1121511768487010418),(1535,779210707002572936),(1536,118209782292633),(1537,1121523313761656947),(1539,5030619471559233034823523358998559),(1540,1004423126850265222),(1541,8191340768109532520602),(1542,37783396492999085485949016),(1543,11437733490063571353655),(1544,14020088512500852293692),(1545,15436611648),(1546,126456388042925),(1548,10551929453568162258958),(1550,8670956105778502656114),(1552,1121520566325100658),(1554,86441553801713007995387935),(1555,34758831188952601950634006),(1556,851282596369686674),(1557,9445818447611649433760),(1559,8191345281052122964082),(1560,1085496168560271475),(1561,633900260636207286206967578776),(1563,9445854489054595588249),(1564,12618090910408166268950),(1565,1116998272919207993),(1566,309521584070535900715876286496),(1567,846779544820039794),(1569,16926990841650492131713038),(1570,9187564043225978699891),(1572,70428120319816605694771338),(1573,15436562490),(1574,12349530278),(1575,1360011),(1577,1022419931227078791),(1578,127558852821161),(1579,15704965174),(1580,140750441906209),(1581,1925259),(1582,309521584070535900715809177632),(1583,1360007),(1585,103366643654795),(1586,16108044367),(1587,86446239720617418101612566),(1588,129205167079578),(1589,1058472919582457970),(1590,14020088505352482938909),(1591,128655344107686),(1592,8671010157771130781831),(1593,102816485294234),(1594,1153027618821636249),(1596,8228117154419027738777),(1598,16107618358),(1599,1098981675721973874),(1600,1121523863517569138),(1603,1121520564580032626),(1605,842273196212314227),(1606,15503540393),(1608,103366643761299),(1609,614076294640027436117242904608),(1610,10551947455322220896270),(1611,1058472920589344882),(1613,1117016964818419826),(1614,571996609764109550677930729494),(1616,11409670183),(1617,1117016964482875506),(1618,1085494518755958899),(1619,98416425255046),(1620,8338874179505261527154),(1621,8486502191235264069766),(1622,999917878961627271),(1624,846779546565165170),(1625,1098993770350174322),(1626,846779545558401138),(1627,127005942538390),(1628,80273879416966),(1629,8117432186925086769185),(1630,6272586602631016144947),(1631,9187518997881440100524),(1633,4503239691824098032424754027577386),(1634,111829918476942290041921591),(1635,129204025663563),(1636,9187564038826791084185),(1637,11437499272096421175334),(1640,98967590600734),(1641,127008760782983),(1642,986406527370879090),(1644,15436890285),(1645,37783396411922745173434393),(1646,129207784399021),(1649,102265051004955),(1652,12617969311018801094687),(1653,936861433173614728),(1654,1116998272918429726),(1655,136355146047575),(1656,925792),(1657,1966176),(1658,12987070831177165439005),(1659,12617998506),(1660,12617998509),(1661,12549627934),(1662,1121502422637977753),(1663,129204697235598),(1664,100617260572807),(1665,1121498023584948377),(1666,36574286124867380379582496),(1667,1153054011463368876),(1668,36574286124867380446691360),(1669,102816283992218),(1670,1116998273120755879),(1671,1040455773099180166),(1673,1058473471284396146),(1674,1121525515335049330),(1675,12416532649),(1678,12416524427),(1679,16107061278),(1680,9150566928848098377817),(1682,8634076146023963771018),(1683,12885540897),(1684,118209782366343),(1686,64684246315537051739750414),(1687,1392779),(1688,10469859356),(1689,1058470171877269642),(1690,129207784521915),(1691,9003029023752843591794),(1692,1053900593833893959),(1693,1040449174217474163),(1695,136902151053472),(1697,15503999111),(1698,1384583),(1699,6383294111765815738503),(1700,126456052400296),(1701,1392786),(1702,9799065630),(1703,36574249186331140179812377),(1704,1237127),(1705,824242854582894678),(1706,140753663484105),(1707,869298643206905886),(1708,132506923581613),(1709,124257498996850),(1710,66497856869815823421882521),(1711,8191345281055142944907),(1712,8670969634721742692491),(1713,129208119345182),(1714,129758144512139),(1715,2028471242300489109506482273075206),(1716,12987016787981905813536),(1717,7969898749689559433364),(1718,7969898769480768733332),(1720,869296444452053127),(1721,1058472919582482546),(1722,71032730830600308893786227),(1724,837770698042974323),(1725,132506655146153),(1726,9150449853955188408377),(1729,8523413693229423755432),(1730,66799055180945065252061320),(1731,1116972981198831730),(1732,1153046312129896601),(1733,999914576467411037),(1734,98967590600846),(1735,65288746582760457151651976),(1736,119311374590104),(1737,132504104698040),(1739,9187564043225643245683),(1740,8043744285425212391538),(1741,102265051635847),(1742,37783211921949165929889821),(1743,981890278393331745),(1744,6936818046562150465651),(1748,299610809352780439751368302624),(1750,1040449173277950067),(1752,136902151184556),(1754,9150666030035837517881),(1755,4239479217460481894408915371786376),(1757,1058465771750236275),(1759,115461405974642),(1760,1153058409375310005),(1761,869296444452053131),(1762,9445854489602136907926),(1763,1062978719844090065),(1764,1080993118353195178),(1765,98967590600871),(1766,1116991675178483832),(1767,1032495794575179479080858001434),(1768,78074721927201),(1769,1153054011328569487),(1770,15772123323),(1771,633900564269754368099884785778),(1772,981870491076845706),(1773,15772000422),(1775,1058472920589369458),(1776,968375087236792473),(1778,8523287577596651708530),(1779,68725718106141),(1781,124806650757288),(1782,633892705772207930005364375705),(1783,64987289796530653948436616),(1785,8671010166016729825418),(1786,9445854491254290030706),(1787,1153027619828211773),(1788,136354072559709),(1789,11409866887),(1790,94904919883651758474739738),(1792,13024518337396371808312),(1793,544759812652633238847762882674),(1794,1153027618016272414),(1795,1058472916428152946),(1796,35063091916325800731099158),(1797,15771943051),(1800,127005942538418),(1802,299616551934913580619228512281),(1803,7121289991997579591795),(1804,309521584070576447957808676896),(1805,127001244287006),(1807,1121528813870317752),(1809,1153027619090071694),(1810,129208119943337),(1811,11437499272096421175318),(1812,1022419932166848682),(1813,1121521114201645228),(1814,8670811972445465002098),(1815,1053941280395296874),(1817,103366643785875),(1822,98967590600782),(1824,981870484633411611),(1825,1040432129639604338),(1826,950359589014364275),(1827,136355548954703),(1828,352295),(1830,1035926881885814886),(1832,119857236893723),(1833,77380402909691622370549912),(1835,9445854480805909438578),(1837,96718677800160054364004384),(1838,10588822941716789379103),(1840,11806208974138932191257),(1841,7932928700348475007112),(1843,129205166997661),(1844,968367938397724810),(1847,16107987058),(1848,1157543865919889555),(1851,71031291804382835762086022),(1853,15503646862),(1854,127244054745456930695086105),(1855,1121530463808970936),(1857,131957167767739),(1858,123617129618052973334986786),(1859,128653330194523),(1860,1117024664487215287),(1862,1966314),(1863,1053928081825996833),(1864,16644915320),(1866,15772434571),(1869,12282085511),(1870,1417355),(1871,1711498158918238268),(1872,66196068168295132548989075),(1873,10552181678238582693913),(1874,990912328639266843),(1876,1085496717511073962),(1878,67964488909673283996701188193312374818),(1879,128655746220065),(1880,64987511238522682488291475),(1881,11806461178467179749408),(1883,1359887),(1884,1153027619626918041),(1885,37781108803954885181751310),(1886,1053928081825964123),(1887,11437274089915626496022),(1889,1117012562409168989),(1891,9150580471538388451442),(1893,1917052),(1897,319503),(1898,85767141990461),(1901,102815813828687),(1903,12986944725439192760335),(1907,1121528813870096557),(1908,3579060206902842753046),(1909,15705047104),(1911,1966187),(1913,119853277749326),(1915,1040453574210543751),(1916,77380440032884794013974680),(1917,12550774926),(1918,128653061644312),(1919,15704719384),(1921,633900564306647844700552495256),(1926,828762946549137542),(1928,309512515282083774287235506190),(1929,206716307021912),(1930,11806956639297712128032),(1931,11843201539279130247199),(1932,8117414164280642871450),(1933,119857237680263),(1934,9445854480806043885734),(1937,8043618185727237677083),(1938,963870385950048399),(1939,8117490718327281238164),(1940,9187564038827596390553),(1941,66196547657538609962229900),(1942,986374640459890766),(1943,42885316059195),(1946,1153054011530363053),(1947,981834201152593979),(1948,842259452384034912),(1949,52780920709179),(1953,132506923557069),(1956,779210707002663047),(1957,6973711527561803710492),(1958,1085480220876841096),(1959,100617461899402),(1962,1080962878159519856),(1965,1053962166686457949),(1969,9187577549626411516057),(1970,129207784415405),(1972,1035927976699158551),(1974,15704997946),(1975,1085495066498539680),(1976,131954280882240),(1977,16108044384),(1978,6862891410292029530143),(1980,1004408831118409881),(1983,1117012018962522312),(1984,10469998625),(1985,132504104665241),(1986,122608500015257),(1988,1080990364205138054),(1989,122608499892377),(1990,828762948696744074),(1995,9150422813660022513722),(1996,85772108308513),(1997,1116976276981882958),(1998,122608499925149),(2000,1116976278793887833),(2001,122601586999374),(2002,9150589446846235230297),(2004,85768417288270),(2005,7896035226496384827538),(2006,136902151053469),(2008,106115221528733),(2009,132504104665245),(2010,132504104698016),(2011,8043649714780571410522),(2016,981886981669904411),(2017,140750441783453),(2019,1116976274834137118),(2020,1085496168560468137),(2021,56826413324833400894414988),(2022,16711688345),(2024,981886983817388059),(2025,131953878229050),(2026,309521584070576445756839034909),(2029,869297544769020057),(2031,1884256),(2032,11585046203638290464813),(2034,1392655),(2036,7121294487350735511648),(2039,9150666051479267885225),(2041,119858848432296),(2042,16108011616),(2043,1966310),(2044,963868736749756550),(2048,16644964472),(2049,1153027620029595805),(2050,8892393622248183554218),(2051,136905372786893),(2052,117656066662489),(2053,12987070831177367224352),(2061,15772000398),(2065,309519768837001462063827255318),(2066,1917158),(2067,1884284),(2069,9150548929847785488473),(2070,1117024663345430617),(2071,7932964726946336424000),(2072,15705260122),(2073,6789108968389319221384),(2074,9445602255036648521824),(2077,633900562867603635371987148896),(2078,9187564022331163779168),(2079,129207784661131),(2080,6936682921528952782988),(2082,1035933474257379361),(2083,6789163013784072274067),(2084,7084207325725359611937),(2085,12986944727088460570656),(2087,119859653066785),(2088,15436824666),(2090,16108044394),(2091,16107913306),(2092,15348200029416728420384),(2101,16107143247),(2102,1966204),(2104,16711925953),(2105,105565598990369),(2106,1892487),(2107,102814874558598),(2108,1022419930287661190),(2111,127008761372807),(2112,842259452384034894),(2113,869297543762387097),(2114,102815814008966),(2115,8154397733216500940936),(2117,11806758473767282212896),(2118,129207449002171),(2127,129206643695786),(2132,12550774923),(2137,127008761233591),(2138,113643639274792352479641625),(2139,1004420377198420115),(2140,26297162157915291007500302),(2141,8560036900521772703815),(2142,284752505349182113926925770781),(2143,1400667868462891030),(2145,121510666264714),(2147,10588949044705781800982),(2150,9445854496201488539832),(2151,77380440032882043422941354),(2153,16711606441),(2154,1044962122311319761),(2155,1116998272918601785),(2156,12618117929806504124441),(2157,9150666051479267885222),(2161,616563963369134864528970277043),(2163,122608500048056),(2164,284752808613717738307371589654),(2167,114359947960455),(2169,66496823744058005826723980),(2171,12953542829),(2174,1121528813870080173),(2179,11806974655895244832800),(2182,8855419042361449373723),(2186,284752808613717738307371589657),(2194,2398324455051618361358),(2195,8043613682685285965914),(2196,15237447501882203758617),(2197,936854835633946760),(2201,12886147105),(2203,1080981568514555993),(2204,14630494238),(2206,102814740209757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71462785631d29 0x3440c183b120ea 0x234c064857b0216 0xd3c45a813904c2) (w 0x2874733884b04ba 0xea441784830a0a 0x196c79a8a5b1fe6 0x3f7c2e488cf0a52)) (q (w 0x1422064ca39111e 0x4343ca818385aa 0x4e412e8f430192 0x120c50e8e671096) (w 0x22d413088d3069e 0x296c7f983a9105e 0x233c294865b1e6a 0x28e44478fdf0b92))) (q (q (w 0xcbc02788648193 0x97427b85230f72 0x9740c1879511aa 0x22d41a784830272) (w 0xec61d4882f0a52 0x23543dc8b9110c9 0x212c6ea8e671762 0xea441780c90762)) (q (w 0x234c2418a5b1fe6 0x196c79a8fdf04c2 0x172446785291472 0x24dc65b40c9911e) (w 0x60e12e81828763 0x1e3c7cd82df13b9 0xf46054885f113a 0x8f45e88b352049)))) (q (q (q (w 0x93c1e9824d03ce 0x84c3d4423d8cb6 0x3a3411789930762 0x3cbc394422f9fee) (w 0x8f4038894b0cf2 0xf440788c01045e 0x3242418fa310be 0x11fc294834f04c2)) (q (w 0x79c637423d8152 0x22ea1e8d0250ade 0x3fcc1d483d39476 0x3c4600822f1e6a) (w 0x32411e83d10b9e 0x196c294834f061e 0xf4e2e783d2892f 0x204c194832b0d7d))) (q (q (w 0x329c14c820511be 0x7bc1038a5b03c6 0x93c5e8854b00e2 0xea41638a85043e) (w 0x2f244c981e7048a 0x17241e8849707a6 0x324187865b047a 0x2a4294834f04c2)) (q (w 0xea452d8bd083c7 0x173c79a88bb1326 0x4e451f903120ae 0xd3c187865b03c6) (w 0x103c36441e38a52 0x3e9416a8c43055e 0x20b4461848b0f26 0x12e428a8492840f))))) (q (q (q (q (w 0x30f45148601097e 0x3f04307832f2046 0x81c75c886305a2 0x3cd412e8a5b1172) (w 0x230c41685cf07e2 0x40c445b880120ae 0x4e47208a3f026a 0x3aca11ec30f0cb6)) (q (w 0x3cdc14cca6b12d2 0x1edc04a88c487a3 0x81c1e88863009e 0x415c461882d04ba) (w 0x21d2103c8b71002 0x3fcc3e487a31d72 0xf4632d8f3514b6 0x3bac3e0804f0f35))) (q (q (w 0x199a1e8c58507a2 0x1cc41858aed0c02 0x142c40f88e90cf2 0x255472483168617) (w 0xc2c1e9c6cf0dc2 0x60c1e882d10fbe 0x173c1f885cd04ba 0x81c2a2850d0a16)) (q (w 0xd3c13081e3047a 0x3b0c06485290906 0x81c2a2850b107e 0x98406481e3047a) (w 0x81e2948483069e 0x75410589db1995 0x61c038824f049a 0x435c42f83d30cf2)))) (q (q (q (w 0xf46414825d113a 0xf4e21884bf10f1 0x14c429983e50092 0x61c595882b07e3) (w 0x143433c87230e62 0xb1c0ea82ac8917 0xc9c105836b0492 0x1b3c3708a6b062e)) (q (w 0x3de46c642ad84ba 0x1c40d18a251d72 0x19e424581870f66 0x255c07180df055a) (w 0x20a40c1878f07a2 0x3e8c44887f9113a 0x11fc0f1823d040e 0xd3c29484830cb6))) (q (q (w 0xc820f1c0c904c2 0x81e7a587b32102 0x143427183f109c1 0x3fcc0da826b040e) (w 0x774107821b20fe 0x93c12681d3204a 0x1c407180df14be 0x1c8c3988187030a)) (q (w 0xd3c29484830cf2 0x1fe44488fa30192 0x78c4228261113a 0x150c251423d88fe) (w 0x106419085f10172 0x14c429983270952 0x260434c872b02ba 0x10c02484e30e4a)))))) (q (q (q (q (q (w 0x61c0c280d500ee 0x1fe4130834f0cb6 0x24c0648fa30a1a 0x21142948ff304d6) (w 0xf4a021c47f03c6 0x14c429983e507aa 0x277c39584e309c2 0x120c021869d0d36)) (q (w 0x22743fc88910a52 0x11fc7d1850d04c2 0x254a021c0930192 0xb1c86b8e69018a) (w 0x2a8c4d184a91f36 0x86c842804301c6 0x3e8c0648261069e 0xaa423f81e3108a))) (q (q (w 0x10e0ea85291fe6 0xc9c5d88eb31dd5 0x12fc25684248093 0x1cac271853107ca) (w 0x1a7434d843113be 0x1c40c386cd101a 0x12467b8043049e 0xb5c74688970ba6)) (q (w 0x22441a7848320fe 0x78c4228261113a 0x143411e86ed0552 0x14a4064847f1f46) (w 0x2ec4759885e8087 0x10c0e98dd5064e 0x98444e85290906 0x8f437681e3108a)))) (q (q (q (w 0x8746188e8c8087 0x422c42f4049991a 0x24e10790f721ae 0x24c0218a352049) (w 0x2114154823d0dda 0x3fda021c26103c6 0x12602490250ac2 0x41fc842826b040d)) (q (w 0x375467b81d3204a 0x24c7f980431e96 0x124130823d0dda 0x14a424181e3108a) (w 0x9ac84240438552 0x33dc190907f1fe6 0x229c0e9902519f2 0x49409687b31cce))) (q (q (w 0x120c024847f1f46 0x2e2c2a540938a52 0x264c0f3820f0436 0x5762639024818b) (w 0x24c0218829018a 0xd3c29484830092 0x2a62021c1e3108a 0x15142d581251e6a)) (q (w 0x24e6ea8bb11cce 0x1edc4318b911189 0x2ec450e8093105a 0x375452f81911cce) (w 0x1f02049c0490cb6 0x17341a38ebd0e66 0x41dc23c85448323 0x42141358321024a))))) (q (q (q (q (w 0x41fc7f9819119ee 0x24c0e990310ade 0x9841a7865b018a 0x120c02180490192) (w 0x14a4241815d0a52 0x3e5c70a87888127 0x18040c440c590b2 0x412c2998493081e)) (q (w 0x18d20aec6790e62 0x1bb43b5836116ae 0x28a419d815d82ba 0x342442d84bf0972) (w 0x31475c88411afa 0x21343f785cf0b92 0x4dc411828310b2 0x183c7e040c58a8a))) (q (q (w 0x21644248545018a 0x646285885a818b 0x6442a280c51fa1 0x3cd452d8ff30752) (w 0xba44248c4b1eda 0x120c32d80430126 0x324130834f0a52 0x1bc4249404383c6)) (q (w 0x218c09c88408127 0xb1c09c8c26818b 0x400c08383271096 0x2a403780d906de) (w 0x196c89986fb0f2a 0x148a064c7db031a 0x235409c825d0a72 0x212c19388d31192)))) (q (q (q (w 0x31d41b78bcf151e 0x1f6c0c6865b0f4e 0x183c74f4191916a 0x79426183871666) (w 0x3408583df11c2 0x201c6aa8f4314b6 0x316c83a88cf0ee6 0x28e47ef85c90db2)) (q (w 0x644447865b14d6 0x4e402184830192 0x78e3ed8529116a 0x28e42e48f35119d) (w 0x223c32d8f3b03c6 0x22d4064819110ca 0x78e29484830086 0x229a103cdd51471))) (q (q (w 0x78c42582070092 0x22d40648191133e 0x12629484830086 0x8bc1d4861f1191) (w 0x30040788a391fbe 0x120c02188b50192 0x126024882f0a52 0xc82064c5c9119d)) (q (w 0x63463c826b0796 0x1b46f74191800a 0x267c01c80c314fe 0x38cc0c8836f17a2) (w 0x10c0c6865b1922 0x3d2400341918092 0x6344cf90491a8a 0x63432d836f03c7))))))) (q (q (q (q (q (q (w 0x4340368dd0840f 0x41240778037053a 0x81c63c83b9133e 0x6440248043031a) (w 0x318c6f6899e8323 0x634294865b0322 0xdc14e41918086 0x172426d420781de)) (q (w 0x367c2858026845f 0x12462c902f0a52 0x42a11ec65b0086 0x4746b5829f1662) (w 0x1b4130c0b9021a 0x14a40a9859902ee 0x267c0658191031a 0x196c0218c59205e))) (q (q (w 0xd3e3fb822e85af 0x2384291811f0216 0x35ac82482f9070e 0x349c0c68207023a) (w 0x367c09c899f0196 0x3d3c037825d205e 0x316423385290906 0xb5c11e81910cb6)) (q (w 0x47e02180490332 0xb5c08f8ac7045d 0x12462c8d270332 0x27da08fc0430cb6) (w 0x110407583bf00a2 0x1fdc10385210dfe 0x316408f818d158e 0x430c32d80430092)))) (q (q (q (w 0x14608f89c30a52 0x5dc03680eb04c1 0x32c02881530b32 0x267c0c8818d0a52) (w 0x146021865b18b2 0x1b45bd80391bdd 0x78c4cf818d00d6 0x12432d8c5900a2)) (q (w 0x2614513411f8086 0x17241d384db136a 0x120c08683c90946 0x2dc05c80051a4e) (w 0xec01c800d2082 0x54c06180eb1b0a 0x14a40c68191023e 0x31644cf805103c6))) (q (q (w 0xd3c021865b0092 0x634294811f02a6 0x196c62c899f1a4e 0x14602181910092) (w 0xfec01d80cd0215 0x111c6e881731976 0x24032807906ce 0x196c62c899f00a2)) (q (w 0x1460248043031a 0x316c08fc5cd1d5d 0x23e20c8c0431a4e 0x64463a8079151e) (w 0x646021818d0cb6 0x101a11ecf750f9d 0x9240ea823d1ca2 0x2dec163834d0472))))) (q (q (q (q (w 0xc9c3d38a8f020e 0xa40c6865b18ea 0x33b443440298152 0x3044291877d0272) (w 0x1bc1c3850b04ba 0x37847b188e108ce 0xc9c14a82a3068e 0x144014899f1b3e)) (q (w 0x10c29484830092 0x2042f7822e820f 0xe45bd8a690482 0x196c08381e31cc6) (w 0xa44cf8d270322 0x14a4241804900a2 0x3cd45bd41078086 0x173426d8eaf0296))) (q (q (w 0x30420c8cd270b92 0xa6c0c841e38a16 0x196c0288029020e 0x12402185290906) (w 0x1e3c0d7874a8053 0x23c40c6819700a3 0xa489980a90092 0xc243c141078086)) (q (w 0x10c0248029020e 0x63454f83128053 0x19847e183090cc2 0x2a402840439f32) (w 0x10e1848043031a 0x12614f82930c11 0x293a028cc5b1471 0x21847fa410789ee)))) (q (q (q (w 0x37520c8c02915f6 0x1bd42bb41af868a 0x33c42ab81b1076e 0x1d8c2fc86350c6e) (w 0x389c36589970eaa 0x23540c8860f04ba 0x351446981c105aa 0x1443ca81ef1f5a)) (q (w 0x28e40d7884b0b1e 0x40f46198fb280a3 0x14467980a90cc6 0x63437d87db01b2) (w 0x10c3ca80a900de 0x1467e190348087 0x6461b48fb11fd1 0xd440d7c49b10e1))) (q (q (w 0x3bc00181c084c3 0x205c03c81c085af 0x21c04883f314f6 0xa4267810d00da) (w 0x39bc30341c18072 0x134438d81c108e6 0x3340b7816d0226 0xb5c08c81650242)) (q (w 0xbec8418e6304f2 0x10c0e48b030072 0x2022089c18d0152 0x370c6b8806d007e) (w 0x4145ff8087011e 0xa42cc80cd0222 0x1ac410410586d2 0x5961b4817905ea)))))) (q (q (q (q (q (w 0x5be1a5834d1041 0x2b7402a80eb004d 0x1ac0558104804f 0x59417a8821004e) (w 0x10c089816f06d2 0x1540824027831a 0x1ac0bc81530156 0xda417a88b902cb)) (q (w 0xd340b242799f6e 0x142c0c882f51192 0x634021802704f2 0x32b2013c5050226) (w 0x1ac0e1817d022a 0x53c7c441658052 0x33408880910e36 0x431c2a6414f82fa))) (q (q (w 0x58c086811b01aa 0xa940a7806d00fa 0x37ac6b88b431b96 0xbfc16380a902ca) (w 0x50c09f836905ea 0x10c17a8d8c80fb 0x53c6a381c2829f 0x1bc09f814300fa)) (q (w 0x9c28281130152 0x1f6021818d06d2 0x1f40bc806b16f5 0x634021836905ea) (w 0x197203ec5050226 0x8b42a4414f86ca 0xb2c16985950baa 0xc4431b86330caa)))) (q (q (q (w 0x1dfc33d87630ee6 0x373439d87670eb6 0x10b423785df04ba 0x155c2b58e4c82c7) (w 0x1cec31985f90ae2 0x24743ab8fcd1b9a 0x13f40928a6b0dba 0x6a4296814f02c6)) (q (w 0x232428a82a504ba 0x37ac5a180071b96 0xd3449c865102de 0x9c03e83270696) (w 0x2a403780290a0a 0x2dea013c1130086 0x1f6089834b069a 0xda417a811316f5))) (q (q (w 0x53e021818d00fa 0xe0c5ff898f02c9 0x58e01481c3006e 0x263c088803f0121) (w 0xc0a1817902e6 0xa40a7806b02c6 0x63403e83690086 0x3a842678d6c807f)) (q (w 0x1f401f80eb0186 0x128201fc18d0086 0x41046c280b9022e 0x30c006806b02a6) (w 0x1f6014800901d6 0xa4250846d0df9 0x2434675414f8b32 0x16640a7810d022e))))) (q (q (q (q (w 0x2b7478c8dea829f 0x115437e81051946 0x53c06681150942 0x1f44b382ff0052) (w 0x416054836905ea 0x3bc00181c316f5 0xda417a807d020a 0xfc089818d0086)) (q (w 0x148c7e68dcc80fb 0x328a082c13904ba 0x2d0c6f581051f9a 0x19447db8c2902de) (w 0xc9c1a5834d1aae 0x1bc013803f00fa 0x9e08980430152 0x2f443d48e171935))) (q (q (w 0x205c5ff403f9bd6 0x385c10a81b5006e 0x59203ec3450052 0x70c01b8bff02c2) (w 0xd1410c8fdb00fa 0x1ac10c8fcb02c6 0x33f41a282f5007e 0x63402180271fb6)) (q (w 0x64c46440278226 0x33ca01fc7bd19a2 0x1f60c9818d1f6a 0x63403e801106dd) (w 0x198c4e1407d804e 0x1f60c6807d06de 0x14c60888690ef9 0x2d6c7c0823d0a32)))) (q (q (q (w 0xbfc1b2803f0fce 0x1bc0c682c705f6 0x1f419380430152 0x41601387a50fb6) (w 0x291460887530bf1 0x16943f041138fce 0x1f8c08985c50a6e 0x9741b886630cc2)) (q (w 0x44c57d8d1e8227 0x9047c0823d0a32 0x63401483430472 0x1f419380a900de) (w 0x41401387a50fb6 0x4140948352820b 0x232a082c07d004e 0x171446685c71c4a))) (q (q (w 0xd4c52e8193119e 0x9c03e8105007e 0x45674788cc8227 0xfc17d8f830225) (w 0x34c2089c0270086 0x45451c814f8326 0xa44b18c48822b 0x17ac38d84cb0152)) (q (w 0x10c33181150bde 0x9c1208239020a 0x297203ec07d0226 0x1f408280270326) (w 0x3e0a03ec07d19e6 0x10e021807d05ea 0x270a03ec10900f9 0x64c67841058086)))))))) (q (q (q (q (q (q (q (w 0x221c03e8011020a 0x42a013c0270086 0xf6c6054043873a 0x6e40db8ca280fb) (w 0x13845b28766820b 0x23c1ff80868213 0x1b403d8088811f 0xdc0c6899f021a)) (q (w 0x25e2089c0272266 0x1ac0858007073e 0x32b4044400780da 0x46c09080cd000e) (w 0x3bc01b8113040e 0x6340149133133e 0x41144654007804e 0x9c01b91328227))) (q (q (w 0xe0c047810a8243 0x3bc08d80cd195a 0xa44cf91330242 0x21f2047c18d004e) (w 0x486693811b8b92 0x44cc04784cb0e36 0x13ea003c027000e 0x23e014844b027e)) (q (w 0x153a0a9c5c510f9 0x1c014808f1abe 0xf32047c027133e 0x233c2bd839d0e36) (w 0x44cc01d85c91fbe 0x136a0b1c0271a4e 0x349c0b185c903fe 0x147c086851d004e)))) (q (q (q (w 0x267c0479133131e 0x4346b54163804e 0x58c07580c3131e 0x267c899808f0a3e) (w 0x11a446a408f804e 0x22438d815282c7 0x3cac757810b0076 0x1941ee805907b6)) (q (w 0x9c4cf9133031a 0x263c01d8dee8113 0xa5434141538a3e 0x112c758815302ee) (w 0x634044854f0186 0x9c4cf9133000e 0x50c09f854e8113 0x9c4cf808f0112))) (q (q (w 0x43cc22a4089800e 0x23e1c283fb07fe 0x282c066871f0a9d 0xa4047810b0dca) (w 0x3c44cf8007031a 0x27ca0a9c0272266 0x2e42a78add00b6 0x1734757835102a6)) (q (w 0x1c1d38d270112 0x9c89980f10776 0x1734693405b891a 0x132c38d811a82a7) (w 0x3c402d84a102cb 0x9c69391330052 0x349c0b2913280b7 0x44e46084165804e))))) (q (q (q (q (w 0x1dfc33d8773175e 0x97430785fb0eb6 0xa42508351085a 0x261c5d7416f865e) (w 0x389c1d186cb0fb6 0x126c1da82d104ba 0x44cc0b780d501d6 0x1bc044904f20e6)) (q (w 0xba0b7c02702c6 0xff4085842b0b76 0x3114066871e82f3 0x40c6e841918e36) (w 0xfec84f871f00ae 0x371c3a681910856 0xed44cf80652266 0x5e4075849b0a9e))) (q (q (w 0x16c0b2816f070e 0xeec00383a70112 0x15e0139133133e 0xe1404780b908a9) (w 0x12841a88d970856 0xa40b7838700ae 0xe9c4cf9133031a 0x16c0b283bb000e)) (q (w 0x349c08f80270112 0x9c08d4057804e 0x26fc193840680b7 0x92c6cb859903aa) (w 0x1c6c037843f08da 0x233c4f980d70272 0x1e4252849f0fb6 0x44c75783a3043e)))) (q (q (q (w 0xa42e485cf0b9a 0x413c8399133031a 0x59402b8d270112 0x267c003854f00ca) (w 0x3ac252408f804e 0xa402b8165011e 0x3dc202bc0272266 0x9c02b8d270e36)) (q (w 0x40e0138c12811f 0x14ec08dc3a31dd5 0x44cc43280290206 0x15e02b808f004e) (w 0x44a047c1f30da5 0x9c081cd270b9e 0x42c05c8f268227 0x3ac061853b0942))) (q (q (w 0x169c75741658052 0xa6c00682390b9a 0x47401c80b902e6 0x6340148ad70942) (w 0x9c69380c301d6 0x63408b809082df 0x14dc2d18eae82f3 0x1d8c3bf85f90b9a)) (q (w 0x12a42f685710c66 0x1bc12e85c910fa 0x58c3078d27196e 0x13440bc8027070e) (w 0x10041fa816102de 0x9c085907300da 0x14ec07580570112 0x35aa044c0290226)))))) (q (q (q (q (q (w 0x381c08f416f899e 0x16e475741799a4e 0x349c01385cd00b6 0x2ce40b14191804e) (w 0x1b7402d891d0bda 0x6444da806f14d6 0x41cc1c38d2702f2 0x134409280b7064e)) (q (w 0x5940ba817d0952 0x5bc085808900da 0x3ac02b8027031a 0x30c01481130a76) (w 0x24202dc027133e 0x1e42a740898072 0x234013800700b6 0x16c4cf854f00ca))) (q (q (w 0x15c0038027031a 0x94202bc0272266 0x153c4a8813d0186 0x267c8998057000e) (w 0x21ac4cf405b804e 0x44c02c8a5e8227 0x267c02d81410442 0x349c08f8057004e)) (q (w 0xd1c0b9405b804e 0x42a42a741138196 0x63403583491f96 0x267c8998057000e) (w 0x6340e0411f804e 0x16c0139133133e 0x5be0b58d2682cb 0x2c0a0800902c9)))) (q (q (q (w 0x9c4cf8057023e 0x267c0a0816e82cb 0x3d34004805b04fa 0x47c00591330072) (w 0x15c013818d133e 0x5e60788bea82df 0x44cc08f800b02de 0x48a0b7c18d004e)) (q (w 0x44cc01c818d1a3a 0x42c1dd80888323 0x5940b78191019a 0x504089811f0016) (w 0x63402b9133133e 0xf40b54089804e 0x3340858d270112 0x5e413e816f0322))) (q (q (w 0x2c004805b02ca 0x44cc4cf81410226 0x47c0c68057004e 0x3401c8d848013) (w 0x3ac061811302ea 0x634004854f027a 0x267c8998057000e 0x31a004c11f004e)) (q (w 0xe4085800d04d6 0x4f407580c31ad6 0x1b42a7810d1bde 0x267c08f800900ca) (w 0x1c013818d2266 0x65c3f0400780ae 0x2c46db40098f36 0x4152005c0c32066))))) (q (q (q (q (w 0x3c9408c80cd0e36 0x2a404380910016 0x38bc17d8039000e 0x634757834d0696) (w 0x22f47ad8a028017 0x11ac013c4fd0c12 0x3c940b483c30216 0x20dc003819b1852)) (q (w 0xd1442983270152 0x9a01eceaf11fa 0x11cc01e80b3016a 0x48c08c830111f6) (w 0x5c40b6816700da 0xbec7c580390016 0xd3442988fd1c5e 0x63419383450696))) (q (q (w 0x2a441b80070336 0xbd41b4400b9d5e 0x2c0c0c6806b1c5e 0xda2013ceaf0016) (w 0xe6757800b031a 0xf648681172255 0x2345258055001d 0x39c713860880ab)) (q (w 0x5043f0885312ce 0x2ffa02bc2c7106e 0x15c00780371146 0x1b4448e86370c1a) (w 0x106429787350e5e 0x1414277803d00aa 0x2a40c6904102fa 0x23ec25882c7004e)))) (q (q (q (w 0x38bc003819b05fe 0x2c581803905ea 0x1c6c746400f9d5e 0x3c06681110122) (w 0x3e013818d0072 0xbfc17a8a2b1d8d 0x14140548837058e 0xda4820812509de)) (q (w 0x2dc3f088bd01ce 0x2ac8208853027e 0x9c00780c31f96 0x1c0cd818d0016) (w 0x2475780a9106e 0xa8c71740099d1e 0x19841b6864b1a7e 0x3e0148af08017))) (q (q (w 0x4e4013cf5b0a89 0x1f840048897117a 0x23f41b18e8c8073 0xe645e803910a6) (w 0xacc4e68331011d 0x19dc3958a6b046a 0x1a7c34d89870eea 0x39c5878adf0d3a)) (q (w 0x16d41be403d84ba 0xb8436986d50666 0x1541448b9280ab 0x7cc25584af00ab) (w 0x389c15989cd0a62 0x1a6c3ba86770e56 0x15e12e869d0d3e 0x10bc30a84ab1c11))))))) (q (q (q (q (q (q (w 0x24774889680b7 0x20dc00788ab01ce 0x1da043c7e10152 0xacc299801b081e) (w 0x1df43bd86d10e62 0x14cc20788968113 0xacc046c6cf0e62 0x224043805503e6)) (q (w 0x4c409a80571832 0x16c1ab80fd007a 0x39c429825d11fa 0x20dc3f0800f1156) (w 0x203c46d80090152 0xacc00d83bc80ab 0x1cd419986d1037e 0x273416982cb1822))) (q (q (w 0x15c60c808900aa 0x3f401e8131026a 0x214c12e88fd06ae 0x1f8400788ab01ce) (w 0x236c00480a9106e 0x234597403d901e 0x203c02b8c19007a 0x3f41ab800911b6)) (q (w 0x39c429825d11fa 0x22ac3f080a9106e 0x746b3403d801e 0x33a402ac535075a) (w 0x191402380e721d2 0x1b3c398871715be 0x23ea02bc25d165e 0x22625880879f9a)))) (q (q (q (w 0x2446d880f00ae 0x1f84054883710a6 0xf428a800f1156 0x224455405791fa) (w 0x103444b408d801e 0x1c5439584870a6a 0x23e004869f0d36 0x130402786b103e9)) (q (w 0x1b3c15981f30036 0x33a402a84868123 0x4d404887170e62 0x2340478b0f0262) (w 0x3c45580e70012 0x203c3f080950f82 0x20dc429825d11b6 0x23f401e85150152))) (q (q (w 0xeb429a405580ae 0x14542f2861b090e 0x2c3308a24811b 0x121c25484b111f6) (w 0x3c45580e70046 0x68c3f080a9106e 0xccc19886748017 0x234005823714d6)) (q (w 0x1c5439582b303e6 0x1a7c34d89870cee 0xb1c02a8c190d3a 0x2543e0803d00ae) (w 0x203c429825d11fa 0x22ac073800911b6 0x1f840548837001e 0xa5c28289cc8017))))) (q (q (q (q (w 0x33f41a2814511f6 0x22ac05480090346 0xf601c800b001e 0xb84145828902b5) (w 0x39c56f82b303e6 0x1a7c33b869d0d2a 0x37dc0ad4055961e 0x15412f825b017e)) (q (w 0x3f41ab86890dae 0x20dc587869d0d2a 0x23ec17f86610152 0x10847c188f680ab) (w 0x15c02a861a80af 0x23ec5d284ab05fe 0x1f0467a86a70a32 0x2c3c34d872b007a))) (q (q (w 0x22ac073800911b6 0x23f43f080a9106e 0x6c159403d801e 0x39c34d89971832) (w 0x2734568889680ab 0x2a441b80090962 0x21c00788ab0fc2 0x68c1a2829680af)) (q (w 0x15c28285190f82 0x2c47e803d024a 0x13c746400b8152 0xf647e85190f82) (w 0x1c0469c84150735 0x1c3421d837b0982 0x7440780470002 0x29400584871832)))) (q (q (q (w 0x137439a86a3161e 0x1cac38884850072 0x39c01e80090a62 0x22ac3f080a9106e) (w 0x3c4558089001e 0x2639884b28003 0x43dc5d88db106d5 0x19c4304400b8cc2)) (q (w 0x341439a860d0da2 0x103c4f6400f8a62 0xe656884b30816 0x29cc1598a370ca9) (w 0xac47980e712a2 0x285444f882903aa 0x3fdc2cb869713ae 0xc9c3d48d17191a))) (q (q (w 0x120463982590b5a 0x87452f8c690b5e 0x5145b1402b8d22 0x2c1c42287b3060a) (w 0x13743fc82cf2046 0x222c06d888f032e 0x18a4548403d8052 0xaca023c65b0c8e)) (q (w 0xf14530405784ba 0xa429540878cb6 0x13cc519864a8113 0x23e32d8bfd0c4a) (w 0x387c5ca829f16f5 0x2d34048cb2314b6 0x173c2e691370aa6 0x1f742548a230b92)))))) (q (q (q (q (q (w 0x104444140a58052 0x227421981390aa2 0x89c3d840ab9186 0x87403190ce817f) (w 0x11c35080c78cb6 0x3f661c88c2819b 0x4464328c070fa1 0x94c59686811401)) (q (w 0x1a3c14741138052 0x1cd409a86ef0d46 0x1fa208bc4b31596 0x336c813411998ba) (w 0x1d143f3411f8bea 0x1a1a0adc873113a 0x30400b80350cfe 0x40424284870136))) (q (q (w 0x1c44288836101fe 0x249c19b86ef0d1e 0x2c1c3b687631a12 0x107c85a860f187a) (w 0x5e054815b05be 0x187c65283b119a1 0x35406d89f713ea 0xb7c2ee81ed002e)) (q (w 0x44c044815b0052 0x2c4a00bc0a9014a 0x15c485d40358152 0x1c643b684870c72) (w 0x36c16f81e706ee 0x1f6c469888f1fbe 0x2940898035002e 0x265c20c84b6802f)))) (q (q (q (w 0x26e32d8e27022e 0x20f43f380391139 0x4ac48b87608183 0x1a4c35487ab1046) (w 0x173c41a8ca51b26 0x30ec41487cd18fa 0x30453b82c705aa 0x2940148017051a)) (q (w 0x20a404d88448227 0x1d140f688910ff2 0x29dc14680a50bba 0xe4422409b8052) (w 0x1c843d541659046 0x20d4652841f1faa 0x20a463e88250b9e 0x12cc02e853082cf))) (q (q (w 0x4d43468731003a 0x22443fc86cf156e 0x4454713825d0306 0x26c0b281670072) (w 0xa3404480c114ee 0x44c0528029002e 0x30f4193803c80bb 0x3043a28829083e)) (q (w 0xa400b828d0112 0x185a04dc113014a 0x173441a8837194a 0x20a463e88250b9e) (w 0x1ffc12c830482cf 0x1fe442f85f302aa 0xc3c04d81670072 0x5c14680a500ba))))) (q (q (q (q (w 0x44c04484dd0052 0x102c00486ce80bb 0x1baa004d1151c4e 0x26e883841f1cfa) (w 0x26c3e881291ba9 0x1f544fb80090f9e 0x304089805d0f9a 0x22453b828d014a)) (q (w 0x2ada02ec0170052 0x26e88a825d082a 0x1a7c48e90b511a9 0xb5404d884b0f7e) (w 0x234c4178a39111e 0xa3453b805d0fb6 0x5e01480a5002e 0x17244678a5b00a1))) (q (q (w 0x1bec51c888f1fbe 0x5c0c683092266 0x14624180178cb6 0x32ca02ec27f2015) (w 0x4364544860d085a 0x9cc48d87190eda 0x47c625409b85be 0x16f413482868227)) (q (w 0x14f4575861f1792 0xa429e90db023f 0x2c54289412983ce 0x307413982a90a7a) (w 0x22c20b3c02904a6 0x59c500415b82b6 0x34120b3c029165a 0x1c3c21d845d08be)))) (q (q (q (w 0x4364243801d07d6 0x62438881350262 0x10645ac84b7154e 0x1fe44228899022e) (w 0x36c3a2809b1122 0x56c16f85dd02ce 0x14426e803500a6 0x5c05280290cb6)) (q (w 0x47c46740358152 0x28e44478fdf0b92 0x2a48998017006a 0x26e29e8c9c806b) (w 0x3c395842d2251 0x2474789400f8a62 0x2b0409c869f0522 0x15642af8a4c823f))) (q (q (w 0x14c400a883282cf 0x1b4439581010562 0x1c6438881350d1e 0x5619f8ae317be) (w 0x406883890f0f7d 0x2a6c2be90d50d79 0x1ad41c4802909ce 0x356c6c941698a7a)) (q (w 0x5a46ac80a31536 0x209441a8a5b0a7a 0x20a463e87450b9e 0x14c014828d18ae) (w 0x26c0b3889482d3 0x14c204dc2d5071a 0x1cac07f809702ae 0x1c6438886a30d1e))))))))) (q (q (q (q (q (q (q (q (w 0xcfc57189ed002a 0x359c5a7401585aa 0x30643888135003a 0xfa45ac8aaf161e) (w 0x196c08b8419075a 0x394c637409785aa 0x3bac3f28fa90ac6 0x3a3432d8165012e)) (q (w 0x3c1c69025193a 0x22443fc80150136 0xb54029803909ba 0x14453b81690182) (w 0x5c0148035051a 0xd2465a4097814a 0x3ea40a280ff884e 0xf5c0078c9d012e))) (q (q (w 0x541c6809b204a 0xe416a88910ff2 0x196c02980c102d2 0x13741468017014a) (w 0xd4014805114ee 0x110c6aa810a801f 0x2e246ac88c917ea 0x172429e88cf1af6)) (q (w 0x3c4478a391fbe 0x3e00b865b00a2 0x296c5bd40158612 0x3f7c2e488cf025e) (w 0x223c89986fb1f3a 0x5451c800f002a 0x6240f38eb6801f 0x2940ec8929002b)))) (q (q (q (w 0x23043ca80290f22 0x3b7c0c44017801e 0x121201ac92915a2 0x247433b871501ee) (w 0xd400b878680a3 0x1e0c0148791014a 0x1e2c46087950f1e 0xb1c65b4017801e)) (q (w 0x441a04bc02903b2 0xcbc3b687890dde 0x183c04b8c3d0c6e 0x3c46087a1014a) (w 0xa409481d8812f 0x35453b841f012e 0x2243c788c1002e 0x3c3c580290f06))) (q (q (w 0x1e040d28262802f 0x2b4429a86a70832 0x2a43c387a1031e 0x296c3cb40978f06) (w 0x3e742e78799025e 0x1e8c3ca80970df6 0x29400780290f22 0x1e3c007874b002e)) (q (w 0x3e0078eff001e 0x189458e826915f9 0xa432d8cbf17f2 0x110c1e3810a802f) (w 0x2ca41738d910c92 0x5c7268be30c4a 0x5e00780290cb6 0xbb204bd0e30215))))) (q (q (q (q (w 0x433204dc00f0052 0x11ac27984d91466 0x196c312808f17fa 0x1f4a047c00f0052) (w 0x3842060c0290b02 0x8da07bc3b11ff2 0x1cac243808d0732 0x1a7c34d8bc70e2a)) (q (w 0x35e2094c00f014a 0x10b4570412f85e2 0xddc0ea82b082af 0x96475f802482cb) (w 0x10b402486090c96 0x196c33b8715090a 0x59e0078625014a 0x16841978ea50f61))) (q (q (w 0x290c23588450416 0x274426c90b30b92 0x3a3407b8ef9024e 0x296478e849503da) (w 0x79c1d880af05ce 0x94c007865b048a 0xf442f40f78052 0x2194449884a807b)) (q (w 0x9420f803d0072 0x196c2bc8dc11e06 0x36c044800f014a 0xe60e4802904a6) (w 0x4d4098801d00ed 0xb3c56f9115007b 0x9743fc885f224a 0x7b463e82e90b92)))) (q (q (q (w 0x3dc01c812784a6 0x94c06d8089014a 0x78456d40398052 0xc0c04d41698052) (w 0xe40b48127194a 0xe6014800f014a 0x15e45f689a903a5 0x13d463941278052)) (q (w 0x3a342e1821d13b2 0x3346c881cd024e 0x5a60078029019b 0x32940b5d0fd0bb1) (w 0x1efc487908a82db 0x217c4c98829059e 0x3a342e4821d1116 0x3c014816d03da))) (q (q (w 0xe6044803902d2 0x10645ef839900ed 0x14040c4859f0bde 0x49409481350262) (w 0x36c32d820b0f62 0xcbc44a87f91122 0x3f7c3a29025083e 0x304c7fb80291402)) (q (w 0x11c417380890072 0x5b60078be508d6 0x1b0411382db04ad 0x2f1c2db87b11222) (w 0x6244b783930252 0x5b4126807113da 0x242c05285830216 0x22543fc889101b6)))))) (q (q (q (q (q (w 0x15045c4841f065e 0x28047ef8745204a 0xe46098ff70052 0x4a600782e70112) (w 0x1924314808709b1 0x196c1738129008e 0xe47fb8029001e 0x654414812f1c7a)) (q (w 0x150420f8cd91896 0x28047ef8745001e 0x22401c8c130052 0xac27a8d34808f) (w 0x304c3a2903f008e 0x28047ef8541204a 0xae04480290072 0xb3c3758bd7083d))) (q (q (w 0x3bac7b68c5702ce 0x7240e68045002e 0xac044800f0cb6 0xa412980db0aaa) (w 0x182c04b809e802f 0xf642788ddf1842 0x18bc060853d0e82 0x1d1c4c9403989ba)) (q (w 0x3a341eb809b0606 0x3c014865b0072 0xac0448017008f 0x5c0478046802f) (w 0x3eaa00bc02b0112 0x2ca41348e2b089e 0x11e0e6800f0052 0x20a40b386eb1cc1)))) (q (q (q (w 0x3c32d8df5008e 0x434c71e404781b6 0x21e7fb90250c3e 0x1b140c4807119fd) (w 0x45c37384190d36 0x21c41482cf1cc2 0x29432d832f008e 0x107c3fc889101b6)) (q (w 0xa45008fdf0e8a 0x402023d025001e 0x23c0438829059e 0x304c3a28047108a) (w 0x5c5008fdf204a 0x3c01480890056 0x29dc1678008802f 0x2bc3ed87cf0f9a))) (q (q (w 0x3c05289c3024e 0x263ea80290fae 0x270c6528b9519a1 0x1f44007800913ee) (w 0x5c4fa4009802e 0x5c02940098012 0x21ba004d1330012 0x11435040179576)) (q (w 0xbdc572402b9902 0xd2c5c14047801e 0x172406680a9173e 0x3c32d804703da) (w 0x11e00480290112 0x38f42ec85c91ea9 0x23e601800e810f 0x196c55d83c51701))))) (q (q (q (q (w 0x2c42240978052 0x270c0f685c90e26 0x23c04380971d1a 0xa453b800f008e) (w 0xf5a005c0090152 0x11e014865b0182 0x1cd457986a31d45 0x14f451c8c570966)) (q (w 0x15e455d88030832 0x35ca047c029051a 0x3a347378c7d0e4e 0xac0238087011e) (w 0x196c044800b00a6 0x24054828d001e 0x2745cf400b8052 0x2dec10e8d930696))) (q (q (w 0xbf46ac8d491b62 0x2248128ff71fbe 0x2a400780a50a82 0x1822015c00b0012) (w 0xfb450c84d90886 0x1e145bd8bbf0c4a 0x2248128ff705fa 0xa432d800b0056)) (q (w 0x2e00480a9001e 0x1bec7ce8fad2075 0x24007865b11e2 0x30aa004c00b031a) (w 0x371453b400b8cb6 0x3c014865b01aa 0x5a407b87868057 0x1e742bc802b006a)))) (q (q (q (w 0x1e2c00780a50b92 0x1e3c3c180290f22 0x2e543cb402b8012 0x3c2e6879b194a) (w 0xac3a580090f1e 0x2d7c3ca80890f1e 0xae00488e30012 0x11477e408f8906)) (q (w 0x243c7800f0cb6 0x25e004878f0e9e 0x3c2e680390f35 0xac04780970f1e) (w 0x243a7402b8012 0x1e3c015874e811f 0x2ae43cd402b8012 0x1e1c05285cd031e))) (q (q (w 0xa43c1878f0f22 0xac00788f10152 0x1e3c04780090f2a 0x7a40d940098012) (w 0x239c49d81470292 0x3f940c4400f92c2 0xa4401402b843a 0x25e1ac8932811f)) (q (w 0x43f4683409b9c4e 0x74a04ec65b0af2 0x343c04fcf4f00c2 0x14ac42184df1192) (w 0xa400481e71b5a 0x29601481e71a76 0x36b4687809f19a1 0xa40f3884309be))))))) (q (q (q (q (q (q (w 0x664052409f8012 0x313c7a740a5848a 0x172442a861f1686 0x14ac7b688451086) (w 0x2be00481e70052 0x3e67784b1001d 0x2413282e51c21 0x79c0148d3a8183)) (q (w 0x382c7a740af815e 0x74c56d81e70012 0xc3c42184df1a1e 0x3360f380090052) (w 0x2be014852b015e 0x2cc056817f00fd 0x297c63484811746 0x94004821d1286))) (q (q (w 0x11f427580bc81b7 0x24067829f0526 0x3f5420f40f7888a 0x3dc08e81a10f56) (w 0x3d0c08587ed019e 0x196c6aa907518b6 0x24c2067c0250012 0x3540678a9b0426)) (q (w 0x329406d8823157e 0x315c412882918fa 0x14ac41e882f136e 0x33e01480af051a) (w 0x211c42280351081 0xde43d940db81ce 0x49403881591a86 0x273465281d3064e)))) (q (q (q (w 0x441c1ae81850312 0x1bac34f872f1132 0x227486b8051039e 0xa414680e7006a) (w 0x1c54205848681ef 0xac568869f0d76 0x3dc439885f1dd6 0x33c073852b001e)) (q (w 0x3de01480af051a 0x32c0e282a11d41 0x1e348154117931e 0x162c0d0810b022e) (w 0x32946aa90751e86 0xe542e487c71202 0x33bc2588873113a 0x14ac004865b0952))) (q (q (w 0x3dc06d825d01ce 0x33c01480af051a 0x4c409a8076824f 0x43a401e87de80ef) (w 0xd43fc90d71a5a 0xf612e828d01ce 0x4a656884770d75 0x49c01e887310be)) (q (w 0x33c07380f701b6 0xf601480af051a 0xae015890f220d 0x212c07bd023083d) (w 0x21944df8a390056 0xa3406780e7007a 0xae014852b015e 0x3e46538e0b1ed9))))) (q (q (q (q (w 0x79c3638cb71c22 0x24201ec00905e6 0x172455f88550952 0x3db4422884101ce) (w 0x2be014828d1046 0x33e62b80911071 0x2440878b511745 0x23c63240f9843a)) (q (w 0x172407c812783a6 0x250c65e878c81f3 0xa34063821d010e 0x2432d8c370052) (w 0x3a32063c0f91052 0x26ca04ec0c7013a 0x33d424287b3085a 0x1a6c20f87150e56))) (q (q (w 0x1efc84683d90d3e 0x74c5ae8e8c818f 0xd44e580c702b3 0x27425484d5004a) (w 0x59e014828d0012 0x3e601280f91051 0x63c4e5821d1d51 0x59c254885f1dd6)) (q (w 0x2bc07c80e7013a 0x24014803d051a 0xa4066852a807b 0x264405f82b8813b) (w 0x7941cb83e3024a 0xb24197830f0196 0xb1c3258a6d059a 0x39c004841f2046)))) (q (q (q (w 0xa432d886f0ce6 0x1e3404340af821e 0xe543e180af010f 0x30dc2e4809110de) (w 0x19cc07380090cb6 0x49c01e825d0052 0x12a425584af019e 0x1724014803d0ce6)) (q (w 0x2fe01280ce815f 0x2b4429a8419002d 0x2bc05f80e7006a 0xa401e86730b92) (w 0x164c0d88b04802f 0x408c24982cd0d56 0x107c1f1860d065e 0xa0c17c81e50c96))) (q (q (w 0x9742aa80090cb6 0x163c0488899010e 0x19cc07387f91122 0x196c61b825d0052) (w 0x23c74640af8012 0x2be057808f83a6 0x19cc25484ab095e 0x123c43640bf8052)) (q (w 0x2bc21180cd9596 0x107c1ec851f00b6 0xe543d9800903ca 0xa433980e704ba) (w 0x21c0488899017e 0xa433980e704ba 0x23c004865b186e 0x23e80389ca810f)))))) (q (q (q (q (q (w 0x15411b40af8012 0x9545ed82b90dce 0x1264067c32f04ba 0x107c811805b0592) (w 0x2bc44c80cd0846 0x2fc3fc889107b2 0xe543d984d5131e 0xf8c33980e704ba)) (q (w 0xa429580871396 0x21c26a81590012 0x27400b885f1052 0xa42958009007a) (w 0x23c04840178056 0x28e42e4803d919e 0x240158017111e 0x187c0608cd0802f))) (q (q (w 0x247452286368057 0xac67691070dd6 0x1f5c3f384b10fa2 0xcbc582402b8052) (w 0x16b412c8a45083e 0x3d3c172819d1c22 0x187c6878cd10a6e 0x329400481e709be)) (q (w 0x107a02dc7cf0052 0x16c6768a450b66 0x1f9c258802b0f9e 0x32943eb89f70fa2) (w 0x72a015c0291386 0xac04884d509a6 0x5c4fb89c30fb6 0x5e00480290a56)))) (q (q (q (w 0xa41298d530a2d 0x14407e402b8012 0x26c5ed40518e2a 0x16e37786d10cf6) (w 0x31a46398ca50f51 0x17240a2874915fe 0xa4693852b014a 0x21e10e8017133e)) (q (w 0x2462cd85a12009 0x2f2c0ea857102a1 0x58c30780911a1e 0x14040358b7b022e) (w 0x42c09f84451e56 0x41d47a1898f0fea 0x136c6528d550b16 0x2432d81990962))) (q (q (w 0x349c2e4852b031a 0x974014819b01ce 0x41cc4cf80a500de 0x45a043c017010e) (w 0x2445bd8c9d0952 0x1114795850100d6 0x263c403810b027e 0x162c83a8f43074a)) (q (w 0x26fc4678ca51aaa 0x172403780e7010e 0x196c693852b014a 0xa40cd818d0012) (w 0x21e00b8387133e 0x21c04dc1531d5d 0x25cc5bd4087802e 0x52c2bc9007172a))))) (q (q (q (q (w 0x172401e800909b6 0x21c00b80091a4e 0x327201ec0170136 0xe1c67680d50962) (w 0x2074048818b017a 0x3cac750850100d6 0x42c061813f088a 0x3d0c1d2898f0dfe)) (q (w 0x35542c5806f20ea 0x196c29589c3013e 0x267c014819b031a 0xf400b8cfb0fb6) (w 0x5e01e89f70012 0xae014802b0519 0x35240598d0d208d 0xdd46348a991cee))) (q (q (w 0x297c4eb894300f6 0x257c81f8009043a 0x8ac5bd403d8cb6 0x40fc043c0091e9e) (w 0x15e07380568123 0x173c2588f69157d 0x27600b8c1311e6 0x20a486b80e701ed)) (q (w 0x40fc015809d10be 0x257c01e80911896 0x1504014852b0cb6 0x3fdc00b8fdf002e) (w 0x3564048402b802e 0x192c2c185e8807b 0x35245bd8d0312e6 0x2432d8cc91396)))) (q (q (q (w 0x35645c4803d0123 0x1504014852b0056 0xae00b8ff7002e 0x21144238b6910b5) (w 0x27d201ec2531092 0x4092015c02b002e 0xb72015c02b002e 0x5c7ef802b002e)) (q (w 0x39c0558858802f 0x90410990048057 0x69c17a8fb516f6 0x27652d80091f0a) (w 0x42f4174409f802e 0xdc41638a5d18fa 0xa34004865b034e 0x29601480170152))) (q (q (w 0x68c6c48c751b05 0xa432d8eb9144a 0x389430b40ab8012 0x5c04f80ab014a) (w 0x212c52a8eba813f 0x297403884f50326 0x84c80d8a2111c2 0x1e9c5478b7b144a)) (q (w 0x39c04e836f0112 0x27c0c6806f18ea 0x2a414680090cb6 0x368204ec029002e) (w 0x196c4e38343041e 0x26da04fc0170152 0x106429a86bb0ea2 0x2dec2b8800b1c02)))))))) (q (w 0x3f3416382f51642 0x196c7c28d55034e 0x74c054828d0012 0x329400b80ab1472) (w 0xb8052 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053948425945301089),(1,106113409409163),(3,1761313),(4,1826968),(5,72846414748462025798475808),(6,98967590600851),(7,74961924198260191886254167),(8,17248256028),(9,164713282907300581937537245383196120678425),(10,10552578042283247788054),(11,14966849651),(12,326707297479799010224456539914513796038687),(16,846849518089030855946956030024),(18,14564114486),(19,4746623621151732603012484549566490),(20,1827031),(21,5030577379782221039558510847983647),(23,616566985868119814990397153433),(26,1967611635298177712997310776205334),(28,616565172479421921543903936626),(30,74961444560395728753270842),(31,810742502202245153),(33,1040449725651321031),(34,9445854491254625575026),(35,1121523315774922866),(36,115461137539186),(37,1414163272303001611),(38,1117024664487215239),(39,132504104444057),(40,8539508527287539113596986302324758),(41,933918),(42,124824800856404757194203143),(43,93695994163116321102151711),(45,71947000857817277339220382600986361878),(46,309514329630174497402702463008),(47,102816619135090),(48,129207314391179),(49,134705946517685),(51,113648177592672550789120056),(52,71032583247640519962632307),(55,12214255649),(59,23576230351425398206750726),(62,67103463585864089290883211),(63,7969822186296669536399),(67,122607828828298),(68,1827034),(69,58492968948332319092419315865548873750),(70,67797768039999964398932169738355474454),(71,1121528813870325913),(72,75264524637604717662748844),(73,1472732059369308232),(74,309515236545769524621889232925),(75,6368961373795884011951493940174897),(76,1116976275706552375),(77,15705047073),(78,1058472920991293471),(79,122608097271923),(80,4766908530817115286564888622915607),(81,8228117153869539983414),(82,72543777262489925258051615),(83,37783101264017565484982304),(84,1581239),(85,127008559866013),(98,8043645209524696244251),(99,21468292129508691458781767526328972662796441608214),(100,16106913871),(103,37361029557394780168056576227783341733437218488351),(105,1103506163989913714),(107,72843573598554318691221644),(109,41210408780412767232747044755116130335),(110,1080984316958097520),(112,11806749441829015871520),(127,8375664074963968802930),(128,581888338956221946707763789855),(129,15436611617),(130,9150395788766475239538),(131,386275075653531644853609783351),(132,309521584070553929409513275418),(133,14228750536),(134,119311441690777),(135,131956093378672),(136,74962071650612846535794752),(137,69521278245993372564594713),(138,128653329702943),(140,299616249371295670502372409374),(141,8523260533453126893601),(143,164715609056293214607369159134857245483030),(144,16107700257),(148,2454411749009051605876224420995094),(151,1121498574078943347),(153,127005874348055),(157,222846737750257574251306500102),(167,702620372251713567),(171,63774084003459423694667790),(173,9150548936441365012505),(174,27368130127073746046780194727726509527060727008136879105745528029219299516426),(175,842273747042017394),(176,121510666362994),(177,12885917729),(178,130877657206841125934194710),(181,9187564043223696834728),(192,217903744039531901117022855194),(199,594240538555127000283929116703),(202,37783174906860529969782809),(205,14362001441),(206,129758144454795),(207,999901933895303246),(215,71032915266511447329529970),(216,194620672491619),(217,91819019944070),(218,94018043199622),(220,124804368777350),(221,299607786041985620508739362830),(222,1080944732324888602),(225,95117554827398),(226,99515601338502),(231,36574175444400187866800160),(232,968376186748067955),(233,15705333875),(235,1324114368224616454),(239,9187320822454533054599),(241,114852565094406982325723196),(246,131955757875312),(252,75264524655623513413435506),(254,842273745968218226),(257,4192877687674215211631825992392432482469347382),(258,19647110820264355939172366),(260,1044962119492378760),(262,1342130966025822218),(264,77380403098848854839500914),(267,71031144072793262534402093),(273,5030616993865876554747850454548614),(279,1080969470195392545),(280,47688082829932397421023843468236267546),(283,15089702383366206349318),(285,8486502173637977514081),(286,837755299107913761),(287,1927667096901771329),(289,72541305124040277894774806),(290,15503646784),(297,14362820694),(304,8671010164369073160306),(307,14942407690241203429452),(308,100617462112370),(310,102816485367922),(311,465519560400557409046023528562),(312,136355548930163),(313,102816619585650),(314,100617327632498),(315,102816350888050),(317,8191327264458147045523),(320,837769598262722675),(322,6863017558367844589683),(326,14362787926),(328,1349350269887736214376938461898709597021224982),(332,299616248522722925113529073690),(334,7969808679346279465096),(338,8338914727845095194738),(341,124252666609747),(342,129364508300989014944964634),(346,8855423561908492648595),(347,1153054011530428621),(348,284745856294081232413839851546),(349,14630494286),(350,6511203194343999572902320936321046),(354,8597025012095827361942),(364,11806479223652350337056),(369,11584848044704326213661),(372,16107651130),(373,127008761364663),(387,1116998273120780440),(389,71282305685716634040921000708099268631),(390,120409208348827),(406,4766915968734585979564082393727114),(410,75263749811297729922900116),(412,129208119607438),(424,1058472920454709362),(429,292673577661513987895267728940690815016991),(435,1269899),(441,131951194357894),(442,8670987648568349089959),(443,1950149900264267798),(446,1805998431794724936),(449,999917328266371207),(451,136352327729185),(453,4888632709881555368296136372732039),(455,4766915968432169989640401739473011),(471,93702598165047054264844328),(472,127005875413142),(474,71032915243979706371031154),(478,1823976541990764550),(480,8892398125847945208020),(485,7084391982655930638369),(491,140753193582761),(496,8892389100503392747690),(499,1062972114116157470),(501,1841990940500246534),(502,132504104640691),(507,129207784546474),(508,15503532174),(513,986406528108871734),(514,77380440032892491400659058),(516,1017933924456882290),(527,14967070844),(539,7505328435577908255056601729613842),(540,1824012830304206920),(545,120410819158130),(548,120410953375858),(550,118211661160562),(551,120410684416114),(553,579423041849184339849221587059),(555,124255217016946),(556,1058456975187476648),(557,846853145309220564801958363154),(562,136347294523470),(569,136355885293748),(570,9150562451642387767445),(571,217903744039531901117022855190),(576,129205234262170),(584,3894532158230787802892022227140639),(585,1747451636638908488),(588,1837523629186318408),(602,6826119560573819879577),(608,1769933346462318598),(612,136903762043084),(619,1117016964818444402),(621,1080969471202172961),(643,36272091640008665385730100),(644,16926990841650492131721241),(653,517249969361716922252418954640481151582236),(658,986407080079573106),(669,999917329071677587),(670,129208120270962),(671,15705358563),(672,15436898419),(674,29319845736435318991872026),(677,7932924208294927843466),(679,864771402066083873),(686,9482666903610414227570),(697,1053944579668476076),(698,37782916774043986778521632),(699,13282160193960348811304),(706,131956025860189),(708,1080992019110232232),(709,1085487917256876171),(710,9482572292279950385241),(712,8671010163816297185394),(724,136349643120727),(728,33853944816845430664527916),(731,14942425704640249831496),(735,8191345281056015335538),(736,7896107292887120011378),(737,131957301805228),(741,126456051654710),(744,1032479775902164654429017956383),(750,36574175444400737622622240),(752,14351832620417824284678),(753,511804786755282129721090455014657052999714),(754,15053106169082507141192),(755,309512515282083774287235506198),(762,126458467721309),(763,9482684926257677164683),(767,134705409843314),(769,124808731189362),(772,134154512908402),(773,124258908258418),(777,8191322759208849580167),(781,15052993577442018517068),(782,616565172184242473574168100978),(785,136905641074802),(786,136905640812658),(787,1010265462141132823407404638240),(790,136355885252788),(792,859166961513258265664530341919),(799,1085473625686319257),(808,869298643206906003),(821,16107659378),(822,849264650346164774728439889952),(826,15089887040847405711394),(827,3449143),(828,3514655),(829,3547451),(830,309519165923766794971811274812),(833,544751652587908354480348020884),(843,128108541165738),(845,3383583),(849,3547423),(850,14499591230488700059682),(851,106390084357094681826557981),(854,869297544567799922),(855,10884029392041627942946),(858,1017936123883069554),(859,981886975428763675),(861,12987052816778589241376),(863,33853612532238480413360162),(867,1121523313090437255),(872,3547447),(876,3383611),(877,2810171),(887,3547457),(889,1085494516071604377),(891,127558852821175),(895,80273610948638),(897,571983612040409045366091284506),(898,3383631),(899,3481935),(900,8523413677836462268531),(901,3187027),(904,3383639),(906,3449175),(907,3514711),(909,16174973137),(911,8117274542246364086411),(912,1085473624343945270),(920,3514721),(921,3579082731498452017181),(923,1080944184179867760),(924,8892199941071967682713),(925,9150395803062139527283),(928,1058470170803470504),(930,3579060206902305873945),(932,8670811987840976789619),(939,3449203),(940,1589834447854518322),(942,128655344107655),(943,549957784193497929607120731413282958934050),(947,13651153631026661179442),(948,284755830743754298146871984154),(951,136904701657257),(954,3416445),(955,102266997989527),(959,3383667),(962,129208052793517),(975,16107372568),(979,1153027620029595801),(980,98968060395688),(982,129208119943303),(984,18136064199188913963876374),(986,1085496166010282144),(989,132504104689821),(991,86446866914381592246091807),(994,6369226327423067943008630473195579),(997,549708852911251646710138282073),(1006,136353804386393),(1007,16926990841650492131721238),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1021,80273610948686),(1022,11140423695),(1027,80273610948704),(1030,27808651527870649867649038),(1032,1116976276981882910),(1034,284753715308100461477128036381),(1040,98967590600828),(1043,7084391971109716361277),(1053,127005942538291),(1059,1117010367815032890),(1063,105565599793213),(1064,8523395679382079324310),(1067,72846451641947976275509362),(1070,1058472920454586482),(1072,74962071826271373609713778),(1076,15975398314778928021559),(1080,1058472919313989746),(1085,68312278770055771986509938),(1086,131954281152545),(1088,8701693507767119348545638724198432),(1090,120409074057355),(1092,8634062633022300176498),(1104,8043744286519219970071),(1106,614076294639919340379128987678),(1107,103916399558813),(1108,123615579794298910191771654),(1111,136904701304985),(1124,98967590600800),(1132,837753100084658209),(1134,8892389116448727556210),(1139,1117021912754765944),(1141,1085496715766096032),(1142,1062978720179241074),(1145,16644882552),(1151,3246987287826171904014),(1160,19647258430245742634549270),(1161,864776896872423488),(1162,1117024659184681049),(1166,3449209),(1167,36574286156377732552253472),(1168,1058473471284658290),(1169,9150643533480191475826),(1170,15939103901042480971832),(1178,37781108803955435071840278),(1181,129205166981262),(1182,101167351931015),(1185,120409073991835),(1186,8523395679932774555783),(1190,842273745229897842),(1191,127558852731015),(1192,842271545871089778),(1194,11437526296992653131814),(1195,5192774738148786062753467663073302),(1197,11806479192865622130736),(1198,136355885252793),(1199,9445849990953801924781),(1200,136351992373368),(1205,309514328670813196232205615135),(1206,9445854489604284416153),(1207,19647258394216945615552526),(1210,3121505),(1214,29319845686888028321480733),(1215,549711876443407393187007512634),(1216,3383643),(1218,9187564043225978830963),(1219,3416379),(1220,2580767),(1223,121510733349021),(1225,15503646890),(1227,3383607),(1228,36574286156372784414244886),(1229,36574286084320138514333728),(1230,2629943),(1231,12886179873),(1232,26297162157928486757777430),(1233,16926990787607296603275286),(1234,6288081825264291465718382450753558),(1242,127005875388566),(1243,1117010367546597430),(1247,1116998272918749241),(1249,1966110),(1250,16107700288),(1252,127008761258119),(1253,136903761952921),(1254,12987052816778924843040),(1255,29319845722916825407553568),(1257,986407080079843475),(1259,15772115110),(1264,9150287688076464742427),(1267,12765664863547799822362),(1268,936843840987570318),(1269,132506654916777),(1272,127558852591799),(1274,1884190),(1275,1916958),(1276,606662256222175263997708968090),(1277,128653329965117),(1278,19647110820264355939139598),(1281,2535600816705977789725482202652727),(1282,66196252496120982392701068),(1283,981870487116439579),(1286,130304208887976),(1287,9445849990953869033640),(1291,842266599142613106),(1294,14631010397),(1295,72846304000435343800713352),(1296,129206173802669),(1299,1116998273120780461),(1300,37783211921949166198521888),(1301,2332704912893443004169322554933270),(1302,3039543),(1304,130307833036989),(1305,102816753819802),(1308,1917024),(1310,1153027619090071709),(1311,119859250315291),(1314,136347294523422),(1315,309521584070576447957741568032),(1316,8338910223695779127410),(1319,10469908508),(1321,19647221536763092773609498),(1323,129207784136843),(1325,1085496718316527785),(1326,16107405340),(1327,15772115086),(1329,864791192133902366),(1331,8191345281055680061587),(1333,11585073225236054728730),(1335,15436529718),(1338,1032514536947242088814227193882),(1339,117659959230487),(1340,986406529451376754),(1347,124807925784691),(1351,140750441848992),(1352,9445854489604351754355),(1353,842273746773524594),(1354,842273747041992818),(1356,8670834508587825594522),(1358,8338928240844812271730),(1360,999917328870744214),(1362,999919527894032538),(1364,1017928977057505394),(1365,1035946121862733938),(1366,999899733798363233),(1368,127007620407462),(1370,9482747978299311702166),(1371,16926990841650492131688462),(1373,136905372786896),(1374,126035128903319903525101618),(1375,240186967199484584104573526038),(1376,10551947470165694996502),(1380,871587468889126070882539372576),(1381,29319698112917294823981078),(1382,1004408280489803840),(1383,10551803340134145040406),(1384,106690950599804599530684447),(1385,8523382168583801094294),(1392,26599578134303431016497166),(1393,26599578080272879938953242),(1397,1085494518957400233),(1398,12987052816778052313120),(1399,1540347084392824919),(1402,129205502664768),(1403,119861063278730),(1405,16175055041),(1411,4612122915974116999197),(1412,999917878962176135),(1415,10551929453568162258970),(1416,4503237210804313755287719671758870),(1420,126035128862779262621941786),(1421,1121523315976364201),(1422,1121520564311597170),(1423,8671014676764995158130),(1425,1121530463808970968),(1426,1099007517198532722),(1427,1711502556964552764),(1431,11437373169657520209951),(1438,16712081630),(1442,134150553231474),(1443,8523395679382683050007),(1445,1080993118353596618),(1448,11409776786),(1450,10588822942266880737311),(1451,277330306866150144393750085666),(1458,3039579),(1459,999917328870269063),(1462,1666456664415027250),(1464,1085494518957662409),(1465,1121523315976626377),(1466,1080993112984207494),(1468,132506722107585),(1469,12081004712),(1470,1062978720179503218),(1474,57128423418805974448898184),(1475,916177787583101432530488442964),(1476,1085496717980950733),(1477,842273747646120104),(1478,8523395679382683443335),(1479,37783211944481459865616416),(1480,309521584070553915114050027549),(1482,1121528814138876077),(1483,999920078253801619),(1484,1819510327235371014),(1485,127008761258150),(1486,136355885252797),(1487,6863008536324243087438),(1488,8523395679932774531207),(1489,6899902032168378056819),(1492,63475173277808086433841299),(1494,6369280797389296321101713841291323),(1495,94905288935630121780789279),(1496,106115557187752),(1499,842274297670320242),(1500,9482743470853809397874),(1502,5050916748228279694518374927663136),(1506,7785363769252576936051),(1508,15503655095),(1510,986406526230118514),(1512,98967590625448),(1513,1121528812863561843),(1514,1153054011463368891),(1515,11806479192865622130720),(1516,9482612859316515086483),(1517,11806479192865622065184),(1518,6936818044912748806259),(1520,131953946189936),(1521,9445854480806043885682),(1523,134705007009907),(1526,9187564043226314358899),(1528,1017933924591100018),(1529,5050916748228279694518374927654944),(1530,9150643533480057020530),(1531,1067475172176052429),(1533,846779546565034098),(1535,779210707002572936),(1537,1121523313761656947),(1540,1004423126850265222),(1541,8191340768109532520602),(1542,37783396492999085485949016),(1543,11437733490063571353655),(1544,14020088512500852293692),(1545,15436611648),(1546,126456388042925),(1548,10551929453568162258958),(1554,86441553801713007995387935),(1559,8191345281052122964082),(1563,9445854489054595588249),(1564,12618090910408166268950),(1566,309521584070535900715876286496),(1567,846779544820039794),(1570,9187564043225978699891),(1573,15436562490),(1574,12349530278),(1575,1360011),(1577,1022419931227078791),(1578,127558852821161),(1579,15704965174),(1580,140750441906209),(1581,1925259),(1582,309521584070535900715809177632),(1583,1360007),(1586,16108044367),(1587,86446239720617418101612566),(1588,129205167079578),(1589,1058472919582457970),(1590,14020088505352482938909),(1591,128655344107686),(1592,8671010157771130781831),(1593,102816485294234),(1594,1153027618821636249),(1596,8228117154419027738777),(1598,16107618358),(1599,1098981675721973874),(1603,1121520564580032626),(1605,842273196212314227),(1606,15503540393),(1609,614076294640027436117242904608),(1610,10551947455322220896270),(1611,1058472920589344882),(1613,1117016964818419826),(1614,571996609764109550677930729494),(1616,11409670183),(1618,1085494518755958899),(1619,98416425255046),(1620,8338874179505261527154),(1621,8486502191235264069766),(1622,999917878961627271),(1624,846779546565165170),(1625,1098993770350174322),(1626,846779545558401138),(1627,127005942538390),(1628,80273879416966),(1633,4503239691824098032424754027577386),(1634,111829918476942290041921591),(1635,129204025663563),(1637,11437499272096421175334),(1641,127008760782983),(1642,986406527370879090),(1646,129207784399021),(1649,102265051004955),(1652,12617969311018801094687),(1654,1116998272918429726),(1655,136355146047575),(1657,1966176),(1659,12617998506),(1661,12549627934),(1664,100617260572807),(1666,36574286124867380379582496),(1667,1153054011463368876),(1668,36574286124867380446691360),(1669,102816283992218),(1671,1040455773099180166),(1673,1058473471284396146),(1674,1121525515335049330),(1680,9150566928848098377817),(1682,8634076146023963771018),(1683,12885540897),(1684,118209782366343),(1686,64684246315537051739750414),(1687,1392779),(1689,1058470171877269642),(1691,9003029023752843591794),(1697,15503999111),(1698,1384583),(1700,126456052400296),(1701,1392786),(1702,9799065630),(1703,36574249186331140179812377),(1704,1237127),(1706,140753663484105),(1708,132506923581613),(1710,66497856869815823421882521),(1712,8670969634721742692491),(1713,129208119345182),(1714,129758144512139),(1715,2028471242300489109506482273075206),(1716,12987016787981905813536),(1722,71032730830600308893786227),(1725,132506655146153),(1726,9150449853955188408377),(1729,8523413693229423755432),(1731,1116972981198831730),(1733,999914576467411037),(1735,65288746582760457151651976),(1737,132504104698040),(1740,8043744285425212391538),(1741,102265051635847),(1742,37783211921949165929889821),(1748,299610809352780439751368302624),(1750,1040449173277950067),(1754,9150666030035837517881),(1757,1058465771750236275),(1759,115461405974642),(1764,1080993118353195178),(1765,98967590600871),(1767,1032495794575179479080858001434),(1769,1153054011328569487),(1770,15772123323),(1771,633900564269754368099884785778),(1772,981870491076845706),(1773,15772000422),(1775,1058472920589369458),(1778,8523287577596651708530),(1779,68725718106141),(1781,124806650757288),(1785,8671010166016729825418),(1788,136354072559709),(1789,11409866887),(1790,94904919883651758474739738),(1793,544759812652633238847762882674),(1794,1153027618016272414),(1795,1058472916428152946),(1797,15771943051),(1800,127005942538418),(1804,309521584070576447957808676896),(1805,127001244287006),(1807,1121528813870317752),(1809,1153027619090071694),(1811,11437499272096421175318),(1812,1022419932166848682),(1814,8670811972445465002098),(1825,1040432129639604338),(1826,950359589014364275),(1827,136355548954703),(1835,9445854480805909438578),(1837,96718677800160054364004384),(1838,10588822941716789379103),(1844,968367938397724810),(1847,16107987058),(1848,1157543865919889555),(1853,15503646862),(1855,1121530463808970936),(1857,131957167767739),(1858,123617129618052973334986786),(1859,128653330194523),(1860,1117024664487215287),(1862,1966314),(1864,16644915320),(1866,15772434571),(1869,12282085511),(1870,1417355),(1876,1085496717511073962),(1878,67964488909673283996701188193312374818),(1879,128655746220065),(1881,11806461178467179749408),(1884,1153027619626918041),(1893,1917052),(1897,319503),(1898,85767141990461),(1901,102815813828687),(1907,1121528813870096557),(1908,3579060206902842753046),(1909,15705047104),(1911,1966187),(1913,119853277749326),(1915,1040453574210543751),(1917,12550774926),(1926,828762946549137542),(1928,309512515282083774287235506190),(1929,206716307021912),(1930,11806956639297712128032),(1931,11843201539279130247199),(1933,119857237680263),(1937,8043618185727237677083),(1940,9187564038827596390553),(1941,66196547657538609962229900),(1942,986374640459890766),(1948,842259452384034912),(1953,132506923557069),(1956,779210707002663047),(1959,100617461899402),(1970,129207784415405),(1974,15704997946),(1975,1085495066498539680),(1976,131954280882240),(1977,16108044384),(1983,1117012018962522312),(1985,132504104665241),(1989,122608499892377),(1990,828762948696744074),(1997,1116976276981882958),(2000,1116976278793887833),(2004,85768417288270),(2016,981886981669904411),(2019,1116976274834137118),(2020,1085496168560468137),(2022,16711688345),(2024,981886983817388059),(2025,131953878229050),(2026,309521584070576445756839034909),(2031,1884256),(2032,11585046203638290464813),(2034,1392655),(2039,9150666051479267885225),(2043,1966310),(2048,16644964472),(2051,136905372786893),(2052,117656066662489),(2053,12987070831177367224352),(2061,15772000398),(2065,309519768837001462063827255318),(2066,1917158),(2067,1884284),(2070,1117024663345430617),(2071,7932964726946336424000),(2072,15705260122),(2073,6789108968389319221384),(2079,129207784661131),(2084,7084207325725359611937),(2087,119859653066785),(2088,15436824666),(2091,16107913306),(2092,15348200029416728420384),(2101,16107143247),(2102,1966204),(2104,16711925953),(2105,105565598990369),(2106,1892487),(2107,102814874558598),(2108,1022419930287661190),(2111,127008761372807),(2114,102815814008966),(2115,8154397733216500940936),(2132,12550774923),(2137,127008761233591),(2139,1004420377198420115),(2140,26297162157915291007500302),(2143,1400667868462891030),(2153,16711606441),(2155,1116998272918601785),(2157,9150666051479267885222),(2163,122608500048056),(2164,284752808613717738307371589654),(2167,114359947960455),(2169,66496823744058005826723980),(2171,12953542829),(2179,11806974655895244832800),(2182,8855419042361449373723),(2195,8043613682685285965914),(2201,12886147105),(2204,14630494238),(2206,102814740209757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3294005809f0e71 0x31e2005c0170012 0x2be00b8009034e 0x3fba05ec0291b05) (w 0x27c05780bd1806 0xa4055800b014a 0x2e04e801703a6 0x5c00580ab0229)) (q (w 0xbfc873400b813a 0x2dec5068239141e 0x24054865b1a92 0x196c7c581a7151e) (w 0x27600580170012 0x2dea04fcc7516f5 0xdbc5478d490472 0x2a432d818d18ea))) (q (q (w 0x2747fb40a58012 0x379c684400b8016 0x291416387e90962 0x69c7e683710fce) (w 0x196c3ed8e050f4a 0xa400b80a9051a 0x14ba04ec0090016 0x379c60883e712ea)) (q (w 0x1f9c3f482410962 0x3f341938a8f16f6 0x1f6c70287a518b2 0x196c04e818d18ea) (w 0xa400b80a9051a 0xafa005c0090016 0x240f382e504d2 0x189473f40178016)))) (q (q (q (w 0x276005800905f2 0x1a72057c6d102c9 0x359a05fc32f0ba2 0xac429a83ad0046) (w 0x265c398848719d2 0x1bb43368515026a 0x396c6d489110dce 0x36a2060c2d1065e)) (q (w 0x3bac7488c5713f6 0x72407f86b4819b 0x350c0da40f78016 0x40fc278844f18d6) (w 0x224005853d17ea 0x73432d8d0681f3 0x39c1688c9c81fb 0x14c6778e9118ae))) (q (q (w 0x1d7460480fd0ac6 0x94c32d8d5518de 0x5c0e68acd0052 0x3a3404480f90016) (w 0x274746401781f2 0x2c32d8017008a 0x182c059807e802f 0x289c06984730366)) (q (w 0x436c02684f12036 0xbac6ac8d37207e 0xa429e8741017a 0x11604480090016) (w 0x1fe11182751369 0x15cc62789930386 0x79c0058bc918be 0x39c01a8fa881a7))))) (q (q (q (q (w 0x14c6778c57019a 0x94c0058acd133e 0x37ac05e40cd8052 0x11406980cc81fb) (w 0x2c0fc40cd802e 0x3a3408ac009115e 0x5c06681178072 0x31ba066c0890016)) (q (w 0x71c0ee8d450b22 0x28e2093c00b0052 0x5c09380cd008a 0xe408a8f72808b) (w 0x49c0668017008a 0x71200bc0890016 0x35544c7875d1c06 0x22432d81a10b16))) (q (q (w 0x2400b80cb039a 0xe607c8e8d0016 0x28140be84f31b7d 0x272c4c781a100da) (w 0x196c01c8e5709aa 0x2400b80cb0112 0x27e431640398016 0x3d942d284f509d2)) (q (w 0x1d0410982eb1a6e 0x3f400580290a7a 0xe406980458112 0x1fe4060406d802e) (w 0x3db407380351122 0x33bc7758e9118ae 0x4fc87940cd80a6 0x94c00580cc81a7)))) (q (q (q (w 0x3e6044841f0052 0x3554824898f01a5 0x6347a4806b0b16 0x224004865b01f2) (w 0x3f40368e8d002e 0x28e400b8039008a 0x5e01c8017008a 0x5c01c800b022d)) (q (w 0x296c86d40178112 0x77400580290a7a 0x5e09380168073 0x1ea422c84f10c15) (w 0x21a022c00b1bd6 0x3fdc32d895f18b6 0x284414406d802e 0x273444e408781ce))) (q (q (w 0x12c406040a19ad2 0x1fe4422889d0183 0x12c455f40d39122 0xa412988f301f3) (w 0x107c014825301a6 0x21c5378c130112 0x5c01482530016 0x2c029808900da)) (q (w 0x5c7ef80170206 0x1924754858880db 0x189426a89cb043e 0x196c0e48be31e9e) (w 0x2417980890016 0x70c13a8f8c81a7 0x2449e800b18b6 0x4548698044822b)))))) (q (q (q (q (q (w 0x24179808901a6 0x112069c06d002e 0x395c0448f290f0a 0x45632d80090016) (w 0x3fdc3c28f430121 0x4094069801700da 0x13cc54a4017802e 0x2c0dc81b51552)) (q (w 0x3a485b81fc80db 0x9cc4428d0100da 0x224004800b0052 0xe466e804480db) (w 0x3bac0a280f70a7a 0x5c044800b159a 0x337435a80bc808b 0xe6005853d0072))) (q (q (w 0x14d42b884190be1 0xb440578735124a 0x11462b8e9101ce 0x2c32d800f0cd6) (w 0x1b4014828d0112 0x14a007c0170072 0x1abc1d740458016 0x28e400780448123)) (q (w 0x342a007c0170072 0x3bec03d894312a2 0x224005820f2152 0x19ac04e816a8073) (w 0x5c007800b008e 0x31cc2798608801f 0x224005826d00c6 0x1b42e54047843a)))) (q (q (q (w 0x304a031c00f002e 0x1efc33c809d847e 0x1b41468063001e 0x3c8128029002e) (w 0x1214155863680c7 0x2bc29f87190eda 0x435c25880e70202 0x18c42f889d1052)) (q (w 0xa4007828d0016 0x3f7c022801700da 0x4547fb4045801e 0x3c00b806d0952) (w 0x89430e40af808a 0xe4c2f289cb0cea 0x2bc2438531018e 0xb3416487150e56))) (q (q (w 0x40420f869f0d36 0x2400587bf008e 0x1fe4448885f008a 0x20a4073800f112a) (w 0x1b4146808900c6 0x3c8128029002e 0x3c7ef800b00a6 0x7744eb83d6801f)) (q (w 0xe4014865b01fa 0x3c4cf814501ee 0x3c08180170112 0x14c5aa8c18801f) (w 0x1c412480a303aa 0x2dec1638e230472 0x69c1b78a8f06e2 0x24005865b1f16))))) (q (q (q (q (w 0x3c0548029051a 0x196c0d387a6802f 0x5e00b800f0012 0x28e4000814f00a5) (w 0xdc4547803f0422 0x29463a8fcd0156 0x196c0078017031a 0x2392000c00b0012)) (q (w 0x1ddc64d40099e26 0xe92005c53d06a2 0x42cc5cd800b1a86 0x2e29e81e71792) (w 0x20f4484832f14d5 0x354381400f90e6 0xa67e88c67002f 0x152c73884a91a11))) (q (q (w 0x9243f8865d058e 0x142c83a8c5b1792 0x214c01e885b0c1e 0x40f3884b10b2) (w 0xf65e287ca8073 0xfe4698df90a89 0x20ea01ec0f10079 0x261c2f38baf058e)) (q (w 0x4022022cac10d3a 0xcac12c85e30a96 0x82c1ae8361062e 0x316c5e48249058e) (w 0x11446a881f15da 0x261c48e86e70e56 0x2b0434e869f0d36 0x79c12285d30aaa)))) (q (q (q (w 0x173401c8139007e 0x7bc35f8204808f 0x1c4163881f11d2 0xcbc19583290f52) (w 0x26d41d88e7b196e 0x376c02380d50e06 0x4e40f382450ba6 0x28e2023c5cd0072)) (q (w 0x4e40238027804e 0x57201cc5cd0072 0xcec09b84bf0972 0x28a42a28d09066e) (w 0x35f442d860f0a16 0x1fbc42088591046 0x174c2aa884b109a 0x332c0f88090808f))) (q (q (w 0xc2c37686cf06c2 0xa643ef832b0652 0x23a441f825d05a2 0x4e42a2850b103e) (w 0x1b6197829880c7 0x4e403188d5105e 0x226285854480c7 0x18c048c86510ea)) (q (w 0xe40238139007e 0x36b425a40398aaa 0x79c3798bc90492 0x104c20890b8808f) (w 0x1bc073863109ca 0xe1c2198139008e 0x1c0cd913320e6 0x5c02240398072))))))) (q (q (q (q (q (q (w 0x3b2c00bc139065e 0x116122800b1eda 0x28e42580db04a5 0x1e438f806501ad) (w 0xd4442e80eb1b0e 0x4c3c480a302c2 0x151439981251fa2 0x208c6be885b0a16)) (q (w 0x21343f7885910a6 0xe402285cd1096 0x20bc044883e8027 0xd440d7887a80cb) (w 0x268c254900903aa 0x23a446a853d0522 0x39c1a88252814b 0x179c05240ab81aa))) (q (q (w 0x29616881390156 0x242013c5cd004d 0xfc0328027014a 0xe402280130272) (w 0x2c03f81b48027 0x2f2462790750492 0x2d414e402783ce 0x248c2288c551b96)) (q (w 0x325c2bd8b9b0076 0xfe29e8d590702 0x47401b80b501f5 0x32c26b8f7f0246) (w 0x2c7c2be8d9917ea 0x3abc29e8d59007e 0x267c003818d2266 0x173401c8013004e)))) (q (q (q (w 0x348416f8c3c8027 0x2f2201cc8c30f26 0x554014403fa24e 0x12f434d87750a36) (w 0x266c37386e9098a 0x1e4c01c82df17ae 0x2314307832f007e 0x212445b81e71bb6)) (q (w 0x179428d40299186 0x11843ba86b7046e 0x1ba40718299076e 0xcbc48f899b1452) (w 0x23143078e5b2046 0x2004014882d05a2 0xa64618849116e 0x21840ea81af0769))) (q (q (w 0x94c158835110ba 0x2ac37380c1132e 0xcbc4168eb305a2 0xa445a88c50016) (w 0x218c81888c3209e 0x4c40088b71092 0x20a472d889e8027 0xa642f8845113a)) (q (w 0x444e803d1f35 0x5c14c88288073 0x28fc44e889f065e 0x4c01ec85f108a) (w 0x217c00b889e807f 0x225c15d8b18808b 0xa42f386e90156 0xcbc022882921ae))))) (q (q (q (q (w 0x217c4228a3f113e 0x18ca01fc03f0026 0xfc4464045923a 0x4e0098d270026) (w 0x4c01e801720d5 0xf600982e920ae 0x4c2aa80631c8d 0x20a4036889e807f)) (q (w 0xba409c803f113a 0x4c82b8013007a 0xf4009887c807b 0xf42e48d26807f) (w 0xf600989c5007e 0x98201fce6f1d11 0x47c4d1902d03aa 0x36d474680ab076a))) (q (q (w 0x2154467803f1072 0x44340de8901117e 0x1724031c03d0026 0x126c0ea887080ff) (w 0x2ac1a8887b1346 0x94c2548e8d1cde 0x20a486b81cf0bba 0x1fc51f889d111e)) (q (w 0x4c01e8063007e 0x349a01ec013138a 0xf400981990192 0xf400989c4807b) (w 0x9241ad89088027 0xf60f38bc918b6 0x18e20d85150a65 0x1ac4f48f2b0e35)))) (q (q (q (w 0x7bc410407f8342 0xca406a86bf0762 0xddc10b881f11d2 0x6d45eb836106ba) (w 0x316c6ed8249058e 0x174c0f38bc918be 0x163431b40918dde 0x3543758bc5123a)) (q (w 0x211a052c9fd06c2 0x25fa057c4a913a6 0x14141bb80d5178a 0x18dc684884f0eda) (w 0x6d416380af187a 0x317c5e48c5b0492 0x212c0f3885b0c1e 0x400984dd10b2))) (q (q (w 0x11c0ad87a0815f 0x1c2201ec8d3007a 0x2f1439d85030b42 0x29406a81250762) (w 0x40f389fd040a 0x19c25489d2814b 0xcac1948b570bc6 0x6240998310817b)) (q (w 0xd74373869b0db2 0x2bb405e80a48183 0xcbc44f88d5103e 0xb1c105803d0182) (w 0x316c12481b500e2 0x93c39a876d1792 0x79c0488c5f1bb6 0x174c00985550cba)))))) (q (q (q (q (q (w 0x2e1a01ec001015e 0x16dc3a140918362 0xef435c40a58aee 0x2f607180af841a) (w 0x1acc3af8a2d075d 0x263c6b087ec8183 0x2e84250839d0896 0x146a063c001094a)) (q (w 0x1ba423083b70eea 0x1cf438580908197 0x2bb425c84390926 0x2474398863700c6) (w 0x1bac376847f0efe 0x15541b080a30dce 0x2114426801309ba 0x34e42c860f1096))) (q (q (w 0x10f43f8871b21dd 0x4ec0208ad30896 0x1374427833d0342 0x35e092885b0fde) (w 0x247c25f81fb0149 0x2963078c3d1452 0xfac06dc5e50a65 0x35c0c38073081e)) (q (w 0x38c06c8aed0f12 0x1a7c39780d501be 0x7c431a891d1332 0x21342e986bf03f6) (w 0x216c19d83370fde 0x183c06980a3014a 0x208c6be884b10b6 0x1554426884510b2)))) (q (q (q (w 0xf42e980130b1e 0x10741c8841681a7 0x1cf41de85b700ea 0x10b41e785fd0362) (w 0x163c28284fd09fe 0x10742d840d78002 0x15d42998463045a 0x18c06b89cf0cae)) (q (w 0x1dfc3ba87310622 0x4d409886d90e0a 0x1b9c37486ed024a 0x9742c78bdb0572) (w 0x35c32c40e9865e 0x1c1c3ab87730466 0x1b7c36e86d90d7e 0x163c0fb80970592))) (q (q (w 0x4d4092832f04ba 0x89c05e40d78262 0x4c406b896b2046 0x3a412e858f026a) (w 0x14440d88436817b 0xfac299873f0e1e 0x1cc03a840f01be 0x1d5c0c38185161e)) (q (w 0x1b8436e86790e62 0x163c26e80bd001e 0x974484881b11ca 0x242007c89d107a) (w 0xdf4258873d0e1a 0x2bb428882030b6e 0x24743988c1100c6 0x1bac376877f0eea))))) (q (q (q (q (w 0x183c41886e70dd2 0x103c11b80da8123 0x80c4e640bd80ea 0x3540638253136e) (w 0x4ac3d580bd0312 0x1cc448e831515da 0x1dec3bc86a30cf6 0x8cc11386550efa)) (q (w 0x2f6c5eb81f70d7e 0xcbc307809105b2 0x20c43f58025107e 0x962c784dd0aaa) (w 0x46b0832d1815 0x8143fe8dfc8123 0x21444c78091024a 0x75406a82530f92))) (q (q (w 0x25547138b2f05c6 0xd8437389970db2 0x31e00082d104ba 0x14cc41085051ab9) (w 0x684038840f00fe 0xe744c7809080ff 0x2adc06a84a501af 0x19c2548fa100fe)) (q (w 0x1cc43b18aed0bc6 0x7c466586cf132e 0xca435f81ef03f6 0x174c2aa83270656) (w 0x23a440f82d104ba 0x409587c9024a 0x89c1de80c080ff 0x389c188801f03e2)))) (q (q (q (w 0x1b9c4cb86d912aa 0x4d4098807f1d66 0xb4412e858f0aaa 0x2ba00fc8e9103e) (w 0x261c0c38dfd00e6 0x332c36786cb0cf2 0x37c07186bf03e2 0xa643ef832b0652)) (q (w 0x207c47480c7003e 0xb4412e85d30b1e 0x151c1f585e4803f 0x4c40d680e3097e) (w 0x30f448f8a29026a 0x183c036896b2046 0xb4400f8073865e 0x34c007802504ba))) (q (q (w 0x155400985d3007a 0x12fc28a8d66803f 0x28a409a80e30ece 0x1b4811877f187a) (w 0x227c373825d065e 0xa441490d708ca 0x3c00f88910ff2 0xf406985d30aaa)) (q (w 0x4ac065400f8026 0x396c61e891f1452 0x26fc197860f00da 0x231c46988d5105e) (w 0x137401e80d3001e 0xe4129400f8026 0x197200fc89d0962 0x3c012c0010cca)))))))) (q (q (q (q (q (q (q (w 0x2c0518822801f 0x3f4c007801311ba 0x3940ab89228073 0x14f409285e1153a) (w 0x3c005403d8002 0x1cc405e8b0e80db 0x25bc37386ed0d36 0x1fe1978ee917b6)) (q (w 0xb2430d85071d59 0x1cac1ae806303ee 0x1a7434d87750dce 0x1c4422d40a38956) (w 0x8dc39580af8e1e 0x1d420a8131017a 0x2afc0518189161e 0x20f4484832f00fe))) (q (q (w 0x1fe77488e51036 0x94c036808701f2 0x3c00984dd11ba 0x3c01f40a38072) (w 0x137403f403f8146 0xa94129808701f2 0x3c29e8013007e 0x8dc057403f8072)) (q (w 0x1b9c03a84150262 0x21c72d81bb1222 0xcbc005882f137e 0x137446e88d504a6) (w 0x201401c800f0026 0xfc064803f11a6 0xfa404980208073 0x1aec4e6842d0766)))) (q (q (q (w 0x24743988b250c72 0x1bb430686190e22 0x2f5c4cd86e70dd6 0x86258832f0aaa) (w 0x94c010800b21ad 0x224400988dd113e 0x94a005c89d108a 0x1b441482a5039e)) (q (w 0x2274447800b1132 0x4c007853d0072 0x38646d4883e8017 0x1b444d2400f8962) (w 0x17e406a81d50eb6 0xe7429b84a50ada 0x263c2bd84cf16e2 0x21d430780950f5e))) (q (q (w 0x209412e88670fe6 0x1fd2010c0011082 0x82c6b08ea90c26 0x183c04a8cc30f5e) (w 0x2e5c27c843d10ea 0x219c3f980130042 0x2104412825d10e6 0x60456540218002)) (q (w 0x12c40738b11024a 0x2094088802104a6 0x21944398013048a 0x86000800b10be) (w 0xe2c250844b0fe9 0xe6000810d205e 0x94c25880e70251 0x91441281110072))))) (q (q (q (q (w 0x4c01083d907ba 0x2c42f886510e6 0x124c01e8ae28043 0x18c288840b081e) (w 0x3ba456889cd0d76 0x12c41228825010e 0x8446e887504a6 0x210443387f30026)) (q (w 0x2c42f886510e6 0x2e005885f1ee2 0x2a742218e070769 0x44ca010c0010a7a) (w 0x3240058007008e 0xe60058d270332 0x89c06083ef04cd 0x304418886550c6e))) (q (q (w 0xcbc307895b03f6 0x1b9c3b1816300ce 0x1b2c4cb89870eea 0x1bc4df825d165e) (w 0x66c2c785550072 0x2014003838720e6 0xe60058199118e 0x24841d0903f0a9d)) (q (w 0x13b45be8b4b0782 0x263c28e8923089e 0x232201ec53d133e 0xdc3798d8f17fe) (w 0x287a01fc53d19a6 0x84085871b0742 0x14f442b8b89007e 0x30bc40380c9006e)))) (q (q (q (w 0x4c693803d1ac2 0x6644cf9133031a 0x401c800b000e 0x1c44398808a806f) (w 0x16b432987730ef6 0x39c08d813f0bda 0x15ec214824500de 0x172443a84db0c1e)) (q (w 0x21942588505131e 0x442f80070336 0x2d401d8b848073 0x13f41c7868302ee) (w 0x63408d813f0186 0xe44329133000e 0x2c01b8873133e 0x46a01cc0010026))) (q (q (w 0xf628e8923089e 0x4c01e8c2f0235 0xdc0058865133e 0x2402005c0010072) (w 0x2b3a01bc9cd0142 0x1464381823101aa 0x16c201cc32f0256 0x18c57685110466)) (q (w 0x1cc45ed8c110caa 0x1d943b586ef0eea 0xf6307832f0eda 0x32dc3cd80f104a5) (w 0x18cc16382df0962 0x15c42e6803d0c6a 0xf630781d30dee 0x1d9470882591579)))))) (q (q (q (q (q (w 0x7c62e8633058e 0xcbc307803d112e 0x1bdc0f385711d96 0x174c7b68e9103a6) (w 0x1cc765401f9d1a 0x7c62b825d05a2 0x2c7488a391eda 0x189a00fc00b0136)) (q (w 0x18c57684990972 0x2c00f8eea807b 0x79c1428f0c803f 0xef45cc8056807f) (w 0x1b9c09a899700aa 0x15612e835f0572 0x1ec2031c00b1d21 0x3db2036c20b024a))) (q (q (w 0x313c08240738016 0x79c32e80490aba 0x4c2248b8d1792 0x2eb2024c001003e) (w 0x15c428289f115de 0x1c443988925139a 0x1bb4377860d0db2 0xcbc5eb899b0dce)) (q (w 0x12c45e482c71d96 0x1cc00f800b0026 0x4031804904a6 0x2c04d800b1472) (w 0x8dc07181888093 0x37c454407f817a 0x1fc488818701c6 0x2bb446d880f007a)))) (q (q (q (w 0x1a6c19782d10b9a 0x396c37687310dce 0x31b42ca8a5280ff 0x22e3d98ce31f52) (w 0x335402c8ca10561 0x29e45e6888901aa 0x3cb45a3891080b3 0x225c0458059024a)) (q (w 0x1ba44cb877500fe 0x3b2c1978e5b0dce 0x4201844905a2 0x94c0668eca80b3) (w 0x2c009807300b2 0x28e40248063003e 0x4e005809b0016 0x4e009800b1dd5))) (q (q (w 0x7e00081d10475 0x12611d8aad18bd 0x94c00f85cb0051 0x1df416884b10dde) (w 0x183c6088a291c32 0x312c813832f11e6 0x40248fde803f 0x3a416880a48093)) (q (w 0x173c46b880b106a 0x265c4aa4059865e 0x324c373825d0ab6 0x16401488951052) (w 0xcbc00f85f50092 0x409c4798fdf0c1e 0x7e2e980131896 0x409400f80131fed))))) (q (q (q (q (w 0x7e0098c130026 0x1660008aad0585 0x18e00080f50475 0xb7c02c80ed0f1d) (w 0x3ac5d44073858e 0x22e0098c4a80ff 0x435a02cc06300b1 0x409a031c2d10b96)) (q (w 0x49415e40938026 0x3c4417787928143 0xb1c14980710f52 0x16474d8d291bb6) (w 0x166000823b155a 0x1642e886e90051 0x44c00f9025065e 0x414409c854511e6))) (q (q (w 0x24c00985f50116 0x174039823a8053 0x94c6d484b11052 0xcbc2fa85450052) (w 0x414409c809311e6 0x3f7c000808b0026 0x141459340298026 0x49412c85bf0c12)) (q (w 0x42248911055e 0x263c3e2899a80b3 0x2a846558d9b0952 0x16406a8bcd0a4a) (w 0x265c19784490806 0x1ba43ba86e70db2 0x244202cc00117ae 0x94c04384b10142)))) (q (q (q (w 0x1240318bd700b2 0xa4479832f1fbe 0x4c00f808b0126 0x304c00990250002) (w 0x331c32c401f8026 0x6647ef402989c6 0x4c609801f0026 0x7e0798aaa8027)) (q (w 0x12662284cd1309 0xfa02ccb4b09fd 0x74432e86431c16 0x1e473d405d8002) (w 0x18e08781d10e6e 0x1ce092809119c5 0x375a03cc0011679 0xc40858ab50886))) (q (q (w 0x7ac68988711736 0xf746ef807916ea 0x2fc458e874107b2 0x1f2043c53d1636) (w 0x2f4a03ec0010286 0x381c27e408b899a 0x10a048c0011952 0x425084a5087a)) (q (w 0xfa421c8b988087 0x14c421783ad0046 0x2b8400484870a6a 0x20fc7ea87aa8127) (w 0x41d41d289eb0e42 0x26dc63e86631aaa 0x24a050c0a9107a 0x1c54395805703e6))))))) (q (q (q (q (q (q (w 0x1a7c34d891d0cee 0x9740738c19156e 0x7485f82b28127 0x1194319401b8036) (w 0x2b2c34f85db123a 0x1fe444c8077161e 0x1554049801b031e 0x2bea00dc0e704ba)) (q (w 0x6c800401d8002 0x27844ab401b803a 0x17244808663009e 0x6c2d484b1113a) (w 0x6e12980a101ce 0x2b4407384770a69 0x6c4228823108e 0x20ba00dc2530152))) (q (q (w 0x8a435240778152 0x4d402583170512 0x7cc0eb86b10982 0x15c24381ab0046) (w 0x247433b87150012 0x1a7434f8435130e 0x39c60c8ae1156e 0xb1c7c1400984ba)) (q (w 0x10546a790e90f2a 0x2444788d319e6 0x13c3dc400981ce 0x198c4ab812b0b52) (w 0x1dc073800919e6 0x155400d884b04a6 0x1345dc83728013 0x3a34737903f0cba)))) (q (q (q (w 0x6e0008afb0002 0x1cc11b83ab0931 0x1a7a011c7f91122 0x23fc0c385db008a) (w 0x93c3688c0e808b 0x1fa025c6370eda 0x13e225813f056a 0x11403880778672)) (q (w 0x141428a85110046 0x1e3c7ea8c0d14ba 0x9c47468899113e 0x38c800801b0012) (w 0x8e0548c7d01b2 0x1cfc01e81b10eb1 0x10483a8736807b 0x237c481803d07d6))) (q (q (w 0x8c2e48813021e 0x3bbc2aa80df01c6 0x2a463e825d04e2 0x1fea011d0010036) (w 0x264039804f0706 0x22648008ab7008a 0x1060008e8d1ac2 0x1c402580770131)) (q (w 0x303452e85050082 0x3a3444c889f1faa 0x31f412e800904e2 0x8c800801b0152) (w 0xccc7f086548083 0x1a7474289870eea 0x2b2a022c189156e 0x11403a840f046e))))) (q (q (q (q (w 0x204c46f8903007a 0x400401180410b92 0x9741388eef0aaa 0x8e00d80a918fa) (w 0x10c1b9837f00f9 0x1fea01ec0011742 0x13c01e800301de 0x227c7cd809514ba)) (q (w 0x31f412e88910ff2 0x1cda020c4a90152 0x297401e800301de 0x237c4818915012a) (w 0x1042e48813021e 0x2412e80230952 0xba40548c7d0036 0x1972004c00115f6))) (q (q (w 0x2bec679401b8002 0x192004c0010012 0x2a4414882d1e46 0x2264606889e8047) (w 0x4e480085850a8a 0xaa01ec00920ae 0xc083402b8962 0x128458480eb0ff6)) (q (w 0x227c7cd8109085a 0x16142a2889d1132 0xf4254802b04a6 0x415c011813904ba) (w 0x2bec17480010012 0x172488640038002 0x1cd43518b0f147e 0x2dd44308253006e)))) (q (q (q (w 0x39bc2c2804d1d2a 0xc0118afb1d1a 0x33ca001c0010012 0x48388003003a) (w 0x260c683708007 0x63451e8eb9013d 0x2d41b290328047 0x303428284fd02ee)) (q (w 0x8c061803b113e 0x3cb43c784b1071e 0x43c2e4889d0f66 0x65c83a8c5b06e6) (w 0x6346798e8d0326 0x400180070336 0x30e2015c00120e2 0xb1c38b8a2b0a5a))) (q (q (w 0x1c0cd8009055a 0x279a01bc0a900de 0x9c42c28cc516ca 0x66c054806f0272) (w 0xee6799057000e 0x4e401d8661006d 0xac679905705d2 0x66c054806f01ce)) (q (w 0x1f1a015c003000e 0x3b9c1a6857100ce 0x82c6468b7b1ede 0x261c53583110256) (w 0x389c43486cb0eda 0xdbc54782c7064e 0x39c0c6825d0012 0x1c0cd80a900de)))))) (q (q (q (q (q (w 0x2601586630006 0x212c11e802311b1 0xac33180030012 0x8e00080588013) (w 0xda464d80ad04dd 0x16441b981dd0ca2 0x41c462d8d430022 0x33cc74681930cba)) (q (w 0xc003818d1cde 0x457d80010012 0x270c0008afb1fee 0x9ea001c00115f6) (w 0x2512004c0010896 0x2db452b402b8002 0xf7427c84ff085a 0xde00080090dfe))) (q (q (w 0xee44e8ef31399 0x129201bc02b006d 0x4253403d8002 0x11600084fe8083) (w 0x13f2025c0010941 0x429d404d8002 0x1660008aa4809f 0x299a032c00117ed)) (q (w 0x45cb406f8002 0x1d60008d2480e7 0x362a03bc00116cd 0x46ba407d8002) (w 0x24e0008ef680ff 0x114a04cc0011959 0x40cf409f8002 0x28e0008aac8143)))) (q (q (q (w 0x41c2034c00100d1 0x1c0cd40018002 0x44e45148a03014b 0x2be3f4832f0fb2) (w 0x2d6001801313e9 0x142205ec0a70571 0x26245d740c1859e 0x3b4c02b40c3984a)) (q (w 0x1b7433c86771832 0x267459740c78dc2 0x1e47fb40c986ba 0x39c49a40cb816a) (w 0x1f9c52280ae819b 0x1dfc2828036815f 0x1b9c51484a91022 0x2bc72d832f18ba))) (q (q (w 0x1f9c53187e9148a 0x1f6c12e87d10552 0x2be2588118806f 0x298c05780370519) (w 0x1f6c3e882a90fce 0x18dc434876c806f 0x12c43f48a45065e 0x298c3ed8037014a)) (q (w 0x1f3c3e882a90fce 0x358c00180cb0016 0x2e06580030016 0x43c5ec85c9173d) (w 0x42c0218b751cd2 0xde5b984c920fe 0xe3418886db0911 0x334c638842d064e))))) (q (q (q (q (w 0xa045ba8335054e 0x190c0858bd901a2 0x132021c57f0c76 0x32e44d0813f085a) (w 0x75412381e9071a 0x10a052c56b0ad2 0x6c15480a50c82 0x82c00580cb00f2)) (q (w 0xcbc188404384ba 0x1b2c2e4898710be 0x7545ba8057021e 0x10c4c78b9b1392) (w 0xc07389350022 0x974836820b0036 0x32c005807905d2 0x6c01b828d1386))) (q (q (w 0x32c00580790552 0xdc1178d26806f 0x35943b78bd119e6 0x1e46e485c30b46) (w 0xde065800b0006 0x1cc52b907f0369 0xfdc03f80231696 0x32c01b8b8907b2)) (q (w 0x2401581b8806f 0x27140ca879f0087 0x67483682e91386 0x13242e180370006) (w 0x224202bc0cb0016 0x15404b88df0b92 0x29ac16681ad0262 0x66406380c90622)))) (q (q (q (w 0x270c197825d0b1e 0x33cc83682e9138a 0xa3406585550006 0x37aa02ac0570552) (w 0x30dc70f8b23053e 0x39c01a87890952 0x21143e790730e8a 0x32c00188411096)) (q (w 0x15202bc00b0cbe 0x10a02ac00b00f2 0x270c0ca879f09a2 0xc83682e9138a) (w 0x90a021c0cb0016 0x97407380cd149e 0x267c83682e91386 0x10c14680690a3e))) (q (q (w 0xdc1548003033a 0xcbc3b4404380aa 0x41b417489c504ba 0x10042168045024a) (w 0x14dc001804300ca 0x1e402a83d9006e 0x4e405e40378016 0x270c2c284910032)) (q (w 0x415c679906d138a 0x66174858f0006 0x6644e14043806e 0xc0908042808b) (w 0x15600189c48087 0x11602a804519e5 0x11ec0bd808502ed 0x13240858b231576))))))))) (q (q (q (q (q (q (q (q (w 0xc9c803808b0092 0xc2858bbd109e 0xa3402b8bec8093 0x1f3c2a281250092) (w 0x10c00580cb0552 0x142c42280031082 0xdc424885b1096 0x217c06280888093)) (q (w 0x1f44432887510c6 0xbc54840578006 0x23c017c5790cbe 0x30450e87a300cb) (w 0x227c4628fc10a8a 0x32c02187e911aa 0xdc02b804904ba 0x228401a40698016))) (q (q (w 0xbc25484d1051a 0x2540ca87b70f26 0x1f6445a8801111a 0xbe12e82a9116e) (w 0x25b201ac50b17e5 0x1e5414686e701c2 0x2ebc0ca80c30db2 0x1a401780350fb6)) (q (w 0x197c01b82a900ae 0x2c06580430af2 0x267a017c04904ba 0xc017913300ca) (w 0xbe00580cb0086 0x240158e9d0385 0x270c0ca879f09a2 0xbc174906d138a)))) (q (q (q (w 0x2600180cb0016 0x23429985d70cb1 0x33c38c87350efa 0x172444887f900b6) (w 0xcbc06482c901ce 0x1afc074402b84ba 0xac40988df1132 0x163c06482c9059a)) (q (w 0x8944e1832f04ba 0x41b41548009051a 0x155417489c519e6 0x6400180cb005e) (w 0xbc065800b172a 0x32c0058b95008a 0x1b40114009805e 0x37200cc3d907ee))) (q (q (w 0x23b42d68575014e 0x3404882130a0a 0x27245ba844f0812 0x41b419780190216) (w 0x14f4010903f19e6 0x2ac17489c51a2a 0x24005858f1c36 0x6600182a90196)) (q (w 0x415c83680bf1581 0xc4e2801919e6 0x163c70d82e90156 0x33ca00cc0cb0012) (w 0x163c70d80550332 0x6600c80cb0012 0x188c08583bb1575 0x15e42028921056e))))) (q (q (q (q (w 0x2429e80190cbe 0x2615480cb0016 0x2e00180131489 0x25f200cc0091d19) (w 0x146405385750bae 0x244fb4021865e 0x62004c0030026 0x270a004c00900f2)) (q (w 0x31f200cc0030026 0xc57a40238012 0x35c4f8402b8046 0x79c0e8805d1e5a) (w 0xec46d687a8805f 0x5201ac1e7136a 0x1a6c017803501aa 0x8478a8a5d0dce))) (q (q (w 0x415c197812f0b92 0x3fdc17489c3002e 0x1b1c030803e802b 0x297403181ed05e6) (w 0x5440988df0072 0x33cc7fb801720ae 0xac83682e91386 0x415a00ac0190046)) (q (w 0x270c7fb8017010e 0x1994015906d05d2 0xc00a80230036 0x5ca00ac0451d1a) (w 0x353403580b7015a 0xb945e882390a96 0x924023824f189e 0x1bcc3f380a31792)))) (q (q (q (w 0x2400180130f9a 0x4c05a87db002a 0x4c02940178006 0x46200bc0170006) (w 0x1f9c01387db1022 0x1f343e88fc70f9e 0x2d400480030026 0x4640134017802e)) (q (w 0x1f3c00487cd0fce 0xc00987d11f8e 0x6843ed8811016a 0x5e0018013002e) (w 0x94c16380f1196d 0x3f5428c84b11b3a 0x1f9c02987e90016 0x1e9405a87d10f9e))) (q (q (w 0xc00987cd002e 0xc00987db0012 0x1fa44088b068017 0x1f440058fc70fb6) (w 0xc00980170f4a 0x5e00191328017 0x2d400a8047004d 0xc00987cd002e)) (q (w 0xe00580070012 0xe00180790029 0x26001819319f5 0xc946458e4500e9) (w 0xa005c00318e6 0x9b4001401384d6 0x5e1a08002802b 0xa00cc3470005)))))) (q (q (q (q (q (w 0x25440014021843a 0x9e0a480028047 0xa015c1470005 0xc74001402f828a) (w 0xde0a08002806b 0xa01cc13d0005 0xc8c001403f863e 0x11619080028087)) (q (w 0xa023c3250005 0x83c001404984e6 0x15e10d800280ab 0xa02dc2770005) (w 0xd24001405d8632 0x18e18d800280c3 0xa032caa90005 0x314c00140699526))) (q (q (w 0x1b6037800280d7 0xa037ca170005 0x322c0014073990e 0x21667b800280ff) (w 0xa043cd330005 0x24ec001408998fe 0x23651980028117 0xa047cb8b0005)) (q (w 0x2edc00140919962 0x25e5d88002812b 0xa051ccb30005 0x38a400140a58bee) (w 0x2b64a180028157 0xa057cedb0005 0xf2c00140b59e72 0x2f661f8002816f)))) (q (q (q (w 0xa05fd0790005 0x32d400140c1a0ee 0x31654a80028187 0xa063cbdd0005) (w 0x31a400140c98902 0x33645380028197 0xa067c8eb0005 0x375400140d197c2)) (q (w 0x35e5ea800281a7 0xa06ccbfb0005 0x43dc00140dba20e 0x286050800281bb) (w 0xa06fc30d0005 0x2e8c00140e194be 0x39689e800281c7 0xa074c94d0005))) (q (q (w 0x170400140eb9bca 0x3be3dd800281db 0xa078c6ad0005 0x38b400140f3858a) (w 0x3de741800281eb 0xa07cca990005 0x1eb400140fb9492 0x406473800281fb)) (q (w 0xa081cc730005 0x4214001410592c2 0x42660a8002820f 0xa085cdf30005) (w 0xdd4001410d8f6a 0x44e0ef80028223 0xa07fc0ff0005 0x209c001411582be))))) (q (q (q (q (w 0x4663df8002822f 0xa08dc7490005 0x17c001411d9b76 0x47e335800280bf) (w 0x4092001c09d0005 0x37c023409d8042 0x5c484340df807e 0x3e2090cb7906aa)) (q (w 0x1c6c041851d019e 0x1b412482010242 0x38c08180bb001a 0x37c05680e10192) (w 0x2747fb81090d2e 0x3d4052801a80db 0x1ea41248b5103b6 0x1b406f801500b6))) (q (q (w 0x56812809d0212 0x31412485410221 0x409401080ad0042 0x295c0434015802a) (w 0x1b403f808680db 0xf4019808a813b 0x1c407040338132 0x150404e403d8312)) (q (w 0x33c34b8dd28117 0x266010866301c2 0x32a04ece95010d 0xcc30181b906ce) (w 0x3542548ac91556 0x1a6c398803d2016 0xb4406d86e70dda 0x6c04e850b1826)))) (q (q (q (w 0xea019d05111e6 0x1a6c33c872b0006 0x22c019828d0232 0x27d404c8a6f204e) (w 0x1e47ef80151fee 0x2fc07a40039fee 0x34bc126808700f6 0x22c04c8003133e)) (q (w 0x40947fb80150042 0x542a0809c8007 0x257457b83e08067 0x2e416080a30536) (w 0x19941b38d871bb2 0x6c04881151e36 0x840198049018a 0xce00180a9002a))) (q (q (w 0xee01b80390389 0x3da019c0332049 0xb9c626403d80f2 0x434c02a824717a2) (w 0x154089810680f7 0x150401e9024810f 0x3f940c3403d8066 0x1cb43518dcf0fb2)) (q (w 0xc9c50e8d690e6a 0x45402f8011024a 0x8400d80cb0122 0x1e406880490142) (w 0x287453a90588117 0x24408a8125064e 0x7c2168087018a 0x22c29f80fb00ca))))))) (q (q (q (q (q (q (w 0x1e406880a1002a 0x21e0018033007a 0x373c34e8fe51929 0x17c0088125064e) (w 0x6c0658091022a 0x19f2045c0490042 0x70c08b80c501ca 0x7c694842d00aa)) (q (w 0x3ec03288c900be 0x22c29f88cd00e6 0x5404387db116a 0x28402490d30152) (w 0xcc01e807901a2 0x2fc07f401f8006 0x44cc4cf80fb1a02 0xf4024801f000e))) (q (q (w 0xc054803321a6 0x113c03a4003802a 0x560108e8c800f 0x40c07180dd0019) (w 0x54006c003191a 0x1bc6a5401f804a 0x1ea200fc01f002a 0x323404b4033991a)) (q (w 0x25c1f68044807b 0x7c0018fc917a2 0x1a9a02fc02100aa 0x21d43d788650e56) (w 0x19660c81bb0d36 0x21d44328913148d 0x3acc1688f1680df 0x146470c407380de)))) (q (q (q (w 0x20fc3d589b7105e 0x281c4884087907a 0x2874037800f05a2 0x41fc04f400f81ce) (w 0x74c02b8003020e 0x754039408b8042 0x21c0e98d0f1d22 0x2f4400c832713ee)) (q (w 0x15401081d31af6 0x22c002844b051a 0x15c00f800300ea 0x3b2a039c02100be) (w 0x3a4462b8eeb1722 0x22e00d8011143a 0x40c47658e871821 0x3bac75986e90eea))) (q (q (w 0x6462b8e910123 0x17c022832700e6 0x840e98d7b17a2 0x17e02a8003003e) (w 0x28e481881e31d95 0x3bac75986e90eea 0x41a039ce9118ae 0x2f440098099a0ea)) (q (w 0xc00f81d31af6 0x4e010805f00aa 0x17e0c6810d0135 0x4e00f80210026) (w 0xa3403781bb1149 0x1044cf807d010e 0x46c6ed8d590ace 0x2ec05983270f52))))) (q (q (q (q (w 0x40c071800d00e2 0x40407080cb0192 0x4c001801f191a 0xa34007808680df) (w 0x1e942878a28801f 0x33b43ec87e9148a 0x4c023407d8fa2 0x36009800c810f)) (q (w 0x40c3d480610115 0x340058c8d0086 0x1bc04380030026 0x364fd80908017) (w 0x7c037805f0015 0xfe401689ea8017 0xc00380988027 0x1e005802100ae))) (q (q (w 0xa8c304844d0131 0x204104402d8006 0x13c51883070bda 0x11343048b9d070a) (w 0xfe42be8013020e 0xc00e802d17a2 0x2c0228055003e 0x36a451c402d8042)) (q (w 0x28747758c571d22 0x2ac451885ec809f 0x27ac00983a506fe 0x645e881dd0afa) (w 0x1c016828d009e 0xc00e8045064e 0x1e02a8021003e 0x17401180130185)))) (q (q (q (w 0x1a00cc0570006 0x7401080190136 0x8a003c01f0016 0x11c12481e91a5e) (w 0x1e001800b000e 0x1c001802b0131 0x3b5419e80ae8017 0x41c01c8eeb0022)) (q (w 0x6c83f866300e6 0x840e980070006 0x1daa00cc00b002a 0x1f740338a1d1102) (w 0xb1c2b880ef18ae 0x198c6c9863f01ae 0x35ec5e8800700c6 0x154001801503a6))) (q (q (w 0x2c00c828d1d22 0x33bc028401f8042 0x315c58780e70d3e 0x44e468287da8047) (w 0x3b2c307802319da 0x7c011ceeb1d22 0x4940058019051a 0x26200cc021000e)) (q (w 0x634086899f0072 0x1c00180150032 0xcf45c740198042 0x20b441289b7105e) (w 0xb44583401f907e 0x3bac7658a3919de 0x14a016cc571d22 0xb1c49286a3030e)))))) (q (q (q (q (q (w 0x1c403b85ff054e 0x24c03584a908ea 0x253c5e885710af6 0x49405e8d430026) (w 0x1c01a806300aa 0xc00c80150042 0x28e41688d088027 0x41450e8eeb18ae)) (q (w 0x18342548567049e 0x2e4044804b0082 0x4c0a68dd908ae 0x84003806300ae) (w 0xc00c8015003a 0x41d405e400b8016 0x6400380630027 0xb400840358006))) (q (q (w 0x74005828d006a 0x2e00d8021002a 0x2600880091471 0x6400d800b0026) (w 0x1c001802100c6 0xe401b8b748017 0x9c0158b748027 0x6600180fd000e)) (q (w 0x5e06e80171bd5 0x7605880b90081 0xc64680170049 0x64003800b00da) (w 0x7a46fd401981a6 0x6600c8e8c804b 0xb600580ad000d 0x53400e8a870491)))) (q (q (q (w 0xd603680bf06ce 0xc9c082800f00f9 0x323406980e1012e 0xb401a806d017e) (w 0x3f400180070016 0x20c5bc400f8006 0x347754035821a 0x92400e8565006a)) (q (w 0xc5a88039049a 0x29dc3ee8c9c801b 0xd40d382c70aca 0x323408680971b26) (w 0x8c12681050492 0x41462b800d051a 0x1c0928003049a 0x3c0e980190016))) (q (q (w 0x2dc05a400d805a 0x2ac00b8368801f 0xc64680dd01ee 0xdc0854017831a) (w 0x267c001802f0072 0x340058007002e 0x33c08640179d1a 0x267c01c8b508033)) (q (w 0x340c680170032 0xfa006c00b000e 0x3c406e803d0f52 0x2d4200bc003191a) (w 0x7a00cc0031c0e 0x27dc306828d00ca 0xc9c2b386090082 0x16c05880b90022))))) (q (q (q (q (w 0x214038810508ae 0x9241268b510182 0x6c00c8017015a 0x1c005800d0006) (w 0x160028b50803f 0x1400f800f0011 0x3400d80170032 0x922002c0070016)) (q (w 0x3a240f381d30042 0x2d12003c003000a 0x3b40da8381173a 0x2f4412780eb01d2) (w 0x25403480d9011a 0x79c024854b00aa 0x3194050400980ae 0x1474480070a7a))) (q (q (w 0x152c68740078006 0x42cc04780f30062 0x15c0e98aeb0ad6 0x1c0f3802100aa) (w 0x79c1248003000a 0x6d2003c003000a 0x15c0048e431aa2 0x79c00380691326)) (q (w 0x34b2002c003000a 0x11c432682c70b92 0x3346d685270ac6 0x1d407b8c8d0f52) (w 0x13402c8ad317ce 0x43c12c8e4500e2 0x1fc021824d0166 0x1408180e3008e)))) (q (q (q (w 0x462003c0150006 0x4b440640099cba 0x26004882d0866 0x32c08d811d0f51) (w 0x270a005c0071d1a 0x2a1c020828d0012 0x1c450e824903aa 0x9647228ca70022)) (q (w 0x32c00d80e100fe 0x2c003801501ee 0x1e00a81031d1a 0x31c0e1866106a9) (w 0xbc01580270036 0xac01381c48013 0x205482b40098012 0x7414689c318fa))) (q (q (w 0x9245a883cf150e 0x32346f580111442 0x3dc00d8013018e 0x5400380090006) (w 0xa2005ce8d000a 0x1b9c37489810eea 0xcf444c80a706be 0x415c8368cf30e66)) (q (w 0x287409289c51386 0x3a34000801b0022 0x1c004800b0076 0xca003c015000a) (w 0x4065899f0236 0x5401280071d1a 0x267a004c003000a 0x9400380010026)))))))) (q (q (w 0x60018005002a 0x40a003c0091d1a 0x3a3400380150002 0x60028079023e) (w 0x79c127807b0491 0x180050002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  intro h55 h59 h72 h79 h87 h88 h95 h97 h103 h112 h123 h125 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1948 98),Z2947⟩,⟨⟨(R u72 Z386 72),Z4093,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1287,Z2185,Z3380⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,Z1440,(R Z2327 u125 125),Z3644⟩,⟨Z735,(R u98 Z1736 98),Z2682,Z3918⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4016 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,Z2025,Z2991⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R Z2219 u123 123),Z3465⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R (R Z2376 u112 112) u126 126),Z3737⟩,⟨(R u72 Z814 72),Z1782,Z2745,Z3938⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,(R u82 Z1120 82),Z2094,Z3114⟩,⟨⟨(R Z484 u2 2),Z4130,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1390 u95 95) u123 123),Z2241,Z3550⟩,⟨Z652,Z1527,(R Z2538 u97 97),Z3794⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R Z2804 u126 126),Z3956⟩⟩,⟨⟨⟨Z244,Z4068,Z244,Z244⟩,Z1259,(R u34 Z2128 34),(R u127 Z3297 127)⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,Z1420,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),Z2623,Z3854⟩,⟨Z952,(R (R Z1901 u97 97) u103 103),Z2896,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4004,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1021 u88 88),(R u55 Z1961 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u72 Z401 72),(R Z4101 u126 126),(R u72 Z401 72),(R u72 Z401 72)⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),Z3420⟩,⟨⟨Z598,(R Z4167 u126 126),Z598,Z598⟩,Z1444,Z2331,Z3690⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),Z2696,Z3924⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4038 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R u72 Z2056 72),Z3007⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2223,Z3491⟩,⟨Z620,Z1501,(R u127 Z2420 127),Z3756⟩,⟨Z830,(R (R Z1798 u97 97) u103 103),(R Z2751 u125 125),Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2102,(R Z3119 u123 123)⟩,⟨⟨Z495,(R Z4134 u112 112),Z495,Z495⟩,Z1395,Z2252,Z3572⟩,⟨Z664,Z1534,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R u63 (R u55 Z2814 55) 63),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z282,Z4072,Z282,Z282⟩,Z1265,(R u34 Z2137 34),Z3318⟩,⟨⟨Z541,(R Z4151 u126 126),Z541,Z541⟩,Z1425,Z2304,Z3615⟩,⟨Z711,(R (R Z1653 u88 88) u95 95),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u87 Z962 87),(R u34 Z1916 34),(R Z2906 u119 119),(R (R Z3980 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u87 Z1052 87),(R u55 Z1970 55),Z2968⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4106 u103 103),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,(R u18 Z1306 18),Z2201,Z3445⟩,⟨Z605,(R (R Z1469 u31 31) u61 61),Z2341,Z3716⟩,⟨Z780,Z1753,(R u55 Z2701 55),Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2070,Z3087⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1366 u31 31) u59 59),Z2229,Z3500⟩,⟨Z630,Z1507,(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2767,Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2112 u97 97),Z3196⟩,⟨⟨Z504,(R Z4138 u112 112),Z504,Z504⟩,Z1401,Z2259,Z3579⟩,⟨(R Z668 u79 79),(R Z1550 u126 126),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u82 Z914 82),Z1854,(R u55 (R Z2829 u23 23) 55),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z300,Z4076,Z300,Z300⟩,Z1273,(R u98 Z2154 98),Z3325⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,Z1429,Z2313,Z3620⟩,⟨Z717,(R (R Z1657 u88 88) u95 95),Z2647,Z3868⟩,⟨(R u18 Z971 18),(R u34 Z1924 34),(R (R Z2910 u88 88) u119 119),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4012,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,Z2011,Z2977⟩,⟨⟨(R u1 Z414 1),(R Z4110 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1323 82),Z2209,Z3458⟩,⟨Z612,Z1478,Z2345,Z3724⟩,⟨Z787,Z1766,(R u55 Z2716 55),Z3934⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4046,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1107 82),Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,Z2235,Z3524⟩,⟨Z634,Z1514,Z2499,Z3767⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2782,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2117,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,Z1407,(R Z2271 u112 112),Z3589⟩,⟨Z681,Z1617,(R u55 Z2600 55),Z3840⟩,⟨(R u87 Z948 87),Z1886,(R u55 Z2863 55),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u87 (R u72 Z329 72) 87),Z4081,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,Z1282,(R u98 Z2161 98),Z3337⟩,⟨⟨(R Z560 u79 79),Z4159,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1436,(R Z2323 u125 125),Z3637⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),Z2678,Z3876⟩,⟨(R u18 Z982 18),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),(R Z3993 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1949 98),Z2958⟩,⟨⟨(R u72 Z388 72),Z4095,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1288,(R (R Z2191 u47 47) u59 59),Z3385⟩,⟨⟨Z593,(R Z4164 u126 126),Z593,Z593⟩,Z1441,(R Z2328 u125 125),Z3670⟩,⟨(R Z745 u31 31),(R u98 Z1737 98),Z2690,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,Z2028,Z2994⟩,⟨⟨(R u1 Z423 1),(R Z4115 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R Z2220 u123 123),Z3467⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R (R Z2378 u112 112) u126 126),Z3739⟩,⟨Z815,Z1792,(R (R Z2747 u119 119) u125 125),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2096,Z3115⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,(R (R Z1392 u95 95) u123 123),Z2242,Z3553⟩,⟨Z653,Z1528,(R Z2539 u97 97),Z3799⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),(R Z2805 u126 126),Z3957⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4069,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1260,(R u34 Z2131 34),(R u127 Z3299 127)⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,Z1421,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z702,Z1644,Z2624,Z3858⟩,⟨Z953,Z1905,Z2897,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4005,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u55 Z1964 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4103 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u18 Z1302 18),Z2197,Z3432⟩,⟨Z599,Z1445,Z2332,Z3697⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3925⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1082 18),(R (R Z2058 u103 103) u112 112),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z437 65),Z4119,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,Z2224,Z3495⟩,⟨Z621,Z1502,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2752 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4056 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),Z2103,(R Z3120 u123 123)⟩,⟨⟨Z497,(R Z4135 u112 112),Z497,Z497⟩,Z1398,Z2253,Z3574⟩,⟨(R Z665 u79 79),Z1538,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u63 (R u55 Z2817 55) 63),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4073,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1267,(R u98 Z2145 98),Z3319⟩,⟨⟨Z542,(R Z4152 u126 126),Z542,Z542⟩,Z1426,Z2306,Z3616⟩,⟨Z713,(R (R Z1654 u88 88) u95 95),(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨Z963,(R u34 Z1917 34),(R (R Z2907 u88 88) u119 119),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4009,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1053 87),(R u55 Z1974 55),Z2969⟩,⟨⟨Z406,(R Z4107 u103 103),Z406,Z406⟩,(R u82 Z1316 82),Z2203,Z3451⟩,⟨Z606,(R (R Z1470 u31 31) u61 61),Z2342,Z3718⟩,⟨Z781,Z1754,(R u55 Z2703 55),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4123 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1367 u31 31) u59 59),Z2230,Z3505⟩,⟨Z631,Z1509,(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2768,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1197,(R Z2114 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),(R Z4139 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1403,Z2265,Z3582⟩,⟨(R Z670 u79 79),(R Z1551 u126 126),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,Z2859,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z315,Z4077,Z315,Z315⟩,Z1274,(R u98 Z2157 98),Z3327⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1430,Z2315,Z3632⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),Z2664,Z3873⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2912,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1063 87),Z2013,Z2978⟩,⟨⟨(R u1 Z415 1),(R Z4111 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1325 82),Z2211,Z3460⟩,⟨Z613,Z1481,Z2351,Z3726⟩,⟨Z790,Z1769,Z2732,Z3935⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4047,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1108 82),Z2089,Z3108⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,Z2236,Z3525⟩,⟨Z643,Z1515,Z2511,Z3769⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2783,Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4064 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,(R u34 Z2119 34),(R u127 Z3251 127)⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,Z1411,(R Z2275 u112 112),Z3591⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R u55 Z2601 55),Z3841⟩,⟨(R u87 Z949 87),Z1887,(R u55 Z2865 55),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),Z4083,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,Z1283,(R u98 Z2163 98),Z3339⟩,⟨⟨(R Z564 u79 79),Z4160,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1437,Z2324,Z3639⟩,⟨Z722,(R u34 Z1720 34),Z2679,Z3878⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),(R Z3994 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u72 Z394 72),Z4097,(R u72 Z394 72),(R u72 Z394 72)⟩,(R u18 Z1290 18),(R (R Z2193 u47 47) u59 59),Z3412⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,Z1442,Z2329,Z3680⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),Z2691,Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R Z2034 u8 8),Z2995⟩,⟨⟨(R u1 Z424 1),Z4116,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R Z2221 u123 123),Z3488⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R (R Z2379 u112 112) u126 126),Z3741⟩,⟨(R u72 Z817 72),(R (R Z1794 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4053 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1126 u88 88),Z2097,Z3117⟩,⟨⟨Z488,(R Z4132 u126 126),Z488,Z488⟩,(R (R Z1393 u95 95) u123 123),Z2243,Z3560⟩,⟨Z654,Z1529,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63),Z3958⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4070 u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1262,(R u34 Z2132 34),(R (R Z3316 u112 112) u126 126)⟩,⟨⟨Z530,Z4149,Z530,Z530⟩,Z1423,(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z703,Z1645,Z2630,Z3859⟩,⟨(R u87 Z960 87),(R u34 Z1906 34),Z2899,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u23 23),Z1965,Z2965⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4104 u103 103),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,(R u18 Z1303 18),Z2198,Z3437⟩,⟨Z600,Z1446,Z2333,Z3703⟩,⟨Z777,Z1746,Z2699,Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2064,(R Z3017 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3496⟩,⟨Z622,Z1503,Z2448,Z3759⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2753,Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4057,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2106,(R Z3121 u123 123)⟩,⟨⟨Z498,(R Z4136 u112 112),Z498,Z498⟩,Z1399,Z2257,Z3575⟩,⟨(R Z666 u79 79),Z1540,(R u98 (R u82 Z2577 82) 98),Z3821⟩,⟨(R u82 Z910 82),Z1850,(R u63 (R u55 Z2820 55) 63),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4074,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1268,(R u98 Z2148 98),Z3321⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,Z1427,Z2307,Z3618⟩,⟨Z714,(R Z1655 u95 95),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z967,(R u34 Z1918 34),(R (R Z2908 u88 88) u119 119),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1057,(R u55 Z1977 55),Z2971⟩,⟨⟨(R u1 Z408 1),(R Z4108 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1319 82),Z2205,Z3452⟩,⟨Z607,(R (R Z1471 u31 31) u61 61),Z2343,Z3719⟩,⟨Z783,Z1763,(R u55 Z2704 55),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4044,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u18 Z1094 18),Z2080,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4124 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2231,Z3506⟩,⟨Z632,Z1510,(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),Z2773,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,(R Z2115 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,(R (R Z4140 u112 112) u126 126),Z512,Z512⟩,Z1404,Z2269,Z3585⟩,⟨Z671,(R Z1552 u126 126),Z2594,Z3835⟩,⟨Z917,Z1872,(R u55 Z2860 55),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z318,(R Z4078 u126 126),Z318,Z318⟩,Z1277,(R u98 Z2158 98),Z3328⟩,⟨⟨Z558,(R Z4157 u126 126),Z558,Z558⟩,Z1432,Z2317,Z3633⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2665,Z3874⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z2922,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1064 87),Z2016,Z2989⟩,⟨⟨(R u1 Z417 1),(R Z4112 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2214,Z3462⟩,⟨Z614,Z1490,Z2362,Z3733⟩,⟨Z793,Z1780,Z2733,Z3936⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4048,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u82 Z1109 82),Z2091,Z3109⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R Z1388 u95 95),Z2239,Z3545⟩,⟨Z650,Z1516,Z2525,Z3773⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),Z2789,Z3954⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R u34 Z2122 34),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,Z1412,Z2276,Z3593⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2604,Z3848⟩,⟨(R u87 Z950 87),Z1898,(R u55 Z2866 55),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u72 Z380 72),(R Z4085 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1285,Z2166,Z3341⟩,⟨⟨Z565,(R Z4161 u126 126),Z565,Z565⟩,Z1438,(R Z2325 u125 125),Z3641⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z2680,Z3879⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4099,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3417⟩,⟨⟨Z595,(R Z4166 u126 126),Z595,Z595⟩,Z1443,Z2330,Z3684⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1740 98),Z2692,Z3923⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R u72 Z2053 72),Z3001⟩,⟨⟨(R u1 Z426 1),Z4117,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,(R Z2222 u123 123),Z3489⟩,⟨Z619,Z1500,(R (R Z2381 u112 112) u126 126),Z3745⟩,⟨(R u72 Z820 72),(R (R Z1795 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1167 87),Z2100,(R Z3118 u123 123)⟩,⟨⟨Z489,(R Z4133 u112 112),Z489,Z489⟩,Z1394,Z2247,Z3561⟩,⟨Z663,Z1532,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u63 (R u55 Z2811 55) 63),Z3959⟩⟩,⟨⟨⟨Z281,Z4071,Z281,Z281⟩,Z1264,(R u34 Z2135 34),Z3317⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,Z1424,Z2303,Z3614⟩,⟨Z705,Z1651,Z2636,Z3860⟩,⟨(R u87 Z961 87),(R u34 Z1911 34),Z2902,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4007,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u87 Z1051 87),(R u55 Z1968 55),Z2966⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4105 u103 103) u112 112),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,(R u18 Z1305 18),Z2200,Z3439⟩,⟨Z601,Z1447,Z2339,Z3706⟩,⟨Z778,Z1751,Z2700,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2067,Z3071⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u31 31) u59 59),Z2228,Z3498⟩,⟨Z628,Z1504,(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2755,Z3946⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2109,(R Z3122 u123 123)⟩,⟨⟨Z501,(R Z4137 u112 112),Z501,Z501⟩,Z1400,Z2258,Z3578⟩,⟨(R Z667 u79 79),(R Z1548 u126 126),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u82 Z912 82),Z1852,(R u63 (R u55 Z2823 55) 63),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,Z1271,(R u98 Z2151 98),Z3323⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,Z1428,Z2309,Z3619⟩,⟨Z716,(R (R Z1656 u88 88) u95 95),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z970,(R u34 Z1922 34),(R (R Z2909 u88 88) u119 119),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4011,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1058,(R Z1980 u47 47),Z2972⟩,⟨⟨(R u1 Z411 1),(R Z4109 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1322 82),Z2207,Z3456⟩,⟨Z611,(R (R Z1473 u31 31) u61 61),Z2344,Z3722⟩,⟨Z784,Z1764,Z2706,Z3933⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4045,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u18 Z1095 18),Z2086,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,Z2233,Z3521⟩,⟨Z633,Z1513,Z2488,Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z2776,Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1205 u8 8) u23 23),(R Z2116 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,Z1406,(R Z2270 u112 112),Z3587⟩,⟨Z678,Z1606,(R u55 Z2595 55),Z3837⟩,⟨(R Z940 u23 23),Z1875,(R u55 Z2862 55),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R Z4079 u103 103),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1280,(R u98 Z2160 98),Z3333⟩,⟨⟨(R Z559 u79 79),Z4158,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1433,Z2320,Z3635⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),Z2670,Z3875⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4015 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1065 87),Z2019,Z2990⟩,⟨⟨(R u1 Z420 1),(R (R Z4113 u103 103) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R Z2217 u123 123),Z3463⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),Z2364,Z3735⟩,⟨Z796,Z1781,Z2736,Z3937⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4049 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1119 82),Z2093,Z3113⟩,⟨⟨(R Z483 u2 2),Z4129,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1389 u95 95) u123 123),Z2240,Z3546⟩,⟨Z651,Z1520,(R Z2537 u97 97),Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2795,Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4067 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R u34 Z2125 34),(R u127 Z3295 127)⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,Z1413,(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z700,(R (R Z1630 u31 31) u64 64),(R u55 Z2613 55),Z3849⟩,⟨Z951,(R (R Z1900 u97 97) u103 103),(R u55 Z2869 55),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u72 Z384 72),Z4091,(R u72 Z384 72),(R u72 Z384 72)⟩,Z1286,Z2170,Z3355⟩,⟨⟨Z588,Z4162,Z588,Z588⟩,Z1439,(R Z2326 u125 125),Z3642⟩,⟨Z725,(R u98 Z1735 98),Z2681,Z3881⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2946,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
