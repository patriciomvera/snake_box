import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2460556 : Store4 := (node (node (node (node (node (lf 90119) (lf 725166411895472272) (lf 114363102478478) (lf 1056881)) (node (lf 43433863553039) (lf 1433647) (lf 6510288981) (lf 3227973)) (node (lf 86321931657363) (lf 466985) (lf 6510338079) (lf 3416479)) (node (lf 102815008776331) (lf 15638012103) (lf 139104396091565) (lf 1917034))) (node (node (lf 11208302727) (lf 1384489) (lf 132505178595533) (lf 3547567)) (node (lf 96217938927759) (lf 96218677297294) (lf 12765570287955624935450) (lf 3359067)) (node (lf 2080563207) (lf 846779546229620890) (lf 123709622460577) (lf 119856431841296)) (node (lf 121506840682651) (lf 58829174300683) (lf 132506722107568) (lf 138554572243056))) (node (node (lf 900812294652559497) (lf 58827026571307) (lf 8855378520966094717072) (lf 3522847)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 68725987057755) (lf 3408231)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 860201) (lf 102265050841116)) (node (lf 86441664369572614550798350) (lf 1679437) (lf 8389566517) (lf 86441664369572614550798350))) (node (node (lf 13624500363) (lf 1053937981860438154) (lf 16443416787) (lf 3408183)) (node (lf 5570224147) (lf 7852171285) (lf 121510733455517) (lf 3482023)) (node (lf 50031738740763) (lf 1630279) (lf 62129722712141) (lf 102266258800686)) (node (lf 53328528793625) (lf 1695823) (lf 14020102025498824769596) (lf 53328528793625)))) (node (node (node (lf 1204359) (lf 1482921) (lf 53331750412365) (lf 3187075)) (node (lf 25840603750407) (lf 11142112670088899674150) (lf 15101272277) (lf 3211591)) (node (lf 117110136283283) (lf 33539064487979) (lf 1843297) (lf 3383707)) (node (lf 120409073868939) (lf 14027399305) (lf 1135039063399170220) (lf 123159127523406))) (node (node (lf 13355835527) (lf 7046766601) (lf 114912858284177) (lf 3375377)) (node (lf 113810124955787) (lf 26941189333009) (lf 121510733439131) (lf 3490139)) (node (lf 87421443301511) (lf 102816283967642) (lf 123709823778976) (lf 138548129792016)) (node (lf 121508719730837) (lf 113813212455051) (lf 7852417075) (lf 121508719730837))) (node (node (lf 5033287691) (lf 58827026554891) (lf 6107586579) (lf 3326245)) (node (lf 114909770817679) (lf 3959857203) (lf 68725718605853) (lf 3359083)) (node (lf 7969822190145161576584) (lf 1135011022429913260) (lf 59930565173291) (lf 123155772080156)) (node (lf 88521357615247) (lf 6241787981) (lf 7852597337) (lf 88521357615247))) (node (node (lf 86321394720907) (lf 3020251149) (lf 16443482325) (lf 3522871)) (node (lf 10134659219) (lf 16443154611) (lf 139103322218709) (lf 3506547)) (node (lf 85232590957988797898440714) (lf 13893181639) (lf 68727060930637) (lf 123156980039726)) (node (lf 53328528777233) (lf 43435743043599) (lf 139104597409980) (lf 53328528777233)))) (node (node (node (lf 4764803079) (lf 3154452519) (lf 62127843434569) (lf 3285391)) (node (lf 81605370651179753903570950) (lf 97318524510375) (lf 14564270233) (lf 3342667)) (node (lf 954862087519248530) (lf 11584834534455804051498) (lf 53332555800657) (lf 3506559)) (node (lf 8043618172539944263818) (lf 8560262142083443769480) (lf 13577380161132188991536) (lf 123159932829786))) (node (node (lf 7305658333200028598407) (lf 12416589993) (lf 132506252353741) (lf 3375385)) (node (lf 113811198697607) (lf 62125695639569) (lf 990912328639266970) (lf 3318163)) (node (lf 10671546503) (lf 33539064438813) (lf 196819561496646) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 203417436438578) (lf 8117414157133615939732))) (node (node (lf 10403029131) (lf 102816082665643) (lf 14698569875) (lf 3375405)) (node (lf 6493974569610265067656) (lf 417811) (lf 53332555702301) (lf 3506539)) (node (lf 32437673631771) (lf 516143) (lf 1630361895557480490) (lf 102265185058846)) (node (lf 87971601793166) (lf 14027432139) (lf 1693423836420964440) (lf 87971601793166))) (node (node (lf 112710479126669) (lf 90673421238059478307651596) (lf 1777863) (lf 3473723)) (node (lf 12013723795) (lf 16443220149) (lf 139103322218653) (lf 3424633)) (node (lf 120407194837147) (lf 113263121064070) (lf 13429788191944845393964) (lf 113262180548666)) (node (lf 123705863954589) (lf 12322848423588720590862) (lf 1139544861982818492) (lf 123705863954589)))) (node (node (node (lf 2617434119) (lf 96218610196615) (lf 62128917192781) (lf 3416479)) (node (lf 113809185431691) (lf 96768768688294) (lf 51133398278219) (lf 3440975)) (node (lf 1677910035) (lf 103916399648939) (lf 106390194929471083827036192) (lf 86871082516496)) (node (lf 51131384569869) (lf 43435877294091) (lf 132507057660081) (lf 128657893703776))) (node (node (lf 92919001391241) (lf 15637881001) (lf 123709085524113) (lf 3522845)) (node (lf 7600842263877932630150) (lf 97318524493969) (lf 120410617757850) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 103916399665309) (lf 1908841) (lf 123155503644696)) (node (lf 1302559) (lf 981897982156300426) (lf 958549) (lf 1302559))) (node (node (lf 11476787339) (lf 129205167055019) (lf 7852433491) (lf 3457327)) (node (lf 1204243) (lf 1482805) (lf 123709890977997) (lf 3342701)) (node (lf 32437673615379) (lf 1679561) (lf 129758144315562) (lf 123155906297886)) (node (lf 18144022470681) (lf 15906513101) (lf 2072701) (lf 18144022470681))) (node (node (lf 43431850270731) (lf 12685025453) (lf 1728663) (lf 3350935)) (node (lf 14161436819) (lf 1396149973103722518) (lf 9298154428528259072156) (lf 3187075)) (node (lf 120407060603019) (lf 5973352521) (lf 132507057873069) (lf 131953878499386)) (node (lf 88521223381137) (lf 114912858267791) (lf 210015311609918) (lf 88521223381137))))) (node (node (node (node (lf 155659) (lf 1008894837687255184) (lf 114363102445710) (lf 1056865)) (node (lf 25840603750411) (lf 26941189349391) (lf 53332287332377) (lf 3293509)) (node (lf 99516071190675) (lf 466969) (lf 6376087631) (lf 3441021)) (node (lf 120407194820747) (lf 13490512009) (lf 1135039063399416012) (lf 1966192))) (node (node (lf 13355786375) (lf 3825541159) (lf 114912858316945) (lf 3383707)) (node (lf 113810124972175) (lf 1450033) (lf 12765561280206010400794) (lf 3391835)) (node (lf 10256524826167014998022) (lf 103366643826858) (lf 123709823844560) (lf 123154966773776)) (node (lf 121506840682645) (lf 12175328513094859710474) (lf 1085497268139327664) (lf 121506840682645))) (node (node (lf 1138699) (lf 58827831877675) (lf 8855446076609772716176) (lf 3178789)) (node (lf 82209907429036952849055752) (lf 797232803100295312) (lf 53332555816989) (lf 3424615)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 132506789159081) (lf 1277980)) (node (lf 86441664369572614550765582) (lf 5436448843) (lf 139104664330421) (lf 86441664369572614550765582))) (node (node (lf 7453250302387237781643) (lf 1053944578930204810) (lf 14295916693) (lf 3424567)) (node (lf 3422773267) (lf 12416622771) (lf 139103053766861) (lf 3359091)) (node (lf 50031738707987) (lf 5302198343) (lf 62129722712109) (lf 1425454)) (node (lf 53328528793617) (lf 44535523139599) (lf 14020102025498287898684) (lf 53328528793617)))) (node (node (node (lf 1204363) (lf 1482925) (lf 62127843434573) (lf 3195139)) (node (lf 43432789794823) (lf 11142112670088899674126) (lf 14564368537) (lf 3260743)) (node (lf 99516339658901) (lf 33539064487963) (lf 53332690051161) (lf 3408255)) (node (lf 6862900449933387776138) (lf 15638143177) (lf 1974385) (lf 128656685744206))) (node (node (lf 11208417415) (lf 11879653543) (lf 132506252353743) (lf 3178773)) (node (lf 113811198697611) (lf 62125695688745) (lf 121510733373595) (lf 3539291)) (node (lf 10671562903) (lf 1548349) (lf 123709555343520) (lf 85772107743256)) (node (lf 121508719730829) (lf 129207314784459) (lf 6644457523) (lf 121508719730829))) (node (node (lf 2885902347) (lf 58827831861259) (lf 1522266157712302098) (lf 3162411)) (node (lf 114908697043081) (lf 434227) (lf 68725987057749) (lf 3391851)) (node (lf 1269787) (lf 1135011022027194524) (lf 59930564976683) (lf 128653330300956)) (node (lf 88521357582479) (lf 7315529805) (lf 7852597305) (lf 88521357582479))) (node (node (lf 112709673787531) (lf 7315234859) (lf 14832803989) (lf 3359035)) (node (lf 10403094675) (lf 12685090997) (lf 123709890928797) (lf 3252619)) (node (lf 87421711769747) (lf 113812943986823) (lf 68727060930605) (lf 128654538260526)) (node (lf 53328528744465) (lf 12322848423588720623686) (lf 139104597278908) (lf 53328528744465)))) (node (node (node (lf 1543626759) (lf 335911) (lf 62128917192783) (lf 3293443)) (node (lf 81605370723237347941498886) (lf 97318524510351) (lf 123709622493337) (lf 3457357)) (node (lf 954862087519273109) (lf 11584834534455804051482) (lf 106390194929471084095537232) (lf 3539327)) (node (lf 8043618171440365453450) (lf 1663051) (lf 13577380161132188794928) (lf 128657491050586))) (node (node (lf 22541666230281) (lf 11879653513) (lf 123709085556881) (lf 3522841)) (node (lf 113811198828687) (lf 11216124826914795126824) (lf 120960977617050) (lf 3375457)) (node (lf 1253401) (lf 68723570860077) (lf 196819561496614) (lf 1245208)) (node (lf 8117414157133615939724) (lf 120410416439435) (lf 203416228479026) (lf 8117414157133615939724))) (node (node (lf 11476770955) (lf 129204361732267) (lf 119860996235410) (lf 3359023)) (node (lf 7674566190327676371080) (lf 3959840787) (lf 68725987057693) (lf 3178861)) (node (lf 50029859676187) (lf 516127) (lf 130307900137643) (lf 1294366)) (node (lf 87971601760398) (lf 14832738507) (lf 1693423836420964408) (lf 87971601760398))) (node (node (lf 1171471) (lf 11879686315) (lf 1777815) (lf 3506491)) (node (lf 14161207443) (lf 4228325415) (lf 139103053717661) (lf 3449251)) (node (lf 102814874558611) (lf 1646665) (lf 13429788193594314162220) (lf 119859250413626)) (node (lf 88521357598865) (lf 12322848423038629232654) (lf 1056863) (lf 88521357598865)))) (node (node (node (lf 4764917767) (lf 11678318759) (lf 62128917192777) (lf 3449251)) (node (lf 87420906365063) (lf 792729753094504590) (lf 50033349713947) (lf 3457359)) (node (lf 2080579607) (lf 103916399648923) (lf 106390194929469984315408416) (lf 102264245534736)) (node (lf 85835946946058649289785356) (lf 58829040082955) (lf 132506990739664) (lf 131956428636256))) (node (node (lf 110511187435657) (lf 15637749897) (lf 132505178546321) (lf 3408159)) (node (lf 1187857) (lf 132503030849705) (lf 1810525) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 139100906021045) (lf 925801) (lf 128653061865496)) (node (lf 18144022421519) (lf 1053955576194228362) (lf 958517) (lf 18144022421519))) (node (node (lf 13624270987) (lf 129204361715851) (lf 6241820693) (lf 3522863)) (node (lf 1812111379) (lf 4094074931) (lf 139103322218715) (lf 3375473)) (node (lf 50029859659795) (lf 1745097) (lf 15772237994) (lf 128653464518686)) (node (lf 18144022470673) (lf 14027432077) (lf 68727329366109) (lf 18144022470673))) (node (node (lf 43431850270727) (lf 15906250925) (lf 1630359) (lf 3547567)) (node (lf 7748434236364146507923) (lf 1396149972701069334) (lf 9298167940976408625308) (lf 3219847)) (node (lf 120409073885339) (lf 5436416009) (lf 139104127639757) (lf 1687630)) (node (lf 123705863938201) (lf 113813078204559) (lf 1056893) (lf 123705863938201))))) (node (node (node (node (lf 141838208024582) (lf 160532187676712) (lf 113813011087502) (lf 8657969249)) (node (lf 43432789794827) (lf 26941189316623) (lf 6510288969) (lf 3342661)) (node (lf 117108257235091) (lf 12416614568) (lf 6376087583) (lf 3539325)) (node (lf 120409073901723) (lf 14564335817) (lf 1080994218401956012) (lf 2064508))) (node (node (lf 10134610055) (lf 7046832169) (lf 123709085573321) (lf 3211535)) (node (lf 113811198713999) (lf 26941189365777) (lf 12765570287405265141786) (lf 3440987)) (node (lf 87421443301523) (lf 103366643826842) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 121508719763613) (lf 120410416455883) (lf 7852548179) (lf 121508719763613))) (node (node (lf 1812062219) (lf 32438747488267) (lf 1728595) (lf 3195173)) (node (lf 88520417992841) (lf 1080961228892078224) (lf 51133398294557) (lf 3457383)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 15638003880) (lf 113260167282716)) (node (lf 86441664369572064459407374) (lf 6241755211) (lf 16913440948) (lf 86441664369572064459407374))) (node (node (lf 24740957921293) (lf 3288703019) (lf 14832836821) (lf 3473719)) (node (lf 5570256915) (lf 12685058227) (lf 121510733389981) (lf 3391859)) (node (lf 50031738707979) (lf 5302181895) (lf 68726792478797) (lf 113261375242286)) (node (lf 18143888220177) (lf 44535523106831) (lf 139104127525053) (lf 18143888220177)))) (node (node (node (lf 9799024774) (lf 12081004712) (lf 44535523155985) (lf 3219847)) (node (lf 43433863536647) (lf 11142112670088899641358) (lf 15101272265) (lf 3342663)) (node (lf 117108525703317) (lf 33539064422427) (lf 53332690051153) (lf 3441023)) (node (lf 8043492070650799079562) (lf 14564270217) (lf 62129722695729) (lf 131955220676686))) (node (node (lf 13355901063) (lf 11342766217) (lf 123709085573265) (lf 3277079)) (node (lf 96217938911367) (lf 62125695688721) (lf 120410684874907) (lf 3244381)) (node (lf 10268893319) (lf 33539064504349) (lf 876643) (lf 86871619387416)) (node (lf 6936696433977169445004) (lf 120410282221707) (lf 203417436569682) (lf 6936696433977169445004))) (node (node (lf 5033385995) (lf 10994520702001000833034) (lf 14698586323) (lf 3309867)) (node (lf 114910844559501) (lf 3959857203) (lf 53332555767837) (lf 3441003)) (node (lf 17044376608787) (lf 516155) (lf 1630362445917470794) (lf 138548935098396)) (node (lf 720663361889681550) (lf 7315628109) (lf 7852466233) (lf 720663361889681550))) (node (node (lf 112710479093899) (lf 7315267629) (lf 16443416725) (lf 3391803)) (node (lf 12013707411) (lf 12416622741) (lf 139103322218701) (lf 3375481)) (node (lf 87421711769739) (lf 13490512007) (lf 13429788193594314408012) (lf 138550143057966)) (node (lf 88521357631641) (lf 12322785372643846045710) (lf 139104060407996) (lf 88521357631641)))) (node (node (node (lf 2617368583) (lf 385063) (lf 53331750412305) (lf 3326211)) (node (lf 87420906365067) (lf 97318524477583) (lf 123709622395033) (lf 3359055)) (node (lf 1237015) (lf 11584834534455803985946) (lf 106390194929471084095537184) (lf 83572547584016)) (node (lf 8043618172539877081226) (lf 50033081294923) (lf 13577380161131920359472) (lf 131956025983066))) (node (node (lf 84122371432583) (lf 15637815465) (lf 132505178579089) (lf 3244315)) (node (lf 6420178585566483398790) (lf 97318524526737) (lf 120960977551514) (lf 3408225)) (node (lf 13745439023113) (lf 68723570860061) (lf 196819561267238) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 129206509461643) (lf 2007157) (lf 8117414155484147122316))) (node (node (lf 13624254603) (lf 102815948431499) (lf 1744981) (lf 3408175)) (node (lf 7674638256168252850316) (lf 102816485367955) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 50029725442059) (lf 4228243487) (lf 15839617226) (lf 113260301500446)) (node (lf 87421510402190) (lf 15906480331) (lf 1693423836420833336) (lf 87421510402190))) (node (node (lf 17043571204107) (lf 12684992683) (lf 1728711) (lf 3522875)) (node (lf 12013756563) (lf 1396149973103820838) (lf 139103053652125) (lf 3506553)) (node (lf 120407060603027) (lf 5973286983) (lf 139104396091627) (lf 123157785346106)) (node (lf 123705863954585) (lf 114912858300615) (lf 1056831) (lf 123705863954585)))) (node (node (node (lf 4765048839) (lf 11275657350) (lf 62128917192721) (lf 3482023)) (node (lf 96216999387271) (lf 96768768688270) (lf 12765570287955625001034) (lf 3490127)) (node (lf 1677910023) (lf 103916399583387) (lf 123709890961569) (lf 1179664)) (node (lf 85837127663781805736280076) (lf 58829979639883) (lf 132506990739632) (lf 138553498501216))) (node (node (lf 110512261177481) (lf 1400875) (lf 132506252353681) (lf 3473695)) (node (lf 26939175854093) (lf 132503030849681) (lf 53332555817045) (lf 3539297)) (node (lf 84122774184073) (lf 103916399599773) (lf 7584161865) (lf 138548666662936)) (node (lf 17044242358287) (lf 1053962173263995018) (lf 8389566549) (lf 17044242358287))) (node (node (lf 11476885643) (lf 129205167022219) (lf 14564368595) (lf 3211569)) (node (lf 1812127763) (lf 7852171315) (lf 123709890977949) (lf 3441009)) (node (lf 32437673615371) (lf 1745101) (lf 1941613) (lf 131951999451166)) (node (lf 53328528793629) (lf 15906611405) (lf 14020102025498824900700) (lf 53328528793629))) (node (node (lf 25840603766799) (lf 12684992653) (lf 118761350283414) (lf 3178821)) (node (lf 15944596496403) (lf 1515577) (lf 6510338139) (lf 3375485)) (node (lf 102815008776339) (lf 14027399367) (lf 139104127639725) (lf 1785946)) (node (lf 123705863938193) (lf 114363102478534) (lf 8658067569) (lf 123705863938193))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 1712209) (lf 3162371)) (node (lf 43433863536651) (lf 25841409253391) (lf 6510288921) (lf 3162439)) (node (lf 117108525670547) (lf 1531963) (lf 6375989279) (lf 3359103)) (node (lf 120409073868947) (lf 15638077641) (lf 1135037413930401964) (lf 119860592590926))) (node (node (lf 11208351879) (lf 7046897705) (lf 132505178595529) (lf 3244303)) (node (lf 96217938911371) (lf 62125695688749) (lf 121510733439179) (lf 3473755)) (node (lf 10268893331) (lf 103366643761306) (lf 123709823844512) (lf 131951059927056)) (node (lf 121506572181645) (lf 129206509478091) (lf 7852548147) (lf 121506572181645))) (node (node (lf 2885804043) (lf 58827831894059) (lf 6107603027) (lf 3309861)) (node (lf 97317584773263) (lf 1466419) (lf 51133398229021) (lf 3506535)) (node (lf 7969822186296669536392) (lf 851282596235411612) (lf 1925227) (lf 119857237147676)) (node (lf 88521357615255) (lf 7315497035) (lf 16443408564) (lf 88521357615255))) (node (node (lf 42333143965709) (lf 4094009387) (lf 16443449557) (lf 3506487)) (node (lf 5570453523) (lf 12148170901) (lf 139103053766813) (lf 3424627)) (node (lf 85231410240267290920763402) (lf 1468216364308684806) (lf 68726792478765) (lf 119858445107246)) (node (lf 53328528777241) (lf 52232104534087) (lf 139104597410012) (lf 53328528777241)))) (node (node (node (lf 1105927) (lf 1368103) (lf 53331750412361) (lf 3227907)) (node (lf 43433863667727) (lf 11142112669538808283150) (lf 15101272217) (lf 3162443)) (node (lf 954862087250813074) (lf 32439015923739) (lf 53332690051105) (lf 3473791)) (node (lf 8043618172539944263826) (lf 15638012041) (lf 13577380161132188991568) (lf 138552290541646))) (node (node (lf 13356032135) (lf 15637749927) (lf 132505178595473) (lf 3293463)) (node (lf 113810124955783) (lf 62125695672337) (lf 120960977617098) (lf 3293533)) (node (lf 10671546515) (lf 68723570860085) (lf 7047241767) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 129206375243915) (lf 203417436569650) (lf 8117288054694580748428))) (node (node (lf 5033517067) (lf 10994736881380184383498) (lf 14295916691) (lf 3326251)) (node (lf 114910844690577) (lf 483379) (lf 68725987057741) (lf 3457387)) (node (lf 17044376608779) (lf 4228341791) (lf 1630362445917470762) (lf 95668115193886)) (node (lf 87971601793174) (lf 100344827939109294114947084) (lf 7047159865) (lf 87971601793174))) (node (node (lf 95118293082253) (lf 7315365933) (lf 1777875) (lf 3440955)) (node (lf 10403111059) (lf 12685058197) (lf 123709890863261) (lf 3408249)) (node (lf 102815008792731) (lf 13893165191) (lf 13429734148749316948012) (lf 1523770)) (node (lf 88521357631633) (lf 12322848423588720623630) (lf 1139544861982818492) (lf 88521357631633)))) (node (node (node (lf 4764852231) (lf 319495) (lf 62127843434513) (lf 3350935)) (node (lf 96216999387275) (lf 96218744414351) (lf 1794139) (lf 3408207)) (node (lf 17044108140563) (lf 11584834533905444192282) (lf 106390194929471084095471648) (lf 85771570872336)) (node (lf 1286173) (lf 58829174317131) (lf 132507057856689) (lf 138553095848026))) (node (node (lf 110511187370119) (lf 12416524425) (lf 132506252353737) (lf 3375389)) (node (lf 7600770206283894702214) (lf 132503030849709) (lf 990912328639266970) (lf 3440993)) (node (lf 48932092846103) (lf 11658900734477227950124) (lf 196819158614054) (lf 119856968712216)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 1024117) (lf 8117414157133615890572))) (node (node (lf 10403045515) (lf 102816082649227) (lf 5973385299) (lf 3440943)) (node (lf 7674638256168252833928) (lf 12081062034) (lf 123709890978005) (lf 3309933)) (node (lf 50031738724379) (lf 178126521466952) (lf 15839617194) (lf 119857371365406)) (node (lf 1318945) (lf 14832771277) (lf 1693423835615526968) (lf 1318945))) (node (node (lf 25839664226315) (lf 15906218155) (lf 14161600663) (lf 3178813)) (node (lf 14161240211) (lf 1396149973103820822) (lf 8265136760400524181660) (lf 3539321)) (node (lf 102814874558603) (lf 7047028807) (lf 132507057873101) (lf 128655343566906)) (node (lf 123705863954577) (lf 114912858300559) (lf 778303) (lf 123705863954577)))) (node (node (node (lf 9597689991) (lf 11678310534) (lf 123709085573325) (lf 3514795)) (node (lf 113809185431687) (lf 96768768655502) (lf 12765570287955625000986) (lf 3162451)) (node (lf 2080563219) (lf 102816351084699) (lf 123709890896033) (lf 113259361976336)) (node (lf 103914654638235) (lf 50033081278475) (lf 132506990543024) (lf 131957099724906))) (node (node (lf 900812294115631238) (lf 32438747504683) (lf 8855446076609906966728) (lf 3490079)) (node (lf 82208726765350394861289480) (lf 132503030833297) (lf 53332555817037) (lf 3359079)) (node (lf 119307280490633) (lf 139100906021037) (lf 860233) (lf 86871887822876)) (node (lf 86441664369572614550798358) (lf 1053962173398212746) (lf 8389566517) (lf 86441664369572614550798358))) (node (node (lf 13624369291) (lf 837765199746654346) (lf 14832804051) (lf 3359031)) (node (lf 3422740499) (lf 4094107701) (lf 139103053766869) (lf 3457393)) (node (lf 50029859659787) (lf 14228750536) (lf 68727060930667) (lf 138549069316126)) (node (lf 18144022437905) (lf 8707854109071898132620) (lf 14020102025498824900668) (lf 18144022437905))) (node (node (lf 43432789811215) (lf 15906349229) (lf 1777753) (lf 3195205)) (node (lf 10182981059645284720658) (lf 466997) (lf 6510338127) (lf 3391869)) (node (lf 120407194820755) (lf 14564270279) (lf 139104396091597) (lf 1835104)) (node (lf 123705863905425) (lf 936862535504150670) (lf 8658067553) (lf 123705863905425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e38e82ad0ec5 0x10023d2c38506bd 0x16523d3c40506fa 0x1bcc32b47a98f46) (w 0x1eb621184008f57 0x1bcc37847af814a 0x1bc437986dc8f63 0x1ed6248835e8f67)) (q (w 0x1ada3dbc7090ca5 0x14643dcc6f10de6 0x1ef629d85d08f77 0x187c388c7110bf1) (w 0x1f060e187bf8c7e 0x1f0e31187070bf1 0x1c2437647c58dda 0x1f2638486b28f8f))) (q (q (w 0x1f2e35987090e0d 0x1f3e28c87cd8bf2 0x1acc3e8c7090cd5 0x1a0c35886468fa7) (w 0x17523eac357040a 0x187436247d78f8a 0x1ef23edc5370fb3 0x1f1c32f47dd8f8a)) (q (w 0x1f7e1d884ae8f8f 0x1b6a3f0c3d10f49 0x1f9638387e38e12 0x1f9e211842906bd) (w 0x19023dcc7b90ba9 0x5840e086418c42 0x1b523f4c5f90e26 0xd5c2b886810dd6)))) (q (q (q (w 0x1fb612c82a08fd7 0xc9a3f7c2150511 0x1edc36d47f1847a 0x17e431087128f6f) (w 0x1d3c12c87508fe7 0x1fde09481d28feb 0x1fe620e81eb0a31 0x7023fdc3530ea5)) (q (w 0x14ec3d447fd82c2 0x13f428087568f53 0x1e4428287588fff 0x7dc0e947ff8ffe) (w 0x170419785de9003 0x10841af432f8bf6 0x70a2e0c37d06e2 0x200e1a981e10236))) (q (q (w 0x201613a82770bd1 0x1e12403c1fb0efd 0x20263be877f09b6 0x1f82405c5750b35) (w 0x12cc293852908ba 0x15d42aa445d896a 0x1e141a0876e901b 0x1bfc38086b4901f)) (q (w 0x204609581d28d6b 0x742409c12b039d 0x4ac0a148158166 0x29c0064817891e) (w 0x206e31186fc9033 0x1a6a35cc6bb0d71 0x10dc295481d8dc2 0x1a7635d869c903f))))) (q (q (q (q (w 0x32410c61b0cc5 0x1a82411c17502f2 0x209635986a18e12 0x32413c7010cd9) (w 0x32414c17302ee 0xd7a415c16b02da 0x13b4274882d884a 0x20b2417c5270a56)) (q (w 0x1144006482d89b2 0x1c3638685f89063 0xd7c276841f0a51 0x20be41784950926) (w 0xd7a3f9c7f30cd1 0x12d2419c4ed09d2 0x1ed241ac4e3074a 0x2cc3c347b58916))) (q (q (w 0x2a43c347678ece 0x7d440b4837801a 0x340548788902f 0x20ee054800c9073) (w 0x20f63c480b30ed1 0x1012418c8310971 0x2c0c7483f88f6 0x107c1af418f8322)) (q (w 0x32420c77b0323 0x21160bf88438306 0x211e3ce84fd0f2d 0x21262ea87c705f1) (w 0x17e432c86e10e1d 0x196a425c28d0cb3 0x138c1af465b8c42 0x213e38086fe909b)))) (q (q (q (w 0x75230fc61f0c7d 0x135c1af463f8166 0x214e05481d090a3 0xd5a42ac0b30539) (w 0x185c32448578cfa 0xecc25a4617840a 0x216605381d08c93 0x1d9242dc125039d)) (q (w 0x3242ec0a9014e 0x75242fc18102fa 0x1dea430c181014e 0xd443b1483b9076) (w 0x21963bd80b310c7 0x32433c2590ab1 0x1ee428d48698766 0x21ae37685d48f73))) (q (q (w 0x73c0e8812f1031 0x21b60bf81ce9033 0x1acc437c7090d29 0x21ce38086a290e3) (w 0x21d641983690805 0x1dfa43bc81d0c79 0x1eac33148798c06 0x11ac0d481108f57)) (q (w 0x16c05a41a985de 0xd7a43dc40307fa 0x107c29483fd07a6 0x21fe379869890fb) (w 0x14d2440c3b3095d 0x14b43ad48838a76 0x14042968798910b 0x134c28d4887910a)))))) (q (q (q (q (q (w 0x22263ac873f0ebe 0x222e05582570539 0x15122e0c5c10b41 0x22362cf859d070e) (w 0x223e1c2838b0b41 0x1e4236fc61d0dbd 0x22463a4879d0992 0x224e1ad835d0885)) (q (w 0x1bb444ac7090d91 0x163c3d985d6912f 0x2266222847c8f67 0xc8c19380f505ad) (w 0x227637986e69137 0xb3c18985af0cde 0x9dc2c3489f866a 0x16842ce829907b2))) (q (q (w 0x83c10a879b0ed2 0x174c17a85390a76 0x188c30c86ed0cc2 0x17cc2d786e30dca) (w 0x16dc3cc852d0bee 0xf441de48a18f3a 0x229620188a3880a 0x229e029805901a1)) (q (w 0x174a3f1c7e30d91 0x157c29d854f112e 0x1c2437148a98be6 0x22ae2ae859c8e13) (w 0x16842ce83d90b0d 0x22be2a285a0915b 0x22342c3835907b2 0x22ce1b784029163)))) (q (q (q (w 0xeea45ac1ed039d 0x12cc25c88b787a6 0x1d9c45dc0b31173 0x11d420248bd8502) (w 0x1d54460c4b9117f 0x230e28084ff0ffe 0x1df2462c36f0061 0x2bc00648c789fa)) (q (w 0x23263bf84ff0ef6 0x11f2465c4ff0ef5 0xe941fd88cd8f6a 0x233e22881270972) (w 0x23462af853b0b1d 0x109c311875d0db6 0x11342d6835f0dc6 0x100c23e8407088a))) (q (q (w 0x16dc2f9836f025a 0x5ec19448d38f6a 0x8f416382cf0ea2 0x1b2437185510b5e) (w 0x121c2ea86ed0c46 0xe4c1d288d30e5a 0x1d542f9836f080a 0x235628085b709fe)) (q (w 0x153444ac8950df9 0x109c3ae855f0bba 0x13841af83690806 0x3422884b30976) (w 0x230c1c983b3074a 0x1ffc2f988d51046 0x14042db84ff0eaa 0xb3c194875091ab))))) (q (q (q (q (w 0x15442d7823d058e 0x1bb431186c90dc6 0x233c39684870baa 0x17cc1c983b3001a) (w 0x235e28084ff0eaa 0xd7c21388d10eb9 0x23462f983d7080e 0x1b6c468847510f5)) (q (w 0x1b8c04c80ab0c46 0x114422685ad001a 0x235c25c84b5088a 0x16dc27f87551046) (w 0x1c2436d487b8a02 0x111422688d10b5a 0x16dc25c84b507fa 0x15742cf875c91a3))) (q (q (w 0xa342a682a3055a 0x23662fb86530d92 0x11f41c8844d06bd 0x17542e9847f0a72) (w 0xfdc46c86230dda 0x1cc2f98393074a 0x236e380866091b3 0x16bc17a88dd8dca)) (q (w 0x5ec3a888df859e 0x1c6410a88d911a2 0x27c00f80250e9e 0x235443d836f0162) (w 0x13fc3aa87ff0bee 0xc8a00fc5010b6e 0xbd4195823d058e 0x195433085e1051e)))) (q (q (q (w 0x1b9431186190dfa 0x21ee2fb85f30dc6 0x12bc23283d709f5 0x21ec2d6844508fa) (w 0xdbc012818b07fa 0x1ffc02b80b50012 0x12e20c5c21500e6 0x1b8a43dc8d108ea)) (q (w 0xcd42d785e11036 0x1d3a40dc5f3059e 0x34058809f0316 0x206c3a8818700ae) (w 0x62e3ff875f0e7e 0x34468c36f0809 0x61c0c5818911ab 0x206c3a887ff10f6))) (q (q (w 0x62e3af85b70e7e 0x101c24381e70f71 0xdbc46984030e5a 0x16dc27f87550be6) (w 0x235a3dcc4d30a02 0x206a469c009030e 0x119423e48d789a6 0x12cc1d283fb09f6)) (q (w 0x4bc0bf84510972 0x236611c839089f7 0x1c0a470c6ed0bad 0x238e37885e10c36) (w 0x12e42598059116d 0x11143b881850652 0x16bc2d682c7059e 0x4c4097800c916f))))))) (q (q (q (q (q (q (w 0x12e40ea83b311cb 0x157c29d87b291cf 0x4c442147b38be6 0x23a60e981d101de) (w 0x23ae17182eb0649 0x23b62ee884f0ddd 0x239e0ea847911cd 0x91c14787ab05e9)) (q (w 0x9823d5c5f7059e 0xc9419488ef84ea 0x2a4057885f11e3 0xca402c88ee91e7) (w 0x140c3c848ef864a 0x1be430348f58f12 0x814002864311ef 0x906120824911f3))) (q (q (w 0x120c47dc5b90ba9 0x9242a8839b06ae 0x182c31680050246 0x182430686110cfa) (w 0xd9c34386890d16 0x14cc29b83770036 0x1b2c33186c305f2 0x188c30c861b0dda)) (q (w 0x17cc32986550cae 0x14b428084ff0bee 0x1d44051871a8493 0x26c390439b8ee2) (w 0x32241c18510be 0x1d5438c8187013e 0xca402b84830ffe 0x140427f84fd0736)))) (q (q (q (w 0x2d400782408907 0x6143be46118502 0xb1c19480570c22 0x2ec154876f047a) (w 0xa3c146823d0906 0x1eac16882cb0492 0x13f416380730bee 0x23cc3bb40bb8efe)) (q (w 0x1404167878b0eb6 0xa0405d879909fe 0x121c2ea40bb858e 0xa3415188a08493) (w 0xbd4331861b0cae 0x120e2fb80730176 0x182432185bb0409 0x1164112844b0d3e))) (q (q (w 0x14b42d985af0a66 0xc9c17282d701b2 0x896057885f0652 0x1e1c2db852d116d) (w 0x186437282250f1e 0x199430e86c50cc2 0x13f41468265047a 0x195c147848309fe)) (q (w 0x2ec17a86630c36 0x91c3b780730bee 0x186c32b828f0f02 0x17dc05d82f50cc6) (w 0x16dc2d7422580e6 0x1404112875f110a 0x198430c86e50906 0x2ee2fb80bb05ea))))) (q (q (q (q (w 0x206c0c588d30edd 0x16dc006873f09a6 0x1d3c05880ab003e 0x14043aa875f0eb6) (w 0xc920c5c7ff09fe 0x1bf407885e10656 0x197c23f862308fa 0xfec08d82f91092)) (q (w 0x12cc25c87390976 0x17dc2f98187119e 0x114428387890b6e 0x120e38086e4844b) (w 0x3411288df0ee9 0x16dc3c480b10156 0x1e743b487590a0e 0x17dc3ff88870316))) (q (q (w 0x114445c42258176 0x1e44006817f0c23 0xf8428180a7015a 0x22f2316c83d0ed2) (w 0x2b4006817f08a2 0x1a1e42e87670eca 0xb1c2ea87c705e9 0x68c39780fb090e)) (q (w 0x13ec46784b3039e 0x16dc0bf812f08a2 0x2cc057876d001a 0x13fc3b3885d0d0e) (w 0x2ec112862d09fa 0x1bb205dc5f70be6 0xb1c2ea85af0e12 0x68c39780fb090e)))) (q (q (q (w 0x13ec46784b3039e 0x16dc0bf812f08a2 0x1dac3b6800d0a5a 0x217434380b3015e) (w 0x18b427e84ff0ece 0x237417b41a38be6 0x1e6a112c5f70b5e 0x9d445485870b3e)) (q (w 0xc94194823d0526 0x89416382cf0eea 0x1ce41d283f70236 0x16dc3cc88cf0972) (w 0x2c400684510f3a 0x1d6428387890156 0x1ffc443818b0ed2 0x89605d82150346))) (q (q (w 0x61c3a4889f0ee9 0x34112814b1046 0x16dc3c480b10156 0x1e743b487590a0e) (w 0x68c3ff88870316 0x2ee2fb80bb042a 0x1d520c5c247051d 0x5fc00641a38d0e)) (q (w 0x1d12112c0570ea6 0x5c4057876f11ae 0x8943a984ff030a 0x13f43be877f0a02) (w 0x233c39942258efe 0x13ee41d877b0efa 0x1cb443d88cf10d1 0x1a1e27d87ff0eaa)))))) (q (q (q (q (q (w 0x1dea345c5010ea5 0x894343868b015e 0x1dfc28084ff09fa 0x1e1429680bb0606) (w 0x8962db87848177 0x2ea343c5b70ebd 0x1205dc781044a 0x1b02384c6090c0e)) (q (w 0xb42014721904e 0x190c07e87088e5f 0x2f403b82050336 0xa2414782a50552) (w 0x16dc2d840778bee 0xaa61398262817b 0x1eca39cc2a1053e 0x1e143c187330606))) (q (q (w 0xe2402047698f02 0x1da210dc21b118a 0x101c217847d08fe 0x10142018203095a) (w 0x34098836f11d2 0x2ec0c1817f02e2 0x23323b4c0bb11ce 0xdbc20283a5095a)) (q (w 0x7540c1817f001a 0x1da605d87690256 0x1db63c784ff0f39 0x1dfa3c8c1850965) (w 0x18425c47b39196 0x1da63b487b28f8f 0x23d427e84ff0f0d 0x20f617282d68f0f)))) (q (q (q (w 0x1da4424c8c70efd 0x21a61b788a48ed3 0x8f42f088950aa1 0x17cc19283290656) (w 0x154419587f090f7 0x186c37e86cd0bc2 0x16bc37186e70c46 0x12ec1c9887b058e)) (q (w 0x1fc62f984b30972 0x101243dc21505f1 0x1adc28d4895874a 0x1cfc30d84d303ce) (w 0xc0c2ea801f0de2 0xe9420387b50e5a 0x11fc23884050806 0x13fc3aa87ff0be6))) (q (q (w 0x178200fc5010b6e 0xc8c39f832b09a6 0xb3c3a887f102f6 0x1ade28085f3058e) (w 0x83c10a82a10e9d 0x4541b0847c8e9f 0x198436082fb0a6e 0x16bc37286190e9e)) (q (w 0x14042db85f70d6e 0x61c19a87508d6f 0x208c00685e10e7e 0x12bc1b7805d0976) (w 0x15441c984051186 0x1b3438186b7047a 0x13fc3aa87ff0be6 0x1ade00f85010b6e))))) (q (q (q (q (w 0x4b43dc83030e59 0xdbc202847d074a 0x5ec0c4800d0e7e 0xb3c3a887f1030e) (w 0x1adc30d86e70b5e 0x16dc27f87550ffe 0x1d7200fc01f0a02 0x1b34213854d0abe)) (q (w 0xe4c1d2861b06be 0x16b420284030dce 0x7c2228475089a 0x1d543af875b0b6e) (w 0x221c3bf84ff0a02 0x7e05d87690ffe 0x5ec41180b104bd 0x143428584b51112))) (q (q (w 0x1bf42ee84bb0a1e 0x1d7c2db85f30d66 0x1642aa82770aba 0x1d543ff83b10ab6) (w 0x2ee00f850109fe 0x1624285c42706bd 0x11d422683dd07fa 0x32286c4b9096a)) (q (w 0xc5a287c02501de 0xa3a35bc5f7059e 0x1adc3fa86c1842a 0x2ec31186530cd6) (w 0x52c11e85f700e6 0x15542ad82770a1a 0x13fc3aa801f0762 0x19d205dc7ff0a02)))) (q (q (q (w 0x1c1435b86218c42 0x12ec0c385dd0ea2 0x11d41b784af001a 0x52c05d805d080a) (w 0x157413b823d0a1a 0xec42aa855b0b6e 0x17cc3ff87550ebe 0x2ee28084ff003e)) (q (w 0xcd4286c5b70bc1 0x23443b6874509a6 0x17cc0bf8171001a 0x1d1a33ac0bb09fe) (w 0x342ef816b066a 0x15541b785b70aba 0x19d44238787080a 0x2ec27e801f0be6))) (q (q (w 0x134c19a85e08ceb 0xc0c2ea47038be6 0x11f40f6847f0e6e 0x34098836f03a6) (w 0x1114381874702d6 0x211c3c385b70b62 0xb3c05d84fd0be6 0x19ac31186fd0dda)) (q (w 0x1cb6337861b0dce 0x1db43a285b70e05 0x19d439683b102e2 0x2ec27f801f00ba) (w 0x19d633586230dfa 0x1dea381c8e70e89 0x1cb605d84ff11ce 0x1cb409583030e6d)))))))) (q (q (q (q (q (q (q (w 0x19d40ea811505ee 0xb3c05d84fd0bee 0x19d633686190cc2 0x1cc2fb86c10ecd) (w 0x13ee05684fa8e5b 0x12e41d887650606 0x7c11285b1088a 0x1cde05d84ff09fa)) (q (w 0x13fc27e84fb0ec9 0x2bc41844fb8176 0x16dc124474f8762 0x1cdc3a7876d09f6) (w 0x1bb4167801f0be6 0x186c373866b0c46 0x19d439680590cde 0x8f433686190caa))) (q (q (w 0x13ee05d84fd09fe 0x3405680af0ec9 0x1cb402c84fb02fe 0x19b430c86550cea) (w 0x2ec27e84ff047a 0x195411e85f70d82 0x19d4039866d0c32 0x926181824889f7)) (q (w 0x7c02c874f0ef5 0x3233ac0bb09fe 0x4c409784790f8e 0x19d605d867503aa) (w 0x1adc0a584fd0efa 0x234227dc23d09f6 0x1dc400683b1015e 0x19d40c2805d02fe)))) (q (q (q (w 0x13ec05d84ff003e 0xec446540bb918e 0x7c05d855b09f7 0xc4c3e886fc803f) (w 0x19d605781d28177 0x7e3bf801f118d 0x1cb602e805f0ab5 0x2ee19a80bb0bc1)) (q (w 0x17cc2e9852f05e9 0xec420247378bee 0x16402d855a8ed3 0x1ee63db828c8edb) (w 0x16523e3c53b11c1 0x175a3e8c41d055a 0x15d42ab47f58a76 0x212427d877e8fff))) (q (q (w 0x83c11e82a089f7 0x197c33582f5062e 0x96414e48318bee 0x8ac11988c4908f) (w 0x16d419585ea910f 0x1bb433682490626 0x197c33086230c32 0x102444c5f70be6)) (q (w 0x11c4018838d0466 0x227e2ba85e68467 0x1d3e47380a90e9d 0x22860bf81c911a9) (w 0x2282345c68b0efd 0x13fc3bd874f0306 0x1d3e34584fb0efe 0x97c450c0ad0019))))) (q (q (q (q (w 0x23940e7818502fe 0x15542be88e900b2 0x7c27d874f0ab6 0x213227dc8490d16) (w 0x2136257874f89be 0xdb4454c8450971 0x11e40ea48b788ea 0x114425c48bd8952)) (q (w 0x1b02466c1871187 0x171c40246c18bee 0x119c2e348d38416 0x139c41184b291ab) (w 0x1ed4093847c91af 0x237e10a87aa91bb 0x23bc193833b05ad 0x12ec2da85ea91c3))) (q (q (w 0x23d60c384b291e7 0x3247ec12d0019 0xda43a748ff86de 0x1b3a480c405095e) (w 0x154433889038dc2 0xa72482c2470d6e 0xa72483c27704f6 0x17b4484c27504f2)) (q (w 0x8ac14e490b920e 0x872487c21d121b 0xa74150822b0056 0x240623a89009223) (w 0x1741504913880a 0x240442449158e72 0x22dc1af4901803e 0x1e1c25784df09c6)))) (q (q (q (w 0x11d4345801f1202 0x245e17885c69203 0xf5448cc5ed0bce 0xeec255835d1237) (w 0x17c27d801f0f0e 0xd741e9891a923b 0x246e27d801f077a 0x2472390c7210d6d)) (q (w 0x17c48d817f11fe 0x1a2c23d81d51202 0x19c4167831291ff 0x1b3c14e861d0ec2) (w 0x16142a682630b32 0x179c195855d04fe 0x11f43f084670bd6 0x52c27d85f70262))) (q (q (w 0xe9400f868b030a 0x12ac256891d0806 0x23fc1c9805f1236 0x17c48d817f001a) (w 0x90403b46718d16 0xbe417a85bb01be 0x1bb432a86610baa 0x188c30c82210c6e)) (q (w 0x1b24365871b0436 0x9fc2c2854d085e 0x179c181832b0aba 0x1f8423387310bd6) (w 0x3c23e847f0f6a 0x23a400688e503ae 0xa0410a89050e82 0x13ec2fb85f30ce2)))))) (q (q (q (q (q (w 0x5c40bf81850296 0x100c1d2801f0d16 0x246c25584ad123a 0x1de47f839300be) (w 0x166410a829d0ed5 0x9fc2c282f504c6 0x17ac2f383031112 0x1ed43f084670e76)) (q (w 0x1ddc47282cf08fa 0x13ec2fb80770437 0x7c34581850296 0x1dfc48e8403074a) (w 0x17c48d84ab095a 0x17dc10d852d11fe 0x1a2c0c2814b09f6 0x247420183a5003e))) (q (q (w 0x246c25584ad0efe 0x90203bc8ff00be 0xb8407e82290022 0x9242eb85510a6e) (w 0x1b2c36281390276 0x186430e86310dda 0x197c33086650c46 0x121c181821505f2)) (q (w 0x1e2c39a87650a5a 0x231c47388d70e06 0x7c2fb85f309fe 0x7440eb839309f6) (w 0x24440958479022a 0x4c4097800d00c2 0x1dfc345807703aa 0x1de38086ca8023)))) (q (q (q (w 0x3f60ea84790971 0x23fc00884051195 0x109c20140118efe 0x8a617482d68437) (w 0x32124c5990b09 0x18c609482e1824a 0x153437386f30d99 0x188418846718b5a)) (q (w 0x80c46788c68d93 0x4bc0e780110146 0x22e43c346cf8d16 0xc9c1a080f90d9e) (w 0xa0427d801f11e2 0x223c23e46cf8016 0xab41fd874f0ef2 0xe6c22884b90966))) (q (q (w 0x7c36787730ee2 0x1a2c09780110372 0xe6e27f84fd0546 0xe6c0bf885f0ee5) (w 0x1dfc004868b09fa 0x1cc2fb8215051a 0x233c101439b8022 0x1dc427f87748dcf)) (q (w 0x3402b80a911c2 0x4434584fb003e 0x20e427e88368e07 0x1c6e3c383e1015e) (w 0x1c0c27f80af0ee1 0x1c0e008868b0eea 0x1c6c381818511c1 0x4434584fb003e))))) (q (q (q (q (w 0xeec05186e68e07 0x13ec25c84b307a6 0x4bc0e7800b0022 0xd0442486e78d16) (w 0x7c477832701f2 0xa04381801109f6 0x1cc62ae854c8e37 0xfdc3bc83930b36)) (q (w 0x14e429d84510972 0x14b429987730ee2 0x1dd410a84fd09fe 0x186436580110e36) (w 0x195c30d86c30caa 0xe6e14087030736 0x5f43b984fd0ee9 0x1c0c1cd874182fe))) (q (q (w 0x8f4140868b048e 0xa8c2d0879e8e07 0x195c28d828d083a 0x198c311861b0d66) (w 0x11f417a838b0cbe 0x1d3c1818487059e 0x1ddc1fb83fb0976 0x12e4259873b03ae)) (q (w 0x114446781cf0d9e 0x2394006872502fe 0x1e2c05480af0146 0x13f427f82150f26) (w 0x17cc11e87030f32 0x1a2c27d801f0bee 0x1b9a28dc01100e6 0x114400f800911ae)))) (q (q (q (w 0x19b435b46cf9092 0x52c36086550c32 0x146c00880730d9e 0xe6c38d87768a37) (w 0x1a2c28d874109f6 0x146e23485ec8737 0x9d4402827711a6 0x7c005839b04c2)) (q (w 0x42130c28109f6 0x1eca1cdc68b1192 0xe6c008868b0152 0x1be434f426184c2) (w 0x233c46b82028737 0x23940bf8451039e 0x217405780a3001a 0x13f427f81a30ece))) (q (q (w 0x13ec00f82610c5a 0x46008868b0372 0x20b200fc6f90d1d 0x149c29581a389ae) (w 0x13ee215852284c3 0x12e2316c2a3053d 0x2bc3fb468b8762 0x1a7e2d087828d1f)) (q (w 0x1d8a367c2ad0a72 0x17cc3fa46e78166 0x1b743d185908e07 0x1bc4311861b1062) (w 0x16d42ae85d30dda 0x1c6e2f985eb0bda 0x14ec38d851f10e9 0xc4c19583350f0a))))))) (q (q (q (q (q (q (w 0x17dc28181570ef6 0x23b439b471b8022 0x16dc181855d0b5e 0x1ccc25984bb0aae) (w 0x1dfc3be81f508a2 0x1dec00684ff0a06 0x2cc05681c9014e 0x1cde371865f0be6)) (q (w 0x1cee2fb830305e9 0x12bc25a80f71085 0x1d862cd87828e83 0x1d96057802b03a9) (w 0x1d9e02f80f70019 0x1df43b5c4ad03a9 0x1dc628385030ea6 0x1b0c2a883e70a6d))) (q (q (w 0x195c30c861b0d96 0x14b4123828f0caa 0x1ee43d443e78bee 0x157c2c945378f46) (w 0x1bce37986c28d97 0x1dce3bd84251081 0xda41af84d90969 0x10023c3c3fd089a)) (q (w 0x1dcc3c387b380ae 0x1dec228844d001a 0x1ee626c835e8f0f 0x1d0a3f0c4d7095d) (w 0x20ec41f47f5866a 0x1c823fbc3e1025e 0xa7429a876f047a 0x8ac29d814b10be)))) (q (q (q (w 0xfe410f821d03aa 0x1fdc107847d06c2 0x1d4c244842b0f06 0x1dcc3f0877d0a0a) (w 0xbc23e472187c2 0x1dcc24487210056 0x11941af472187c2 0x1c8639080108fef)) (q (w 0x12ba402c0b30801 0x1df43f0835f09b2 0xff43a983690a0a 0x1c84008821f100a) (w 0x9c01783fe8fc3 0x1c8639087e107ff 0x11f4474851d095d 0x22a4013802b005e))) (q (q (w 0x140c3a9877f0efa 0x1c843bd850709fe 0x1f861b483fc8e43 0x20ea416c77b0ee6) (w 0x101241bc77b015e 0x20dc45f4839805e 0x140c282877b0ea6 0x1c84226844f0efa)) (q (w 0x201428287529077 0xffc3c3821f0efa 0x20ec390877b0ee6 0x87c05388bc87ff) (w 0x141c3a98741001a 0xffc281877d08a2 0x17ac3c247878e42 0x16c419583350b6a))))) (q (q (q (q (w 0x186433686e50626 0x1ccc167873b0cc2 0x5c40fa876f0e86 0x23a445e814b030a) (w 0x1df43c3802701fa 0xffc28385030ea6 0x1c84222820f0bee 0x208439d40fd8022)) (q (w 0x1ccc35b82cf0cde 0x1df427e877f03ea 0x52c42f817f0ede 0x3447281d503a6) (w 0x83c14e823d00c2 0x135c29143ff81fa 0x19be1d2835f0912 0x1404282877f0efa))) (q (q (w 0x87411583ff0ea6 0x3f41fa8369043e 0x21140ea43ff805e 0x243c10f46e5805e) (w 0x1df423d86e48e43 0x1dec28385030ea6 0x16242ab43ff87fe 0xeec25985c109b6)) (q (w 0xe0414b8295040e 0x87c10e835906b6 0x3422883fb06e2 0x1df40bf802f00b6) (w 0x13fc28187530efe 0x16c3bd800d0a0e 0x3f401783ff07f6 0x10e409780b6852f)))) (q (q (q (w 0x12341c8847d07ee 0x16c00682970022 0x874116822f01fa 0x1414059875287ff) (w 0xffc228877d0772 0x3f402d800d06b2 0xfdc33743ff843e 0x141c3bf877d0ef6)) (q (w 0x170607e85010a0a 0x11f4259851d1031 0x1dfc3be845102fe 0x2cc3bd84ff0a06) (w 0xffc2e0875311ca 0x3f402d800d043e 0x5fc0ea421f852e 0x113c244847c87ff))) (q (q (w 0x1dec3bf84030ee6 0xffc3be850309fa 0x3410f829711ca 0x11f407784b28b83) (w 0x100c3b9848909ae 0x1dfc3be877b08a2 0x1d4c28085050a0e 0x3410f82970b82)) (q (w 0x170403087208b83 0xb1210fc21f01fa 0x169c2e945c18416 0x1afc378873b0a66) (w 0x1b74311861b0cbe 0x83c2f9866f8db6 0xa8c42346dd8606 0x64c36e87a90b2a)))))) (q (q (q (q (q (w 0x75440b81f10e66 0xef429d85050ea6 0x117c23185270efa 0x12243c1847d089a) (w 0x17cc3b9842b085a 0x9c0048007052e 0xf8410f80210056 0x4407e83d1080e)) (q (w 0x14cc2a485908043 0x8420144638512 0x8610f8027052e 0x175c38185390ec1) (w 0x197c1ea86230dda 0x1234290873b06be 0xc0c167847f0912 0x12b4399876f08fa))) (q (q (w 0x23a40ea81f5030a 0x140c3a9877f0efa 0x843bd850709fe 0xa5c10f80270056) (w 0x862f9820f01fa 0x85404083e70f01 0x100c3b183ab0ef6 0x1224290829f06be)) (q (w 0xc423e8233071a 0x1c7442281f50042 0x1dbc00888e903ee 0x1d8a07ec1d5030a) (w 0x8f4040821f8542 0x19b434c86b707da 0x198433186190c36 0x4d40cd42978042)))) (q (q (q (w 0x81403283310186 0x1430386090c86 0x186434b83ed00f2 0x1adc106866d05b2) (w 0xa8c15d86290c6e 0xa7c311823d04a6 0x4643b188310542 0x1cec17b8213042a)) (q (w 0xf4422083bb052e 0x11c43bd8523080e 0x3f41b0836f06da 0x3c3b78303059e) (w 0x61438e87430e66 0x52c02f88450956 0x75c0fb81f103ea 0x842fb88e903aa))) (q (q (w 0x148a061c0110726 0x11c41fa836910a2 0x12243b940fd874a 0x1dec07e847d0806) (w 0x4406187530a0e 0x11f429084028187 0x1e142db80ba81fb 0x1dbc25d8833059e)) (q (w 0xfd41b4885f0a46 0x1d0c07e836f08e2 0x7540e9814b03e2 0x140c282877b0ea6) (w 0x17dc2f980c30efa 0x85433740bb8022 0x221c14f87630f52 0x1ccc46283030082))))) (q (q (q (q (w 0x1d4c0ea81f50ece 0x1df4293853b0a0a 0x10b4226845f0f06 0x101c21287730856) (w 0x842f9877b0806 0x2ec23784750022 0x1512020c0bb0ee2 0x2ee2cd859f046a)) (q (w 0x30e3bd85030ef9 0x3f6244848d06bd 0xd7a09ac1f10a51 0x16dc435429786fe) (w 0x179c32f87850c46 0xb5416388d50e76 0x8543d5876f11e2 0x1e043b185f30606))) (q (q (w 0x7240fa873308fe 0xf541d3887d0a46 0x1cc1ac835d07a6 0x20dc1fb83fb00b6) (w 0x14143a980b307c2 0xf2c2b643ab8082 0x14d413880c10a76 0x8141b38065054a)) (q (w 0x183432186d30d12 0x14303860b0c12 0xbe40aa82cb023a 0x198c36184a30e76) (w 0x186c31486510d46 0x195432b86230c32 0x83436082210ca6 0xcfc195833b047a)))) (q (q (q (w 0x8542fb83250652 0x1a8a032c3030bb2 0xb3c251873b11b6 0xdcc032876f02ae) (w 0xd7c3a184f90e66 0x3e40eb81f103ea 0x12ec22f84450ece 0x3f4291847d0a56)) (q (w 0xeac1de8547042a 0x20dc3b1871d01b2 0x1d4c05980a3015e 0x1cc1c9877d0a0a) (w 0xfdc1fd83e100b6 0x3f423e40658082 0xfec08ec4a70183 0x55603283a50082))) (q (q (w 0xe940aa80fd0a45 0x4402083f700ca 0x5562ae876080cb 0x1bfc1f685dd082e) (w 0x1bbc31186190d2a 0x1dba110c5f30dda 0x1cdc16382cf0652 0x154c2ee86fd0c46)) (q (w 0x14ec3c1859b0aba 0x16dc18182210ba6 0xeec399871d0172 0x7d40fb84bb1012) (w 0x12cc1ac837d0702 0xa44228371039e 0xe4c2f9836108ea 0x1d4c020805b00e6))))))))) (q (q (q (q (q (q (q (q (w 0x1df427f877f0a0e 0x2e6032877b0a06 0x14a208ec3d30239 0x30425983d10392) (w 0x14dc3c14221823a 0xd7c3b18437042a 0x101c1e880c9015a 0x11442918527001a)) (q (w 0x474110846f089a 0x1d4c3bf877d0172 0x1dec28384ff0a06 0x104039805b00ca) (w 0xc2020c5f70be6 0x141c3a987410392 0x149c25a882d0712 0x8407e835f0a46))) (q (q (w 0x20446f40658082 0x1dbc39c83030ec6 0x7d40c181850e66 0x1c743a987810392) (w 0xf6421985070aaa 0x148c29384b50ee6 0x194226802108de 0x1042578041089a)) (q (w 0x1dcc1fe40658022 0x1dfc2028837089e 0x140c3bd804109fa 0x1943be85050ea6) (w 0x30420f83fc8173 0x13f43bd877f0172 0x104032877d0a06 0x1dcc22f80c080cb)))) (q (q (q (w 0xff4032801107ae 0x55205cc0410ef6 0x174c2ee85390a76 0x3262f986ed0dfa) (w 0x8f412c86c10ec5 0xb3c3c0876f0ab6 0x1b8c2d685b10a5a 0xc0c06486230ca6)) (q (w 0x147c0fa85b70e66 0x12a445e81cf00e6 0x202426c80c1088a 0x140c3a9877f0efa) (w 0x10405c850709fe 0x1ee2032c0650976 0xa8c36740b989ae 0x194c35f828d0a6a))) (q (q (w 0x22dc05c40c18bee 0x141c28187530efa 0x32208ec0650082 0x30439986230606) (w 0x1e1410a85b703ea 0xda423888330a56 0x1d8c38e84bb06c2 0x100403988050146)) (q (w 0x194020811d0ef6 0xda405c877c8183 0x1dec06087530a0a 0x148a060c065023a) (w 0x30603280c108e2 0x1940208475095d 0x1ea431685948083 0x1c6c33586230db6))))) (q (q (q (q (w 0x1d0c39982cf0606 0x7c40fa853b0ede 0x7540e9878310be 0xfe4216842b06de) (w 0x140c282877b0ea6 0x842f980410efa 0x106060840700ca 0x1dec3a983f903a5)) (q (w 0x135c3be85030a0a 0x1041eb851f06be 0x4403280c106fa 0x19616383288083) (w 0x118a060c52d0f01 0x187436d86570d8a 0x198c33286230c36 0xc0c29d82f90cbe))) (q (q (w 0xab410a85f70be6 0x1d4c1da88e48193 0xa3411e807d0ab6 0x1b6c31186530512) (w 0x1c743c182ad0f52 0x17dc2f9842d0856 0x85414080110082 0xedc25c411d880e)) (q (w 0x1df44728131108a 0x11e428385030ea6 0x14143be41558082 0xff40e583b10ea6) (w 0x1dec08e852b0806 0x11cc23d801102aa 0x206c3b7411d8082 0x12ac2db87f10e86)))) (q (q (q (w 0x11e425d880909ba 0x14b400885090082 0x4b439941558efa 0x1c743c1800d0192) (w 0x12cc216842b01de 0x4541d981550a46 0x10423984790022 0x72e3be811d0f02)) (q (w 0x72c257851f07f9 0x11ec008877d04c2 0x72e020847308f2 0x10ac38e80c90f05) (w 0x2a43998403085a 0x14143a988e50256 0x11ec00881150396 0x32608e87810082))) (q (q (w 0x211425981550971 0x140c3a9877d0262 0x1e04064877b0a0e 0x3260208479023a) (w 0x17420284b90185 0x2394053891100c2 0x1d8c020847908f6 0x2ac28740c38192)) (q (w 0x80208ec4050972 0x2454006817b025a 0x12cc21683f701de 0xecc3c081550a46) (w 0x1dec130811d0762 0x1d4c28285070efa 0x11cc06487630186 0x84008847b08f2)))))) (q (q (q (q (q (w 0x9fc2c240118082 0x642010c5e70bd6 0x2cc2024041884a 0x1447b867c8187) (w 0x10dc1af40c986ae 0x55604a81d0823b 0x64629583d70a4d 0x72e29483850a4d)) (q (w 0xd7a110c4670bcd 0x107428c403d807a 0x9c61d883fc84c3 0x18ea152c4db0bd5) (w 0x16dc3eb43ab8e02 0xfb63e6851487cf 0x1274212c8730e15 0xe7c06444638bf2))) (q (q (w 0x17c1dd4395872a 0x171a1cfc4b3095e 0x7f4220446785d2 0xd741ad85230a4e) (w 0x143e1ee85868947 0xc3e2a8830f0b65 0x6fa29bc55f0a99 0x1a8a2a4c161069e)) (q (w 0x124c1af43ab8756 0x10c408e456d892a 0xe740a984a0823b 0x166c13d850e8b63) (w 0xbc419145f38b42 0x5440df460785d2 0x1eec2eb4609869e 0x1282306c53b090e)))) (q (q (q (w 0x243415046198982 0x187602f87b28c37 0x1ba2311c70b0bf1 0x18b635485ad0d76) (w 0xbda31dc1f303a5 0x1c3c2fc46518fe6 0x195634d86e10ca7 0x163a32bc7bf037d)) (q (w 0x1a4031465f8826 0x198e20785188cc3 0x1522335c4870a29 0x9dc12f466f8f7e) (w 0x1a5638086228cfb 0x1a8e2ee869b8dfe 0xd5a35bc4c107d9 0x9dc2ad46858d0a))) (q (q (w 0x1f2428946bf8b12 0x188438946c18e0e 0x19a2362c5f9062e 0xa41fe46698cf6) (w 0xcd418946cf8802 0x1b8e0eb85288dbb 0x145a372c66905f5 0xf6429146ef904a)) (q (w 0x1f942fc46f187ba 0x1c0629d85308dff 0x512340c68106ad 0x1a54336470383ae) (w 0x128234ac3150cdb 0x1a0c1ab470782c2 0x1c2e28285f88d07 0x17e2387c26d0fd5))))) (q (q (q (q (w 0x21c428b46c18d82 0x1aec354471b87de 0x19b633683128d53 0x155c2aa80610771) (w 0x1b0e43f86c28d77 0x130438587cb0a2d 0x1c863e685168e17 0x10962fc8425093d)) (q (w 0x1bd42eb82f30a65 0x1fc0e042f38d8e 0x1bd630087bc8d8f 0x152239bc5011005) (w 0x13f430c45498a0a 0x1cee30287f88c33 0x128a130c60504c1 0x11cc11944a389d6))) (q (q (w 0x11ce27e86b68467 0x1832280c5010e15 0x184c002460d8c06 0x185630a80048c27) (w 0x12305c60b0009 0x190c10240058c1e 0x190e32282048c1f 0xd5a102c6470409)) (q (w 0x1a4c1e743578cfe 0x17e638985f8879f 0x18ca1e7c6e1079d 0x19ec31c46338cf6) (w 0x191637c864a8c73 0x190a305c6fb0c15 0x1bec1ab46438df6 0x16375800486af)))) (q (q (q (w 0x18ba323c6eb0d01 0x1ac4357462f8d62 0x184e35886128c97 0x193a33dc6b10d05) (w 0x19e430a464f8cf2 0x119e23084668c2b 0x1ea2124c3d90491 0x17fc23946798c02)) (q (w 0x14062ff850088e7 0x161c13d8207115d 0x1b72340c0bb0cff 0xf742cf468382ae) (w 0x14fc2a087d48d27 0x1ac613a834a8d5f 0x1ade00580f711e1 0x175a2c9c6ff0b25))) (q (q (w 0x15fc05d46dd8f62 0xff402d83bc8dc3 0x9ec2c346eb8806 0x163a37cc59b0b42) (w 0xbbc08746fb8dfe 0x73c0d781b301d2 0x195632a83ee81d3 0x10cc37fc1fd0a51)) (q (w 0x1dc2a6470b89de 0x164e2af85928e27 0xfc23a0c4450965 0xe521f8c07b06ca) (w 0x1a6c2f043958892 0x1c4e38986968ec3 0x178434185a9093d 0x1a0e23085ea8b53))))))) (q (q (q (q (q (q (w 0x3235fc6bf0aa9 0x238c2ea4767804e 0x1dce2ba86ba8ee3 0x15bc3c3c67b0dad) (w 0x26c0e9456f84de 0x1bd444b85368137 0x12d237ac5b70a5a 0x1b3c00647a9830a)) (q (w 0x1b1a367c4ad0c3a 0x7d440847ab8f7e 0x1afe1d886be8f67 0x16a626481570b51) (w 0x1272178c2f10bd9 0x14e42cd462d8c5a 0x118e1ce84628f73 0x15ca3ddc3d30aa9))) (q (q (w 0x15443dec54d04d6 0x1b0620986c08f7f 0x1f2627984f506bd 0x8823e5c6170db1) (w 0x1aea110c91908ca 0xdf42cd47cd86b2 0xe1c2ce47e58702 0xf541dd43878b3e)) (q (w 0x191c35684d48fd7 0x16541e6870e8d5b 0x1532387c53b0b1e 0x14c21e2c3cd078a) (w 0x5ec19247b98f72 0xca441e83268fe3 0xe141c5880a8fe7 0x4b4093800c8717)))) (q (q (q (w 0x200e08e85288ff3 0x163a35bc0f90d6d 0x122429345698ad2 0xe4c25a48059006) (w 0x1394270835e9033 0x20962bb85549037 0x1e9623283d70f49 0x12ca416c5770b35)) (q (w 0xcfc2f6483182ea 0x1914126483b8afa 0x22742d6483f8c1e 0x9cc16148418e1a) (w 0x212608e880a9087 0x20b21cac4470729 0x46c0df482d823a 0xf741ea84ae90a3))) (q (q (w 0x21ae2c085e890bb 0x16a206ec0dd0c25 0x26400645a9866a 0xe8a43ec09f10eb) (w 0x1f7a00fc857003e 0x12d243fc46908c2 0x15ec48c48879036 0x1002444c35f0af7)) (q (w 0x119c2f7489780b2 0x20961d388248bdf 0x1f7c25a80f70d9d 0x41407d46cf8762) (w 0x7434483669153 0x1a22457c53306ae 0x84c299435786ae 0xed420046898a82))))) (q (q (q (q (w 0x1eb61d387ac916f 0x1f82210c4210a15 0x17c0e8450b884e 0xf5433f48bd880a) (w 0x1f142eb467f8176 0x22fe12585508f8b 0x246224cc4990f7d 0xd7a3dfc35d0afe)) (q (w 0xd742c248c587b2 0x232629d8594918f 0x22223e3c7c30f8d 0xe2c37548899066) (w 0x1b42465c35906fe 0x16dc3b848cf8d3a 0x5ac00647718bea 0x235612c832891a7))) (q (q (w 0x178a46bc05d0019 0x57430a48db866a 0x57c309415982b2 0x13ac1af48df82b6) (w 0xf2c2b948e189de 0x239e1d387ae91c7 0xca2474c1850971 0x17b2476c32705ca)) (q (w 0x5ec19348ef89d2 0x23de1a085ec91e3 0x12da47fc09d053d 0x964193490182ea) (w 0x219c2cc829c920b 0x4940ea490d84b2 0x2ac202490f82fe 0x186c10e82a09237)))) (q (q (q (w 0x247e17285ea923b 0x248625a80f7095d 0x228c491c0b30805 0x155c1ea83b89147) (w 0x14ec36e49258ab6 0x10b429446dd8d9a 0x100c1e98296924f 0x5cc0d842978802)) (q (w 0x3ac0db49298682 0x8bc10e492b8366 0xc9c07a8322925b 0x24be13c859e81eb) (w 0x24c60a985050381 0x1ee2499c1e90e7d 0x27c20147b98fb2 0x1d3c259493586de))) (q (q (w 0x81c15b888c926f 0x24e610782a0911b 0xd2a1ffc12f07fd 0x3c4006493b85ca) (w 0x8741038262927b 0x247402e8739123a 0x21b6097886c927f 0x1fca4a0c26711f1)) (q (w 0x18448e494384ae 0x2a445e49458802 0x251e0808144917b 0x15524a4c3dd0b11) (w 0x73a33ec55b0cfa 0x60c0e8494b825e 0x253e1d8855a929b 0x25461c9855d0ab1)))))) (q (q (q (q (q (w 0xa2417d823d00c9 0xd5e1ab836680cb 0xa22221c3d70885 0xb3c17a49538cb6) (w 0x255e13f858892ab 0x3ce0bf80f303a9 0x100a10dc36b0435 0xdae21386f90702)) (q (w 0xd6c26f8683126d 0x14ac275804089bf 0x8f407a44eb8a4e 0x155c1ea855a8d07) (w 0x20404787188df3 0x1d5403e871e92b3 0x105c2ca471f92b2 0xa3e32c828e8b2b))) (q (q (w 0x1c7232cc4730ef9 0x25663bf875303c6 0x25624adc4d30a29 0xfba4aec1d701ae) (w 0x104c3bd495f8826 0x197e302865e92c3 0x1be42ab8957064d 0x1b2636485f892af)) (q (w 0x258e3bd808f0ea5 0x17d426186ef0941 0x184c32646ef8bee 0x2b40e94965849a) (w 0x5fc42d49678252 0xa6402b876682ff 0xc9c07a8767853a 0x12a422f845290b7)))) (q (q (q (w 0x17a423485c688bf 0x105437744a98bda 0x29c4504969873a 0x25a60f489689143) (w 0x1c6a4b5c0f90971 0x17dc2fa8415073a 0xbae17583228e37 0x171a4b6c33f1135)) (q (w 0xdc0a1451b8a36 0x1c6e261871a92df 0x155a4b8c5811119 0x7522bec2530afa) (w 0x24241934973815a 0xb8c175490984a2 0x146e28d85c485d7 0x171626084c30e99))) (q (q (w 0x1caa4bac1f503a5 0x4742d04977890e 0x25ee1ce83ea92f3 0x252a4bec05d1221) (w 0x4c442f416b82d6 0x252a4bfc1d303a2 0x4c44b9417d82fa 0x114445d83fe9297)) (q (w 0x95c0c2894b001a 0x22844bf48bb84b2 0x614193497f82fa 0x4c401481d49303) (w 0x1d1c26987969307 0xf742c245c58b8a 0x1e5e45088628e8f 0x249238dc1e90e35))))) (q (q (q (q (w 0x25fc431492584b2 0x261612c855a92ff 0x13e61ac835b09f1 0x1d6a2e2c5c51121) (w 0x1d1c2f548918abe 0x86447f47478bd2 0x25fe4bf87fa91ff 0x261e219843906bd)) (q (w 0x2626012802b053d 0x262e15d82b70419 0xf5c419874f09ed 0x12d2234c4690f92) (w 0x26361db84f782f2 0x16424c7c4130a2d 0xec0a149918a76 0x23c61a088f09327))) (q (q (w 0xbc62ba82f1113d 0x11a62f484690bd9 0x1956281839d0ca9 0x153a4cac11d0a45) (w 0xe74250499780ee 0x266e21d835e9333 0x1bee2fe855f0df5 0x1d5a4cec2470a9d)) (q (w 0x12ec2f6499f8982 0x268e02f81949343 0x194a4d2c3b10801 0x11023edc52d0fb6) (w 0x163a4d3c35b06ba 0xeb425849a98db6 0x16414c49ab89b2 0x26be1c4803e935b)))) (q (q (q (w 0xa7a4a2c0ab1289 0x15b440f49ad935a 0xd641b549b186b2 0xd641de87a686d7) (w 0x21460ec88509367 0x171625d84b30b89 0x14aa22ec4dd08b9 0x20c30a49b581fa)) (q (w 0x170c1af49b78d0a 0x92613d82489373 0x1fea22fc0f708bd 0x1414383486590ca) (w 0x1b2e2fe86ca8e0f 0x16c2286c5fb0a19 0x141c36345b18a06 0x141628287fc8d8f))) (q (q (w 0x263a1c2c3851195 0x1c4a247fd8c0a 0x25160dc895c9197 0x1f7214bc465052d) (w 0x17ec1f347dd8c02 0xbce2fa82f287cf 0x1fea360c6050d81 0xd3c28247978f2e)) (q (w 0x141627f895e869f 0xa5a3fec4ff0ff9 0x2c4a1495d8f4a 0x1b0627f86c09287) (w 0x1dca231c50308c5 0x2cc451495f86b2 0x1c3e300870e9147 0x24a4c7c2770b09)))))))) (q (q (q (q (q (q (q (w 0x14ca049c0050c4e 0xec446046278a5a 0x26f6017892c9377 0x26fe3c784150e51) (w 0x270638b84150e89 0x154c030827704c5 0x270e0fb871c84ef 0x15c20f3c1e70e85)) (q (w 0x18412f43998732 0x200212fc5570aaa 0x2ac00645718142 0x1cba4e2c0b11003) (w 0x1be42c4472f8162 0xe7425245898aae 0x27261ce8550938f 0x1dfa4e5c35b06e1))) (q (q (w 0x96442d49cd8a46 0x2746077818c939f 0x21aa4e9c0ef0649 0x3f228dc5810a36) (w 0x16dc3d0486b89de 0xc9c02f818c93ab 0x14ec2e949d781ea 0x61c4b5832493b3)) (q (w 0x53c0a6861492d7 0x53e0bd84b4829b 0x15624edc2bd0539 0x17d433549dd8726) (w 0x117c2f545f78bee 0x105c365466b88ce 0x12a446385c68d97 0x9ec2ab48c78e8e)))) (q (q (q (w 0xe4c25c49df8b12 0x17ec34d850c93c3 0x1d9e0c387668d37 0x1fa24f1c2cf05ed) (w 0x94407a47e980fe 0x279e301872093cb 0x25524f4c6030f9d 0x98c14e4955869a)) (q (w 0x1cfa4f5c007004e 0x17e24f6c15702c2 0x17f4329495392a6 0x11c4a049ef869a) (w 0x19b24a0c28d0512 0x8f4144466d869a 0x1e8e3d187828513 0x276a4f8c4ef0ad9))) (q (q (w 0x105c2c949f38142 0x86414f49f58bfa 0x106620c856893ef 0x1a122b4c27f10b5) (w 0x156a4fcc4cf0996 0x121433149fb876e 0x27f611f86168cc7 0x185e18082ff0c2d)) (q (w 0x2840e849ff8ad6 0x280e26085169403 0xd5a502c3b11241 0x552503c481090a) (w 0xecc200415582da 0xd343e14a098132 0x22ae29c88aa9417 0x14aa506c42d0a55))))) (q (q (q (q (w 0x148a507c42b03ea 0x152c2504a118976 0x10745014a138bc6 0x4843844a038bfa) (w 0xa6e11e829a942b 0x16c250bc41f0ad9 0xe1c3a74a198756 0x24b6013892c9437)) (q (w 0x148a50ec4070a45 0x116c07f4a1f8082 0x14a4249898681ff 0xb3c3364a218a4e) (w 0x1e9c22184009447 0x276630089d88887 0x28961a684c30e41 0xd7a513c1ff0a55))) (q (q (w 0xf762cf888f07ba 0x223e180821105e9 0x1b2250ac11f1429 0x183a364c34d048e) (w 0x184a514ca1505fe 0x167a515c0890106 0x10f437f4a2d8aea 0xf7623283dc945f)) (q (w 0x1682518ca150c1d 0x20cc2934a338856 0x1db402e88c0946b 0x10d44cd476d8ab6) (w 0x26b413182989337 0x1f2e3e58572935b 0x14b431180770aa1 0x1bfe26e86fe946f)))) (q (q (q (w 0x288251cc54306bd 0x19643c24a2183fe 0x28ee12888ac8cb3 0x1ac619286b10651) (w 0x5a6002863502d1 0xa1451ec29f0ec5 0xa8c039820f050b 0x2906055861a947f)) (q (w 0x1e0a521c20f0fd9 0x258c3e04a4593b6 0xa82523c7530ec6 0x13043b04a498162) (w 0x292e15a829c8ec3 0x212a526c3030e65 0x2244db484b842a 0x24c422484570786))) (q (q (w 0xde4320849f0942 0x1c842fc83ed10e6 0x115e0a984c30c46 0x1faa4dbc4130f9d) (w 0x1c722a9c0610aa6 0x1df2040c77b0102 0x267c3af45018a02 0x1b4e38486d28fd7)) (q (w 0x1a124cfca191261 0x15ba266c4d1099a 0x13462ee85e10796 0x1c8443983c30941) (w 0x6ca2b7c4bf0c46 0x240c645e180de 0xd142f0418d800e 0xf7c49589a2868b)))))) (q (q (q (q (q (w 0x138408681ae8bc3 0x286603480d29347 0x59a2f0c5e10365 0x394002c0050c6a) (w 0x12841ca849e81cb 0x1194235814282cf 0x1e2c2af878c88cb 0x18d61a1820c893f)) (q (w 0x352527c10d0289 0x6ba528c2a300e6 0x1d0a13ec34904fa 0x12ec25b4349901e) (w 0x294e0ee8742896f 0x83252ac4c30e85 0x296611a8a5784e6 0x1c5a52dc2150c4d))) (q (q (w 0x1c6252ec1dd03c6 0x1d2238cca5d1266 0xedc006493383b6 0x7860f0873294bb) (w 0x1c5239ac4870e69 0x145c39a8415090e 0x121c39e47158a2a 0x1cf624f878e8e6b)) (q (w 0x97a33ec3b10cf9 0x176c4d44a5f8aea 0x14ec3ee86c10f86 0x14ec3e849a98826) (w 0x29862af86a28fa3 0x26fe4df84d31381 0x2532429c16d10a5 0xa043d1494d812a)))) (q (q (q (w 0xc4e1a683128f47 0xc5a18ac34d0629 0xd341884317869a 0x25ee281897a8623) (w 0x274a0aac1ef02a9 0xd4c42849c181e2 0x10662fe841890a3 0x264227fc4ff0cc5)) (q (w 0x13f450146638c02 0x1f4630087d09323 0x212a28dc20b0a35 0xd34362484b86a2) (w 0x1d862ff87608d8b 0x16a234ac34d0d29 0x141c3d545a9869a 0x115e27e84568a0f))) (q (q (w 0x13fa3d5c34d13c5 0xd4444744ff8c06 0x26662818998911f 0x1d822c9c5fd0b25) (w 0x140c0b344fd89fa 0x140e28187e882cf 0xfba22bc1dd08ad 0x198c3ca4761882a)) (q (w 0x17ac3df89b88f2b 0x157c3cc47e98e9e 0x5560aa800c9373 0x13644c3856d0a55) (w 0x200a26cca2109ae 0x1d62249c5270926 0x15b638c87231266 0x1d2238cc68d06cd))))) (q (q (q (q (w 0x544189474992ee 0x20cc2f64803866a 0x25de2dd86ae9267 0x1c020f1c1e304c1) (w 0x254006426186c2 0x278e0f0875293a7 0x13f2501c1eb0e39 0x28431d4a638b6e)) (q (w 0x299e414874294cb 0x77642f875303ba 0x1cca45bc099116d 0x18d40d84a039406) (w 0xe401d87c9068a 0x4040fc814094d3 0x29a60808a6894d7 0x27ea529ca530ea5))) (q (q (w 0x7e40d649fb84b6 0x295652a877c94db 0x1dea537c4e70965 0x271e3c0877d138e) (w 0x12c2538c03b01a5 0xecc460447788ee 0x29d61be837094e7 0x1e0244bc061112d)) (q (w 0x1b841af4a778fb6 0x1ffc13a851a8dc3 0xf5405d4a5f94be 0xf5637583fd06b2) (w 0x19fa446c5791119 0x179450d4a7987a2 0xba6174891e9437 0xdfe1bf8383028d)))) (q (q (q (w 0xf62a1803d0721 0x1d0a1c8c42107f9 0x3248fc78509a6 0x1f4c18a4a7b830e) (w 0x29f61fb83b88fa7 0x1e1253fc42f116d 0x14b44e44a8194de 0x1e04542c77b1507)) (q (w 0x7a438e4a878efa 0x2944ed41e98e86 0x28262178a089513 0x163a545c2570651) (w 0x123437047e38fc6 0xb0a546c42b0912 0x114447a42c384b2 0xe7c1db84ae951f))) (q (q (w 0x2a4e12c87629523 0xe9407e4a958aae 0x2a661d380fc952f 0x123405d857701f9) (w 0xda44194a9b89f6 0x26e098809a953b 0xca2444c4891111 0x75c2954a9f9176)) (q (w 0x2a8e0958a649543 0x11f2552c47107a9 0x9cc1614aa786da 0x167c2ab859b046a) (w 0xb0e107895484e7 0x2472554c44f08f9 0x1d0405e4aab84ae 0x4c405781d48e83))))))) (q (q (q (q (q (q (w 0x9644ef8846955b 0x1f0e00887c293bf 0x1d4a557c07f0e51 0x7663a1873303b2) (w 0xa3a558c1311279 0x1a4a147c011042a 0x84c17c469387ae 0x22443ae42138602)) (q (w 0x26e64dc879a9123 0x289a559c39d0a6d 0x18043c14ab58872 0x282e0088a0a956f) (w 0x19460088a4d0ca1 0x50a529ca530efd 0xe1a55cc101024e 0x18143c14abb8aea))) (q (q (w 0x280e501877e957b 0x1e1255fc48d1065 0x1ec0724ac18bf6 0xfbc24e8999008a) (w 0x145c359886f0d42 0x1ee008839d082a 0x14aa072c2bb13ed 0x127c2a7486f891e)) (q (w 0x1e7224fc78f0f16 0x5bc4a5478f9372 0x26e612b800c8f3b 0xa22145c71f0515) (w 0x4438642898546 0x1d0c4cf87808e1b 0x10e40fb852a8e3f 0x2b0e095863a933f)))) (q (q (q (w 0x2ea212c0110849 0x6fa562c57508d2 0x440e141bf8022 0x146600885188387) (w 0x70228ac0110a29 0x440e241c18022 0x1cee008873a838b 0x1272250c0110941)) (q (w 0x4428b449d8022 0x144e00885128a2f 0xfba252c0110949 0x441f543ef8022) (w 0xfce00883f287d7 0xfb23e0c0110f81 0x441f343ed8022 0x1826008860887cf))) (q (q (w 0x1f5a306c0110c19 0x442fc47d78022 0x188e00886228bf3 0x194a388c0110e21) (w 0x4431646538022 0x1b1600886c48c5b 0x16a232bc0110cad 0x441f845a98022)) (q (w 0x1f3e00887ce87e3 0x1f6a37dc0110df5 0x4442047db8022 0x1c8600887209083) (w 0x21423eec0110fb9 0x4435148518022 0x1a6e008869a8d47 0x27d2336c0110cd9))))) (q (q (q (q (w 0x444f449f58022 0x279e00889e693d3 0x284a4f7c01113dd 0x443644a138022) (w 0x164e00885928d93 0x28da512c0111449 0x444a94a378022 0x212e008884a92a7)) (q (w 0x15ba523c011148d 0x4434a456f8022 0x1c5600887148d2b 0x1f1a511c0111445) (w 0x4453047c78022 0x26a600889a894c3 0x256a3b0c0110ec1 0x443e2495b8022))) (q (q (w 0x29de0088a768f8b 0x26da4e3c011138d 0x4433749b78022 0x4600881e28cdf) (w 0x8720f1c1f10e85 0xa72013c29d004e 0x70a496c299125a 0x275c2ad4ac780fe)) (q (w 0x1a40d749d784b2 0x102425f85169593 0x2b360a881c09597 0x116e22d80db0191) (w 0x6fa2c0c581125d 0x36e08b813901b6 0x29c208bc7c30d65 0x24be27987c91336)))) (q (q (q (w 0x29c60a187a501ad 0x17e2066c0cd036d 0x7160e28acf8c82 0x2862568c23d0ab1) (w 0x213c3114a198132 0x2b5612386c495a7 0x29f256bc37108f9 0x270c2954a7d87a2)) (q (w 0xfaa206c407081a 0x243429149c3943a 0x186c14e827b058a 0xe743c0825910ce) (w 0x1ea61c987a90efa 0x1cca400ca491001 0x105c38e490d83be 0x1bd637a8782943b))) (q (q (w 0x78a524c2591239 0x2b66260877f0992 0x1e0a484c9090419 0x21c43b04adb857a) (w 0x17d43b0c4150a2e 0x2b64261834890e3 0x100a56ec7fb069a 0x7242014adf8a3e)) (q (w 0x20ec1624ae186de 0x96442389df0c36 0x10ac2028863077a 0xdbc56f8ae1083e) (w 0x217c0c281810ef6 0x7dc0e4834d0ede 0xb7441f483b8ff6 0x16cc2d6807904d6)))))) (q (q (q (q (q (w 0xfbc3448a870a9a 0x20743ec8903113a 0x271c29686a70d4a 0xd4449287a90f02) (w 0x148423e844510c6 0x6040a584070a3e 0x1dbc42f8131030a 0x7dc38e81c9069a)) (q (w 0x1e641d83e10ff6 0x175447d826b12ed 0x1ec41798a870a9a 0x1a9c35286a91206) (w 0xb763c0852d0bea 0x153420b853b0fc5 0x24642bf855d0f06 0xb744cc8ad90f0a))) (q (q (w 0x1e041e0839d0a5a 0x249423f848901fa 0x6040a585f50a46 0x7dc38e81850efa) (w 0xd343b7883b07c2 0x7d403c8a4d10c6 0x117c23e40798ff6 0x4c403c851d05bb)) (q (w 0xd343b787fb10be 0x1c04361897a80f3 0x233c54342f3882e 0xa84119823d1386) (w 0xf840fb81f5053e 0x1fb43c0839d06c2 0x218c0e48079005e 0x1fec0c2877d10be)))) (q (q (q (w 0x8ce41d834d0ede 0xa841e0c23d150d 0x12ec4cc86a71206 0xbc3f687810466) (w 0x20ec1f0886300f2 0x1df442f814b0392 0xd343b787fb030a 0x155c2bc895680f3)) (q (w 0x8cc31f88b88467 0x114447a84db1276 0xca44a1883d1562 0x1e40f888bb1302) (w 0xd343b787fb12fe 0x17943f2457990c6 0xdc417984f90f06 0x7c428e847d06c2))) (q (q (w 0x21943be81f70e3a 0x7543cb80f9015a 0x18fc49287810a5a 0x25fc03c89431562) (w 0x1dbc2bc88630ff6 0x29d429142f3869a 0x1b742a644f988fa 0x884370855d0f06)) (q (w 0x88623f852d0bea 0x8843c28ad90ee1 0x11fc24684890a42 0x293419582f309f2) (w 0x1e5c07c80ad03ea 0x18fc4928781073a 0x75443285790efa 0x1e443189431562))))) (q (q (w 0x1fec1a6876f12fe 0x11f41ee85ea8443 0x105c1b087850f06 0xfcc2da85b7080e) (w 0x227434e85af07de 0xa4c54386cd0da2 0x14b411080f5047a 0x249407c8781073a)) (q (w 0x18fc039879710ca 0x1c741638ab103aa 0x250c2bc877d03ee 0x1dbc3fd897f00f2) (w 0x110c863069a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17530531315172179787726854),(8,12987016787981636984849),(15,32039633624114613744893962),(16,9335151511563212128460),(19,792729753094520999),(30,4888595568657767060404891605606545),(32,123709286916303),(50,6288294749438710144517871759573014),(59,3416427),(60,123705863921727),(61,174242352255585656570465671540793808224273),(64,113259361722383),(73,23575750664013640577925126),(77,87971601719431),(92,123709890977992),(93,132506990543048),(94,203418040418354),(96,1917027),(97,932356186829086879),(100,3099395317538511470598),(102,544756790596415182150296567953),(109,5801462419665033234209012604674067),(110,1823972694035611654),(114,1085463728806281351),(116,544757696257681158551681302668),(121,986404327542382734),(122,103366643761299),(126,15101272268),(127,10183021592041931055122),(139,23690477630),(142,132506252378321),(154,1013430876397363357),(166,1841989291971141638),(167,990912328102273181),(170,716158662213771398),(172,1842004685268148230),(179,104575478007445987801645062),(180,27202970889757340920266758),(181,87971601817747),(190,102815075917971),(191,986376289995923603),(197,91277847263391892178780174),(198,981871590655615111),(199,981886983952629915),(200,123709555318944),(209,1013431426891784399),(212,121508719665298),(223,10551816850933027127318),(224,10551816850933027127310),(225,10551816850933027094542),(226,4722645723090717425678),(229,123709823721632),(236,86871888822305),(238,842258351462817825),(240,83569393541151),(241,123705863954460),(243,85768416796697),(244,85771571437601),(258,222104838832168),(265,170428463390742),(269,1085481323139809415),(271,93469629595694),(272,15100960831),(274,2064501),(276,16443138194),(281,9298217461877994504346),(288,32340684347767820887670790),(292,130307833077937),(303,1062978717159375020),(304,196825936961634),(312,1058466322915647686),(313,8892393622246639755408),(315,130305752514731),(318,5111711970866114490478215791067284),(322,6494001589552519897103),(324,11142630651667019063334),(325,747778049237899519168210133034),(327,576494840318345230),(331,995414828620832910),(333,792729752825872427),(338,1139544861244612796),(340,1053944579265749130),(353,170435509968952),(366,995414278193504406),(368,716156463526002822),(372,139102986346675),(373,102816753819818),(376,1139543212648267957),(391,916185040805901156987932467227),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,1414162721943142426),(407,1711436585125765173),(418,76472675437228434505547921),(420,103912170799132),(423,10551947470165694996494),(427,3099404326940413845510),(437,9298244509316563935374),(447,7416487435122425118868),(450,9335137988668561154249),(451,132506990485680),(453,1139543212648243401),(456,1085484072322023622),(458,3357681263619953197062),(460,901257829322032526695904673803),(461,3187027),(463,8634067138824709456076),(469,2842911),(480,1630431722599989419),(482,1630361895557636173),(487,128452353245149422426865676),(490,8892384605701536342214),(494,1085489020795486384),(499,68725382823992),(501,1504246261309063238),(502,4722803382616941117472),(503,1504246261309063182),(504,1504246261308596231),(505,1504245711217672206),(511,120407194755214),(518,8302007698105421127757),(524,13577366650333038387277),(528,132505379938511),(530,4722780864068645797914),(545,72543814313632103021019278),(555,38689205305880087349157917),(557,28110329535413350150782982),(558,1013430323420307610),(559,14832787611),(561,38689574245281106435366974),(562,8154420235271450837128),(563,16443400371),(564,1139540462124204220),(569,4612122917624927993888),(571,8117553791814627180695),(577,3416435),(585,1085491220019675289),(588,60487216347533177735584843610320429132),(590,1558296054712647754),(591,896344759624742151614636867626),(592,1558296054712582170),(593,8855450584058294812829),(594,1558295504352788506),(596,139104060145844),(603,986403780672307293),(614,1837521980522823709),(616,63140926257732844179407098236942032968),(620,1013430323420274833),(623,1139531116543705242),(629,1013428677307007133),(635,990912328102027403),(636,68010194893608305338531974),(637,1085491220020134095),(638,4612208489316584243260),(639,1585320400450560032),(640,65891069291908865890451487),(641,316940156034318402448647249937),(642,12322934001327489499150),(643,38688541092472550863355921),(645,132505044336841),(646,208915598639164),(647,1135037413930541228),(649,12987084341976316444752),(650,12987084341976316444704),(651,12987084341976316379168),(652,12987084341976047943712),(653,139104395690157),(667,13356005721448725102666),(676,10551947470165694996502),(681,130305953980587),(692,8744598960837414461610),(694,1008893188419747873),(695,38689205305888334693007386),(696,1013406134097330321),(700,15101288511),(701,1139539913106686157),(702,139103992930477),(704,1139543210836074669),(708,1135039063264690346),(713,4612194984014522073136),(714,111225898279992691517685777),(724,940939013525417482114432458781),(728,104576031414278396255133725),(736,1080963428250878096),(738,9298167934925336166493),(752,321263112565330333312722423503567937839244),(759,9335115471769533120691),(761,9298244509318241820880),(763,12986944727637142274073),(764,28992077886),(771,134702725243050),(772,10551803340134145040406),(773,216055242899462),(774,4169401053806437072921),(775,213308745809960),(776,8634062628074497925258),(777,222652312666118),(778,224851335921670),(779,27447992364),(780,12765709902292852490266),(781,96218677321870),(782,114363102093451),(783,3514655),(784,3547451),(785,27918336062),(787,196819762872358),(790,4280086028447740739658),(791,3318039),(792,87421443301514),(793,3547417),(794,1139514621117661341),(796,3547421),(797,716156463458951310),(799,932341340804694166),(800,3547423),(801,216057524879400),(802,3186987),(803,218258695880776),(804,990912328437547147),(805,3318109),(807,3350827),(808,684617516265652246),(809,28455206974),(810,38689574240771459292577806),(811,4722645723640808816662),(812,9298140851200600817696),(813,3547439),(815,13577312604388730871887),(816,61057026490673648194666635),(817,202317723697200),(820,3547447),(821,1139526716819398811),(822,576493741612089370),(823,38688983814345163366719510),(824,4280131072690821414986),(826,932333094467453063),(828,1657420330048561232),(829,222656742391880),(830,8670956116773820547210),(831,9298244509316631060680),(832,9298244509316631068872),(833,103366643572779),(834,224306009833544),(835,138549069258782),(836,24025776169),(837,1058466323049865370),(839,932333094467477639),(841,132505983885488),(842,576493741612023834),(845,68725651259452),(846,3514703),(847,127557308907632),(848,3383643),(849,4722929496601989447742),(852,3514715),(854,37480131907821365445066780),(855,472924145462968364),(856,9298001285247925452954),(858,3121505),(859,1053958323832209555),(860,3514721),(861,1062978719307120844),(863,9298240006267497734348),(864,4169401060405654708286),(866,576493191252230170),(867,86441110967250403264249873),(868,4722848401019082522671),(869,111225787599529898527817745),(871,1058466873409667279),(873,200662080110598),(879,3481969),(881,123709823778849),(882,1950092726867640342),(883,113810124955694),(885,8634058125577939419334),(887,240187873635572358946872336410),(888,130307229155533),(889,3449191),(890,1080932637227024458),(892,15772262570),(893,4612194984016132833342),(895,1013430326641533073),(896,196820165476422),(897,7969822186296669536289),(899,12765561280205473407007),(900,213856219643910),(901,123708816728209),(902,28186771518),(903,911161349783889529181959749704),(904,28723642430),(905,1508765255978467402),(906,871572052945076654060780355616),(908,1837511533753065478),(909,264948488215860274008162443278),(911,4746470112355399432225769054789646),(912,4722803382616404246560),(918,15771852939),(919,936862533691826311),(920,1630433364417462346),(922,1134990677303369817),(923,1288082821822488590),(924,8633913992245169733770),(925,12987016787981636935697),(926,9298240005716868702286),(928,13651581526869948735538),(931,9335151511563211866284),(932,1008892088639234076),(935,139103053766856),(944,316941969902739739748860043278),(946,932336942758183047),(947,8080516174183870578843),(948,1058466322848465038),(949,8080624275417260540046),(950,1058466322848497803),(953,9335137998014477091020),(963,200666509836360),(967,9298240005718076661856),(968,990912328639144095),(970,13577884622014814830640),(971,9799065663),(974,842269348257308807),(977,131951059410991),(978,14832836817),(979,113813011112078),(981,170428262187030),(982,1058459725644046478),(983,932357836364963985),(985,123705729687694),(986,14564294809),(987,3023151),(988,15680817959919646687302),(989,129758144471245),(990,7383693401798483610300883088785451),(991,139104395952333),(992,4722645723640808783886),(993,27717009470),(994,576517932814155832),(995,576522880616480824),(996,139103053611165),(997,37480832969660159670714408),(998,1062978719307120841),(999,4722803380417380991008),(1000,1657386791789256721),(1001,1589803657770385434),(1002,3099395317540793450536),(1003,576524529883922488),(1004,3481959),(1005,576519580873637926),(1006,63779258433598),(1007,1058466873409683663),(1008,114363102478537),(1010,132506990485703),(1011,116562259992721),(1012,9335137989217175961781),(1013,9298140884736309698590),(1014,1058448728514674830),(1015,1360121175547961386),(1016,986391685037965469),(1017,102815746965650),(1018,85770296074299),(1019,121510599164104),(1020,10268893322),(1021,1294399),(1022,12987016787981905813536),(1023,139104396075178),(1024,7637740269920173834383),(1025,11585118260681968443421),(1026,132506252443808),(1027,88521223381088),(1028,121504357154906),(1029,1139543212648366288),(1030,139104396075210),(1031,103914385932346),(1032,87971601784974),(1033,87971601793177),(1034,932341340871843994),(1035,1013397337601638536),(1036,120960977158219),(1037,121510733349021),(1038,3481935),(1039,1085491219751575712),(1040,3449143),(1041,120407060603014),(1042,132506923425997),(1043,3416379),(1044,102814874558598),(1045,87421711769734),(1046,8892389116998885998797),(1047,1139534414675706009),(1048,990912328638898323),(1049,139103322218696),(1050,1139531116141191322),(1051,87420973473870),(1052,932356184748441735),(1055,17531343052985563827470346),(1056,576524530555174974),(1057,797232803033186448),(1058,120407194820742),(1059,1058448728581857422),(1060,9335137998015416770772),(1061,70371965788174),(1062,1139531116342493384),(1063,3416445),(1064,1288046537804562457),(1065,932333094467510411),(1066,932341891634380959),(1067,213310893555784),(1068,788217906391629963),(1069,846779546095444138),(1070,130306826453197),(1071,102815008776326),(1072,842269348257251467),(1073,1425471),(1074,9597206591),(1075,1062978718233223343),(1076,8634058125023820988551),(1077,123709890961565),(1078,120407261962387),(1079,123709018079385),(1080,240188175830133774456746811406),(1081,3416411),(1082,932325396946477190),(1083,2744607),(1084,1835137),(1085,1396149973103796246),(1086,113809252556943),(1087,1103511116020621519),(1088,990912328639307915),(1089,196820165247014),(1090,128653464461342),(1091,986399382491603098),(1092,1139539913442271432),(1093,932347939015483531),(1094,132506923163821),(1095,170427658133545),(1096,8855491084563197567006),(1097,1080987070167130256),(1098,986402131606552718),(1099,114363102224523),(1100,118760544583763),(1101,103366643843242),(1102,3449203),(1103,1139544862318485724),(1104,96217938935951),(1105,70730204160225930347012234),(1106,8634058125027579117706),(1107,6494024117452704669832),(1108,64383048328715367900954771),(1109,132502963200105),(1110,9298244509318241452204),(1111,886396503815582440888140890183),(1112,9298244509314483323048),(1113,114363101986951),(1114,716158662750707862),(1115,1058460275534078091),(1116,8634062630277010899082),(1118,932353985255563403),(1119,13355924648406880313355),(1120,986402131404865678),(1121,120410080493715),(1122,130306356682952),(1123,9335133493863080427692),(1124,1657395039200477232),(1125,114363102257291),(1126,120410080764051),(1128,113813010628743),(1129,716158662817693830),(1130,1058448728716075162),(1131,94018647244934),(1132,65289669010057027776749704),(1133,114852675792881974466011165),(1134,945868085222645907),(1135,1824007878944710662),(1136,123709890822301),(1137,13429788193594314203180),(1138,10671546506),(1139,1058459725644292241),(1140,986403780672577695),(1141,102816753819802),(1142,102816485294234),(1143,1139540463198052540),(1144,1139531114798727325),(1145,139100838338653),(1146,990912328639144083),(1147,1139540462862295197),(1148,1918659564040838266886),(1150,84122774159498),(1151,792729753027223687),(1152,8117553796212875042963),(1153,3481963),(1154,1058449279075868826),(1155,130303873360014),(1156,6899893027718841974926),(1157,1139531663749259406),(1158,83565098557457),(1159,986375739837407374),(1160,96218677174414),(1161,1139531116141166734),(1162,8633913992245169840270),(1163,16443408573),(1164,139104060408020),(1165,932356186829086859),(1166,96218677100678),(1167,138548934877277),(1168,120960977551507),(1169,936862535235526815),(1170,8670951612624504479882),(1171,1013430876330262673),(1172,76472675500278829288685715),(1173,8117414157133615882380),(1174,128104917229738),(1175,5132046383621863369512268780912780),(1176,86441553689108172293513230),(1177,1139540463197946044),(1178,114363102011527),(1179,1139531116342476954),(1180,96218677100583),(1181,1135011021960085660),(1182,98416425255046),(1183,8633913992244431536262),(1184,50179614501320403205255507223513284614),(1185,102816082509963),(1186,67707520536664406315245599),(1187,65288783381671362860073107),(1188,1135039063399309484),(1189,96217939001479),(1190,986376289995858059),(1191,129207314800810),(1192,129204025663563),(1193,4722645732437975711782),(1194,170428262187046),(1196,123155906691105),(1197,106390195055573522660458525),(1198,121510599188622),(1199,9335137998014477091017),(1200,113257281757265),(1201,113260301246479),(1202,17531121683048928624328710),(1203,788217906391621767),(1204,264948488215860274008162517009),(1205,986399381686542483),(1206,1139513522142945450),(1207,65289410570967669760229511),(1208,139104395583661),(1209,788217356300238983),(1210,1013397337601654926),(1212,1085495068646342832),(1214,788215157075591307),(1215,12550668351),(1217,109412078534791),(1218,129206173786287),(1219,123709286916241),(1220,96768768532615),(1221,132503232192687),(1222,1058466873409249419),(1223,1080994218401956011),(1224,106390084321065885076029457),(1225,65289410570967669760229521),(1226,1085491220020134100),(1227,1878060425422848042),(1228,12765628834750780792858),(1229,132505379938449),(1230,13355929156955920621615),(1231,1013428676904345745),(1232,139104060145757),(1233,66196547657538609962229900),(1234,1058466322915647630),(1235,1080981022584717456),(1236,38690238422646651091542078),(1237,8302021236950171861131),(1238,8633913992795529773222),(1239,941344690761965702),(1240,1085491218744606873),(1241,8634058125027780444298),(1242,123709018439840),(1243,38689795628726339617931296),(1244,842269349062525062),(1245,1058466322848104590),(1246,15637995687),(1247,76169927396920719559073873),(1248,103366643605651),(1249,100953607963565375965708358),(1250,113811198722191),(1251,12766200861180406939674),(1252,13355924648408021327914),(1253,117111814414470),(1254,120960776274016),(1255,1058449279075877039),(1256,8043492070650799120522),(1257,716152614832693382),(1258,138554572185712),(1259,71032435529555147406688412),(1260,206715971575864),(1261,1085463728873414798),(1262,129758144053323),(1264,120410617364555),(1265,86871619936289),(1266,846779546028318867),(1267,436899746759032864),(1268,436897547735777312),(1269,70729023428980979902242951),(1270,711654509138894875),(1271,233104854622267),(1272,1013431426757140633),(1273,1085463728873529489),(1274,37783101309046415067316241),(1275,792729753027199111),(1276,1837537373954220104),(1277,129207314538635),(1278,15089702393262884872232),(1279,1842040974655463481),(1280,788217906391629969),(1281,123155504037921),(1282,1058466873409659027),(1283,3579069213552543326214),(1284,1085487920612253835),(1285,27717009467),(1286,1013428677307007121),(1287,8892344072205310877849),(1288,123709555343453),(1289,63145347830456800377835441619514777626),(1290,213857092165642),(1291,1013429227197423769),(1292,62871780292669494613074056),(1293,9335137990317962666160),(1294,79172421165135),(1295,1013430876934668495),(1296,123709823328401),(1297,70372771192858),(1298,38689205305889983759122461),(1299,1013428677374058641),(1300,2103127004778806304778),(1301,1823983689688825871),(1302,1139543212648169648),(1303,1085491220019650705),(1304,1918659564041710788618),(1305,1085495068646301872),(1306,1139534415280013472),(1307,576519581142073386),(1308,1085495617529675945),(1309,623994626214584604382704558251),(1310,96768164479022),(1311,3288653839),(1312,932341341543014539),(1313,1058448728514478119),(1314,788223403010146416),(1315,62266099888730167451058198),(1316,1058448728514478214),(1317,788225053955334286),(1318,1245241),(1319,65289853400915678606860438),(1320,7674566190327541407759),(1321,123155906789409),(1322,119857237205085),(1323,98967926169768),(1324,128105185681579),(1325,196819762872367),(1326,1058466322579603590),(1327,1139543212647989422),(1328,38690238436166247341850686),(1329,563003285842673724),(1330,788217356233130129),(1331,102814740168732),(1332,626446022704158281875865084041),(1333,55616380669045303061651592),(1334,56825306493165181198278796),(1335,1139531116342124698),(1336,4482848325663525781442146834940040),(1337,986402128183541899),(1339,1053912686247002150),(1340,9298244509316429734088),(1341,986391133134340230),(1342,981899631356141706),(1343,1085496716705276043),(1344,986403777652408444),(1345,1630361895087759402),(1346,1630416321987174442),(1347,1630431722599989290),(1348,1085481321395208337),(1349,842270998598467723),(1350,1139543211977154767),(1351,120960977428627),(1352,8117553796213143863435),(1353,129205167022126),(1354,129758144192558),(1355,1013430327245922507),(1356,1058469622054510795),(1357,8892389113150259724495),(1358,1139534415615615175),(1359,8080516175283382116506),(1360,123709555343393),(1361,96217938993297),(1362,8892384605702140330191),(1363,972892981723054215),(1364,972894630789169299),(1365,842269347116310662),(1366,113810125045895),(1367,9297807599670978142223),(1368,98416962232458),(1369,109412398870107956041179215),(1370,1013428676904296593),(1371,1966209),(1372,7969714102104837218440),(1373,1139543212648112304),(1374,16107184225),(1375,139103322218713),(1376,2064513),(1377,87421443252366),(1378,1139543212648104124),(1379,86441110967250403264217105),(1380,66496823744058005491163275),(1381,106390194929469433955590176),(1382,86440483764441098257408014),(1383,19261292606),(1384,129758144315435),(1385,25569525822),(1386,4722848400468722704410),(1387,7969939309027394764934),(1388,725166959570427995),(1389,97318524297328),(1390,6973594392734772977727),(1392,7674777868307396780167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460556,get4 s2460556 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460556 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbce0ea80fb0f2d 0x13e228ec8e50ff5 0x1ac408984e90912 0x7d40f882f305de) (w 0x2b431f832512fe 0x1272089c86303aa 0x101c222846f1422 0x1a7435483ef0226)) (q (w 0x2194543839d0da2 0x14740ea863f00e6 0xca446a823d0f02 0x25fc03c89430442) (w 0x218c1a6876f0ff6 0x250a03cc5790efa 0x1dbc558897f038e 0x44e3fd8863069a))) (q (q (w 0x1df4492839d0f01 0x18fc43083930972 0x1e5c431886501f2 0x1dbc3fd811303aa) (w 0x1a0c5434221869a 0x1dc3be892515ba 0xfbc25d86970f22 0x1c7420a822110e2)) (q (w 0x1e5c43280a101f2 0x75c0ea863f00e6 0x218403c877f12fe 0xd343b7811310c6) (w 0x104c52242218ff6 0xe744b486ef0e3a 0x218c03c877f03ae 0xc7c4bf81c90296)))) (q (q (q (w 0x6143be816f0e86 0xd343b787fb0442 0x13e6492878085e7 0x218c43083e105e6) (w 0x1dbc11081850226 0x1bba089c7fb069a 0xbce06184070726 0x44c3bd836f15c2)) (q (w 0x5bc0c287430efa 0x218c110814b10be 0x1dbc3fd897f03ae 0x44e03c877f069a) (w 0x2b843a182f30ef9 0x217c0b7818506de 0x1dbc4bf81d70296 0x218c03c877f069a))) (q (q (w 0xce410142218ff6 0xc8413c80cf041a 0x95c520888b1196 0x8840ea812b0a3a) (w 0x1dbc4bf877b10ca 0x44c4318079069a 0x2b7419242218ff6 0x75c0dc85f500f6)) (q (w 0x1e0411080790efe 0x65c089886311aa 0x1dbc4bf81ef0e3a 0x1c7203dc7fb069a) (w 0x1dfc03980a10e36 0x23543c0822100f2 0x2a7c3be807b0e86 0x1dbc3fd811310c6))))) (q (q (q (q (w 0x2a2c28e407b869a 0xd343b7807b03aa 0x1ee3fd811310c6 0x2b0c35985f70e65) (w 0x25a44cc871d0d42 0x7240a5822103ae 0x5bc3a184c312fe 0x1fec03d81850efa)) (q (w 0x1e43bf834d0ede 0x1ec0c0818509f2 0x1fec431822107c2 0x24ca03cc34d0ede) (w 0x214203dc5751576 0x28e442441138756 0x5840a98348832f 0x88615d87628393))) (q (q (w 0x210a13cc6d30ae5 0xf4c1dc42f38526 0xd2655e877e8643 0x65c55d82f30aad) (w 0xda420183d50aea 0x136c27484ed1066 0x2adc2158a8d09f6 0x226a0cbcac110f2)) (q (w 0x9c14c42eb85d6 0xbce490800c804f 0x55c0b081e30ea5 0x2b045468ab683c7) (w 0xd221d5c8790a46 0xd260cb842f085a 0x167c3f280c70805 0x15d41b486ea818f)))) (q (q (q (w 0xe1440f80c709da 0xeac43c883309b6 0x2adc56081970692 0x9e20cbc77b018f) (w 0xc5213cc24b0486 0x21e21a4c26f04d6 0x13b43df438581fa 0x21e456083850757)) (q (w 0xee613587ca870b 0x28d21c2c385156d 0x3221e9c1f7133e 0x12ec4cc40c9898e) (w 0x13c40f8852689d3 0x9ac16587ca89f3 0xf142a685af0d12 0x120c3798999150e))) (q (q (w 0x1a5c34c887300ee 0x17642f389c30b6a 0x162c1c280c71582 0x14b41ce8497156e) (w 0x1ee4353451d8f02 0x12ec4198999086e 0x14b455b8ac10a3a 0xb6c19b451d8f02)) (q (w 0xbdc3d58a8704d6 0x19a448183cf033a 0x266435586a70c72 0x19dc2068067098e) (w 0x79430a87090d0a 0x343998a4d0086 0x45409781310256 0xd841b2836308fa)))))) (q (q (q (q (q (w 0x111406385d90bea 0x1d0c2248447092e 0x21e41e9871d09f2 0x1e041ce8ac1070a) (w 0x1aa427489c280cf 0x15742a686d10d3a 0xe7429680670a3a 0xeac3b983850f02)) (q (w 0x31c55b849710f2 0xf4413940679582 0x2b042ba85550ee6 0x207c51a4273818e) (w 0x154411e87f285b7 0x85417c86651206 0x4c400689430ec6 0xbde2fa8115025e))) (q (q (w 0x1f941f9855d0e25 0xd844c1837100e6 0x14b417b847d03aa 0x7d452682730f02) (w 0xf4c16d81e30ede 0xe140638ac110f2 0x9ce0a58497156e 0x19e22280670936)) (q (w 0x23bc1a382750ffd 0xf441cf857505e2 0x12bc3c889950a46 0x21e43be84f909b6) (w 0x9d61c280c71582 0x19e55b844500ce 0x1d8a17bc2bb0419 0xe7431643379316)))) (q (q (q (w 0xcec167876e868f 0x166c2c08543041a 0x15342d9855d0bd2 0x240c5608ab70a5a) (w 0x1274352889d0d4e 0x257c3c08067073a 0x31c25d88330a3e 0x2b041c28ab705b6)) (q (w 0x215a1e7c77d10f2 0x324002440d898e 0xd941b1804503c6 0xfbc252849d01c6) (w 0x1a7435485b307d6 0x153436686d1113a 0x1e042ae839d0a5a 0x227c2f3840708aa))) (q (q (w 0x6e41e78523132a 0x2adc43c82db00ce 0x163be8ac1070a 0x1aa423082730949) (w 0x157425d86e91232 0x14b433883470b5a 0x31c3b98781073a 0x2adc43c83ab00ce)) (q (w 0x142da877d1582 0x9d42268994800b 0x2adc002849709b6 0x1643c8ac1070a) (w 0x20ca033c39d0ef9 0x44a064c4db12be 0x1d0c3c085b102a6 0x12ec27880c91012))))) (q (q (q (q (w 0x143a980c70bb2 0x2b0455b88790a12 0x1e0403383ee8193 0x11842ba881d073e) (w 0x2b1c2f585ed0c7a 0x80438e834100fe 0x148c4ca8407087a 0xeac3d5876f0192)) (q (w 0xb6c0eb80c70bea 0x2b041c28ab710f2 0x1d4c399811b149a 0x10f42914067800a) (w 0x2adc1c280c90e3a 0x199c30f8ac710f2 0x17d4399811b00ce 0xb6c0eb80050ea6))) (q (q (w 0x2b041c28ab710f2 0x20244af871e80cf 0x17d425d84db1066 0x143a980c70bb2) (w 0x21e416d81d70a12 0x3265608385156e 0xfbc1ce87730f01 0x1df4498863d103a)) (q (w 0xb6c0eb80c70bea 0x143a9807f1582 0xe142918431080e 0x1b1a063c879156e) (w 0xe4c0a583ef10ee 0x31c22684af126e 0x148c4ca8407086e 0x1c743a1807f0192)))) (q (q (q (w 0x75c00287530bea 0x2adc16d81ff03f6 0x19c43c8ac1070a 0x19e0cf85ec800b) (w 0x65a063c9e30efd 0x1f40e04005800a 0x38e00287c08193 0x11a2089c0051415)) (q (w 0xf4435d41978aea 0x2274386419f8aaa 0x1436241e38b5e 0x9ce00286228403) (w 0x14388427590e6 0x94e1298a4a868f 0x21021c2cad30bbd 0x1e413943cf800a))) (q (q (w 0x26c4470849284e7 0x10c6260851487d7 0x124e0df861f068d 0x10d6038843501ad) (w 0x44224dc00507d9 0x240c329411188d6 0x157c2fe8384895f 0x9fc13d89ce870b)) (q (w 0x196c334806484ff 0x131e0fa882e80cb 0x600180010245 0xb5a001c0051095) (w 0x107428b44e981f2 0x125624a8ab48a3b 0x1f0a28fca211066 0x130c2504579800a))))))) (q (q (q (q (q (q (w 0x16062d584a48aff 0x16ae19d86070bd1 0x22b22d6c2590ffd 0xfaa2b4c59d0ad2) (w 0xa243ff43eb83f6 0x28c2014289945a 0x70c090814c8b63 0x142fc414d8382)) (q (w 0x15a651d85688bd7 0x11c009824311f1 0x187c32b81c1062a 0xd3431188270e22) (w 0x10442058684862b 0x104607e84fa8817 0x17d62ff84d30e41 0x28da2bfc1570afd))) (q (q (w 0x1438645f7873a 0x18b641581ce8c0f 0x219a31cc5b70d45 0x1234444463d8aea) (w 0x12be25785508ccb 0x17e20f0c1e10efd 0x1425745518dca 0x199e00286c8895f)) (q (w 0x2b0a338c2cf0d89 0x144a946778146 0xd3e567834e8d07 0x10843a7887f113d) (w 0xec43b64697884e 0x61c35b88b88d33 0xdc0a346a38016 0x1a960fc8992806f)))) (q (q (q (w 0x202a21fc4a3087d 0x72a11aca2d046a 0x7ec29444a383e2 0x8ac3f646a789e2) (w 0x1fda115c259053a 0x5060a08145071a 0x3160a380c50289 0x6b214ec05b14f9)) (q (w 0x33c066438d82e6 0xf763d283dc819b 0xa2a0f1c52d03c5 0x1642145c0790f46) (w 0x1aae3ae875f1122 0x1c4235bc1c90ef9 0x114a361c00500f2 0xebc2ac46c588c2))) (q (q (w 0x25640bb8ac88ab3 0x155a364c1d714a6 0x14b44cb46cd84b2 0x197415946d18c46) (w 0x1fec0e242b38c86 0x3bc0e941c58372 0x2292077c0b3102a 0x16641624643805e)) (q (w 0x10141e884028cbb 0x1b4e052840287a3 0x78e00281e30f01 0x25b236ec31d0ecd) (w 0x28e44bc46e18416 0x136c07e89948dcb 0x263c37085848dd3 0x2c41b788948b0b))))) (q (q (q (q (w 0x11f41b7839e8ddf 0xde09680368e27 0x1fc238dca6f14a5 0x76c38e471f8682) (w 0x20b23b6c7430ea6 0x4cc0f0477186ba 0x1e5e2ff895a83c3 0x1fba271c4e30f7d)) (q (w 0x181428e47a986a2 0x10c62ff84308a3b 0x2a422ffc34d1599 0x9fc36647b19102) (w 0x1ee603c8a7684ff 0x2a6a1a6c34d0cdd 0x16142c1466f8856 0x16162fe8a608b07))) (q (q (w 0x2b5a01ec35b0079 0xd4c0a645fd8256 0xd4e1ad843e829b 0x291a0f1c07903c5) (w 0x18144d4443f80f2 0x194600286508fc7 0x115a0fcc1f9125d 0x18043e3435586aa)) (q (w 0x180600287b888af 0x18e2147c351051d 0x18144db45fb8bf6 0xf621d803c8c0b) (w 0x10fa1a9c35d06a5 0x1e4328443b800a 0x8ce12c8232887f 0x27da1aac60306a9)))) (q (q (q (w 0x4a44b946398162 0x19460b888b48253 0x10023dcc7e71269 0x1ba23e3c7a7118a) (w 0x2abc3af46e9889a 0x1f3c4df83ec8fdf 0x1fde174820c8fe3 0x67c2cf8a590b35)) (q (w 0x6da0cfc6f90aee 0x1460ca818f00a2 0x1f5a0c7c27d0361 0x15c0ca427d8606) (w 0xefe02d83be8aef 0x166e004800b016d 0x1a523ebc4c10b09 0x67c3b947fb93da))) (q (q (w 0xa0c2a7878a833f 0x1dc30f81c1011e 0x29aa047c6230e22 0x1ed455c4827824e) (w 0x1c74281876e9057 0x140e002877d0ef6 0x14063bf85010f09 0x140e03c85030ea5)) (q (w 0x3ea08bc005022d 0x1440d8482d824e 0x200640082a080a3 0x26944c6802905e5) (w 0x247c3be82710762 0xa62ec84bb0982 0xa3a179c3810175 0x1d8c41dc23d00e6)))))) (q (q (q (q (q (w 0x15544c2855b0f8e 0x1b423e3c3a706ba 0x20f603c86d1800a 0x123605d848d0a45) (w 0x754526811510f5 0x11dc48d484380f2 0x2ab41ff800d0766 0x1c8425d8ad90efa)) (q (w 0x75c0598079000a 0x243c00644778c7e 0x101c23b41298252 0x242c3c244778ec6) (w 0x101c06785f513d6 0xbc06184030956 0x211439c87430406 0x75c03c818502e2))) (q (q (w 0x1daa390c77f0166 0x1dae05984010e5e 0x92425388f70405 0x1ce43c280c3019e) (w 0x1d9423b802d1312 0x1dac3bf82810c7e 0x92605980f3001a 0x61425688390e71)) (q (w 0x2cc079800d0492 0x80c23b8a808493 0x33c3c881a30efe 0x1d9439789890e72) (w 0x18fc40a81290d16 0x1c4a101c0b30502 0x100c0e387210a42 0xbc06184ab07a2)))) (q (q (q (w 0x80c0c280b30e72 0x148623f847c88ef 0x11dc0fa877f0f9e 0x1ce40178403080e) (w 0x6140598079000a 0x71e10181c703ae 0xcd411e87d30a2d 0x68c3c282a10efe)) (q (w 0x2134203802f0976 0x26943b487df0f4e 0x140eb81c70762 0x6143b7814b0166) (w 0x71e10181710e86 0xac01687690e71 0x6140e3867508ef 0x320e3c0b30406))) (q (q (w 0x71e05981c707fe 0x1e0c01085930f09 0x924020842b08c2 0x1da415184a70f02) (w 0xb44c480c307a2 0x101c03c863f0252 0x2cc079800d0ed6 0x12b446840c3838e)) (q (w 0x2cc4228183038e 0x3cc53980c281e7 0x60c23b40c38166 0x7440e98185108a) (w 0x1f3a061c0b30186 0x4c400640f383d6 0x2cc0e980ef117a 0x3402e891c8253))))) (q (q (q (q (w 0x7440778129005a 0x19c202ec0b303a6 0x71e3b78129800a 0x12ec260889f0f09) (w 0x83c10a821e8407 0x7a60f4877e8493 0x25621ffc9610f05 0x103c4fc4477856a)) (q (w 0x832253c5150a32 0xe3215ac2b50572 0x10f41a9438d8202 0x26d407e842d130e) (w 0x21cc50943538e16 0x1f0c31187fb0dfa 0x1c452468b93da 0x1446487828e17))) (q (q (w 0x1c8600286528e27 0x76e0ed80050a0d 0xbb60a482ed0285 0x1532283c2470d29) (w 0x1e041ce86531206 0x3f2397c0050efa 0x22bc29847658ee2 0x112c26084988ed7)) (q (w 0x39c1cd86d70a76 0x16bc42b867b0ed6 0x1dc24186f3078a 0x14b442086230e1a) (w 0x11f21cdc60300f2 0x112e02d83fb0ff2 0x1e0c38e87a30d95 0x914043828e8933)))) (q (q (q (w 0x19ee222849c8c07 0x100c1fe83930896 0x112e03c862310e6 0xf0e1e183cb0a99) (w 0x88e11382230a65 0x79e39981e70efd 0xa8448e802f0e15 0x91c3d442278166)) (q (w 0x1c2e113877a8d97 0x1dba14cc2990ec5 0xbe43b8c0731486 0x190433487370a92) (w 0x1e400285f900f2 0x46c28481e1149a 0x1140b445498e66 0x36c17c87ab002a))) (q (q (w 0x18cc3348737037e 0x1e5c2ea86f70c82 0x101c40587850b6e 0x121c03c80050a32) (w 0x11608d850903c2 0x1cdc17c87ab0ee1 0x46c03c86410cd2 0x1c74490887c81b7)) (q (w 0xffc39d83b1134a 0x12ec29c80450f06 0x146428a85d7080e 0x1df406d86bd0dee) (w 0x293424380050a92 0x116399850903c2 0x116a06dc0790bd5 0xbe400a808306f6)))))))) (q (q (q (q (q (q (q (w 0x1cdc0df813b0272 0x36c32086330cd2 0x1428c85150792 0x14240f0848700f2) (w 0x1143b181170236 0x56526873300f2 0x1ed424583a70721 0x1114101849c808b)) (q (w 0x1c4423e84610d52 0x1df43da835f0726 0x86c3b483d1080a 0x4e61b78079000a) (w 0x1df436282030895 0x4ee00283b107ee 0x101c22685750a01 0x4ec1fe83910aaa))) (q (q (w 0xdbc004807908fa 0x142405789590ea6 0xdbc0228139013e 0x8ec11c8146808b) (w 0x1d8c14985a10a8a 0x41423e83f9051e 0x1fe4022800d089e 0x1cc002823d00b2)) (q (w 0x32082c82506be 0x156c02d83fb1552 0x414412835f008a 0x25643e041058ef6) (w 0x4b4006875314fe 0x41408a81270256 0x1dec2848079000a 0x238409a410580e6)))) (q (q (q (w 0x259c09288d6826b 0x4e65328a0113e6 0x1fcc3b1823d051d 0x4ee03980051142) (w 0x24943bd85f70f01 0x1414787630c7e 0xee20b4c49700f2 0x153434483cb082e)) (q (w 0x16ec2db80770de6 0x1c341ce852d0caa 0x1c743c081e30c46 0x18fc05089250e16) (w 0x8f424b8079000a 0x1f6a0f0c07302d2 0x48c000824f0036 0x814307862f0c8a))) (q (q (w 0xbec17a82ff0606 0x17e41328669111e 0x7843b182151096 0x5a411e8329058e) (w 0x1409d800b01b2 0x1cc18381b900f2 0x1934127400183aa 0x9940af88df02c2)) (q (w 0x48e147884b038a 0x4ee2fc86410bfd 0x4ea0b4c4950171 0x1dca09dc079000a) (w 0x20f0c5750f76 0x57c3b7875311ca 0x80e0a5804302ca 0x8e640289b10171))))) (q (q (q (q (w 0x23c0eb81d914a6 0x52c0c2817b0ea6 0x14ec35187830fe6 0x296c2a5877d0ede) (w 0x1e041ce852d048e 0x194c3ec83930ab6 0xa3c11e884b00f2 0x23e3bd8281000a)) (q (w 0x8ee29c853b0d3d 0x10ec399811b0ea5 0x26d40eb81ff03ee 0xa041ff87a30efe) (w 0x14444e6424f880e 0x16dc25d85d108fe 0x93c3ff87850bf6 0x1e042ab86f90aba))) (q (q (w 0xfbc203823b14b6 0x212c11e82a3011e 0x1f6440e877b051e 0x1e43e186ed0ca6) (w 0x19bc3bf408f800a 0x17ec25d8029049f 0x10ac3d1402980f2 0x20ec2024303885a)) (q (w 0xbe21bdc0050ab6 0xd5c1cd801b0b96 0x1e0410a8a5b06ee 0x19a432987d907c2) (w 0x144c25f84bd0bf2 0x1403c87110d72 0x24a21bbc77f080e 0x342108a5f020e)))) (q (q (q (w 0xd5c387800f0f06 0x1e1425d840707c2 0x1ed452741078a8e 0x1f1417e8a4d0ff2) (w 0x41c1b9853f06be 0xddc1bd83a7076a 0x75c32986df0502 0x12fc25e84c10f9e)) (q (w 0x1dfc289849714aa 0x1e438886b90606 0x41e1b08407000a 0x1cca1bbc8d3039d) (w 0x7ac0eb89591022 0x1cc3bf871d0f9e 0x1c4c425842b085e 0x194c36f8407020e))) (q (q (w 0x372083c079000a 0x1294102801b0406 0x16942dd830105f6 0x14cc2e887c50b4e) (w 0x212c13282a30476 0x100c1c98073051e 0x8541b0810707fa 0x1c4435486530fb2)) (q (w 0x17e433487c30dda 0x210a00dc079000a 0x18ea06ecac3030a 0x255417d8a4d022a) (w 0x13142064107859e 0xb440b387430e12 0x1df417a814b02de 0x2b0c06e8a4d1086)))))) (q (q (q (q (q (w 0x20404681070ede 0x23c039808712c6 0x1c4435482150ef6 0x1e400285f90cd2) (w 0x1e0c306877e8103 0x101c217842d03ae 0x217c08a89350cea 0x85403c884305f2)) (q (w 0x21e33b8a4d0e66 0x3760ea812b1085 0x12ec52a824f0f05 0xe4c20384a10cf2) (w 0x100c35486df077a 0x1c4432983d1080a 0x217c0b7877d06de 0x3740a58181030a))) (q (q (w 0x1406d8669010e 0x1dfa043c28100f2 0x12ec23f80fd07da 0x23d41d283fb08fa) (w 0x75c3be88c308a2 0x239442f817d0002 0x21c05480af106e 0x21e1f08079000a)) (q (w 0x9043da87c70f01 0xbf452682ff018a 0x223c17d82f50242 0xb1c49e80ed016a) (w 0xca4004800b01b2 0xa3c334823d0fe6 0xa0403c80050bf2 0x2be0398753042a)))) (q (q (q (w 0x25544478a2905f5 0x212c3348265048a 0x1dbc16785f9051e 0x31610a8079000a) (w 0x1cc06280af011d 0x1cc04740af8ea6 0x3404f876c82df 0x7ae02b818702f6)) (q (w 0x6344ac83eb0f45 0x123c506409f813e 0x77405a877f0407 0x1ccc0eb81eb013e) (w 0x71430f811b0382 0x15c0b787111096 0x1cc06280af0296 0x1d4c1408079000a))) (q (q (w 0x1dfc181886e813f 0x46c0eb81dd0e66 0x31442581c50382 0x14388861f0ea6) (w 0x2932057c14b00f2 0x77417c877f0406 0x1d4c03c81d70376 0x10b42478a26816b)) (q (w 0x1dfc1aa8a6682df 0x195c08d873302de 0x17e43348215016a 0x52c00280790efa) (w 0x1d4c057807d0e3a 0xbfc08f8940816b 0x288c141888f05f6 0x1dbc0e382cf12aa))))) (q (q (q (q (w 0x52c0578089016a 0x19a432d8753042a 0x2be00280790bf2 0xbec17f82671461) (w 0x25545118671111e 0x17e433482cf02c2 0xe8c30c880e816b 0x71e11e8241064e)) (q (w 0x1e0414480290f09 0x9b43c1883d085e 0x8140e38953054e 0xf8410a830105fe) (w 0x17e432d87110d52 0x1dbc00280790efa 0x203a0e3c6150d22 0xb1c192832b14c6))) (q (q (w 0xd543a181c705ea 0x28ac0b7877f0ade 0x6f408f81bb0e66 0x2242fc86690236) (w 0x2d43b7807d0e3a 0x1e410a877d0106 0xa440741bd800a 0x20f43a1842f0f02)) (q (w 0xa9c13683550f06 0x28ac0b782050efe 0xb445268283064a 0x84c03282c70596) (w 0x1dbc0de82fb05f2 0x1f4041871d016a 0x1df42fc8669042a 0x1c0a014c00500f2)))) (q (q (q (w 0x237c3e381c10f6a 0xbfc12082050f02 0xbd409082fd149a 0x24f4076888f05f6) (w 0xca400580d9058e 0x212c11e82650fe6 0x2bc01480c5051e 0x1c4430f8753042a)) (q (w 0x1e43be85f90cd2 0x22642524029800a 0x1fcc399814b0f6a 0x48c11e81150236) (w 0x1c4435480c5051e 0x11f2032c079000a 0x4b43da84bf0cf6 0x5400d837506ae))) (q (q (w 0x11543c1877f1106 0x1c743dc842f085a 0xe4c2a3806500fa 0xf442028403077a) (w 0x1c004800f06de 0x194c35487d90052 0x1e4002877d0e22 0xf8404f8753042a)) (q (w 0x1e0c29d8a5a8037 0x24d43b4842f0f02 0x10bc3c1402986de 0x296c1b0853b0806) (w 0x85403c80050fb6 0x1cb453d867c80cb 0xa403287811376 0xe4c39840298502))))))) (q (q (q (q (q (q (w 0xd8429c84050b3a 0x1e04300852d14b6 0x8f415187a3129e 0x1c7403e828f1096) (w 0x194c3ec89030052 0x85403c80050036 0x23a00dc09f0ea6 0x14d200dc01b12c6)) (q (w 0x2043ec83630a7e 0x85403c80050ca6 0x28c08340298ef6 0x78c2e58a5a80cb) (w 0x75c32c407d8f02 0x173c06e81d3108a 0xd841b48535020a 0x11143bf847d008a))) (q (q (w 0x1e143da80bd141e 0xf841408a5f104a 0x45452686230906 0x19a44aa807d05f6) (w 0x194c3ec82150bf2 0x1dbc1678079000a 0x11600d8029010e 0x212c3bf80730f65)) (q (w 0x1143c187a30fa2 0x255452680650e3a 0x282c2fc86db0cd2 0x6c01480870ede) (w 0x6e03c8005042a 0xa638e83eb1219 0xf52022c41501e5 0x2ac55540658842)))) (q (q (q (w 0x225c031407d800e 0x26430e83a900d6 0x235449d890480c7 0x20610485c080d7) (w 0x149a041c27f0b11 0x2802043c529142e 0x7f41a9408f83ee 0x20e12c8082813f)) (q (w 0x53a051c6990cf9 0x38425240af89ce 0x1c44354815b0cae 0x3160b68858816b) (w 0xae01580250fd9 0x227a06ec0790925 0x2aec0cb40ed9436 0x416002869481e7))) (q (q (w 0x2292083c2510dc1 0x100a091c40500c2 0x28b20a7c29f137a 0x53c2d040f381e6) (w 0x56e40f88e0829f 0x1d0a0b7c5971259 0xe4c187419782ae 0x71e03c87dc837b)) (q (w 0xe120eec3350d35 0x14b455941eb8b6e 0x80e13a899883ef 0x84e25e84bf10ad) (w 0x8ee16d8abf1009 0xfa08dc11b0e65 0x11f40a3837f0046 0xfe26d84b28047))))) (q (q (q (q (w 0x1920a3c42b0801 0x1962a2835b0702 0x90619682cd0625 0x253c1d882930f4d) (w 0x93e0c18858848b 0x153423185db1081 0xe7403c86531206 0x8ac4844265800a)) (q (w 0x237213ac25911da 0x7ac3c1427f889e 0x1362141c7850f02 0xa260ec876d03ae) (w 0x25443c042db94a6 0x132434588db0942 0x1f0c37e82db0efa 0x8f403c862310e6))) (q (q (w 0x147c3c283350d2a 0x54452981d90eda 0xb6e00287430ea6 0x1dba181c8470ec5) (w 0x1c043c142db85b6 0xc4e04b8660861f 0x19c416782870aa1 0xfb2143c00506a2)) (q (w 0x14243827d11e6 0xcd600285d0865b 0x163a1a8c0050ba5 0x142ee4353800a) (w 0xd5e00285e286ab 0x177a1bac0050b21 0x1428b437b800a 0xe0600285a886ff)))) (q (q (q (w 0x16521c2c0050fb5 0x14336439b800a 0xe9e0028a248747 0x1c521d4c00509a1) (w 0x1451143b5800a 0xd36002834c8773 0x1092147c005051d 0x1456543bd800a)) (q (w 0xc5600283148793 0x1aaa0e2c0050389 0x143f843cb800a 0xfb60028ad487a3) (w 0xd3a13ec00504f9 0x14253434f800a 0x10960028602881b 0x1d8221dc0050a0d))) (q (q (w 0x14022444b800a 0x1600280b4808b 0x228a05ac1691441 0x1df20b4c00706de) (w 0x240c543445b950a 0x1fb411e81690e42 0x61403c80ad0542 0x9ac35744639296)) (q (w 0x111c4cc83c50e5e 0x1dec296862708b6 0xb2c3be8781138e 0x52c3d98a4d05ea) (w 0x1aa4231820f015a 0x1c8448187d9068e 0x5a403c86071042 0x2662249c94b030a)))))) (q (q (q (q (q (w 0x1df43bf877b14aa 0x124c1a386a90296 0x252c0c2879d02d2 0x13fc0b3449580f2) (w 0x1e4c3a5878b0986 0x5a424984950f32 0x75c0a5879d001e 0x1acc056813103a6)) (q (w 0x1e41a386a90af2 0x19720b3c94b030a 0x1b344918907019e 0x8640b38847124a) (w 0x6140038463005e 0x2b409881d31296 0x1e4264820282cf 0x6160b3885e82d3))) (q (q (w 0xd5a0b3c1670019 0x112c36688090aba 0x2a3c47484bb0726 0x1bf4000871d0efa) (w 0x5f40eb80790af2 0x4bc0ea80a100e6 0x13a40b380f50656 0x1dec0c288ed0652)) (q (w 0x59c09781850c7e 0x9643c040a18f02 0x43be40a18142 0x4bc31f88b90003) (w 0x2842a3818502ce 0x28422880008143 0x250c0c28167025e 0x10544f34001830a)))) (q (q (q (w 0x29c12d891c8143 0x2843bd40a7800e 0x1e4368878a8143 0x24ac0ca81b282cf) (w 0x65629d8626830b 0x78a101ca5b0eed 0x26c0aa4219859e 0x55652d87808137)) (q (w 0xdea12cc2cf07d9 0x134c0ee43ed8aba 0x118e0fa8a4c8897 0x124e1af83db01d1) (w 0x50224acad10209 0x14920a0c35d08d6 0x2384086813f130e 0x27c4275413f8076))) (q (q (w 0x17b2235c1fb010e 0x12961a086a707b2 0x1e02253c4c113cd 0x1d8c3b782cf0cce) (w 0xcfc195897114be 0x259c3b144bf8a36 0x81c12880268987 0x65e0cb877c804f)) (q (w 0x1f24262c03b1055 0x13d406381d712b2 0xafc03780d689a3 0x13462688a5289b3) (w 0x69c03488fd0285 0x4b441485768a03 0xd0c08582ed035a 0x25140fc82c1041a))))) (q (q (q (q (w 0xec26c84e70a02 0x25644cd81d7018e 0x13cc27a84d106be 0x31c1af849114a6) (w 0x1d4c52984f509e6 0xa1e14381c483f3 0xa3204dc16b0135 0x285430782110556)) (q (w 0xfc38d42118376 0xaae3fa8784851b 0x2562268c55f0da1 0x137404344d990ea) (w 0x15402f81ae810f 0x17e155876e80ab 0x1d7a00ac0150ea5 0x294a155c7eb0b0a))) (q (q (w 0x100a02ac1d700aa 0x1b2a020c44d0082 0x1c8c3ba879b055a 0x17ac4f3865b0f32) (w 0x13ce0f680c4855b 0x265227ac0790e41 0xe2e1ad84db0716 0x11020f7c1ef1401)) (q (w 0x20bc252852907d6 0x72e27881cb0a3e 0x57e042815f0381 0x151c03c80c1095d) (w 0x14064cd859e894b 0x14c42d983611131 0x14461d889128a0f 0x22a2289c2e905ad)))) (q (q (q (w 0x77c3a94515889e 0xd520efc7330e3a 0x10c626084310d6a 0x1e143c085b70fad) (w 0xbc228bc0790efa 0xd8444141e183c2 0x146e2a989188a33 0x15e208bc079022d)) (q (w 0x1e44f4453180f2 0x57c50a82128a7f 0x27a424d861f081e 0x67a1a3c079068e) (w 0xaec2d0419f83c2 0x2ae411b814483c3 0x7ee080848f03f6 0x1e7a11bc0790be9))) (q (q (w 0x45c1bf440f8a5a 0x17f41c1847c822f 0x126a1c1c48f102e 0x75c0b5449b80f2) (w 0x26d427685288a8b 0xe743de89c889db 0x6fe03c81be8a53 0x7020e1c0790385)) (q (w 0x1e417c41c180f2 0xbd603c82f485f3 0x38a17dc07905f5 0x1e41f340e380f2) (w 0x11ce03c847287cf 0x181a2a4c0790d81 0x1e4363455180f2 0x15be03c89308abf))))))))) (q (q (q (q (q (q (q (q (w 0xe122bbc0790df5 0x1e41e7438580f2 0x15e603c869a879f 0x164a2c2c07913e9) (w 0x1e4341458980f2 0x13f603c84fc8b1f 0x1f8a22bc07908ad 0x1e4302459180f2)) (q (w 0x165603c86588b27 0x76a1dec0790779 0x1e42fd41db80f2 0x12be03c84ae8b2f) (w 0x1cba1e8c07907a1 0x1e413e459d80f2 0xd3e03c834e84fb 0x112064c0790191))) (q (q (w 0x1e4002404580f2 0xa0e03c8282800b 0xcb20f5c07903d5 0x1e4225432d80f2) (w 0x28603c80a08897 0xaaa268c07909a1 0x1e40ee42ab80f2 0xab603c82ac83bb)) (q (w 0x62a253c079094d 0x1e4108418b80f2 0x1e603c815e8423 0x8ca0afc14b01b9) (w 0x4ec3a142338afa 0x81c10e413b8ede 0x8761dc876e840f 0x1f44608699127d)))) (q (q (q (w 0x2ae05583b3000e 0x2a4005800709b1 0x21c0ef400794e6 0x75c53980a90132) (w 0x2a404c876d000e 0x68c3f0400794e6 0x21e1d986490172 0xff420387f30559)) (q (w 0x16404c800b0722 0x12d425d8699089a 0x29cc00380870766 0x12e423a80ab0ec6) (w 0x8dc3af40078766 0xe12043c7590e7e 0x21c0648725042a 0x113442686c30c3e))) (q (q (w 0x10041b084070842 0x10140a3856d0f4e 0x5e40a583b31412 0x1a64003818300ae) (w 0xe1204cc0ab0ec6 0x85430a853d0e32 0x2a612c87790406 0x704009811f0f02)) (q (w 0x154406e861f0de6 0x52c02183e10d86 0x1a6404c80ab0ec6 0x1d42064c0070312) (w 0xbea101c75b04b2 0x22410a80a905a2 0x19a414381c50eee 0x2262a886f301b6))))) (q (q (q (q (w 0x1d2c15382410421 0x6ec05480030eee 0x1bcc044811f0242 0x36c2a8865b0c42) (w 0x26410180c90f06 0x1d8c02183e10d32 0x6240bc814b0156 0x2592003c0070306)) (q (w 0xe744e4854d04d6 0x189c3ec84f48087 0x26611e81048113 0xbc2054c1f50471) (w 0xe8445f40ab89b6 0xad40858a6c8193 0x1a3c077800c8307 0x259c1bb40ef90a6))) (q (q (w 0x80e08a847c8377 0x81e13182070e71 0xfca108c52f0b5d 0x1dba11cc08b06ca) (w 0x165a120c77d02c2 0x120442b42598982 0x187c03c8a15068e 0xd417642638d86)) (q (w 0x4540e24287825a 0x122443580e8838b 0x1ca40f2874c81d3 0xab610782fa854f) (w 0xbc6248812d12dd 0x1d8a1a3c3ad110d 0x2b605683778036 0xe1638e81e50e85)))) (q (q (q (w 0x4c40eb80ad03a5 0x4c639c8762815b 0xd7c106836d11b1 0xc120e9c07100de) (w 0xa1c0a480d70462 0xdb609681d7006a 0x75c1b6852b12b1 0x14ac063436d815a)) (q (w 0x2b40eb836d0723 0x2b40eb839086db 0x23840d382f08723 0x4340e941a78a4a) (w 0xd414381490286 0xe4409681a712b2 0x69e05681d706da 0x75c0d3852b14a5))) (q (q (w 0xc3b141a7815a 0x1cc04e82a30007 0xd403880d301ae 0x123c3da8a5312b2) (w 0x2760d380ad03ae 0x69e0ec809f03bd 0x2b404e81d3818e 0x123c4708526813b)) (q (w 0x75c0ef89590eda 0xbc604e8389015a 0x766063809f03b1 0xbc605682f1006a) (w 0x2a9a1b6c0ad034d 0x149c26e88e108a6 0x4b40a18009021a 0xbc40eb836d091e)))))) (q (q (q (q (q (w 0xe2408885268713 0x4b424782ed0286 0xbc400481d706da 0x8c447f83768223) (w 0x4b40a48287060a 0x256406382f103ae 0x71a096c0ad0222 0x11fc2f387850b6e)) (q (w 0x1e0c3da83d90f4a 0x31c096848b1336 0x2b404e811112b2 0xa1e2c8877e8287) (w 0x4b424589170285 0x50e0568111018e 0x11fc2f682870f09 0x1dec4cd878307b2))) (q (q (w 0x50c4ac848b0fce 0x4b404e87b50f4a 0x2760568111018e 0x1e040d9832b03d5) (w 0x75c034898d02f2 0x2402056c95914a6 0x13dc006411188a2 0x446529809d0222)) (q (w 0x229c188832b0305 0x6c3b18313047a 0x75c16780db0c42 0x27400680690ede) (w 0x2564063803b14a6 0x340bc81111036 0x1a92096ca53013a 0x49c080881b0f6a)))) (q (q (q (w 0x31c08884e5025a 0x1e12088c95914a6 0x294c2288175051a 0x8c423c8148825b) (w 0xd7c106803b01a2 0x42c08683450f6a 0x5e402d83ad0f62 0x34273806900aa)) (q (w 0x2740eb812d0f0a 0x4444ac8a53018e 0xa8c2c4878280ab 0x34c06884071336) (w 0x268c3c0835f0076 0x1a41db805b075a 0x256452980c703ae 0x1394262881a80b7))) (q (q (w 0x6c4172818e81a3 0x404228882d01a2 0x2740eb805b001a 0x17644ac8a53018e) (w 0x294c08880551046 0x2740064055813a 0x75c0bc845c80b7 0x154144805500b6)) (q (w 0xa2426e883081a3 0x15602a80d108a2 0xa9a068c4dd0965 0x12ec26b89870af2) (w 0x1ccc0eb85270a56 0x3f44d5800c8223 0xfc436809d0222 0x75c0e7812b01a2))))) (q (q (q (q (w 0x211401f80d100be 0x27442240d1813a 0x7944a6871c8223 0x1d0c00688130e66) (w 0x4b60eb886d013a 0x137425184930269 0x4ac32841359026 0x44409a812c8287)) (q (w 0x3460eb80d1089a 0x1540eb886d00b5 0x75c4a68a0280b7 0x154068805b0286) (w 0x4ac4e981cc80b7 0x27402d81e703d2 0x15406881d710da 0x15604e8055108a))) (q (q (w 0x7a40958a6506ed 0x17c1dc405b83ce 0x16c0eb809a81a3 0x2740eb862c8137) (w 0x2742a2800c8223 0x280c0958110825b 0x1cca02dc05b0136 0x75c4da409b870a)) (q (w 0x5b403680e88223 0x5ac292800d091e 0x1b604e81d709de 0x14ac074c48f0135) (w 0x1b4088413583ae 0x3141bb406d826a 0xe0a062c1d7025a 0x3dc075847d07f2)))) (q (q (q (w 0x1ecc0e780570326 0x314074809b0256 0x15404e81d700da 0x7743c2405780b6) (w 0x12ec435876f0e86 0x2a840eb84ed0dc6 0x4bc2278ad680db 0x10b404e8987001a)) (q (w 0x1b421980fd0872 0x2802036c05700b6 0x75c04a857112fa 0x16c02b806d06ee) (w 0x15c04f82da80af 0x2ae40fd89ae80b7 0x123c04e81d7024e 0xdf40e2847c80db))) (q (q (w 0x269c0c8844108a6 0x1d4c120871d00fe 0xfac247805503ae 0x1dec0ef876d00da) (w 0x29a202dc05700b6 0xdc204acab901ee 0x2b5a04dc37d013a 0xd7c1eb81af01ee)) (q (w 0x75c55c86a50196 0x3160808127013a 0xf6c0db832b0439 0x40406287b50f4a) (w 0x90452980c703ae 0x16c4ac875300aa 0x42c2e340c580ae 0x1e1419580510be2))))))) (q (q (q (q (q (q (w 0x75c2a484c1043a 0x9043bf877d14a6 0x31c23f875300aa 0x1dec4cd878300ae) (w 0xf643d28959018a 0x15c02d80c70f6a 0x1d8c04b891081d3 0x4a400d847d047a)) (q (w 0x34074809b08a6 0x1dbc4ac809d018a 0x1d4c02a824100b6 0x26643c0409780ae) (w 0x1440d684bb0e5a 0x294c0eb800b00d2 0x1dec02a877d12b2 0x9fc006409b80ae))) (q (q (w 0x874354832b0136 0x90404e83710d86 0xd741ad875300aa 0x15c52980c7021a) (w 0x186202dc05b012e 0x1df43c2851713ba 0x32c41540978efe 0x25c3e48051036e)) (q (w 0x4a4195855d047a 0x1aa429d821d06a6 0x1e0c29886c30db6 0x1540eb87530482) (w 0x10a4217876f080e 0x108c52987e7021a 0x15c02d80c712b2 0x77c235876c80a3)))) (q (q (q (w 0x15c02d8051085a 0x77c437895880a3 0x144550405b83ae 0x26e5448762812f) (w 0x29405d827713b5 0x20b40a58128818b 0xd7c0a2844f05c6 0x295c00688e70216)) (q (w 0x8f444b87f90552 0x75c14f82a10572 0x2943b78a53013a 0x83c028805700b6) (w 0xd8406287831106 0x1bcc05284010806 0x25c028805b0aa2 0x8544aa40c580ae))) (q (q (w 0x49c080814505fa 0x2740eb84d90197 0x1d8c06d866914a6 0x1d8c0eb80ca81d3) (w 0x1e0415186ca8197 0x3403488b701aa 0x3143b180e90196 0x75c06d865b0cd2)) (q (w 0x294c028805b013a 0x31602b80970ede 0xec50c882b0019 0x25c52980c506b2) (w 0x14402d809d03ae 0x8f437c409780ae 0x3163d68073051e 0x1e043658a510315))))) (q (q (q (q (w 0x36c32d8215018a 0x1c43b781d70ec6 0x16c248848b06be 0x25c2478a5300a2) (w 0x1bd43c240c580ae 0x11dc0c2820d0686 0x1e041c98039057a 0x1ebc06980d5052e)) (q (w 0x18c06280a511ce 0x1c423f805503ae 0x16c248848b06be 0x25c2478a5300a2) (w 0x15c02d81d900ae 0x15c0e9405b80a2 0x25e0eb886e80c7 0x1dfa062c06300a2))) (q (q (w 0x1fe44a340cb84b2 0x155435d83af001a 0x276417e80cb0aba 0x294c031809d03ae) (w 0x15429886ed0efa 0x15c06285b700b6 0x1e0c3e680ba81d3 0x32c2ae805101d2)) (q (w 0x1543be805b0f0a 0x13f43bf40e9818a 0x14b454185af0612 0x9cc24180770f02) (w 0xafc12f40eb8b6e 0x14e43c185a3057a 0x3a423f8335038e 0x15742db895900a2)))) (q (q (q (w 0x1bb43c280cb01d6 0x1df402d877b0a62 0x15c062876f00aa 0x16ec2dc87d481d3) (w 0xd8c16786890b5e 0x14b42b085630e02 0x11f2075c5510de6 0x343fc8371012a)) (q (w 0x155435d83af06b2 0x2564529809d03ae 0xe74075854c812b 0x197c3bf40eb8a5a) (w 0x3ac3c080950aba 0x14c436d877d0a76 0x1dec139848300ee 0x18c062876f01d2))) (q (q (w 0x1e0c02a805700b6 0x24641ad80ba812b 0x14b41ce854d0aba 0x7e43df87730f02) (w 0x1dec13980770efa 0xefc15a80d481d7 0x1d8c2f083df0686 0x2a0c2a682470aba)) (q (w 0x75c3c0852d073a 0x1c43bd877d0ede 0x1f242bd8a5312b2 0x25424584910f6a) (w 0x9cc03b80e901d6 0x15c02a80c514a6 0x146031805b00a2 0xa8c15a80730005)))))) (q (q (q (q (q (w 0x42c09e80d701a6 0xaf43b1400380d2 0x35c118814880ab 0xce40d640578072) (w 0x954193405b8216 0xcf41c6800d02ee 0x14404e81d700de 0x18e4ac8a53018e)) (q (w 0x10d2037c32700a1 0x157406540958582 0x1e041a385590efa 0x1ed404a878303d6) (w 0xe40bb81d70922 0x25640638063041a 0x1441a087850656 0x213c13940c594a6))) (q (q (w 0x1e042ac855d06f6 0x2543c185b703d6 0x18c10680c70072 0x1e140eb8a5312b2) (w 0x32e25d8578812b 0xc02b40d38d92 0x34c086835f06fa 0xd0406280950f0a)) (q (w 0x18c106806f0656 0x294c0bb805b12b2 0xe0eb8051018e 0x15e43be84c10efd) (w 0xc01e8783015a 0x34c08681a906be 0xd043c280c5012a 0x2c4ac806f0656)))) (q (q (q (w 0x294c0bb805b041a 0x18c0eb8051018e 0xa8c10a858e8007 0x8f412b88a70ec6) (w 0x16c10680390006 0x31c02881d702ee 0xe031895914a6 0xe4413823114e1)) (q (w 0x40402d81af041a 0xc0068173024e 0x31c028809d03ae 0xe031895914a6) (w 0xd7c10682d50a29 0x49c08086a50072 0x343da882b02e6 0x18c001806900e2))) (q (q (w 0x75c0638a5312b2 0xb72001c051013a 0x23ac506852706e2 0xec028809d03ae) (w 0x49c08182ed028a 0x123c04e81d7001a 0x5044c3403b8006 0x14ac182800d024e)) (q (w 0x123c04e81d70a4e 0x261a01dc03b0006 0x14ac006812708ca 0xec01c809d0a4e) (w 0xee0eb8003091e 0x1db4006806d0a55 0x2740eb848f0076 0xee00181a70006))))) (q (q (q (q (w 0xf60018133034d 0x1cca02bc09f0005 0x16e001803d012e 0x1e041c9825d0ab5) (w 0x54c35481690942 0x1dec05c877d0d86 0x12ec02d842d0872 0x147c3a1878500a2)) (q (w 0x1ccc02b87530076 0x1ccc5108003007a 0x126202bc003007a 0x1d8c3c0828b0f6e) (w 0x1fcc11e825704ba 0x1d4c014800b0ef6 0x1db40e5878502ee 0xc01e873300ae))) (q (q (w 0x13ac0eb80510076 0x1ccc24780570eda 0xe00181d7007a 0x144001817d0019) (w 0x1fca005c09d03ae 0x2c0c081d100b2 0x75c028800302fa 0x2e04581588007)) (q (w 0xa6025804d095d 0x1d8a01dc2510ec5 0x543bf403d8456 0x12e13a8762802b) (w 0x1d8a014c0290381 0xadc0134051930a 0x15e20d853e804f 0x249a02cc2bd0a01)))) (q (q (q (w 0xdfa02dc4f103fa 0x24da031c409099e 0x2aec1af80ed08c2 0x1b3a034c4e301e6) (w 0x1432036c6970e9e 0x137426d880900be 0x1be28484970976 0x13fc34284810819)) (q (w 0x21450a406380c6 0x1ab442b85ff0c12 0x25609081c280e3 0x2e071800b01b9) (w 0x2c090811f0c29 0x153400282788017 0xd341a78013095e 0x25e2a68707079a))) (q (q (w 0x141a04ec29b0ec5 0x11140de409f8b92 0x1204242870e815b 0x120438740c58db6) (w 0x104c2c987fd09fe 0x120424283a8818f 0x1bf426084a708e6 0x159c2a740d38a62)) (q (w 0x100c19040d58486 0xa4c1c584370fca 0x15d403d8ac50bda 0x1ba41cf407b84b6) (w 0xd4a074c4e309b6 0x1df2075c3c30ac2 0x1c7438380a1048a 0x2b142f68adb0976)))))))) (q (q (q (q (q (q (w 0xe4c2ba858b01e6 0xaec31a40ed901a 0x9040a880690e86 0x3b419581050296) (w 0x297c3ff888d047a 0x3b636186a90ede 0xc341338a3101b9 0x88c2a6883d009e)) (q (w 0x3ce16f85510de6 0x1f2c1e183cd022d 0x1dbc16f80f304de 0x1bcc111827300ee) (w 0x206412040f78aa2 0x862080c4a50296 0x1dbc24d81038b9a 0x52c25a82408217))) (q (q (w 0x44625d821d021b 0x1dc2a683930216 0x49e3c080c104e6 0x1dbc13581010691) (w 0x16ec16681e28203 0x12ec1e281010f96 0x88c07b81270216 0x1dbc07680c10f02)) (q (w 0x1544379858b0f0a 0x9cc03b80db0c42 0x2ac17b806881ef 0xcac082814b0482) (w 0x2234406823d00f6 0x1ee3b78a5f0ffe 0x1c1c055c8090bd9 0x9bc3e583cd078e)))) (q (q (q (w 0xcac16f80f30aba 0x1dc36186a90f0a 0x1544379822304e6 0x90426d810c81e7) (w 0x37c1668314824f 0xfa095c0dd0746 0x52c1208127015a 0x88c079812b025b)) (q (w 0x1dfc03d80c10f02 0x162c3c2876f01ee 0x1dc2a8889d0de6 0x1ec3bf40f384e6) (w 0x1a24102407b81da 0x4c2dd80e10c26 0x3740e081e30b66 0x13c18682670612))) (q (q (w 0x187c3b7854d107a 0x154444e86f30d86 0x1e04060827300ee 0x1d0c273891881c3) (w 0x52c120815109be 0x12043c340ed8ede 0x126c1e1837911c6 0x9bc4d080f7822e)) (q (w 0x162c19580e10aba 0x30413980770f0a 0x28543d540e18f02 0xf0c1bc848110ae) (w 0x154441081170936 0x1dc2a6804f0ede 0xe4c088883d04e6 0x30413980770a9a))))) (q (q (q (q (w 0x139c3a1404f8f02 0xd24080824102a2 0x115448c41018ede 0x1dbc0b0815109aa) (w 0x9e2088c4bb0f0a 0xe8c0e0801305a6 0x192c08880dd020a 0x3dc1e285730dae)) (q (w 0x384027855d0202 0x1b0c30f858b0ede 0x9cc03b80db0c42 0x1ec3c080c101e6) (w 0x16743bd404f8f0a 0x1cc2da8147054a 0xc3418481c103c6 0x187c2a6883d0726))) (q (q (w 0x30413980770d86 0x1e12070c32b0f02 0x51c22d40ab8156 0x125c04b83930a96) (w 0x3b40e080730156 0x1dbc19580e10aba 0x1b0c354861f0b16 0x1e04060827300ee)) (q (w 0x13c3bf878500f6 0x2274096876e812f 0x38613980770aa2 0x1cc2a089390111) (w 0x7040958763047a 0x25c070843b020a 0x3043c0804f0efe 0x1dbc361861f00f6)))) (q (q (q (w 0xd3c3be404f8f0a 0x1ee201827100e6 0x14fc1a983cd140d 0x7403d8407022e) (w 0x14ec187853306c2 0x1bcc29886db0f06 0x2263bd877f0aa2 0x9044dd80a50145)) (q (w 0x12f432340978296 0x9042c0820081c3 0xe4c1d8823d0efa 0x1aa43b785550aae) (w 0x28fc0e040ed8d86 0x1c741b080971106 0xd4c203841d00f6 0x224076855d0cc6))) (q (q (w 0x1dbc3bf80c70ef6 0x1b6c35987830a76 0x1bcc361861f0a62 0x2262a3804f0aa2) (w 0x13b438e81fd0275 0x1ec3bd841707ca 0x1e0c3c2876f06c2 0x1ee2038089009e)) (q (w 0x187c0e080730509 0x25e10782a30d86 0xec437f8a1d0ef5 0x9040a881270e86) (w 0x101c03d8883012e 0x14ec3b7866306a6 0x1bcc29886db0f06 0x1e14044804f0aa2)))))) (q (q (q (q (w 0x179c230891880f7 0x52c120803f09b6 0xf1c1ca801e812f 0x1c1c1b984470092) (w 0x17b425d8833077a 0x1b0c35487850156 0x155a00fc55d0a12 0x7c1958105047a)) (q (w 0x25c06e81c10026 0x151c044807b0aba 0x1b0c30f87850ede 0x29bc056810c803f) (w 0x9040a8874309ce 0x154444e876f0296 0x98a03dc27300ee 0x14c4359877b09fe))) (q (q (w 0x24c24280108113 0x91c12587090426 0x1acc25280050e0e 0x4636186a90a62) (w 0x4404bc3930809 0x3ac3b7808907c2 0x1b6c13980770f02 0x14cc00e83610a62)) (q (w 0x1544379853b0182 0x1204038401180e6 0x1dec2c987fd09fe 0x25c252401d8ede) (w 0x91c098407180e6 0x1df400e800700e2 0x3ac359876f0022 0x14c436d827300ee)))) (q (q (q (w 0x14cc107830f06c2 0x154437987830a76 0x1ec0e0807301ba 0x187c3c280c10f02) (w 0xa8c04e40118d86 0x76331899d107a 0x6e4281851f0235 0x3043c0807b01ba)) (q (w 0x8f4123821e8113 0x1cc1b0808900e2 0x1b0c30f807b0382 0x1bcc29d8533041e) (w 0x1e043b780c10aa2 0x4ac111835080e3 0x2ac2f3832b0b6a 0x1574038849709b6))) (q (w 0x1cc008877f003a 0x14cc107807b0382 0x7c0608781061e 0x1bb430f86f300ee) (w 0x1544139853b0db6 0x13c3c185310d86 0x8c76f0f0a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12550791327),(1,33),(2,409868250168680467),(3,14698537099),(5,15089792469102716248074),(8,102262903144479),(10,129207649943704),(13,47),(16,9335151511563212128460),(17,534853572365972554773314044048),(19,132503701938349),(20,86442144147048117584379915),(21,1058448728514551943),(27,7969898764532966391943),(29,102815948431406),(30,1058448728111824942),(31,1139534415481421978),(32,8302021237500062253198),(33,60149737269758787654810196241998233606),(34,436897547668365329),(37,1058448727105191982),(40,129206173786158),(42,132503030603822),(43,508960090112991264),(44,1085497266796880017),(45,1139534414675681425),(46,113811198836895),(47,138550948626493),(49,15054128499941815476256),(50,8892384613948544639144),(51,9335115471766177423515),(52,9335137998014543954074),(53,76170997447705630625464474),(54,9335137998014544208072),(55,1711491568291766458),(59,3416427),(60,10551947481160811274251),(62,113812004266123),(64,131953543487632),(65,1135039063264813231),(67,76170591488721168286089246),(71,1013406134097363089),(73,23575750664013640577925126),(74,1288047087694495751),(76,94012271190042),(77,1085481321059459118),(79,916183835901705956851127623730),(80,927794855726546961),(81,1058466322848366766),(83,129204361617547),(84,1085491219952558233),(87,1139531115805499549),(90,123709756219537),(92,123709890977992),(93,132506990543048),(94,203418040418354),(96,1917027),(97,120410416210079),(98,1020100073241002995572709990480),(99,911230258961467465011617718304),(100,13355924648407215857675),(101,14832083004),(102,66498631664601462463430801),(104,1135009371148214298),(105,37783212012043701217615904),(106,13356005718149585920045),(109,432),(110,17594266632214),(112,14647151694822637142088),(113,17594266599438),(114,1085463728806281351),(116,9335137997465191145678),(117,111234531356220838533414989),(118,8707921662515276963871),(119,7637740264422146023577),(122,103366643761299),(123,60150082105389812032584157029074305056),(126,15101272268),(127,10183021592041931055122),(129,128648833622073),(131,139100771705005),(133,8633913949359249498144),(137,3383355),(139,53332488618016),(141,10200801303),(142,132506252378321),(145,8634058125027579355278),(148,3959767066),(152,8633913987295756763182),(156,8892118861434395500689),(159,68007981018575742270840969),(163,1085491219147604110),(166,15090724699382107840526),(167,8892267506061763010702),(170,196828285698095),(173,8892344074954693935261),(175,85214298890262),(179,1053955569750753322),(183,1085497817961980074),(191,986376289995923603),(198,981871590655615111),(202,196820165550118),(203,119857236893723),(207,1139543212648251598),(209,1013431426891784399),(221,52896408282402276133486730),(223,1288047087694594070),(224,1288047087694594062),(225,1288047087694561294),(227,7785554008),(228,851248505401106459),(237,355801414938869777),(240,1085495067505189033),(241,15704424498),(247,788217356501598353),(251,13356005721448725045327),(256,32438948806682),(257,118761350283287),(258,222104838832168),(259,70729023424475179238113414),(264,1666395640848334887),(268,15704424507),(269,1085481323139809415),(271,93469629595694),(272,132503030800430),(274,2064501),(275,8634058125026035843231),(276,16443138194),(281,1058448728514732186),(282,1139543212648169641),(283,563003285104230429),(284,1504245711217352711),(285,139104395993248),(288,119859249930267),(292,11409670183),(295,986384536400289931),(297,1058442131310518414),(300,68726725288027),(304,196825936961634),(306,4612167957469693886543),(312,1058466322915647686),(313,416),(318,7785349145),(321,138554573144124),(327,3154460686),(332,96768433111086),(334,119860794843279),(341,623987672086694262817761796126),(342,170435509895190),(345,4132304886632685076520),(353,170435509968952),(368,716156463526002822),(372,139102986346675),(373,103366643884202),(377,1085497268206436551),(378,170428060811302),(380,170428060712982),(381,170427658059798),(385,1058448728581586990),(391,196828688302150),(392,1414163272303001642),(395,1414162721943142426),(400,995415378242396298),(406,1139514066327568409),(407,1711436585125765173),(410,206715971502168),(411,132503232192558),(424,206715971502136),(425,1657386792527921232),(426,1711436585663037532),(427,1711436585126035516),(437,9298244509316563935374),(442,1657386792527921200),(445,1711436585663037500),(448,114860719424487787185266717),(451,132506990485680),(460,901257829322032526695904673803),(461,13577312602188029493265),(467,3579078221850168524829),(469,139104395993293),(474,106393072869272050417238048),(476,4027015194),(480,1630431722599989419),(484,12986944727088460570656),(485,911200040096166688525549699102),(487,7785431122),(488,76169927396920719559032864),(489,1139534415279677585),(490,8892384605701536342214),(494,132505983983792),(499,8389328952),(501,132506251927705),(502,1711498158918238268),(503,1504246261309063182),(504,1504246261308596231),(511,131955220553809),(517,1837530776011939919),(519,131957099724899),(520,1085491220020060364),(524,13577366650333038387277),(530,43434669105163),(536,37783211994024354503131168),(543,10200956950),(545,72543814313632103021019278),(549,68725986779165),(555,7584022584),(557,1630422925700849706),(559,14832787611),(561,123705863954489),(563,16443400371),(564,1139540462124204220),(565,123708950945945),(582,1085497267669663952),(586,8707921659758041849882),(589,53332488683552),(590,1558296054712647754),(591,896344759624742151614636867626),(592,1558296054712582170),(594,7181254698),(595,563003285842821152),(596,139104060145844),(599,58830449360938),(603,986403780672307293),(607,16980517037),(609,720663361822449710),(611,1139534414675697817),(614,1837521980522823709),(616,68727060914218),(625,139104395944141),(628,14161445043),(629,1013428677307007133),(633,788217356501590155),(634,424),(636,1139534415279677597),(637,1085491220020134095),(639,1585320400450560032),(641,8043708259925788590112),(642,12322934001327489499150),(645,132505044336841),(647,1135037413930541228),(648,1139539913039536270),(649,139102986330258),(652,196825936961574),(653,9335043409777113260203),(654,12987016787981905428497),(655,139103321661585),(656,115462009700441),(660,7383693401798483610300884095459404),(664,413),(667,13356005721448725102666),(671,53332220182560),(680,420),(681,130305953980587),(687,10551893412126692425745),(692,76171219020335034714685615),(695,10551947455322220896270),(699,563012083009781840),(700,8389361724),(703,12765583798203610259485),(705,1080994218401956027),(706,4612194984014454849553),(713,508960090113040416),(714,1135026959375073312),(715,8389492828),(717,927828394523099279),(718,1053962166820683855),(725,1139540460647653546),(726,1139543212647997615),(728,936862535235395729),(738,9298167934925336166493),(759,9335115471769533120691),(761,9298244509318241820880),(773,216055242899462),(775,213308745809960),(776,8634062628074497925258),(777,222652312666118),(778,224851335921670),(779,27447992364),(781,96218677321870),(783,3514655),(784,3547451),(792,87421443301514),(796,932341891634372743),(798,9335137998013403193519),(799,932341340804694166),(800,3547423),(801,70730204160208885702017159),(807,3350827),(808,986375740105891990),(813,3547439),(817,202317723697200),(818,139103993340121),(820,3547447),(821,1139526716819398811),(823,1085496717913850063),(831,9298244509316631060680),(832,9298244509316631068872),(834,224306009833544),(835,138549069258782),(836,24025776169),(841,132505983885488),(843,9335137998014544224463),(846,3514703),(848,3383643),(852,3514715),(855,472924145462968364),(856,9298001285247925452954),(859,981888630937346075),(863,9298240006267497734348),(865,428),(869,1360145915297792047),(873,936862535235526801),(878,8080525187430506422427),(879,3481969),(880,139100771688618),(882,8892344070006086434985),(883,113810124955694),(885,8634058125577939419334),(887,986402131606364295),(888,130307229155533),(889,3449191),(892,15772262570),(896,196820165476422),(900,213856219643910),(905,202326246293552),(911,1139531114798792861),(918,15771852939),(922,1134990677303369817),(926,9298240005716868702286),(928,13651581526869948735538),(931,9335151511563211866284),(932,1008892088639234076),(946,1085496718383653081),(947,8080516174183870578843),(948,1058466322848465038),(949,108202698219675590928728136),(967,9298240005718076661856),(970,13577884622014814830640),(981,170428262187030),(1000,1657386791789256721),(1002,3099395317540793450536),(1004,3481959),(1010,132506990485703),(1012,9335137989217175961781),(1015,9297870661063897899023),(1017,102815746965650),(1019,1139531664017686696),(1020,10268893322),(1022,12987016787981905813536),(1023,139104396075178),(1024,932341341542989970),(1025,11585118260681968443421),(1026,132506252443808),(1027,88521223381088),(1028,121504357154906),(1029,1139543212648366288),(1030,139104396075210),(1037,121510733349021),(1038,3481935),(1046,7748434236364347834515),(1049,139103322218696),(1050,1139531116141191322),(1054,7248633898),(1055,17531343052985563827470346),(1064,1288046537804562457),(1066,932341891634380959),(1069,846779546095444138),(1070,130306826453197),(1076,8634058125023820988551),(1077,123709890961565),(1086,113809252556943),(1089,196820165247014),(1090,128653464461342),(1091,986399382491603098),(1097,1080987070167130256),(1101,103366643843242),(1102,3449203),(1106,8634058125027579117706),(1109,132502963200105),(1110,9298244509318241452204),(1112,9298244509314483323048),(1113,114363101986951),(1116,8634062630277010899082),(1120,986402131404865678),(1123,9335133493863080427692),(1125,114363102257291),(1126,120410080764051),(1130,1058448728716075162),(1134,945868085222645907),(1138,10671546506),(1142,102816485294234),(1144,1139531114798727325),(1146,990912328639144083),(1148,1918659564040838266886),(1153,3481963),(1154,1058449279075868826),(1162,8633913992245169840270),(1164,139104060408020),(1166,96218677100678),(1167,138548934877277),(1169,936862535235526815),(1170,8670951612624504479882),(1174,128104917229738),(1182,98416425255046),(1185,102816082509963),(1188,1135039063399309484),(1192,129204025663563),(1194,170428262187046),(1196,123155906691105),(1198,121510599188622),(1201,113260301246479),(1202,17531121683048928624328710),(1203,788217906391621767),(1205,986399381686542483),(1210,1013397337601654926),(1219,123709286916241),(1224,106390084321065885076029457),(1226,1085491220020134100),(1228,12765628834750780792858),(1229,132505379938449),(1230,13355929156955920621615),(1234,1058466322915647630),(1238,8633913992795529773222),(1241,8634058125027780444298),(1242,123709018439840),(1244,842269349062525062),(1248,103366643605651),(1250,113811198722191),(1253,117111814414470),(1255,1058449279075877039),(1256,8043492070650799120522),(1258,138554572185712),(1259,71032435529555147406688412),(1260,206715971575864),(1264,120410617364555),(1266,846779546028318867),(1271,233104854622267),(1276,1837537373954220104),(1277,129207314538635),(1278,15089702393262884872232),(1279,1842040974655463481),(1282,1058466873409659027),(1293,9335137990317962666160),(1295,1013430876934668495),(1303,1085491220019650705),(1305,1085495068646301872),(1310,96768164479022),(1316,1058448728514478214),(1318,1245241),(1321,123155906789409),(1322,119857237205085),(1325,196819762872367),(1326,1058466322579603590),(1327,1139543212647989422),(1335,1139531116342124698),(1340,9298244509316429734088),(1345,1630361895087759402),(1347,1630431722599989290),(1351,120960977428627),(1353,129205167022126),(1354,129758144192558),(1355,1013430327245922507),(1356,1058469622054510795),(1358,1139534415615615175),(1361,96217938993297),(1362,8892384605702140330191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460556 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x111418580cb0965 0x22742db83cf0b5e 0x1d0200ec14b0aa2 0x165c1bd84bb0616) (w 0x18a00fc14b0b6e 0x1574076877b0016 0x1dbc0ae801d003e 0x14c437e86b30022)) (q (w 0x16ba00ec551113a 0x22742db876f059e 0x185c4fc404f8aa2 0x1abc1a88335090a) (w 0xcbc26784cb0666 0x16dc3b7859706f6 0x1c629886fd0dda 0x21403dc2d30c29))) (q (q (w 0x8f43bd820100c6 0x1c42ae855701da 0x3740e08013009e 0x1dbc069877d003a) (w 0x14c435980110b6e 0x162c2a386c30c3e 0xfbc203848c803b 0xe4c1d8877b00fe)) (q (w 0x28bc25a855d0e3a 0x5440378743003e 0x1bf43b7814b0482 0x2274361869d0a62) (w 0xfac08d401f8aa2 0x1dbc3be83810e86 0x188435485310dfa 0x13e36180dd01b6)))) (q (q (q (w 0x28bc2cf805f07d9 0x1d8c38e843d057a 0x6e43bd89630abe 0x269203fc1c10bb2) (w 0x13c037807f0856 0x1dfc00f81c100e6 0x1bf400885b7003a 0x76361861f0a62)) (q (w 0x12142b586170d09 0x1b6c03884190902 0x14c437689d90a76 0x442db8783038e) (w 0x111416780bc803f 0x52c120806f0966 0x227429886fd0ede 0x140a027c77f0aa2))) (q (q (w 0x5140a4813f09d6 0x1df41c08743100e 0x14c437e876f0372 0x1dfc06d86210d52) (w 0x1c606e81150d86 0x261c10681090019 0x14941298039006a 0x27ec0ff81450292)) (q (w 0x258c2af87630e3a 0x70403981b90ef6 0x1afc20f89a4806b 0x1ccc038806f006a) (w 0x70408a813700e6 0x7c3bf804f01ba 0x71c4ec847f05fa 0x16dc2ec801d0f06))))) (q (q (q (q (w 0x14c437e86ed0022 0x16dc10c86c30c3e 0x202a008c76f0022 0x287a00ec57505e6) (w 0x1643b1401f9066 0xdac33f8146806b 0x1cc0e040398856 0x164c0628116809f)) (q (w 0x25441ab40598a62 0xc008406f8942 0x1c6060830e8023 0x179a03fc08b0129) (w 0x16d4222802110ba 0x12da044c5af0b66 0x12043b5408b888a 0x38c00b8882812b))) (q (q (w 0x15443798121042e 0x15e2428056802f 0x25e21780a5029d 0x2140e0804d0a09) (w 0x2443058624809b 0x12ec08b40858026 0x21f42038a050123 0x34a04ec76904e2)) (q (w 0x1f9413840a58b6e 0x1b634b806d0aea 0x28e05180b30a21 0x16cc22289e1095d) (w 0x22aa055c551113a 0x1b2c52d883d0546 0x1143a240ad848e 0x2ce39587170e92)))) (q (q (q (w 0x2cc39a84d30769 0x8441a840b387a2 0x31616785b712aa 0x93c0bf89670019) (w 0x2014435815a8197 0x2c6058876281a7 0x1d8a076c2570ec5 0xa4c3b140f3852a)) (q (w 0x41615c87628203 0x1d8a084c2910ec5 0x186c3b1410d922a 0x48648e87628223) (w 0x1d8a093c8cb0ec5 0x216c3b1412b9286 0x4ce4928762825b 0x1d8a09ac9c50ec5))) (q (q (w 0x248c3b141378c7e 0x4f64f287628277 0x297a09fc7670ec5 0x27ec3b141418502) (w 0x51649687628287 0x1d8a0a3c9d70ec5 0x23543b14149920a 0x54e119876282a3)) (q (w 0x1d8a0acc8550ec5 0x273c3b1415b8b5a 0x5862b4876282bb 0x1d8a0b4c63d0ec5) (w 0x3943b1416b9546 0x5b636e876281cb 0x1d8a0b9c6ef0ec5 0x30c3b141758c72)))))) (q (q (q (q (q (w 0x5de40087628187 0x1d8a02ec05d0ec5 0x4e43b14179844e 0x1f603e87628273) (w 0x1d8a041c0830ec5 0xac3b1406b80d6 0x23e04787628057 0x1d8a083c1070ec5)) (q (w 0x53c3b1416f82de 0x5f64dc8762829f 0x1d8a0bfc4f30ec5 0x29c3b14027804e) (w 0x60008762814f 0x1d8a0c0c9ad0ec5 0x7843b141839492 0x62e0f78762830b))) (q (q (w 0x1d8a0c7c1bb0ec5 0x3bc3b14191840e 0x25e04b876281df 0x1d8a0c9c6d30ec5) (w 0xc02c40cb8196 0x69e008875280b3 0x5642d882150a31 0x101c20e82a30e3a)) (q (w 0x155c2ae835306ea 0x45421f41598a76 0x6a602e813703da 0x1f44147808505f5) (w 0x58c0cb81a9042a 0x8f4094814b02ca 0x1b6c33486f302b2 0xb3c08980db0aa2)))) (q (q (q (w 0x1dbc3bf87830efa 0x28c1f081a70022 0x7b40774085834e 0xffc02c877a8147) (w 0x17642a3877f0f06 0x12ec0334059810a 0x1aa42bf84a10e86 0x4dc0a583170ce6)) (q (w 0x239402e877d059e 0x1b42ba876f0efe 0x8f44068393014e 0x69c02c81410ffe) (w 0x1a408081d480bb 0x1dbc47281290296 0x5043ff823d014e 0x16402e8067833e))) (q (q (w 0x7409d4059834e 0x1c740b58732803b 0x1df42ca8991090e 0x129a02ec7850186) (w 0x2742d8877d080e 0x1f4429a871d06c2 0x14c4359805d042a 0x27bc29d86df0fb2)) (q (w 0x1dbc3bf87830f0a 0x31202ec059034e 0x22744fc835313fe 0x45c36f86ed0cd2) (w 0x14c406d855100ae 0xffc3c2853b13de 0x1643b7877f0f06 0x1df202ec00300ba))))) (q (q (q (q (w 0x1e142a380c3014a 0x1742c581a70036 0x1942034c0590efe 0x1d0c3be8a4d0c62) (w 0x151c22580a5018a 0x1bb43bf805d0b16 0x227406d86690a62 0x1dbc02c87850aa2)) (q (w 0x27f202ec1a7014e 0x4c29a828f0a82 0x37c164861506ca 0x36c33482f505f2) (w 0x109410a85510de6 0xc44046807a80db 0x185c11f8333051e 0x18c02e842500da))) (q (q (w 0x14c406d86b30c42 0x1dfc3c280690ef6 0x16600180590ede 0x92200ec42b0039) (w 0x65c4aa8129047a 0x11fc27c80c30dce 0xcac0ab849480bb 0x17a440484db0642)) (q (w 0x105c1a9855d0bce 0x1d0c38e805d0ef6 0x11fc2da84f907a6 0x1764284845713b2) (w 0x19a429886ed0db6 0xfba02ec53b01b6 0x1cc36c86130732 0xabc4ba8617040a)))) (q (q (q (w 0x364092835307e2 0x1c7400684170736 0x131c28f84c30ef6 0x293418082ff08c6) (w 0x151c3c1853b00ba 0x14c436d80a70bb2 0x69c02c86c30d3a 0x7c4069405d8ede)) (q (w 0x17400e806680d3 0x7600d81a700b2 0x17626182e1031d 0x65c264809900dd) (w 0x1aa429886fd0efa 0x32a033c7430d86 0x1bb4062406d83ea 0x227406d86690a62))) (q (q (w 0x1be3c2876f0aa2 0x174033c05f00cd 0x1bc526846300da 0x29c02c876f0f0a) (w 0x1482036c01d034e 0xbec0e38445022a 0x19a416785b7017a 0x220c1b0889d01b6)) (q (w 0x1e1410a85510de6 0x1b6036801d0ede 0x29341f580a900cd 0x1643b7878500de) (w 0x740368783034e 0x1660f6805c803b 0x1df202ec53d0fa9 0x19e3c283ff094e))))))) (q (q (q (q (q (q (w 0x1c72036c055012d 0x4e2037c91f0142 0x30c3a9407b83e6 0x1660bf8058810b) (w 0xe9c24387430e66 0xffc3bd877d0b26 0x1dfa046c77f0f06 0x11ec09b406780ce)) (q (w 0x8f409181290296 0x7437380c302f2 0x45c25d8088812f 0x22743bf83ff0182) (w 0x31c3c540998aa2 0x1b6c35987990f3e 0xb3c04c409d8a62 0x69c3b78097003a))) (q (q (w 0x1dbc0d38097011a 0x52c0b880d0811b 0x4c408a82ac8133 0x743738007026e) (w 0x16cc1c9808a800f 0x1e0406085370ffa 0x1dfc3c287830ef6 0x154444e85310d66)) (q (w 0x264003827300ee 0x69c00e80db0cd2 0x1e046876f059e 0x110c0da8081021d) (w 0x1840298a3d1126 0x644107812f024e 0x62c08a802d05f6 0xcac02f81370146)))) (q (q (q (w 0x48c09483110296 0x19a43738179047a 0x69c00e80db0c42 0x1c046876f059e) (w 0xc046800700ce 0x136c0608088800f 0x1c00e8551113a 0x57a016c76f059e)) (q (w 0x11ac26e84b10236 0x16cc1c98743088a 0x1e0406085371006 0x18843c28783010a) (w 0x1dc2a8889d01b6 0xb3c003801d04e6 0x15da029c02d0ede 0x2c342840b0a7a))) (q (q (w 0x14dc06485bd072e 0x1d4c3c080c10432 0x1dc3c287830ef6 0xb43b7801d04e6) (w 0xac402e400b80a6 0x105c2c283970aee 0x35429b85bf0b7a 0x1e0406082190e3a)) (q (w 0x1dc3c287830ef6 0x2c04c808f04e6 0x743b7802d00a6 0x25c0d34007800e) (w 0xd8c3ea400b8ede 0x116438086890b76 0x16742d985630ac2 0x1dec3c080c10432))))) (q (q (q (q (w 0x227416786f30f06 0x1dbc003801d0aa2 0x7dc3c040078016 0x1e143c1877b0efa) (w 0x1e00180068017 0x554365858d1339 0x1dbc3c187810182 0x154437980db0cb6)) (q (w 0x1c00e827300ee 0x60452682c2800f 0x1dbc00e805500f6 0xb60088753000e) (w 0x1d0c12183310621 0xc0417f80590566 0x6041078955149a 0x743c0858b0546))) (q (q (w 0xb3c0088753000e 0x14e31086690ede 0x176373810d026d 0x11fc0f180c1013d) (w 0x1743bd84150a7e 0x25543d5820f022a 0x36c334876f059e 0x742a8889d0de6)) (q (w 0x21452a810a80bf 0x1054081853e80c3 0x1d4c02f80610ef6 0xb438e876f0022) (w 0x12fc00e80db0cd2 0x1743bd405f800e 0x121c08a820f008a 0x2934399843f12aa)))) (q (q (q (w 0xb438e805f00b2 0x7425f80db0cd2 0xb3c00380110ea6 0x1163bf80030ede) (w 0x2fa02cc1f50475 0x1c24039860f0066 0x66411e824b043e 0xee409489990662)) (q (w 0xb64074877d032e 0x174110877b041a 0x83c00187430302 0x45403480190232) (w 0xb438e843f12aa 0x18a433480530d52 0x12fc08980db0d86 0x1ccc52682cf0f02))) (q (q (w 0x443a9804500b2 0x4600e80070ede 0x1bcc06d865b0159 0x443b780070aa2) (w 0x78a003c01d0f02 0x1dbc1678011844a 0xa2003c01d000e 0x6606d864100ea)) (q (w 0x1e043c280c10a6d 0xc1c003401d8f06 0x3d42f28a8e8053 0x2a4c0a18a95001a) (w 0x198c3c1402d800e 0x243f9813f0546 0x15745498083005a 0x14c436d8007152a)))))) (q (q (q (q (q (w 0xce058800c805b 0x11600383b100a1 0xff420380950a7d 0x14ec1c9836101d6) (w 0x304252830f00ae 0x1b6c3c087830efe 0x13d448187d90a62 0xba4463405187c2)) (q (w 0x1c1a0871f09ce 0x160c255891880a7 0xdbc0588173080a 0x1d1c463800d0b86) (w 0x3b401d831d030e 0x8f40284059800e 0x17c202fc02d00bb 0x29bc41a84670b06))) (q (q (w 0x5ec1a0871f09ce 0x5342664061800e 0x13fc033c7fd07d2 0x12943bd8743061e) (w 0x1e0c3a9877f0182 0x36c32085310d66 0x14c034c4f50fb2 0x14e2ec809d047a)) (q (w 0x139c53785530bdd 0x5ec1a080af0e3e 0x17c0294075800e 0x14e003803b005a) (w 0x14c529806100e9 0x1cc0a64053805a 0x6541b382490d1a 0x1d0c187801700ae)))) (q (q (q (w 0x1e0c3a9877f0182 0x1f6406d86410f02 0xf8402fca5309ea 0x9b4327824c80c3) (w 0x1ff43898353099a 0x1d0c02680570a76 0x1dfc3bd83ff00d2 0x1b6c35987830ea6)) (q (w 0x207406d86410a62 0x1360148a5309ea 0x294c2ec8069813a 0x23c4030800711e2) (w 0x14e003802d00a6 0x1d7a03ac00300b9 0x127c257870100ce 0x14c4359852d09a2))) (q (q (w 0x240c3ec80db0c82 0x53202bc05709ea 0x18c11b84af07c6 0x1e343ae87a1081e) (w 0x190429886b300ae 0x13443c2405781b6 0x103c4ea83ce80cf 0x5ec45c844500ce)) (q (w 0x1c3c080570e86 0x19e3c7883c80af 0x1e04033800300ad 0x1c11e80ed00ea) (w 0xc9c0bd805e80af 0x15c1f082830656 0x17e0038053005a 0xcac193817b0099))))) (q (q (q (q (w 0x1c3c080570506 0xb6016805300be 0xca409584e91171 0x1d7a026c00711da) (w 0xb54003405389a2 0x17e19d800680af 0x1a033c339000d 0x62400340759526)) (q (w 0x1ee0c3800680ef 0x1a042c17b000d 0xc6c0034089863e 0x23619180068117) (w 0x1a047c327000d 0xd040034095864a 0x2661948006812f 0x1a01dc03b000d))) (q (q (w 0xc64003409f81da 0x28e19f80068143 0x1a052c31d000d 0x3d400340a791ea) (w 0x2b609580068153 0x1a057c02912c9 0x4cc00340bd825a 0x30e014883e817f)) (q (w 0x1a062c96b000d 0x4fc00340c7827a 0x32e35880068193 0x1a068c2eb000d) (w 0x51c00340d39136 0x3660a4800681ab 0x1a06fc151000d 0x16ac00340eb82a6)))) (q (q (q (w 0x3be54a800681db 0x1a07ac15b000d 0x584003410382ba 0x4360b480068217) (w 0x1a01ec03d000d 0x160c003410f9382 0x46654780068227 0x1a092c16d000d)) (q (w 0x1fcc00341278606 0x4ae37080068253 0x1a03ec07d000d 0x1ac00340838106) (w 0xae015800680d7 0x1a083c107000d 0x5f4003412d91da 0x9e0138006825f))) (q (q (w 0x1a000c001000d 0x60c0034131919a 0x1e02580068267 0x832014c0290085) (w 0x88450d40438222 0x9c02f820d0232 0x109c2a181848097 0x19c10681191036)) (q (w 0x1cca09bc12f004e 0x1714416849b090e 0x4dc06582ef08a2 0xb404a812f0096) (w 0x12cc20380908097 0x2461b7844d0806 0xd7a065c22102e9 0x86c46083a50122)))))))) (q (q (q (q (q (q (q (w 0x12e016804b0162 0xeec1108a1b0969 0x1d402f84e3041a 0x29e41af4091813e) (w 0x8840858543110e 0x22e42268067041a 0x254048809f00ea 0x1540374067804e)) (q (w 0x42e03a88b100df 0x19c08582090695 0x2543bf804b0122 0x372025c02d004e) (w 0x14fc043847f0406 0xd7c201844d080e 0x86c058817306de 0x1dfc033c02d0162))) (q (q (w 0x32c10d820d0fd2 0x21e01680270162 0x157c2ae80350e39 0x1e043a9877b0a9e) (w 0xd6c03a823d0182 0x240c06d86410fd2 0x1ec006808709ea 0x52c0528085013e)) (q (w 0x20f43ad4035805a 0x3942ae80730382 0x9c01a820d0952 0x36c320823d005a) (w 0x29404f807b001a 0x45a01ac0750296 0x247c25781c107c6 0x3043c087530ef6)))) (q (q (q (w 0x8f401a80db0c82 0x27c03d800d010e 0x1d40a580a5010a 0x53a01ac04b0efe) (w 0xf7423e83fb07ea 0x31405388b9066e 0x4bc49e80f900ae 0x284044809f005a)) (q (w 0x42025c075006a 0x86c3f48091858e 0x1d400482d70142 0xb401a804b0162) (w 0x227406085b28097 0x12c45c84450aa2 0x224163809f00ea 0x1bc3bf4035806a))) (q (q (w 0x23404c8085024a 0x35a025c0f5008a 0x2261a581ab034a 0x2244cd84e100d5) (w 0x8340538299045a 0x4b42cd80f9066e 0x1ae00380d90252 0x11fc35980230165)) (q (w 0x1c8a044c3d10a62 0x19043ac87890abe 0xac17380db0112 0xb5c06880550442) (w 0x22c06484ad001a 0x1ac0a5808500f6 0x3d40a1855b0096 0x11401a802d004e))))) (q (q (q (q (w 0x5141fb81848057 0xcdc10680430972 0x134096809901f2 0x32025c0270252) (w 0x52c19b805f00ce 0x32403d8077010a 0x1dfc01680350096 0x17c10640678056)) (q (w 0x9c3bf806700de 0x12c0648221010a 0x19e01680350056 0x126c1da847f006d) (w 0x1fa425d85310d66 0x4417380270fee 0xb1c00680870efe 0x19c068808d01a6))) (q (q (w 0x1ec06480550442 0x12c0a5808500ee 0xc0158035005a 0x1cc0e087528057) (w 0x13a446e8014805b 0x156c096812907f6 0x1d437c800701be 0x28402b88c6802b)) (q (w 0xc00a805c806b 0x23c04b8060806f 0x27200ac015006e 0x1d1a01bc5d908b6) (w 0x240c1e0404b8452 0x5405f805789ea 0x1a2030c02b015a 0x184047809714a6)))) (q (q (q (w 0x17640568015017e 0x240c00540158056 0x152c12c400b89ea 0x1443be801d0f0a) (w 0x20c27a87811206 0x23a00ec77f0006 0x20c00540518656 0x560158015003a)) (q (w 0x374024811f0125 0x72428e856f0942 0x1d4c52a8743002e 0x1acc06d86410efa) (w 0x25c36186a90a62 0x29543fe40178bb2 0x14c43598097002e 0x1d402e40178f06))) (q (q (w 0x14b413088a4803b 0x36c32081c100e6 0xaaa024c4f50fb2 0x1f4024405d8d0e) (w 0xc00e404980ba 0x64c25d80cc803b 0xb9c3ca802f0942 0xa8c0bb800d0102)) (q (w 0x35404680a901a6 0x5c36d86a90206 0x157403e85310d86 0x20c2ad83930aae) (w 0x3cc321402f8296 0x2a405e8177001a 0x1e0a006c07d002e 0xbc00687810092)))))) (q (q (q (q (q (w 0x7400a814b0056 0xdc005400d8006 0x13d4481823d00ea 0x2fa00ec00d0056) (w 0x12c046402f8e5a 0x7409580170152 0xac00a800d005e 0x54015802f0016)) (q (w 0x2e3bf8003001a 0x3601780ad017d 0x1a00ac73d02cd 0x6fc0e1814b00e6) (w 0x10c14e8234802f 0x15d408680ed041a 0xfec003401d80ea 0x1284222814b08fa))) (q (q (w 0x5c08a8393093a 0x1c1437e86410d42 0x1304218835508fe 0x15743be87850b6e) (w 0x9c00e85570ab6 0x1d4c015800b00ea 0x26c4ac40178efe 0x3403a800b002e)) (q (w 0x25c52a40178056 0x2ec2038469022e 0x20f41c9855d0a16 0x7611e8781094a) (w 0x17c0e4804f0085 0x1fe4011402f8bb2 0xb9c39980f312ba 0x88433581770fee)))) (q (q (q (w 0x34c19680a901a2 0xbc05e808f011a 0x1b403e80db0c82 0x1d4c3be801d004e) (w 0x1dfc00580170056 0x159c2b287d4803b 0x1a2416584850902 0x443c28595107a)) (q (w 0x13d43ec87810182 0x642b380c28047 0x8c34482cb04b2 0x30400887850e3a) (w 0x1df427a87d90f02 0x514456401980da 0x643a94023804e 0xac00b801d0016))) (q (q (w 0x2c03689590efe 0x76015877c8033 0x1fc002826b015d 0xe742ce8a8300f2) (w 0x743bd87810182 0x13d448180db0c82 0x1600b80190056 0x9ac36a80e101ed)) (q (w 0xe741e4854d0a52 0x1d544428a8309fe 0x240c002875b0eae 0xac29884f50d66) (w 0x5c00c800b0b16 0xb4430a40058bb2 0x44031807f00f2 0x19043c2877b0efa))))) (q (q (q (q (w 0x2e29886b301b6 0x1d4a00ec4490051 0x6401580050016 0x992002c77f002e) (w 0x1e0403c807f003a 0x19043c2877b0182 0x2e27a890301b6 0x31a002c0030009)) (q (w 0xa200bc20d0146 0x661ce852d0472 0x1d7a002c0010009 0x43c195857901c6) (w 0x100c23e8073022a 0x12ec0d180b906d2 0x4c408c803f152e 0x76097800508a2))) (q (q (w 0xb1c274803f0021 0x1400e812d0132 0x12943c04011808a 0x4a4460823d0726) (w 0x11400880090162 0x1d4308812e8023 0x252408286e4803b 0x83405b803f09ae)) (q (w 0x3bc07584510232 0x4a409680070df2 0x14056801d009a 0x146c25a401d8022) (w 0x14b4055402989b6 0xa0c1958095058e 0x1134014823d0f02 0x4a403a88b9000a)))) (q (q (q (w 0x740048011015a 0x40408480308057 0x143c2f98387071e 0xac08e89950172) (w 0xec23c846f08ea 0x1d445c844d0052 0x740048129015a 0x148a008c0050022)) (q (w 0x28ca00ec5e51532 0x740418337028a 0x156c077812d053a 0x1d4006800701b2) (w 0x11b405080fa800f 0xd7408980210bda 0x11d423d8471143e 0x27c4d981231066))) (q (q (w 0x176435b80948043 0x8403987530382 0x1400386c30c3e 0x4400380350022) (w 0x1baa010c0050076 0x10ac1d58411153a 0x2c41b781228053 0x1c0148021025e)) (q (w 0x15a010c0050022 0x1b92015c005000e 0xaa018c47d1396 0x1d6a010c0110042) (w 0xcac141402b80a6 0xde0038095006b 0x1f64091836100e1 0x24401b403f89ea))))))) (q (q (q (q (q (w 0x4400280070042 0x161c55286f0806f 0x10ac01c81010b3e 0x140088007006e) (w 0x28f2010c0210076 0xde45688b1045e 0x14003802100ad 0xbc3be40218022)) (q (w 0xa0a017c107011e 0xbc3a9404980a2 0x1b0c30f80210092 0xbe0088005000e) (w 0x5c19b80290061 0x3f400480f901e2 0xeac094812d0132 0x1e12004c005000e))) (q (q (w 0x11fc2478a4d07ce 0x10ac03285f309f6 0x1d4c005877c802f 0x240118221002e) (w 0x140038021005e 0x1d402c40078022 0xdbc020847c8013 0x37408a811b091e)) (q (w 0x46015875c8017 0x4bc05880090016 0x1c0a5800500f6 0x7a004c075047a) (w 0x1d445289b308e2 0x231c2e1802d013e 0xec0a580050e8e 0x1b0c30f8007014a)))) (q (q (q (w 0xfa00bc00900ea 0x187c0a581c100e6 0x5c00880750d86 0x1d411e80070012) (w 0x5e05888b28013 0x13ec08086930d01 0xf54552803906d2 0x5c097807b0052)) (q (w 0x1d400280090856 0x9f43994009800e 0x44c378847f091e 0x136c3a385ed0b6a) (w 0x1c9c2688724803f 0x157c08d80b50fde 0x1b0c30f81c101ba 0x4600f80150022))) (q (q (w 0x1543bd855f0e39 0x187c0e08073006e 0xe8447c40158d86 0x1a242b380e70596) (w 0x20f41e785af095e 0x1d7c3438755110a 0x4407480150eb6 0x1403d812f001e)) (q (w 0x29401d823d0296 0x227427a87d9000e 0x2a1c03a80090aa2 0x1d400484f51206) (w 0x9423e4009847a 0xb141be803d14ba 0x148c29380cf0882 0x11400280f50cca))))) (q (q (q (q (w 0x3bc13d86f90ab6 0x16643b28522801f 0x12b4007808302de 0x156c07780c90956) (w 0x10a007c07b000a 0x76c38e401f826a 0x46c28f87430ef6 0x1400f875301ba)) (q (w 0x1c03d80850296 0x136c289808d00be 0x2403d8005020e 0x2c090401f800e) (w 0x1b0c30f81c100e6 0x1d7429d83ca8017 0x2e29886db0016 0xa8c00580330071))) (q (q (w 0x1dc0a580050192 0x1c004800f00f6 0x214407f400b803e 0x99c134819d0336) (w 0x11c38480af0c56 0x34c10582d90022 0x37408f8013006a 0x18dc0a580050382)) (q (w 0x2c361861f0a62 0x7c3a18009001e 0x463a98007010a 0x4401380150ea5) (w 0x52c007801f0016 0xb12005c009000e 0x444093818d00b6 0x13c406a400f8266)))) (q (q (q (w 0x3c14e801d0a46 0x156c04181071532 0x274423e400f81de 0x48422f81a107f6) (w 0x26d400b87650cde 0x3bc007842b02de 0x1f4002855b0df2 0x1f44348120800b)) (q (w 0x14361861f005a 0x2c00480070296 0x1dec0238018800b 0x1a74543877d0f02) (w 0x3427a89030d86 0x187c06e81c1023e 0x1c0a587530d86 0x4001800b000a))) (w 0x36 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h107 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2460556 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z824 u96 96),(R (R Z2008 u111 111) u119 119),(R u63 (R u60 Z3269 60) 63)⟩,⟨Z310,Z1129,(R u60 Z2235 60),Z3635⟩,⟨Z486,(R u60 (R u27 Z1403 27) 60),(R u63 Z2392 63),Z3875⟩,⟨Z658,(R u98 Z1828 98),Z2794,(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z970,Z2040,Z3339⟩,⟨Z334,(R (R Z1181 u95 95) u119 119),(R Z2300 u61 61),Z3733⟩,⟨(R u27 Z529 27),(R Z1494 u95 95),Z2479,Z3908⟩,⟨Z701,Z1868,(R (R Z2910 u119 119) u128 128),Z4164⟩⟩,⟨⟨(R Z193 u66 66),Z1027,Z2060,Z3467⟩,⟨Z377,Z1227,Z2332,Z3786⟩,⟨Z612,Z1536,(R u60 (R u51 Z2656 51) 60),Z3945⟩,⟨Z748,Z1905,(R u60 Z2978 60),Z748⟩⟩,⟨⟨(R u65 Z239 65),(R Z1072 u81 81),(R u98 Z2151 98),Z3574⟩,⟨(R u1 Z421 1),(R u18 Z1308 18),Z2362,Z3830⟩,⟨Z634,Z1746,Z2756,Z4018⟩,⟨Z784,Z1958,(R Z3200 u61 61),Z784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),Z2013,Z3318⟩,⟨Z317,(R Z1151 u55 55),(R u107 Z2250 107),Z3644⟩,⟨Z495,Z1452,Z2435,Z3881⟩,⟨Z664,(R u98 Z1838 98),(R Z2805 u114 114),Z4105⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z986 18),Z2044,Z3392⟩,⟨Z341,Z1188,Z2309,Z3739⟩,⟨Z543,(R (R Z1499 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3917⟩,⟨Z716,Z1882,(R u57 Z2922 57),Z716⟩⟩,⟨⟨(R u1 Z207 1),Z1039,(R u57 Z2083 57),Z3496⟩,⟨Z388,(R u27 Z1236 27),Z2339,Z3801⟩,⟨Z616,(R Z1548 u96 96),Z2707,Z3952⟩,⟨Z752,(R u34 Z1916 34),(R u60 Z3085 60),Z752⟩⟩,⟨⟨Z275,(R u18 Z1082 18),(R u98 Z2160 98),Z3579⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),Z2367,Z3840⟩,⟨Z643,(R u107 Z1777 107),Z2767,Z4025⟩,⟨Z792,Z1971,(R (R Z3225 u125 125) u128 128),Z792⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u27 Z922 27),Z2017,Z3324⟩,⟨Z322,Z1156,(R u107 Z2258 107),Z3670⟩,⟨(R Z510 u66 66),(R Z1469 u61 61),Z2446,Z3885⟩,⟨Z668,Z1850,(R Z2881 u55 55),Z4124⟩⟩,⟨⟨Z139,(R u82 Z1007 82),Z2051,Z3432⟩,⟨Z345,Z1201,(R Z2324 u111 111),Z3756⟩,⟨(R u107 Z556 107),Z1508,(R (R (R u51 Z2615 51) u55 55) u59 59),Z3924⟩,⟨Z720,Z1892,(R (R (R u57 Z2935 57) u59 59) u61 61),Z720⟩⟩,⟨⟨(R u65 Z225 65),Z1051,(R u107 Z2103 107),Z3527⟩,⟨Z400,(R u57 (R u27 Z1251 27) 57),Z2344,Z3808⟩,⟨Z621,(R u63 (R u27 Z1571 27) 63),(R (R Z2726 u55 55) u61 61),Z3965⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1932 98),(R u60 (R Z3092 u59 59) 60),(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z288,Z1100,(R u123 (R u107 Z2204 107) 123),Z3594⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),Z2371,Z3860⟩,⟨Z648,(R (R Z1795 u97 97) u115 115),(R Z2778 u50 50),Z4053⟩,⟨Z807,(R Z1983 u55 55),(R Z3229 u128 128),Z807⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z949,Z2025,Z3331⟩,⟨Z330,(R (R Z1177 u95 95) u119 119),Z2281,Z3683⟩,⟨(R u27 Z515 27),Z1478,Z2460,Z3897⟩,⟨Z691,Z1856,Z2901,Z4136⟩⟩,⟨⟨Z184,(R u82 Z1011 82),Z2055,Z3458⟩,⟨Z349,Z1214,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨Z588,Z1532,Z2647,Z3931⟩,⟨Z724,(R Z1900 u97 97),(R u60 (R u57 Z2968 57) 60),Z724⟩⟩,⟨⟨(R u65 Z232 65),Z1064,(R u34 Z2125 34),Z3540⟩,⟨Z406,Z1288,Z2357,Z3817⟩,⟨Z630,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3972⟩,⟨Z778,(R u98 Z1943 98),Z3177,Z778⟩⟩,⟨⟨Z304,(R u82 Z1113 82),(R u123 (R u107 Z2212 107) 123),Z3613⟩,⟨(R u65 Z452 65),(R (R u27 Z1366 27) u59 59),Z2380,Z3866⟩,⟨Z653,(R u34 Z1810 34),Z2783,Z4061⟩,⟨Z814,Z1991,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z829 u96 96),(R (R Z2009 u111 111) u119 119),(R u63 (R u60 Z3270 60) 63)⟩,⟨Z314,Z1132,Z2236,Z3639⟩,⟨Z488,(R u60 (R u27 Z1404 27) 60),(R u63 Z2396 63),Z3876⟩,⟨Z659,(R u98 Z1829 98),(R Z2800 u114 114),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z972 18),Z2041,Z3341⟩,⟨Z335,Z1182,(R Z2301 u61 61),Z3735⟩,⟨(R Z534 u43 43),(R (R Z1495 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨Z710,(R Z1875 u33 33),(R Z2911 u128 128),Z710⟩⟩,⟨⟨Z194,Z1032,Z2063,Z3488⟩,⟨Z379,(R Z1229 u96 96),Z2333,Z3787⟩,⟨Z613,Z1545,Z2692,(R (R Z3946 u32 32) u96 96)⟩,⟨Z749,(R u34 Z1906 34),Z3010,Z749⟩⟩,⟨⟨Z244,(R Z1074 u81 81),(R u98 Z2152 98),Z3575⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2363,Z3833⟩,⟨Z637,(R u51 Z1752 51),Z2757,(R (R Z4019 u32 32) u96 96)⟩,⟨Z786,Z1962,(R Z3201 u61 61),Z786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z910 82),Z2014,Z3319⟩,⟨Z318,(R Z1153 u55 55),(R u107 Z2253 107),Z3647⟩,⟨Z497,Z1453,Z2436,Z3882⟩,⟨Z665,(R u98 Z1839 98),Z2859,Z4109⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z997 82),Z2045,Z3412⟩,⟨Z342,Z1189,Z2311,Z3741⟩,⟨(R u107 Z545 107),Z1500,(R (R Z2486 u111 111) u128 128),Z3918⟩,⟨Z717,Z1886,(R u57 Z2932 57),Z717⟩⟩,⟨⟨(R u1 Z211 1),Z1043,(R (R Z2086 u33 33) u43 43),Z3517⟩,⟨Z392,(R u57 (R u27 Z1239 27) 57),Z2341,Z3803⟩,⟨Z618,(R Z1552 u96 96),Z2710,Z3956⟩,⟨Z755,(R u34 Z1917 34),(R u60 Z3086 60),Z755⟩⟩,⟨⟨Z277,(R u18 Z1083 18),(R u98 Z2161 98),Z3589⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2368,Z3854⟩,⟨Z645,Z1779,Z2768,Z4029⟩,⟨Z795,(R Z1979 u55 55),(R (R Z3226 u125 125) u128 128),Z795⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u51 (R u27 Z926 27) 51),Z2019,Z3325⟩,⟨Z323,Z1158,Z2262,Z3675⟩,⟨(R Z511 u66 66),(R Z1470 u61 61),Z2456,Z3886⟩,⟨Z669,Z1852,(R Z2883 u55 55),Z4128⟩⟩,⟨⟨Z158,(R u82 Z1008 82),Z2052,Z3439⟩,⟨Z346,(R Z1204 u32 32),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z565,Z1509,(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z3925 u32 32) u96 96)⟩,⟨Z721,Z1893,(R (R (R u57 Z2938 57) u59 59) u61 61),Z721⟩⟩,⟨⟨(R u65 Z226 65),Z1053,(R (R Z2115 u97 97) u121 121),Z3536⟩,⟨Z401,(R u57 Z1254 57),Z2345,Z3810⟩,⟨Z622,(R u63 (R u27 Z1572 27) 63),Z2736,(R (R Z3966 u32 32) u96 96)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1936 98),(R u60 (R Z3093 u59 59) 60),(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z300,(R u82 Z1103 82),(R u123 (R u107 Z2206 107) 123),Z3595⟩,⟨(R u65 Z447 65),(R u27 Z1346 27),Z2374,Z3861⟩,⟨Z650,Z1799,(R Z2779 u50 50),Z4055⟩,⟨Z808,(R Z1984 u55 55),(R u63 Z3235 63),Z808⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z965 u81 81) u91 91) u115 115),Z2028,Z3333⟩,⟨Z331,(R Z1178 u119 119),Z2294,Z3684⟩,⟨(R u27 Z518 27),Z1479,Z2461,Z3902⟩,⟨Z692,Z1862,(R (R Z2906 u119 119) u128 128),Z4137⟩⟩,⟨⟨Z185,(R u82 Z1012 82),Z2056,Z3462⟩,⟨Z353,Z1215,Z2329,Z3763⟩,⟨Z590,Z1533,(R u60 (R u51 Z2652 51) 60),Z3935⟩,⟨Z729,(R Z1901 u97 97),(R u60 (R u57 Z2969 57) 60),Z729⟩⟩,⟨⟨(R u65 Z233 65),Z1065,(R u34 Z2135 34),Z3543⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),Z2358,Z3826⟩,⟨Z631,(R u98 Z1736 98),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3976⟩,⟨Z779,(R u98 Z1944 98),Z3194,Z779⟩⟩,⟨⟨Z307,(R u82 Z1115 82),(R u123 (R u107 Z2216 107) 123),Z3620⟩,⟨Z455,(R (R u27 Z1367 27) u59 59),Z2381,Z3868⟩,⟨Z654,(R u34 Z1812 34),Z2787,(R (R Z4067 u32 32) u96 96)⟩,⟨Z816,Z1997,(R u63 (R u60 Z3265 60) 63),Z816⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨Z315,Z1135,(R u60 Z2240 60),Z3641⟩,⟨Z489,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u63 Z2398 63),Z3879⟩,⟨Z660,(R u98 Z1836 98),(R Z2802 u114 114),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z983 18),Z2042,Z3384⟩,⟨Z336,Z1185,(R Z2302 u61 61),Z3737⟩,⟨Z539,(R (R Z1496 u95 95) u125 125),(R Z2483 u111 111),Z3913⟩,⟨Z713,Z1880,(R u57 Z2920 57),Z713⟩⟩,⟨⟨(R u1 Z205 1),Z1037,Z2064,Z3489⟩,⟨Z384,(R Z1234 u96 96),Z2336,Z3789⟩,⟨Z614,Z1546,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3949⟩,⟨Z750,(R u34 Z1910 34),(R (R (R Z3013 u114 114) u121 121) u124 124),Z750⟩⟩,⟨⟨Z261,(R u18 Z1077 18),(R u98 Z2154 98),Z3577⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),Z2364,Z3835⟩,⟨Z638,(R u51 Z1765 51),Z2761,Z4022⟩,⟨Z788,Z1965,Z3223,Z788⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2015,Z3320⟩,⟨Z319,(R Z1154 u55 55),(R u107 Z2254 107),Z3651⟩,⟨Z498,Z1455,Z2437,Z3883⟩,⟨Z666,(R u98 Z1840 98),Z2872,Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z999 82),Z2046,Z3427⟩,⟨Z343,Z1192,Z2320,Z3745⟩,⟨(R u107 Z547 107),Z1506,(R u57 (R u51 Z2499 51) 57),Z3919⟩,⟨Z718,Z1887,(R (R (R u57 Z2933 57) u59 59) u61 61),Z718⟩⟩,⟨⟨(R u1 Z212 1),(R Z1044 u17 17),(R u107 Z2091 107),Z3524⟩,⟨Z395,(R u57 Z1242 57),Z2342,Z3805⟩,⟨Z619,(R u63 (R u27 Z1566 27) 63),(R (R Z2721 u55 55) u61 61),Z3960⟩,⟨(R Z772 u111 111),(R u34 Z1922 34),(R u60 Z3087 60),(R Z772 u111 111)⟩⟩,⟨⟨Z282,(R u18 Z1089 18),(R u98 Z2163 98),Z3591⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),Z2369,Z3858⟩,⟨Z646,(R u107 Z1781 107),(R Z2774 u50 50),Z4033⟩,⟨Z804,(R Z1981 u55 55),(R (R Z3227 u125 125) u128 128),Z804⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u51 (R u27 Z935 27) 51),Z2020,Z3327⟩,⟨Z328,Z1161,Z2267,Z3680⟩,⟨Z512,(R Z1471 u61 61),Z2458,Z3895⟩,⟨Z670,Z1854,(R Z2884 u55 55),Z4129⟩⟩,⟨⟨Z172,(R u82 Z1009 82),Z2053,Z3445⟩,⟨Z347,Z1211,(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨Z567,Z1510,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3928⟩,⟨Z722,Z1894,Z2965,Z722⟩⟩,⟨⟨(R u65 Z227 65),Z1057,Z2117,Z3538⟩,⟨Z403,Z1267,Z2354,Z3813⟩,⟨Z627,(R u63 Z1573 63),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3969⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1937 98),(R u60 (R Z3094 u59 59) 60),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z302,(R u82 Z1107 82),(R u123 (R u107 Z2210 107) 123),Z3596⟩,⟨(R u65 Z449 65),(R (R u27 Z1363 27) u59 59),Z2375,Z3863⟩,⟨Z651,(R u34 Z1801 34),Z2781,Z4056⟩,⟨Z810,Z1985,(R u63 Z3236 63),Z810⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z967 u81 81) u91 91) u115 115),Z2031,Z3335⟩,⟨Z332,(R (R Z1179 u95 95) u119 119),(R Z2297 u61 61),Z3686⟩,⟨(R u27 Z520 27),Z1481,Z2474,(R (R Z3903 u32 32) u96 96)⟩,⟨Z695,Z1866,(R (R Z2907 u119 119) u128 128),Z4140⟩⟩,⟨⟨Z186,Z1023,Z2057,Z3464⟩,⟨Z356,Z1218,Z2330,Z3764⟩,⟨Z593,Z1534,(R u51 Z2653 51),Z3939⟩,⟨Z735,(R Z1903 u97 97),(R u57 Z2971 57),Z735⟩⟩,⟨⟨(R u65 Z237 65),Z1069,(R u98 Z2145 98),Z3546⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2359,Z3828⟩,⟨Z632,(R u98 Z1739 98),Z2753,Z3977⟩,⟨Z781,(R u98 Z1948 98),(R Z3198 u61 61),Z781⟩⟩,⟨⟨Z308,(R u82 Z1119 82),(R (R u107 Z2218 107) u111 111),Z3632⟩,⟨Z460,Z1394,(R u63 Z2385 63),Z3873⟩,⟨Z656,(R u98 Z1826 98),Z2788,(R (R Z4069 u32 32) u96 96)⟩,⟨Z818,(R (R Z2005 u111 111) u119 119),(R u63 Z3266 63),Z818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),Z2011,Z3317⟩,⟨Z316,Z1141,(R u60 Z2242 60),Z3642⟩,⟨Z492,Z1447,(R u63 Z2402 63),Z3880⟩,⟨Z663,(R u98 Z1837 98),(R Z2804 u114 114),Z4104⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z985 18),Z2043,Z3385⟩,⟨Z340,Z1186,Z2307,Z3738⟩,⟨(R u107 Z542 107),(R (R Z1497 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3914⟩,⟨Z715,Z1881,(R u57 Z2921 57),Z715⟩⟩,⟨⟨(R u1 Z206 1),Z1038,(R u57 Z2070 57),Z3495⟩,⟨Z387,Z1235,Z2338,Z3791⟩,⟨Z615,(R Z1547 u96 96),Z2700,Z3951⟩,⟨Z751,(R u34 Z1911 34),(R (R (R Z3015 u114 114) u121 121) u124 124),Z751⟩⟩,⟨⟨Z262,(R u18 Z1081 18),(R u98 Z2157 98),Z3578⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),Z2365,Z3837⟩,⟨Z639,(R (R Z1768 u33 33) u43 43),Z2762,Z4024⟩,⟨Z790,Z1969,(R (R Z3224 u125 125) u128 128),Z790⟩⟩⟩,⟨⟨⟨Z88,Z917,Z2016,Z3321⟩,⟨Z320,(R Z1155 u55 55),(R u107 Z2256 107),Z3661⟩,⟨(R Z509 u66 66),Z1464,Z2439,Z3884⟩,⟨Z667,(R u98 Z1841 98),(R Z2880 u55 55),Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1000 82),Z2047,Z3428⟩,⟨Z344,Z1198,(R (R Z2323 u111 111) u125 125),Z3747⟩,⟨(R u107 Z551 107),Z1507,(R u51 Z2598 51),Z3922⟩,⟨Z719,Z1888,(R (R (R u57 Z2934 57) u59 59) u61 61),Z719⟩⟩,⟨⟨(R u1 Z213 1),(R Z1048 u17 17),(R u107 Z2094 107),Z3525⟩,⟨Z399,(R u57 (R u27 Z1248 27) 57),Z2343,Z3806⟩,⟨Z620,(R u63 Z1569 63),(R (R Z2722 u55 55) u61 61),Z3963⟩,⟨(R (R Z773 u95 95) u111 111),Z1929,(R u60 Z3091 60),(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z287,(R u18 Z1094 18),(R u123 (R u107 Z2199 107) 123),Z3593⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),Z2370,Z3859⟩,⟨Z647,(R u107 Z1790 107),(R Z2776 u50 50),(R (R Z4050 u32 32) u96 96)⟩,⟨Z805,(R Z1982 u55 55),(R Z3228 u125 125),Z805⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u51 (R u27 Z937 27) 51),Z2021,Z3328⟩,⟨Z329,Z1167,Z2276,Z3682⟩,⟨Z513,(R Z1473 u61 61),Z2459,Z3896⟩,⟨Z671,Z1855,Z2898,Z4132⟩⟩,⟨⟨Z176,(R u82 Z1010 82),Z2054,Z3451⟩,⟨Z348,Z1212,(R Z2327 u125 125),Z3760⟩,⟨Z575,(R Z1522 u32 32),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3930⟩,⟨Z723,Z1898,(R u60 (R u57 Z2966 57) 60),Z723⟩⟩,⟨⟨(R u65 Z231 65),Z1063,(R u34 Z2119 34),Z3539⟩,⟨Z405,(R (R (R Z1285 u81 81) u91 91) u121 121),Z2356,Z3816⟩,⟨Z628,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3971⟩,⟨Z777,(R u98 Z1942 98),(R u60 (R Z3096 u59 59) 60),Z777⟩⟩,⟨⟨Z303,(R u82 Z1109 82),(R u107 Z2211 107),Z3598⟩,⟨(R u65 Z450 65),(R (R u27 Z1364 27) u59 59),Z2377,Z3864⟩,⟨Z652,(R u34 Z1802 34),Z2782,Z4060⟩,⟨Z812,Z1988,(R u63 Z3246 63),Z812⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z969 u81 81) u91 91) u115 115),Z2039,Z3337⟩,⟨Z333,(R (R Z1180 u95 95) u119 119),(R Z2299 u61 61),Z3697⟩,⟨(R u27 Z524 27),Z1490,Z2476,Z3906⟩,⟨Z700,Z1867,(R (R Z2909 u119 119) u128 128),Z4158⟩⟩,⟨⟨(R Z190 u66 66),Z1025,Z2058,Z3465⟩,⟨Z374,Z1224,Z2331,Z3784⟩,⟨Z606,Z1535,(R u60 (R u51 Z2655 51) 60),Z3940⟩,⟨Z747,(R Z1904 u97 97),(R u57 Z2972 57),Z747⟩⟩,⟨⟨(R u65 Z238 65),(R Z1070 u81 81),(R u98 Z2148 98),Z3572⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),Z2361,Z3829⟩,⟨Z633,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,Z3980⟩,⟨Z782,Z1955,(R Z3199 u61 61),Z782⟩⟩,⟨⟨Z309,(R u82 Z1120 82),Z2223,Z3633⟩,⟨(R Z483 u2 2),(R u60 (R u27 Z1398 27) 60),(R u63 Z2390 63),Z3874⟩,⟨Z657,(R u98 Z1827 98),Z2793,(R (R Z4070 u32 32) u96 96)⟩,⟨Z821,(R Z2006 u111 111),(R u63 Z3267 63),Z821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
