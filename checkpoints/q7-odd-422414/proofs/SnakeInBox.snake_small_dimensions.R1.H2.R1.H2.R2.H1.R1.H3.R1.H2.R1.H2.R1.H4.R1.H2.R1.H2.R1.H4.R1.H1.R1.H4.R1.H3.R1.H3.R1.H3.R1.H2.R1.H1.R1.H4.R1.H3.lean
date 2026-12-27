import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14631067738) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893785) (lf 118211393151111) (lf 9298226494919463764140)) (node (node (lf 17043571204107) (lf 1687653) (lf 17043571204107) (lf 17043571204107)) (lf 129204227498123) (lf 16175079629) (lf 3449251)) (node (lf 47830836371463) (lf 12685058197) (lf 123709622509781) (lf 3359063)) (node (lf 102815008776331) (lf 33539064504349) (lf 9298154428528259072156) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (lf 1368227) (lf 1908937) (lf 8389566517)) (node (node (lf 927828394254614662) (lf 123159932829786) (lf 927828394254614662) (lf 927828394254614662)) (lf 15906218125) (lf 118211795902611) (lf 3473695)) (node (lf 118209782145159) (lf 35737953558581) (lf 9150593986187843240136) (lf 3514795)) (node (lf 121508719730837) (lf 106115557138589) (lf 128658163130530) (lf 15704719384))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 1053962173398221003) (lf 136905641238745)) (node (node (lf 5570224147) (lf 1884389) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 14564368533) (lf 3359031)) (node (lf 101715094446217) (lf 136902151184567) (lf 120960977617050) (lf 3342709)) (node (lf 87421577519247) (lf 105565600006302) (lf 1908841) (lf 15704752156))) (node (node (node (lf 11476885643) (lf 15705047104) (lf 11476885643) (lf 11476885643)) (lf 12416524455) (lf 15906611405) (lf 139104664527037)) (node (node (lf 117108257235091) (lf 16644964472) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 972895731106496662) (lf 3440961)) (node (lf 32437673615371) (lf 33539064487979) (lf 139103322218715) (lf 85771570872336)) (node (lf 35736342732825) (lf 630857) (lf 1062978719843958954) (lf 15436333086)))) (node (node (node (node (lf 1204363) (lf 1884195) (lf 1204363) (lf 1204363)) (lf 123708011454621) (lf 1035941177416278150) (lf 16175177905)) (node (node (lf 2080497671) (lf 1966286) (lf 2080497671) (lf 2080497671)) (lf 7315234859) (lf 15101141137) (lf 3383707)) (node (lf 100615582834835) (lf 31339772796967) (lf 136904298930391) (lf 3539287)) (node (lf 6862900449933387776138) (lf 68723570860061) (lf 193520556802136) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 368681) (lf 15638012041) (lf 136905641074869)) (node (node (lf 79724190736521) (lf 15705260122) (lf 79724190736521) (lf 79724190736521)) (lf 401447) (lf 981902380739747986) (lf 3195173)) (node (lf 7896026205551422750854) (lf 66524816023607) (lf 51133398278171) (lf 3309923)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 958565) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 15704997946) (lf 900812294652502150) (lf 900812294652502150)) (lf 127004935774343) (lf 1679437) (lf 136905574121688)) (node (node (lf 10403094675) (lf 1966309) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 9003002018649834406036) (lf 3522871)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 1810525) (lf 3449251)) (node (lf 1318945) (lf 1441187618913386528) (lf 132506789404841) (lf 10603487262))) (node (node (node (lf 1155085) (lf 1687619) (lf 1155085) (lf 1155085)) (lf 11879653513) (lf 13893165199) (lf 139104597409980)) (node (lf 117110136348821) (lf 837769598262853778) (lf 118211594469526) (lf 3547567)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 139103053766861) (lf 102264245534736)) (node (lf 53330676293661) (lf 1876169) (lf 68726792233005) (lf 138549069316126)))) (node (node (node (node (lf 1105927) (lf 1966115) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 4899528713) (lf 203417436569682)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 11879686315) (lf 1008919579920498832) (lf 3522833)) (node (lf 118208171548823) (lf 1396146674501828630) (lf 136903762043033) (lf 3490139)) (node (lf 8043618172539877081226) (lf 68723570810909) (lf 1585320401323098144) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 15704965174) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 129206509478091) (lf 1117027413064843444)) (node (node (lf 11879456909) (lf 15033213024) (lf 11879456909) (lf 11879456909)) (lf 319503) (lf 7852433491) (lf 3326245)) (node (lf 84628054252200188107210760) (lf 66524816023605) (lf 1558296054712582170) (lf 3342701)) (node (lf 1302559) (lf 9298023808194401697964) (lf 2007269) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 12249124504285601153036) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 1080969475564863656) (lf 1540279456911474710) (lf 3391803)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 53332555816989) (lf 3219847)) (node (lf 53328528793629) (lf 12953526449) (lf 136905372803241) (lf 105563719991326))) (node (node (node (lf 95118293049483) (lf 1884227) (lf 95118293049483) (lf 95118293049483)) (lf 15637749897) (lf 16174932173) (lf 3162371)) (node (lf 17044108140563) (lf 4094074901) (lf 53332287348809) (lf 3293509)) (node (lf 120407194837147) (lf 12685107355) (lf 123709890928797) (lf 117657408552976)) (node (lf 53330676293649) (lf 125358554317000) (lf 132507057873069) (lf 12483584058)))) (node (node (node (node (lf 2617368583) (lf 16912449571) (lf 2617368583) (lf 2617368583)) (lf 319523) (lf 14564270279) (lf 2007157)) (node (node (lf 711647915559436422) (lf 15705227350) (lf 711647915559436422) (lf 711647915559436422)) (lf 11879686285) (lf 5839167571) (lf 3244315)) (node (lf 118208171532435) (lf 12416639127) (lf 136904298930377) (lf 3375457)) (node (lf 86322065875085) (lf 139100906021045) (lf 1859683) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 1482925) (lf 129207314800843) (lf 1693419988130267224)) (node (node (lf 1204243) (lf 16107962464) (lf 1204243) (lf 1204243)) (lf 4362477609) (lf 16443416787) (lf 3440943)) (node (lf 101715631349911) (lf 94300641436780481642561560) (lf 121510733373595) (lf 3391859)) (node (lf 1288047087694561294) (lf 1581215) (lf 127558852821158) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 123158187999296) (lf 13624254603) (lf 13624254603)) (lf 3825541129) (lf 13758980237) (lf 1711436585663037500)) (node (node (lf 7748434236364146507923) (lf 16913318012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 119311441748119) (lf 3522875)) (node (lf 50029859676187) (lf 9150449853405433594024) (lf 68725987057693) (lf 3506557)) (node (lf 35736342749201) (lf 581699) (lf 130307900334283) (lf 119857371365406))) (node (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 3959775243) (lf 13893181585) (lf 3293443)) (node (lf 30238650327059) (lf 16443154611) (lf 66526426882073) (lf 3342667)) (node (lf 120407060603019) (lf 35738222026805) (lf 139103053717661) (lf 15436218384)) (node (lf 88521357598865) (lf 127007486189767) (lf 139104396091597) (lf 1687587))))) (node (node (node (node (node (lf 1138823) (lf 15033172003) (lf 1138823) (lf 1138823)) (lf 123705863938201) (lf 127007486173319) (lf 9298240007367613317292)) (node (node (lf 17043571204103) (lf 1876174) (lf 17043571204103) (lf 17043571204103)) (lf 837764100167843978) (lf 15101173905) (lf 3482023)) (node (lf 47832447049751) (lf 16443220149) (lf 136903762043093) (lf 3408215)) (node (lf 120407194820747) (lf 68723570860085) (lf 9298167940976408625308) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 13825916982) (lf 11208302727) (lf 11208302727)) (lf 1400995) (lf 1646729) (lf 112434676557187076642734132)) (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 120410819158163) (lf 3490079)) (node (lf 6715326495144419672198) (lf 66524279136309) (lf 8265118743802991411352) (lf 3539297)) (node (lf 121508719730829) (lf 139101174472885) (lf 827491) (lf 16107372568))) (node (node (node (lf 110512261177481) (lf 123157785346106) (lf 110512261177481) (lf 110512261177481)) (lf 3691323431) (lf 981897982156300426) (lf 136905641238713)) (node (node (lf 3422773267) (lf 1917029) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 16443482325) (lf 3408183)) (node (lf 119309428007061) (lf 101717107875993) (lf 120960977551514) (lf 3252619)) (node (lf 10671579287) (lf 1581121) (lf 1621353596925313064) (lf 16107405340))) (node (node (node (lf 13624369291) (lf 16107700288) (lf 13624369291) (lf 13624369291)) (lf 11342766217) (lf 14832738445) (lf 139104664395965)) (node (node (lf 117108525670547) (lf 16913399932) (lf 117108525670547) (lf 117108525670547)) (lf 837769598330101922) (lf 118761685926038) (lf 3473729)) (node (lf 50029859659787) (lf 33539064422427) (lf 123709890977949) (lf 86871082516496)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 129758144315562) (lf 15704768542)))) (node (node (node (node (lf 1335435) (lf 1884323) (lf 1335435) (lf 1335435)) (lf 106113677861009) (lf 1035945575462789254) (lf 16175145137)) (node (node (lf 87420906365067) (lf 16644685944) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 16174882961) (lf 3211529)) (node (lf 118207768879251) (lf 31339772698647) (lf 123709622509721) (lf 3359067)) (node (lf 8043618172539944263826) (lf 68723839311925) (lf 1585320401323098144) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 1663051) (lf 139104664330421)) (node (node (lf 9731956877) (lf 16107913306) (lf 9731956877) (lf 9731956877)) (lf 401423) (lf 117661972979858) (lf 3227941)) (node (lf 1253401) (lf 31339772715033) (lf 51133398212635) (lf 3342691)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1876195) (lf 10940022812))) (node (node (node (lf 1138699) (lf 16107651130) (lf 1138699) (lf 1138699)) (lf 127005875298439) (lf 6241755211) (lf 136905574121656)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 1761367) (lf 3211577)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 53332555817045) (lf 3506553)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 136904835915977) (lf 10940039198))) (node (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 15637815465) (lf 113813078204559) (lf 139104597278908)) (node (lf 954862087250813074) (lf 7852171315) (lf 1777753) (lf 3178821)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 121510733389981) (lf 105562780467216)) (node (lf 35736342700049) (lf 1745101) (lf 1639370194458083372) (lf 12214255651)))) (node (node (node (node (lf 1006706695) (lf 1966243) (lf 1006706695) (lf 1006706695)) (lf 8265006124671624773776) (lf 7047159881) (lf 203417436569650)) (node (node (lf 113810124972175) (lf 14362124374) (lf 113810124972175) (lf 113810124972175)) (lf 12684992683) (lf 1080977173958426768) (lf 3178773)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 136904298930389) (lf 3539291)) (node (lf 1286173) (lf 68723570745373) (lf 15101305049) (lf 13825671192))) (node (node (node (lf 7305658333200028598407) (lf 16107618358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417385) (lf 113813212455051) (lf 1135041811574325428)) (node (node (lf 11879456905) (lf 15369764960) (lf 11879456905) (lf 11879456905)) (lf 1360113478563840014) (lf 7852433429) (lf 3408169)) (node (lf 84122774184073) (lf 66524816023593) (lf 1558295504352788506) (lf 3285391)) (node (lf 18144022454295) (lf 9298023808193998979228) (lf 128108608643271) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 13825998912) (lf 5033385995) (lf 5033385995)) (lf 3825541159) (lf 1679563) (lf 2072701)) (node (node (lf 14161207443) (lf 1917158) (lf 14161207443) (lf 14161207443)) (lf 1080961228892078224) (lf 1540279456911376406) (lf 3440955)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 68725718605853) (lf 3375485)) (node (lf 18144022437905) (lf 12953526433) (lf 8855486620552901755048) (lf 10603749406))) (node (node (node (lf 112710479093899) (lf 1916995) (lf 112710479093899) (lf 112710479093899)) (lf 8560118009301034123400) (lf 13893214353) (lf 3187075)) (node (lf 30238650343447) (lf 7852236853) (lf 66526963769431) (lf 3342661)) (node (lf 102814874558611) (lf 12550758555) (lf 139103322218701) (lf 119856431841296)) (node (lf 88521357631641) (lf 1630279) (lf 139104127639757) (lf 12885426211)))) (node (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 352291) (lf 15638012103) (lf 8389599349)) (node (node (lf 927820697673220230) (lf 16107880534) (lf 927820697673220230) (lf 927820697673220230)) (lf 15906250925) (lf 6107619411) (lf 3359007)) (node (lf 118209782145171) (lf 12282290327) (lf 123709622395033) (lf 3408225)) (node (lf 103914386186389) (lf 103916399599773) (lf 1594329250314862626) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 1876141) (lf 120410416439435) (lf 1693419988130267192)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 4362477585) (lf 14295916693) (lf 3457327)) (node (lf 101715094462601) (lf 101717107974297) (lf 120410684874907) (lf 3424627)) (node (lf 1288046537603203086) (lf 1532087) (lf 1044962122311188646) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 12885729344) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 1810637) (lf 1711436585662906428)) (node (node (lf 1220629) (lf 1966314) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 119311441649815) (lf 3350935)) (node (lf 50031738724379) (lf 9150449853405433594008) (lf 105181121531399715324264476) (lf 3539325)) (node (lf 53328528793617) (lf 614467) (lf 130307900334251) (lf 123155906297886))) (node (node (node (lf 918828891648401546) (lf 14362984534) (lf 918828891648401546) (lf 918828891648401546)) (lf 10994520700901422022666) (lf 16175079631) (lf 3326211)) (node (lf 47830836371475) (lf 12685090997) (lf 66526963769429) (lf 3375437)) (node (lf 120409073885339) (lf 35738222026797) (lf 139103053652125) (lf 15704653840)) (node (lf 123705863954585) (lf 127008023060679) (lf 139104396091565) (lf 1687715))))) (node (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 127008023044231) (lf 16175177961)) (node (node (lf 2080514063) (lf 1884366) (lf 2080514063) (lf 2080514063)) (lf 1053944578930204834) (lf 16174915729) (lf 3514795)) (node (lf 47832446984199) (lf 9002857885867424759956) (lf 119311441764505) (lf 3424599)) (node (lf 120409073868947) (lf 33539064438813) (lf 1843297) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 1466531) (lf 15638143177) (lf 139104933028053)) (node (node (lf 10035244966473436872716) (lf 15369715802) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 3288686631) (lf 120410953375891) (lf 3522847)) (node (lf 7895918115861830975622) (lf 35737953558569) (lf 9150593986187708924056) (lf 3162467)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 860261) (lf 136349643374616))) (node (node (node (lf 110512261243017) (lf 15369453626) (lf 110512261243017) (lf 110512261243017)) (lf 3691307015) (lf 1053955576194228362) (lf 136905641107641)) (node (node (lf 5570453523) (lf 1917157) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 14832803989) (lf 3424567)) (node (lf 119309428072601) (lf 136901614297257) (lf 990912328639266970) (lf 3375481)) (node (lf 10671546511) (lf 1441187618913452080) (lf 136905372803303) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 136352327729216) (lf 13624500363) (lf 13624500363)) (lf 15637749927) (lf 15906480269) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 819754100241744018) (lf 972895731106496662) (lf 3506497)) (node (lf 50031738740763) (lf 32439015923739) (lf 139103053766869) (lf 10939924496)) (node (lf 35736342732817) (lf 1679561) (lf 129207784521898) (lf 16107421726)))) (node (node (node (node (lf 1335443) (lf 1916963) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 1646665) (lf 132506990739632)) (node (node (lf 113809185431691) (lf 16913121404) (lf 113809185431691) (lf 113809185431691)) (lf 7315267629) (lf 16175079569) (lf 3457297)) (node (lf 87421443301511) (lf 30239992635415) (lf 136903762043081) (lf 3391835)) (node (lf 8043618172539944263818) (lf 68723839311917) (lf 193520556802080) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 1486229663507824650) (lf 1135043461982748884)) (node (node (lf 9731956873) (lf 136354072559706) (lf 9731956873) (lf 9731956873)) (lf 352295) (lf 119860996235410) (lf 3260709)) (node (lf 48932092911641) (lf 66524279136297) (lf 1558296054712647754) (lf 3342697)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1908965) (lf 100066027552796))) (node (node (node (lf 1812045835) (lf 136351925076026) (lf 1812045835) (lf 1812045835)) (lf 819747502366670982) (lf 7315497035) (lf 136905573990584)) (node (node (lf 14161191059) (lf 16644874360) (lf 14161191059) (lf 14161191059)) (lf 132504104607889) (lf 48934106587159) (lf 3277113)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 53332555817037) (lf 3539321)) (node (lf 18144022470673) (lf 12953559225) (lf 136904835915945) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 14630469699) (lf 86321394720907) (lf 86321394720907)) (lf 12416524425) (lf 113813011087502) (lf 139104060407996)) (node (lf 954862087519248530) (lf 4094107701) (lf 53332287348821) (lf 3227973)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 139103053766813) (lf 9664225296)) (node (lf 53328528744465) (lf 1876173) (lf 139104396091627) (lf 12215148598)))) (node (node (node (node (lf 1543577607) (lf 16643981347) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624741008) (lf 7047028745) (lf 203417436438578)) (node (node (lf 113810124955787) (lf 15369683030) (lf 113810124955787) (lf 113810124955787)) (lf 15906218155) (lf 1080987069563076752) (lf 3277077)) (node (lf 118207768879239) (lf 1396146124410372118) (lf 123709622493337) (lf 3244381)) (node (lf 51131384569877) (lf 106115557187741) (lf 15101304993) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 1482921) (lf 129207314784459) (lf 2039929)) (node (node (lf 11879587985) (lf 15436873824) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 14564368595) (lf 3309867)) (node (lf 101715094462613) (lf 66524816023577) (lf 121510733439179) (lf 3482023)) (node (lf 1288047087694594070) (lf 1581243) (lf 127008828350631) (lf 13825703964))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 3288670217) (lf 14832738507) (lf 68727329235005)) (node (node (lf 12013756563) (lf 1966310) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 1540278906820018198) (lf 3473723)) (node (lf 1269787) (lf 136901614182553) (lf 68725987057749) (lf 3391869)) (node (lf 35736342749209) (lf 12953460897) (lf 9150634525732254580904) (lf 13825720350))) (node (node (node (lf 95118293082253) (lf 1966147) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 15101190345) (lf 3195139)) (node (lf 47830836387863) (lf 12416622771) (lf 53332287348761) (lf 3211591)) (node (lf 120407060603027) (lf 846779546229620890) (lf 123709890863261) (lf 123154966773776)) (node (lf 88521357631633) (lf 1468213065706651654) (lf 139104127639725) (lf 12886237248)))) (node (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 417827) (lf 13490512009) (lf 8121131061)) (node (node (lf 927828394321764490) (lf 136353804124246) (lf 927828394321764490) (lf 927828394321764490)) (lf 12684992653) (lf 102157552558725185994768402) (lf 3408159)) (node (lf 118208171532423) (lf 828762948696850582) (lf 136904298930329) (lf 3440993)) (node (lf 103914386186381) (lf 139100906021037) (lf 1053968771944571042) (lf 15369175064))) (node (node (node (lf 110511187370119) (lf 13825949754) (lf 110511187370119) (lf 110511187370119)) (lf 1876149) (lf 129206509461643) (lf 1693419988130136120)) (node (node (lf 3422724115) (lf 138553498501216) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 14832836821) (lf 3522863)) (node (lf 119307280507017) (lf 136901614297269) (lf 120960977617098) (lf 3506547)) (node (lf 10805829787) (lf 1532063) (lf 127558852591782) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 15369502784) (lf 11476787339) (lf 11476787339)) (lf 89464347826477860678582280) (lf 1941709) (lf 1711436585126035516)) (node (node (lf 10182981059645553156114) (lf 16644915320) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3691405331) (lf 118211661586583) (lf 3375425)) (node (lf 32437673615379) (lf 9150449853405433495704) (lf 123709890978005) (lf 3383707)) (node (lf 53330676293663) (lf 680003) (lf 129758144512202) (lf 10604027934))) (node (node (node (lf 918828892453707914) (lf 14631419994) (lf 918828892453707914) (lf 918828892453707914)) (lf 102815948431499) (lf 15101190289) (lf 3350935)) (node (lf 47832446984211) (lf 12416622741) (lf 66526963769417) (lf 3162451)) (node (lf 102815008776339) (lf 35738222026781) (lf 9298167940976811344076) (lf 16107307024)) (node (lf 123705863954577) (lf 118210990497927) (lf 132507057627309) (lf 14362001443))))) (node (node (node (node (node (lf 1335431) (lf 1876131) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 963883583378350214) (lf 132507057856689)) (node (node (lf 2080497675) (lf 1917134) (lf 2080497675) (lf 2080497675)) (lf 1417261) (lf 16175079625) (lf 3547567)) (node (lf 87421443301523) (lf 1499191) (lf 123709622509769) (lf 3490135)) (node (lf 120409073868939) (lf 68723570860077) (lf 53332555800609) (lf 10200834072))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 1859747) (lf 14564270217) (lf 139104933028021)) (node (node (lf 10035244966473436872712) (lf 15436824666) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 401451) (lf 119861130461395) (lf 3178789)) (node (lf 7896026202252887867526) (lf 35737953558553) (lf 1794139) (lf 3260771)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 893029) (lf 138548666662936))) (node (node (node (lf 900812294115631238) (lf 15436562490) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875314855) (lf 1053962173263995018) (lf 136904835801273)) (node (node (lf 10134659219) (lf 1966181) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 16443416725) (lf 3506487)) (node (lf 119309428007049) (lf 136901614297241) (lf 120410617757850) (lf 3424633)) (node (lf 720663361889681550) (lf 1441187618913452064) (lf 132506789404873) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 138551351017536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416589993) (lf 13893198023) (lf 139104597410012)) (node (lf 117108525703317) (lf 837768498751226002) (lf 118761685827734) (lf 3522881)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 121510733455517) (lf 100065222246416)) (node (lf 53328528777233) (lf 1745097) (lf 1941613) (lf 136350046027806)))) (node (node (node (node (lf 89070240874630) (lf 1917091) (lf 89070240874630) (lf 89070240874630)) (lf 123708011454617) (lf 7047028807) (lf 7852417075)) (node (node (lf 87420906365063) (lf 119861129461846) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 1080987069697327304) (lf 3490065)) (node (lf 100615985504407) (lf 1396146674501828646) (lf 119311441666201) (lf 3440987)) (node (lf 8043618171440365453450) (lf 68723839311901) (lf 193520556769312) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 15436529718) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 120410416455883) (lf 1135043461982748852)) (node (node (lf 97316510998665) (lf 138553095848026) (lf 97316510998665) (lf 97316510998665)) (lf 352271) (lf 119861130453138) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 1558296054712647706) (lf 3244397)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 1941733) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 1035927981061849222) (lf 7315628109) (lf 136904768684216)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 864788446778294416) (lf 1540279456911474758) (lf 3359035)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 68725987057755) (lf 3187075)) (node (lf 35736342749213) (lf 12953559217) (lf 136905372803273) (lf 102265185058846))) (node (node (node (lf 95117487743115) (lf 15033172035) (lf 95117487743115) (lf 95117487743115)) (lf 15637881001) (lf 15101190349) (lf 1139544861982818492)) (node (lf 1237015) (lf 7852204085) (lf 48934106603545) (lf 3260741)) (node (lf 87421711769739) (lf 12685107371) (lf 139103322218709) (lf 13825605648)) (node (lf 53330676293657) (lf 1876181) (lf 132507057873101) (lf 12482723875)))) (node (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (lf 1335331) (lf 1646791) (lf 203416228479026)) (node (node (lf 113810124955783) (lf 15436791894) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 1728595) (lf 3522841)) (node (lf 118209782161559) (lf 12416639143) (lf 136903762026649) (lf 3318163)) (node (lf 103914654638235) (lf 103916399665309) (lf 123709823844512) (lf 119856968712216))) (node (node (node (lf 9740205152083120300038) (lf 138550679928886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876137) (lf 120410282221707) (lf 66528305946681)) (node (node (lf 6493974569610265067656) (lf 15705309280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4362477613) (lf 14832804051) (lf 3359023)) (node (lf 119307280507029) (lf 94298575369917379513745432) (lf 121510733439131) (lf 3359091)) (node (lf 1288047087694594062) (lf 1581239) (lf 127558852821190) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (lf 7046832169) (lf 15906480331) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 16644882552) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 119311441748167) (lf 3506491)) (node (lf 32437673631771) (lf 7084382990303170461848) (lf 68725987057741) (lf 3416479)) (node (lf 53328528793625) (lf 869298094524989600) (lf 9150666052578913616040) (lf 117658348077086))) (node (node (node (lf 112710479126669) (lf 16643981379) (lf 112710479126669) (lf 112710479126669)) (lf 3959791659) (lf 16174932169) (lf 3227907)) (node (lf 47832447000599) (lf 12685058227) (lf 48934106505241) (lf 3342663)) (node (lf 102814874558603) (lf 1548349) (lf 139103322218653) (lf 15369109520)) (node (lf 123705863954589) (lf 118211393167559) (lf 130307900154029) (lf 1335363)))) (node (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 811043) (lf 1777865) (lf 8389566549)) (node (node (lf 927828394321764486) (lf 138552827412566) (lf 927828394321764486) (lf 927828394321764486)) (lf 15906349229) (lf 120410953392339) (lf 3440927)) (node (lf 118209782210711) (lf 1515577) (lf 136903761928345) (lf 3490145)) (node (lf 103914386137229) (lf 139100906021021) (lf 126459139874978) (lf 15436283928))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 1026919682631073954) (lf 129207314768011) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 1884261) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 16443449557) (lf 3277107)) (node (lf 119309428007063) (lf 106115288719513) (lf 990912328639266970) (lf 3539315)) (node (lf 10805829783) (lf 1499295) (lf 127008761233574) (lf 15436316700))) (node (node (node (lf 13624270987) (lf 15436611648) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 1679501) (lf 139104664527069)) (node (node (lf 86321931657363) (lf 16913350780) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 118761685926086) (lf 3408193)) (node (lf 50029859659795) (lf 1531963) (lf 123709890977997) (lf 83572547584016)) (node (lf 18143888220177) (lf 811075) (lf 129758144512170) (lf 15369224222))) (node (node (node (lf 1171471) (lf 15034073184) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 16174932113) (lf 3416479)) (node (lf 30238650327047) (lf 16443187381) (lf 66526963769369) (lf 3342675)) (node (lf 120407194820755) (lf 68723839311931) (lf 8265136760400524181660) (lf 136349106503696)) (node (lf 88521223381137) (lf 127008023109831) (lf 8855504637150434525356) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11b2473c41f07e1 0x1d7434d48e9882e 0x1ae2475c6dd0d37 0x23ac1e446b98e92) (w 0x22e427f87a291db 0x5940da48ef91c2 0x23ce02e809891e3 0xf2c373c6870dcd)) (q (w 0xf2c34286e491eb 0x1d243a348f78d46 0x210a47dc6e111f3 0x143c1f848fd82ca) (w 0x1ade3ae86b691ff 0x1d1c480c7490e39 0x18f4481c58f0e8f 0x241e0ee858e920b))) (q (q (w 0x24264538165108d 0x6e4485c69b0e31 0x243e3ae8744921b 0x1c64488c75d0d9d) (w 0x243c360491386d6 0x245621c853c921f 0x239a48bc2650bad 0x11e41f8491988a6)) (q (w 0x1a1c352491b88e6 0x1a3e390868e8d4b 0x247645585510f85 0x247e35d87350d41) (w 0x1f0a490c10311e1 0x454273492386fa 0x249e0b281b6924b 0x2464236492983ba)))) (q (q (q (w 0x7740ec87749257 0x1dc41ff8778925b 0x24c6194830e925f 0x139a499c37f0789) (w 0x6e249ac417083e 0x19a249bc1d701e6 0x1b7249cc293052a 0x24f61b3893b9222)) (q (w 0x165c48cc4b51231 0x1bb249fc5430a82 0x1bb61f187150e86 0x177238ac5110c9d) (w 0x23ac0dc49418bda 0x1d5c38d49438792 0x1ffc00749458eaa 0x25263448752928f))) (q (q (w 0x1c7a4a5c3430291 0x2536372871f8e42 0x1a04362494f8b1a 0x16324a8c3130d03) (w 0x1d5c36f49539216 0x255e1e489558eaa 0x1c644acc75d0e15 0x257634286d692b7)) (q (w 0x1a74368c7570da1 0x25764ae871092bf 0x1d4a400c801001d 0x253c1e4496192b2) (w 0x259640d800e92c7 0x3a3fac7f5001d 0x1fc40074805900a 0x259e23a83f08fe3))))) (q (q (q (q (w 0x25a62cb85730ade 0xfc24b3c55f12cd 0x146c28a896b88de 0x15bc1f8496d92d2) (w 0x141447f496f8ae6 0x25c64a683c891ff 0x62a341c6830d75 0x3a0c5c18d0012)) (q (w 0x1b020c6c3f1100e 0x23ec31e46bb8eba 0x25ce35d86dc900f 0x1a1436349758626) (w 0x25e6351831312ef 0x25ee2d785b10ccd 0x1a7c4bec7490e09 0x1c063ae870092ff))) (q (q (w 0x1a0434f49818e8a 0x1a8c4bb83149307 0x261e0678128930b 0x1af23f6c7ed001d) (w 0xca444e46bd8d0e 0xfc24c4c855104a 0xb6c18a498b8ad2 0x20942798834931b)) (q (w 0x1c0438c498f9052 0x264e3ab87549323 0x1932342c6850d45 0xca445d46a38a22) (w 0x1aa24cac82910b2 0x265e11586cb0ea2 0x1ffe44a87ff047d 0x19a24ccc6eb07c5)))) (q (q (q (w 0x8fa4cdc5af0b62 0x1ac240dc8d11036 0x185233ec22b0cfa 0x1ac6381867f0e72) (w 0x138a4cec0d30a81 0x2543fa499f894a 0x1b4436149a190a6 0x269618a83691347)) (q (w 0x3a4d3c2db06d1 0x121c4b749a982fe 0x26b63ab870c9357 0x171447149af8e06) (w 0x11ec47149b191b2 0x171444b49b3911a 0x1ae436249b59136 0x13140d080ec8d73))) (q (q (w 0x10ec29e46c58602 0xdfc1be87c6936f 0x26ee47b81b89373 0x138a3fdc7fb001d) (w 0x26fe28289bd8942 0x270630684210ba9 0x192a17cc2f905cd 0x16824e1c5ad0b62)) (q (w 0x22824e2c0630bc6 0x271e3dd88bd0aa6 0x2726149829f0bc5 0x272e2d7845d0c05) (w 0x27361f383eb0929 0xd6e1ae823506b5 0x1cea1aec2bb0795 0x1d26369873b8e92)))))) (q (q (q (q (q (w 0x1cda223c453088d 0x273e36e875d8eba 0x13824e8c5e70c19 0x8e41ac49d3893e) (w 0x186c32d49d58466 0x19fe33f875513af 0xf1a3aac267059d 0x276e32d89d992aa)) (q (w 0x1ce44eec7570d85 0x1cde4a4873693bf 0x18024a4c7470b21 0x1aec3a949e18b5e) (w 0xf1c49d836893c7 0x1ae418749e585b6 0x1a9c3a786708d73 0x18ea4f3c22b0002))) (q (q (w 0x13fc31e49e98b82 0x27b630d87e693d7 0x1d1239cc7570e71 0x277c18849ef8eba) (w 0x27ce213804693e3 0x27d646e832910c1 0x24f6c9ed0fd1 0x102a338c6730ce2)) (q (w 0x13fc2c8440b882e 0x19ce30d86148b23 0x18fa4fbc17f1009 0x11b24fcc313121e) (w 0x1b3c4d3440b8816 0x27ee36e86cf8d12 0x1b044fec2db0621 0x27fe36e86c18d12)))) (q (q (q (w 0x280619383290f49 0xfc2501c93b06d5 0x1a1c36c4a0588ee 0x1b6619789ea8d0f) (w 0x16ac2cf49eb9292 0x24443a9459f844e 0x18403185e4940f 0x282e21c846c9413)) (q (w 0x283630684210921 0x283e02e805f0bc9 0x177a508c3290795 0x18643094a138bda) (w 0x19aa50bc669142b 0x199a50cc61906ee 0xca43e84a1b8bda 0x287e16d8616943b))) (q (q (w 0x14f44c5c5651315 0x288e25f86309443 0x289647f810b09c1 0x199a4d1c9a306cd) (w 0x12aa513c66d0606 0x1a1c1b34a298972 0x28b6261866c9457 0x1bac37ec74f0df9)) (q (w 0x28c630d888c945f 0x259a4d4c9a91159 0x10e42a349678aba 0x28d62e085ba9467) (w 0x1df251bc6250cd5 0xcbc4324a398576 0xfdc28083f09477 0x139a51ec4e909c6))))) (q (q (q (q (w 0x11b251fc50707ee 0x157c2a14a4187fe 0x29162af83f09487 0x1ec2523c55f0a79) (w 0x12f41f84a498712 0x293649a84e31497 0x25c4d04a4f88b6 0x106427149a190a6)) (q (w 0x294e22a854094a3 0xfc248cc91909cd 0x141c1f84a55897e 0xa5c1d74a578a02) (w 0x296e20084e894b3 0x150252ec53b09c5 0xfc252fc3f1097a 0x10641f845198a32))) (q (q (w 0x27764ee870c94c3 0x18ca531c4b707e1 0x2996324864f05fe 0x18f2533c55d1489) (w 0x6fc2cb4a6989f2 0x29ae25b84ac837f 0x1924326826f0ba5 0x6fe25b81be8ba7)) (q (w 0x3a4b5c47512d5 0x1d4c32e47898f12 0x12dc2cb46898d12 0x8b40074a6d89c6) (w 0x29be24383f0845b 0x29c632485b114c9 0x165a539c45b0b2d 0xddc3364a75883e)))) (q (q (q (w 0x29e625f866694ef 0x1eda53dc4b50a79 0x167253ec88f02b6 0x1064203459d8b56) (w 0x2a064b8858a94ff 0x2540e3806308d9 0x15a421a85429507 0x249647f8924950b)) (q (w 0x2a1e324826f0c99 0x1d9a528ca5109d1 0x25fc2684a89810a 0x2a36485858a9517) (w 0x294c2a34a8f836a 0x2a4607a81b494a7 0xc423abc7570d39 0x126c16d852f13ba))) (q (q (w 0x108420b85bc9527 0x2a5e28484e2952b 0x111254cc29f0ccd 0x11162a0853d00c6) (w 0x2a6e18889830371 0xf1a54ec38f078d 0x81c2494807900e 0x2a7e1f583e70b2e)) (q (w 0x1c2a300c4610c01 0x1832344c52d0d12 0x26442c7470b8592 0x6e2269c4d31543) (w 0x1d5c3864aa39512 0x59429888f10e1b 0x146c28a83f08eaf 0x14662898518954b))))))) (q (q (q (q (q (q (w 0xfc2537c48114dd 0x17f620f860d0bfa 0x6dc553c90b0b1d 0x2aae0ab81b49553) (w 0x2ab61f8849f0885 0x2abe3af81cd0f05 0x14c2558c3ff09d1 0x256c2c54ab38a9e)) (q (w 0x1c8439e4ab58a5e 0x11a55bc7110c22 0x1b6c37c4ab984da 0x10b6000842d0cf6) (w 0x10c437cc5f30bb9 0x25de4bb87069577 0x260c1884abd8622 0x162a560c1b5157f))) (q (q (w 0x6e2382c7051202 0x6d2480c4d112fe 0x17242dc4ac3954e 0x1bcc1f14ac5848e) (w 0x2b1e01c81488de7 0x1922564c9550cb9 0x1c843834acb8c0a 0x1b2637486c88e0f)) (q (w 0x2b3626f802f09c5 0x137a567c38906d1 0x174a568cacd0812 0x40c0da4ad38a12) (w 0x1c943a786ea95ab 0x25f426846eb87c6 0x193a56cc71d15af 0x2b6e2e685b904c2)))) (q (q (q (w 0x2b762e682470b71 0x16dc2dc8031080d 0x2b8620185be95bf 0x245e2db89170b7d) (w 0x178a571c5c50c91 0x291a572c2750856 0x1bc41f14a47886a 0x2b9e21a853c8de3)) (q (w 0x1c42517ca2f07c5 0x61c2a347118e42 0x2ba608183108e43 0x110a575c0e70991) (w 0x2bb62ef85dd00ca 0x245247dc8fb078d 0xffc26f4aef8aba 0x2bce503865a95e3))) (q (q (w 0xb9a2cec2270b39 0x88412642e7844a 0x93e110824e849b 0x18c2316c5b10c59) (w 0x16c431946318b62 0x168611385a08c67 0xa0a172c22505c9 0x88c14242838446)) (q (w 0xba611282e8850b 0xb8a317c5b10c5d 0x16bc2ff42e3844a 0x175e2d685d68bff) (w 0x1752301c5af0c05 0x89417c45d58b5a 0x288e2d88a2285f3 0x9ea2d2c5a50b85))))) (q (q (q (q (w 0x16a4311421b8436 0x87610e82de84f7 0x127216fc5a70bd5 0xf641fa449d87ba) (w 0x87e10f859a87eb 0x26a22cdc10b137d 0x15c454f45a9902e 0x10b61ed842c8b87)) (q (w 0x22f5c2271389 0x19ec00046238cf2 0x19d633a80008cf3 0x8aa000c6770001) (w 0x1aa411546778d4e 0x1a9e355822a8cf7 0x8aa354c6ad0455 0x1acc12e422b8d5e))) (q (q (w 0xf8e37783e284bb 0x1a32228c6fb08a1 0x1ba4348468d8e6a 0x1a5e37486968d23) (w 0x19d2355c74f0e49 0x1d4433d46758ea2 0x63a180008cf7 0x1c9a353c7430d4d)) (q (w 0x1ccc35446ad8e66 0xf8e39983e28d53 0x1bc2311c7170c45 0x1b6c33c46af8e2e) (w 0x886110800e8cf3 0x3a118c231001d 0x85c0074227844e 0x88e111800e842f)))) (q (q (q (w 0x3a112c225001d 0x1fdc007422f845e 0x1b6e3e5800e8d67 0x3a374c80b001d) (w 0x1eac00746ef9026 0x1bee40b800e8de3 0x3a38bc80f001d 0x1c11f400f8eca)) (q (w 0x2e005823e800f 0x87a006c00d047d 0x168210fc5a307be 0x1842f5423f8b56) (w 0x168e16182828b43 0xf1a2f5c15b159d 0x1b9c1e4472586fa 0x1cce38681b68e4f))) (q (q (w 0x1cd631e898109a1 0x2b523a1c6c90621 0xa7c2ff474f82b2 0xe3433e47518cd6) (w 0x12a606984a88ecb 0x2a423d5c6790e55 0x13e456b47cb82b2 0x258429747f78d3e)) (q (w 0x1cd607b87349017 0x196a407c70d0a5d 0x202e1c4815b1016 0x154c1c789570cb5) (w 0xa5430148138c36 0x255e2ee85e5102f 0x13423fbc0f50fed 0xcbc39a49a981ee)))))) (q (q (q (q (q (w 0x166430c86108e6b 0x27162f68aec937f 0x1d141e38a190c79 0x2a7e38487010dce) (w 0x150a3d5c7ab043d 0x183c31e4acf8872 0x74c5484ad78622 0x1136226842c95eb)) (q (w 0x199a405c5531015 0x5542a047518ea2 0x2be60aa854295ef 0x255a57dc6250ccd) (w 0x55456a49578872 0x2bfe2e28ade95fb 0x1932580c49709c5 0x14ba581c31f0c32))) (q (q (w 0x19b2582c1590aa6 0xc0c3184b078606 0x2c2e39d870e9613 0x3aa55bcab70a59) (w 0x2c360d781ab0192 0x2c263338b090cd9 0x16e2587c1e91501 0x96c2d24b118482)) (q (w 0x2c5608884e29627 0x2c5e2bc857b07e1 0x166430b4b198cda 0x29e625e8a789637) (w 0x7bc1e34b1d9612 0x137c06984ac963f 0x2c8e1fd8b2189ce 0x16da397c72f05bd)))) (q (q (q (w 0x2c8a592c3fb0b8e 0x87c3094b2387ce 0x2ca61fd85b6964f 0x139a595c4210c19) (w 0x91c2de4b2d8222 0x2cc608b84e6965f 0x18f2599c1710a85 0x2c22589c6391626)) (q (w 0x31424e4b358bda 0x1772062c6130c22 0x2a24ec5ef086a 0xf845894b378742) (w 0x2ce616683d69627 0x196c59dc9450b15 0x28be51780c4967b 0x150a59fc2930505))) (q (q (w 0xfc1394b41887e 0x16fc20d85b89687 0xdc61b8866c8837 0x2c3a56ccad90b15) (w 0x10142734b0f86fa 0x2d1e4a981b4968b 0x2d262a180d70955 0xfac2af8435148e)) (q (w 0x29bc2808596948f 0x2d362cc86109697 0x2d3e1f384171641 0x2c225a8c0ef1601) (w 0x31c0764b538bf2 0x14ba063c15102a6 0x1c7c2c64b5196a2 0x197415a89d096ab))))) (q (q (q (q (w 0x1c6c37389930792 0xd9a4e8c58d0e46 0x159c1f84b5784ea 0x118440b4b598ad6) (w 0x2d1240bc5dd0bca 0x17144e84b5b823a 0x2d7615a896293a3 0xe242c689450cb9)) (q (w 0xc41264b5f8ab2 0x163a5b0c5b90b6e 0x14342734b6389d6 0xc5c5b04b6587f6) (w 0xc5e2dc8adb0c9e 0x17725b3c31f0c95 0x140c1f84b698bde 0x1841414b6b8a1a))) (q (q (w 0x17de2ee85e50bee 0x2ca25b6c5cb0b6d 0x4845a24b298b96 0x16dc20c8ade96df) (w 0x147c28b83f08833 0x2dce07a8ac296e3 0x2bde24b8af715a9 0x2b8c5bac4c314c9)) (q (w 0x116c4734b778b8a 0x2dee5bb8b79897a 0x2df61f385cf14c9 0xdfc32d8b03078d) (w 0x2d265a4853c9607 0x2dfe2fa89c90cd9 0xf1a5c0c3530c9d 0xdfc1e44b8386fe)))) (q (q (q (w 0xc5e2e28316970b 0x2e1e313833d0c95 0x19b237cc4350df1 0x19aa5c4c5f5073a) (w 0xdc25c5c6270732 0x29921b8ca850be6 0x1d62532c3e70842 0x2d440da4a8596aa)) (q (w 0x2e36181863296a3 0x17d45c7c3ad0cd9 0x17341a2864e9723 0x1834133864e9727) (w 0xb3a5cac5ed0ba2 0xdfc5404b978522 0x2e6e1bf89d09733 0xfc25cec0f30369))) (q (q (w 0xd1c3264b9f88b6 0x2e8e03a80b69743 0x2d225d2c5fb0cd1 0xfc25d3c915096a) (w 0xffc2db4ba98bde 0x2eb625a89149757 0xfd2217c42f1691 0x19e421686f707c2)) (q (w 0x14bc00e8053017e 0x14e26884cf0a5a 0x19321f0c2950505 0x18942e94baf8c52) (w 0x2342364bb187ce 0x2ed625c83f09767 0x19a25dbc62507e1 0x12e448a4bb98bea)))))))) (q (q (q (q (q (q (q (w 0x13d44d44bbb8986 0x2ef61f5842e9353 0x2bee4c58afb07e1 0xfd25dfcb590a85) (w 0x7626884cf003a 0x2f061f885f31611 0x2c82029c49b00a5 0x14825e1c3e707ee)) (q (w 0x14862f6841f14f2 0x2da25d6c4bd1759 0x38406c4b698862 0x2f1e1f3857e978b) (w 0x19aa5e4c1030371 0xa41264bcb8752 0x2f3e2388a04979b 0x17b420f8a7907e1))) (q (q (w 0x2f4e47a872297a3 0x298a5eac5c90e15 0x25640294a6388aa 0x14e2c587190e02) (w 0x18e25ebc5c51755 0x1c642c749039206 0x2f6e38f858e97b3 0x16f2570c24b15c1)) (q (w 0x12b25eec24b0806 0x2f865588bdf896a 0xffc27380d315e1 0x2f9612f85bc97c7) (w 0x2f9e06b80cf1561 0x245e2db8425122d 0x2d4a5f4c7070e79 0xd543274b5387d6)))) (q (q (q (w 0xfe45b64beb8b9a 0x2db622e83f087f3 0x2cb25f6c49b09a1 0x5b40e34b2d91fe) (w 0x2fc630d880697df 0x2fce29689af09a9 0x10ba5fac4ad09c1 0x14d426f442f8abe)) (q (w 0x2f064b78bc097ef 0x192a5fcc6270c99 0x2de43244bfb897e 0x2a6a5ffc66717fb) (w 0x11bc28c4c0181e6 0x30161a8864e9807 0x19fe2c5867f0e35 0x192c603c4bf0c65))) (q (q (w 0x2cf62ac8b3c9813 0x14ba22cc45900f5 0x34c1104c0b82b6 0x10042734c0d805a) (w 0x20dc1cf87ac981f 0x2e62608c54f0aa2 0x153c0294b998a9e 0x305641b88251827)) (q (w 0x305e19a8bd30b1d 0x139a60cc16d0fd9 0xcd441a4c1b8a16 0x307e088878a983b) (w 0x253e2a7894f1709 0x20d44c784ff183d 0x12d44954c1f8b0a 0x296c20084e71843))))) (q (q (q (q (w 0x30660b78c189847 0x20d2564cac91709 0x58433c4c258c36 0xe2c1e34c2782ba) (w 0xbbc32d4c298662 0x30ae1c583c705df 0x30b615b82b90ced 0x30be1bf8a031709)) (q (w 0x30c60af81630c45 0x30ce2ba857107e1 0x28da61ac551161d 0xae41154c378af2) (w 0x2c3f64c39856e 0x184261dc82d001a 0x154455a4c3d8c36 0x30ee0038c3a987f))) (q (q (w 0x253a61ec5991879 0x207c41b81f10576 0xef41dc8a1b103a 0xfc425f8bad104e) (w 0x11fc23888290ece 0x20b45bc841f08f6 0x3052620c8331046 0x6e40778ab11436)) (q (w 0x76c2c787230d4a 0x1fac410847f0ece 0x11c44194c159046 0x107c4168c4387e2) (w 0x2eb46214c459046 0x310e411882d083e 0x2a2e24d8a8b11e1 0x11ec4194c47903a)))) (q (q (q (w 0x2a2460a882e9893 0x3124414883308fe 0x209c62284bf096a 0x208c62087cd1886) (w 0x20c44168b7909d6 0x310622e85e2982b 0x310e3e683b9103d 0x241a622c1db03e2)) (q (w 0x10e45d349919322 0x291625e8a44974f 0x312e2a180d70a79 0x29ba626c3b90f99) (w 0xdfc5f84c4f8a26 0x12a625a84a898a3 0x162c4adc95b0a59 0x14cc4d784ce98a7))) (q (q (w 0x30ee4168c3a98ab 0x6ba62bc3a50742 0x1fb2064c1ab0192 0x1ea62cc091011a) (w 0x316e0d381a9053a 0x31761a4834f1875 0x185a62fc159036d 0x79c3d44c618eba)) (q (w 0x31964c5854098c7 0x11b45bc805b0a7d 0x2dd43244c678876 0x31a616d861296eb) (w 0xc7c30889df0625 0x31ae324864f0c32 0x31b626f8c0d09cd 0x16fc2e0824113f1)))))) (q (q (q (q (q (w 0x114c24849f98b6e 0x280e50183c898df 0x139a638c9750795 0x4744024c7397be) (w 0x346068822498eb 0x151c2a184b7173d 0x294e5298a5e844b 0x93252fc32718e1)) (q (w 0x2e7e2db85bf04ca 0x71a638c2db061d 0x7941e44c7782de 0x12d42734c7986fa) (w 0x1dd263dc40114b6 0x31f615d88b908fe 0x294a4fbc18313ed 0x1772529c4e314a2))) (q (q (w 0x1e221f0c5e507c2 0x16fa63fc7950232 0x105c1124c8187fe 0xfec1f84c8388da) (w 0x321e1ff8b9e990b 0x13a2644c4390bc9 0x142564c7398e6 0x185252dca5b18f6)) (q (w 0xb6c30a4c7b8e92 0x32364e188cc9917 0x16ac2d68bab1181 0x324621e823e991f) (w 0xffc52089191561 0x324e23f82ce9233 0x325636e86bb061d 0xa9618782a506cd)))) (q (q (q (w 0x53a64bc6631719 0xac2df4c9984d2 0x11ac1f04c9b8052 0x327615d8b8488d7) (w 0x327e2a184b70955 0x2409347218e42 0x327c2a34ca18006 0x328e2e285b8993f)) (q (w 0x165c652c57112d5 0x32a66018968994f 0x17925d4c41f1751 0x1dba655c5df08ae) (w 0x1342656c7d5010a 0x76c3b54caf8206 0x290a658c8590fa2 0x55c3da4a43886a))) (q (q (w 0x162a659c83d0faa 0x17c42ef4cb58ab2 0x32e60818a9a996f 0x211400580070fe1) (w 0x14dc5354cbb801a 0x1c00586da8a6f 0x32f63ef800d0fbe 0x32fe33484c30c61)) (q (w 0x343fa4cc18cda 0x330e42e80070016 0x2786306845d13c1 0xca4a4c9490c79) (w 0x106c2034cc58806 0x17d465f8b888837 0x28b43184cbf873a 0x331e01e814a945b))))) (q (q (q (q (w 0x18ba664c5f50bbd 0x15443e34a2d945a 0x13fc3cb4ccb8a9e 0x15443d74ccd915a) (w 0x17b43064ccf9086 0x15d422f81ae99a3 0x335625083f099a7 0x138a66bc02b18e5)) (q (w 0x15644574cd9895a 0x1e02665cccb0f72 0x1c145f64cdb8c36 0x2dc22f807c8e0b) (w 0x33762cc85be80fb 0x337e1f283e70b01 0x29d24e3cccb138d 0x32541e24ccb99be))) (q (q (w 0x120c24483f0992b 0x25bc4c5857e99c3 0x338e2618b1708b6 0x10fc672c1790a85) (w 0x33a61f5849099cf 0x32f2675c2670c19 0x52a676c2c50596 0x33c61058cef8082)) (q (w 0x33ce130825f07ad 0x2c1e2f68b071435 0x338e3348ce30cd9 0x62267ac5c50c19) (w 0xe643344cf780c6 0x18145fe4cf98c4e 0x189c5c58cf90fbe 0x193c32f8cea9717)))) (q (q (q (w 0x1f7c5bc85d1150e 0x2ff65ed86e48cbf 0x90467dc5b90fc1 0x7bc5ec86bb0626) (w 0x1f5c3c2832701ee 0x17e411f8b6b16e2 0x1f3427587df0bda 0xf2415a860c99fb)) (q (w 0xe7c3d481e917fa 0x13ac67e866d06ee 0x197e32f85d10776 0x197c67ec3b50fa1) (w 0x197c62787da8cbf 0x8fc67d465f8fbe 0x197c5ca864f04c2 0x197e5c58cbd0ba2))) (q (q (w 0x2a1a5c5cb950fc5 0x189c3244cfb8c4a 0x34064b7866a99ff 0x1ea41be815b13c9) (w 0x19ac4c58b170fb2 0x1f3468087db03de 0xd3419e87d10f0a 0x1f7c18f82fb0696)) (q (w 0x19a24f2c5cf0c4e 0x27943264d018bda 0x2e2c65e862719fe 0x1f8232fc65f0f9e) (w 0x1f7c5bc49e58b8a 0x25c42c74b8b8cbe 0xddc53787db03e2 0x13ac3ef8ce314f2))))))) (q (q (q (q (q (q (w 0x18243b187d1083e 0x29e615a8ced0592 0x1c8c3738b67078d 0x192a5b3c1ef0b1e) (w 0x2d9c3e88ced86a2 0x1f6c312866b06ee 0x2dc428c83f10f0a 0x1f7c53c860d0bf2)) (q (w 0x197c65e841f09d6 0x192a32fcb8b13ca 0x197c313866b05f6 0xfc232fc9e51716) (w 0xad447a49e58916 0x29e64c9870291eb 0x10225b3c17b0a81 0x10262568b21000a))) (q (q (w 0x175a5c5c5690ccd 0x1096323826f084a 0x1cd2323c54f0fb1 0x1524336473589f2) (w 0x340e18d84e699ff 0x341658b83ad0cdd 0x341e42684f90f19 0x1e622ebc4210bad)) (q (w 0x22ea684c4f309f2 0x342e68487a509ea 0x343644884ff0f29 0x21ea687cd0b113a) (w 0x1962688c79309ea 0x10dc29f4d138e6e 0x13d43d0455f8abe 0x12e42564d15916e)))) (q (q (q (w 0xe941d08cbc9a2f 0xb241618cbc9a33 0x11ec2468cac9a37 0x192c25f8ba89a3b) (w 0x185a5d4c64f13c2 0x347e24d8bed17d2 0x2e72690c5d113c1 0x148c3244b9d8396)) (q (w 0xfa42d883ef0b5a 0x349620e80469a47 0x24b43b181f10fb5 0x349e1668832925b) (w 0x34a616482c31875 0x1eb2695c5f30cd9 0x17144174d2d8356 0x1eb45ac81a89a5f))) (q (q (w 0x249c0aa8157104e 0x20ca698c82d036e 0xf4460a864f1a5e 0x55c2a48d2c9a5f) (w 0x6dc2c6806902aa 0x1a3c342871f014a 0xb041638c3a80d3 0x24fe2b1893e8d1f)) (q (w 0x20ca620c4531881 0x14044b54d299a52 0x34ce01080469a5b 0x2ce0a9814d0166) (w 0x116c66f8581098a 0x29bc67082d29a6b 0x2d443e588249a6f 0x1b5c0e586850e22))))) (q (q (q (q (w 0x34d40ab83690f16 0x1eb416a8389104e 0x15c418288370aba 0x34dc26184c50ade) (w 0xf3c1e8882d16f2 0x8e411a83b5103a 0xf541dc87cd1a52 0x349c54447cb8a92)) (q (w 0x1c8c3528d311513 0x1e2a5a8c1d70b22 0xf9c2628b510166 0x2ce4168b790a92) (w 0x20925a8c0e502a5 0x34c607780f5126a 0x34c455184791045 0x75c2c887230d4a))) (q (q (w 0x160c2118b510f16 0xf3c1e880b307e2 0x8d441a83b5103a 0xf541dc87cd1a52) (w 0x34bc3e588290a92 0x2ce22d882d16f2 0x55c413856d0f59 0x5443c5458382ca)) (q (w 0x164621180ef1a62 0x7443c58b510f59 0x108c2c88b4703ae 0x338c30488328b23) (w 0x2de405985830b22 0x20741e783d1105a 0xee43e68d29076a 0x1f2c414854907aa)))) (q (q (q (w 0x160e31583f08167 0x1e2c2cb85151a6d 0x20b40ed81d31052 0x1f346948239046a) (w 0x164605983d50772 0x209c412898f1825 0x184424b891515e2 0x20bc5b085990c36)) (q (w 0x20dc39e8831182a 0x1824414866d00d2 0xb4c2c8847b0c16 0xad43f588210ece) (w 0x20d41da881d079e 0x34a411c82351a5e 0x2cc1ea83b90f9a 0x1f345448d271046))) (q (q (w 0x117452a40698772 0x107c5bc8ce30cd6 0xdf40f489628167 0xbec0e181a48b23) (w 0x18260728b510296 0x1fb23e5c5071489 0x12a24b1c107021a 0x130c64b44a989b2)) (q (w 0x14de06b8536948b 0x1a222cc05908b1 0x16bc3004069876e 0xcfe19f8c5c8c03) (w 0x3432496c92d1961 0x43c4b14a559a12 0x16862d585a092c7 0x2df2544c41f169d)))))) (q (q (q (q (q (w 0x8e465f4aa387d2 0x2df61f78bb0969f 0x34825d8c23b1a09 0x7cc3044c138466) (w 0x17f611d85fc8c13 0x27604e8003013d 0xdc204fc50d1785 0x7443e343718ad2)) (q (w 0x211465d4bc3917a 0xc0028188908b 0x325e1c789da98bb 0x1832658c4391905) (w 0x1ec265dc5ad0b5e 0x1b2c19b4cbf83c6 0x19414143378cf6 0x34162ef86cb8bba))) (q (q (w 0x342633b86ab164d 0x2fb2181c3030c95 0x275a686c7190e02 0x32ac3014d218712) (w 0x3437d4d278bbe 0x34a646680070016 0x102a20dc41b0b7d 0x2242697c003087a)) (q (w 0x227a698c8a117da 0x12e42714d358c36 0x34e606781229a6f 0x258658289610cb5) (w 0xc1269dc4290091 0x28b45d24d3d8c5a 0x15d452b4d3f8bf6 0x233430d88d09a83)))) (q (q (q (w 0x1bec30d896491a3 0x2344003800b001a 0x2c00682268df7 0x882468c5ab000e) (w 0x12e43194d43801a 0x351e30d88e29a8b 0x150a316c4bf0c59 0x16c36d4d4982f6)) (q (w 0x353627c8bec9a97 0x193251ac3f31469 0x193a6a7c625097a 0x4926a8c421083e) (w 0x352a6a9c5090a3a 0x45c3c24d4b804e 0x1cde39b89d69aab 0x355e3258c070c9d))) (q (q (w 0x2342689cd130c25 0x33b63258ced0696 0x356619e834511a1 0x25561e4895513ad) (w 0x31fe265811d18fd 0x1e74005800d0f11 0x19aa6adc79d000e 0x31ec1b64a999532)) (q (w 0x150c29e8155092e 0x2c003871698f7 0x88a6aec8c5001a 0x1fea6afc00d000e) (w 0x220c006800b000e 0x192c330860c9ac3 0x3234059864e8cc3 0x17e46714d638c6a))))) (q (q (q (q (w 0xfc26b2c62507e2 0x19a433585f91a9e 0x32346b185cf1aca 0x55c3dc4d4f8c6a) (w 0x35962e28b609ac7 0x23441118a131ab9 0x3234006800b000e 0x353c1d183a70c6a)) (q (w 0x359e39d869e991b 0x19826b1c1651ac5 0x353c64682c90ba2 0x32364b785968cc3) (w 0xd2c2f685fb1ab9 0x1a6a7c66106a2 0xd441a586e91182 0x23040054d698cc2))) (q (q (w 0x19841a583511ad2 0x35a4460800c9ad3 0x3594330834b06a2 0xd2c1a888d10682) (w 0x190c5d243418cc2 0xe9c16186610c1a 0x20921a0cd4f0682 0x1e52321c7951802)) (q (w 0x2012330c10301e6 0x2e96005800d000e 0x6bc0d4805700f5 0x56c0b287a89a9f) (w 0x35ae0ac87ae9ad3 0x1e343e780f5107d 0x1e2c07a88249adb 0x3cc3cf4d6f8cc2)))) (q (q (q (w 0x74c0eb87749ae3 0x35d6005800e9ae7 0x1ba25d2c8b31749 0x35de005800d000e) (w 0x40c18948c19182 0x35ee0ab8b9c9af3 0x88a664c27f1991 0x6a26bec10b022a)) (q (w 0x2c12231c1a508c6 0x2144dd4d7f8e1a 0x126c6454d818576 0x360e3148bce9917) (w 0xda430a85290cb5 0x361636887391326 0x361e2d885ad0c91 0xb426c4ca3910c5))) (q (q (w 0x154c4b04d8b84ce 0xd546b04961871e 0x343c60b4d8d869a 0x305e3ca8891113a) (w 0x1b9c58b8b85113d 0x16342c887230f6e 0x22622c8c8950a92 0x2eec44c4d8f9436)) (q (w 0x152444a8bcf1b1e 0x156444f8551111e 0xf24372871f0b1a 0x11fc3b881f106ee) (w 0x363e3db847b1122 0x36460b28085036d 0x2c7a6c9c0850fad 0xe2c3b24b1f866a))))))))) (q (q (q (q (q (q (q (q (w 0x155c2aa86f28ecb 0xcb4191867c9b2b 0x366603681a49b2f 0x1842567c17b159d) (w 0x34d46344d9b892e 0x36762a7858c98d3 0xd9a6cfc4391895 0x28ba6d0c6130e92)) (q (w 0x13f42a785570eba 0x2fc44ed86dd09f6 0x2d5436b4a2f878e 0x5946d2c36b1b47) (w 0x369e0ee837f0a9e 0x192a6d4c1610ce1 0x13ac4834dab8b8a 0x36b628e864c920f))) (q (q (w 0x2aca353c6a70e5d 0x10ac21c888f02ca 0x17bc21885e28e5f 0x17bc21a85e29b5f) (w 0x125c519888e9b63 0xda430a815502ca 0x33826d9c9110eba 0x120c55285970ae2)) (q (w 0x22443b887b71b6b 0x7240ee81d9039e 0x36de0ea8795112a 0x6ea217c3eb085d) (w 0x36ee1b58db992be 0xda26dec0ff0ce1 0xe240ab85591b46 0x5942a78b469b7f)))) (q (q (q (w 0xeac1d687fe9b83 0x37162e48cd09b87 0x262a6e3caa50b2d 0x95c31d4dc99656) (w 0x15446054dcb8e8a 0x373e05985969b9b 0x163213dc4b104f5 0x144c2cb44b18e32)) (q (w 0x14546704dd194de 0x1a1c4d34dd38b2e 0xe9c3ff4dd58e46 0x26d4483864e9baf) (w 0x18642758ae2920f 0x193c25f85fc9bb3 0x26d467a8dab1752 0x17f644b88951136))) (q (q (w 0x13ec10f85570dd5 0x2fc451789db09fa 0x227c449886b1a6a 0x20fc44f837f1122) (w 0x28be23f87708dd7 0x21ec3758ddb83e2 0x2624375c8911136 0x2cca6eec855113a)) (q (w 0x156444787b70872 0x2742599c5490a9e 0x225c43d8b331bb6 0x37741bf889b1132) (w 0x215444f883f1122 0x11ec43d49d18782 0x27446edc89b1667 0x55c2ac8da493a3))))) (q (q (q (q (w 0x268e4d1830e9b4b 0x2a6a6eec82505b6 0x23e44f44ddf85b6 0xd9c2cc86d30b72) (w 0x209469a82db1b42 0x27a644e8897107e 0x27a26f0c4fd0b49 0x27a641f8ddd0482)) (q (w 0x1c4c44786a5124d 0x28ca397c72f0872 0x223c6eec155092e 0x1ce46c289a70c2a) (w 0xb6c63886c30da2 0xab444e889f1a6a 0x226441f882513d2 0x36943db49e990f6))) (q (q (w 0x361644881c90402 0x21c04480f90c45 0x1a0c34082b3062a 0x87c36a86d30e52) (w 0x34d416d8da106ce 0x20fc41287fd10d6 0x87c63446d5913a 0x1b4c613873b0e56)) (q (w 0xc2418583671b76 0x21ac36a82450562 0x1f5c4f4883f0ffa 0x196a36ac825113a) (w 0x1d7416f87530aae 0x34d463482db1a26 0x365c3958731043e 0x224c4f486d504ee)))) (q (q (q (w 0x224441f88250ffa 0x377a16fc89d113e 0x35bc3b8832f010a 0x72410082050f2a) (w 0xaca36ac89d104a 0x378431d46b98d72 0x31a43ae87450c7a 0x19f4395872d043e)) (q (w 0xe0c1c387fd1126 0x28ba398cd35113e 0x1cc412186b9010a 0x1f5c412883f05b6) (w 0x227443d889b1122 0xc2c0dc46b985be 0x1cfc35e86a50566 0x1dc404281db18d2))) (q (q (w 0xf5c39582cd043e 0x224c35c831f1b2e 0x226c44888250ffa 0x1b541c38377113a) (w 0x227c16f83890f6e 0xc2e41f89d10fae 0x31a407c80ff0f55 0x1b0c34287390376)) (q (w 0x1ae63fe886b0d8e 0x3e407f832d13cd 0xd8435c831518e2 0xabc156827906c6) (w 0xb7c1c383830616 0x20fc3fe889310d6 0x22743eb889f104a 0x36141c487b684f3)))))) (q (q (q (q (q (w 0x1cc216fc89f0daa 0x31c44d186bb1b96 0xb6c69a82a9054e 0x1cac1468d968617) (w 0x36843a9821f0cb2 0xb7c1eb83771b66 0xc2c18f832f0f2a 0xad41538d3505b6)) (q (w 0x1ff4449889d04f2 0x1f5c4e8883f104a 0x21ec44c889f1122 0x18641a98daa84f3) (w 0x166449b86130f2a 0x1b4c2dc86850e76 0xd9c12082b10dae 0x225c4da889b1346))) (q (q (w 0x360c603428d85b6 0xd4c5c08dab05bf 0x36ac16f864e8617 0x225444b828d063e) (w 0x226c43d89b5104a 0x1cac30c8b26851b 0x1a7433e8dab0e72 0x190c49b832b063e)) (q (w 0xe1c1c1830b0f2a 0x11fc3b881db010a 0x225444b82db1122 0x224c3fe889f104a) (w 0x344c30c8cec85bf 0x17942f385f10b32 0xb7c14682750bc6 0x1dc404281db0e5e)))) (q (q (q (w 0x9e44da82db08fe 0x20fc44d889910f6 0x22443eb89d1104a 0x90c1874279913e) (w 0x11fc44d428d865a 0xc2e0ae8da885bf 0x9e2195c0f91b79 0x9e64e883b91bb6)) (q (w 0xb6c64a82a71345 0xf121b0c825107e 0xb6c15482ad127a 0x2624412883f06c2) (w 0x18945e7436190aa 0x21ec2f68bff06c7 0x190e44a889b136a 0x87c309827b0c2d))) (q (q (w 0x19dc33e86ab0e82 0x190e321889884f7 0x2f3a1b0c36104f2 0x21ec2f6866d0af2) (w 0x9e444a889b1132 0xd841be87b706ee 0x375a1b0c855107e 0x130c5e746b98746)) (q (w 0x2f5435c866d0cd2 0x226c44c887b0bda 0x9e61b08279112a 0x8ac10f861d0c25) (w 0x9e444b43618e52 0x187629d85e484f3 0x1ae604480870c45 0x9e235ecd6f0fad))))) (q (q (q (q (w 0x1bac44e46d5877e 0x283c0308c828dd7 0xa9c4aa472f8bca 0x7741bf854f1b4e) (w 0x87c27d80c48e63 0x1c7c35586fd0b16 0x1d4c3ac8c2d0eba 0x53a37ec9d712aa)) (q (w 0x100c0898a0b003e 0x2eb40738179128e 0x10e45a485431896 0x1bf42a485590f6e) (w 0x225c43d8731111e 0x1ff444981dd1132 0x20fc1bf889104f2 0xefc3eb401f913a))) (q (q (w 0x1e5469a801f0dfb 0x1bac18f83350662 0x7e44f8279113a 0xd1619e83450ffd) (w 0xa6e148829b0bc5 0x1ffa375c48513c9 0x2e6a398c2cb058a 0x32dc0d5859f0a92)) (q (w 0x6dc0aa81570f6e 0xa643b88215010a 0xd141628291052e 0x1f5c00f8279068e) (w 0xad41e486dd0d36 0x224441f889f06fe 0x1b9438f890710aa 0xdfc44882b50792)))) (q (q (q (w 0x215400f883f113e 0x225a3a0c89b0fae 0x9e41a285f119ea 0x226c3a085fd003e) (w 0x1b5444c8855003e 0xd160ee86fc803f 0x224442a8279003e 0xbfc17d8668803f)) (q (w 0x1b5608489468bfb 0x1bf63ff82971a7d 0x1d062f685fd04ce 0x163430c85491435) (w 0x1b9447c871f0c76 0x338c1bb83c70dc2 0x1d046688b2b0b82 0xc7c44e88950bda))) (q (q (w 0x284a3a0c8911136 0x17b411c859f0d96 0xa4c69f46cb803e 0x284c2ee80650506) (w 0x7c2f686cb0b3e 0xdac572853080cb 0xf2436e891112b2 0x223c53e87b706fa)) (q (w 0x152444a898b162e 0xad4167848b0d97 0x244a3acc5ed10aa 0x16341bb8a7d054e) (w 0x338c4c58b170d96 0x2c1c2a487591656 0x20fc44a82350472 0x7c2f688551122))))))) (q (q (q (q (q (q (w 0x131c077814e8d97 0x2c241bb80851286 0x305c67187d71436 0x1dc454a83bf0b22) (w 0x225412f82cb04d2 0x17b43a08891107e 0x1bf415a82790a42 0x1bf66c7887a8b23)) (q (w 0x1dc43a0c47f10f5 0x338c6e186fd0576 0x1b2c2c88dc51656 0x7c44a85ed00ca) (w 0x19644c889b10aa 0x1922c8cb17146d 0x2c6200fc01f0c86 0x147c32740658916))) (q (q (w 0x7a28fc3470b96 0x21544488279068a 0xb7c3b8401f9bb6 0xd1628c859685bf) (w 0x29ba365c20d1ba5 0x1d40d746fd8ae2 0x153c5468d908eb3 0x241e5d4860c9127)) (q (w 0x22b2489c3290f59 0x284249ec8e50a9e 0x126c30a49558576 0x434c816a9313) (w 0xf641ee84d48003 0x1a6615f83ca82d7 0x2afc56a49a3864a 0x153c32d49b58206)))) (q (q (q (w 0x2796042894293a3 0x33d24f4c38f0f69 0x2792508c29f052e 0x10a402349e58576) (w 0x28be0ac8a8e8853 0x28de5008c1d0f15 0x28ee5008a3b0f1d 0x132c6b780f70f09)) (q (w 0x2a3e0058d5e94fb 0x189c55fc34d0c99 0x1d3c2a88a8c95cb 0x247e48f8bc88e9f) (w 0x1f8a58cc25f16c1 0x28ba5d4c7e50bda 0x17b44444a2f8aa2 0xca43b34c17910e))) (q (q (w 0xf241e382bb0efe 0x29de2a48a76983b 0x2214634c2cb1b89 0x325644388891ac2) (w 0x33b63c0854f0ee5 0x1fa26afc45b0921 0xe3c47146478c8e 0x5644554d838f86)) (q (w 0xab41b64d858f86 0xf226d0c3151b1f 0x1b4436e836b054e 0x30ba6d2c69d0d36) (w 0x369449382ab055e 0x1832617c37f02ca 0x17143274da784be 0x19c412c86769b53))))) (q (q (q (q (w 0xf2c4b98d7884b3 0x25426dec1dd1b67 0x33124a8c69f0552 0xe408980910496) (w 0x370e03a81aa998b 0x35d26cac7651b29 0x6426bac007001a 0xa8a6e5c003000a)) (q (w 0x17c44694dd386ee 0x376e0b2881c9baf 0x19326efc077034d 0xeb46e14de18c4a) (w 0x159c07381a69b87 0x378e07281488acf 0x379607283ab0351 0x379e0bc81750ff5))) (q (q (w 0x1d826f4c4050b79 0x52a6f5c1e903e2 0x42436d4ded897a 0xca4279863e8213) (w 0x12f4262814a9bdf 0x37ce5bc81a69be3 0x1f126fac3970ffd 0xca444549139226)) (q (w 0x39c0a94df79046 0x1c00686f09bf3 0x39c0a64dfb8016 0x39c0d74dfd8a2e) (w 0x1c00686ee9bff 0x7a43da4e018016 0xb6c24d86169c07 0x24443a989d69c0b)))) (q (q (q (w 0x183414f89e09c0f 0x237c2a788a893c3 0xec414e81a69c13 0x59c0b486229c17) (w 0x5a64cb833882cf 0x1ec24cbc1d10f61 0x145c5e74e0d8aa2 0x383e1a385c50c9e)) (q (w 0x1dba708c3a71a7d 0x23426c8c7d51b22 0x317a709c3a70746 0x1d8270ac55112a6) (w 0x1da270bc1d103b6 0x2f0c3f44e1983b6 0x8d411c82d29787 0x385c63187629c37))) (q (q (w 0x385e0e88aaa98c7 0x368270ec1cd0f75 0x1a7434f86d10d02 0x1d3e0e8874e9b43) (w 0x3702449c1db1125 0x75c3c74e1f83b6 0x7bc3c24e2183ba 0x1c4004e2383ba)) (q (w 0x1e0a712c00d0016 0x1ea2713c1d703a2 0x389e713878503c6 0x3802714c5ed17a9) (w 0x13fc4454e019192 0x22947124e2b8f26 0x389627f884c914b 0x35d25fcc33d17f1)))))) (q (q (q (q (q (w 0x38943c64d758eee 0x38b62ac87c49c4b 0x38be3da85591119 0x227a718c4f50f09) (w 0x3802719c7a709ea 0x239271ac2c1059a 0x7b43c24e2d9c5a 0x75c3af4e3783b6)) (q (w 0x1f0a71bce370ec6 0x3aa71cc7a303c6 0x38ee0d281ab098a 0x38f610282c107ad) (w 0x229271fc43907c1 0x3842720c3a50742 0x17b46824e118472 0xf845078d2e9c87))) (q (q (w 0x38f61d28e3c9a5f 0x39164278165115d 0x2143b981650ed1 0x1492723c1b9036a) (w 0x484113452587d6 0xe9459b4e498236 0x392e0bc853e966f 0x364641e8d9110f9)) (q (w 0x2eca726c4670a7d 0x175c5d54bb3887a 0x39462d685b69c9f 0xffc57884b91641) (w 0x39561ff84e69ca7 0x350e00580071a85 0x395e41e816510f9 0xe9c5dc4e59836a)))) (q (q (q (w 0x396e1ff892a9773 0x18c2667cccf1081 0x6a272eca231a6e 0x136c53f4205840a) (w 0x2cdc1eb4a7f805e 0x23c43dc4e5f8402 0x88c2f24e619556 0x37ee3de8dfa9cc7)) (q (w 0x39963d184f51135 0x20fa68acd151131 0x122733c78d09ea 0x34ea024c0b70846) (w 0x7046a54d3b84e2 0x31fe0888c7e8383 0x38d253ec30714f9 0xd047084d4b858e))) (q (q (w 0xfb61f68a6e9c23 0x29924e0ccbb1381 0x8e469f4a6587d2 0x169e2d386a69a7f) (w 0x2792353c1ff1b69 0x7646c049e583b2 0x36fe0e88dbe9b6b 0x241a71ac23b0dd5)) (q (w 0x33c0e049079976 0x299620f8a648383 0x3852517c1d1145d 0xf9c6744e1583a2) (w 0x1dcc2a8876099d3 0xa5614a8a8e9cd3 0x160a61fc15b187d 0x8f44c5866b16a6))))) (q (q (q (q (w 0x39b614483669cd7 0x1d82737c55d14dd 0x2abc3c24e7183a6 0x1fa40e587c6955f) (w 0x1f940e587c29ce7 0x39de1d08ba49ceb 0x39c655781cb1ce1 0x165c73cc51514dd)) (q (w 0x39f60b5886a9cf7 0x39fe3df815b114d 0x20fe41f84f31085 0x1f6a740c423008d) (w 0x387663187751c3a 0x3a0e45e84f3113d 0x1e8a742c0850ef5 0x72c3dd4e759cea))) (q (q (w 0x32041328e4e9d0f 0x55c1b44e4f9756 0x29b2745c3891d13 0x29b62418ce114ae) (w 0x32162738a731909 0x1d8a690c5531a41 0x39c455787a903be 0x39c603f8a0a955f)) (q (w 0x238444d84f31171 0x3a3e41f884c9d1b 0x349a748c5511159 0x46c4cf4d278446) (w 0x388471187d0933f 0x7b60f6876a9c47 0x3a4e41c81ef0f19 0x2cee2a78b3b13a1)))) (q (q (q (w 0x2efa74ac3bf0fc1 0x7fc6cc4e9782f2 0x1b5608b86d49b33 0x2b62084c10f0211) (w 0x151c2a184970a92 0x3a660f6878e95b3 0x3a6e06f81ff0291 0x13ac27984e3003d)) (q (w 0x265e4cb87d09d3b 0x1b5606786d50f11 0x6923c4c03f0015 0x383442b4e9f83fe) (w 0x7a40ee87a89c1b 0x7743ea4997932e 0x15b42a04ea190a6 0x217c0ee87e09d47))) (q (q (w 0x5344f981489d4b 0x1fd40ee86da93e7 0x1a6619986989d4f 0x390c50982931a7d) (w 0x186c1bf8b3a9d53 0x23646178e949d57 0x167c754885f108e 0x235446983b70776)) (q (w 0x3ab619a8a689d2b 0x390a74ace95114d 0x3722757ca130526 0x10e46974dc98cca) (w 0x1ba2697c59f110a 0x15042a184a5087e 0x3ace1bf867e9d63 0x3ac42a4884711b2)))))))) (q (q (q (q (q (q (q (w 0xeec42f88d31a5e 0x2212697c3b71d2a 0x283c2ee85af1906 0x267c46986e9087e) (w 0x34bc27584f3003e 0xedc74a83bb0b3e 0x34be75488d2941f 0x283c1dd859f11aa)) (q (w 0x219c2ac87b0941f 0x167c5048a0e9d2b 0x3aac4234eb191a6 0xedc1dd885f11b2) (w 0xefc0c84eab914e 0x13fc36a8e9d01ae 0xedc7588eab09e6 0x19fa755c3bb141e))) (q (q (w 0x1ec474a8eb18712 0x2cf274ac83910ce 0x236430d87bf071e 0x282437481751d2a) (w 0x88c30e4b3d8b3e 0x7c36a899f1d3a 0x2cf427584f309fe 0x234c1dd8eab1412)) (q (w 0x18762cf8a0f076e 0x34ba36ac8f50e45 0xeec46a861d0b3e 0x18c02d840a8c3b) (w 0x23d617d83ae8817 0x283e0f881ef0ebd 0x18741db83bf1d49 0x2cf60f486f08c3b)))) (q (q (q (w 0x37ac3d881e70ed5 0x1f7c0ee885c9a5f 0x187630e88d69bd7 0x167a74ac4390449) (w 0x10e450583e10806 0x7543c94eab8006 0x335e0028cd69d6b 0x1c8600481870e41)) (q (w 0x28f651f8cd51479 0x2d2251fc4bb0295 0x245a22bc3eb08ae 0x89c64049179ca2) (w 0x2f8e1ff8be318da 0xfec66acd030b79 0x14f275bc5c71ca3 0x193275cc445087e))) (q (q (w 0x108466a42f985f2 0x3aee24f896a99ab 0x18424ecc9d90cb1 0x1d244d34ebd939e) (w 0x1c8621d87208e93 0x27f235eca7d0d79 0x7943af4a7d921e 0x31610f80c49d7f)) (q (w 0x1d82760c4f90f25 0x71a761c1e103d6 0x3afc3c14ec5812a 0x1df40f587a29d7f) (w 0x349e1178d269d8f 0x1382764c3bd04f1 0x89c6934ecb87fa 0x2d060c18b409a4f))))) (q (q (q (q (w 0x304a20cc5c50831 0x35942e285b904be 0x3b3628585969827 0x1bba767c1fb0b2d) (w 0x1bba0bec17d0302 0x2bc45694181812a 0x14246c384b70986 0x3b4611f8c8695a7)) (q (w 0x212a769c8c907e1 0x11bc6e34ed5877a 0x54417e80ec9b8f 0x11742ee40ed8296) (w 0x1eae1ef87aa9daf 0x207a75fcec31d7d 0x9c2734ec39476 0x73c3b04ed98056))) (q (q (w 0x5942974edb83b2 0x3b7e478870d1dbb 0x38dc3cc8d730fb5 0x38de750887e9ae7) (w 0x3a8645b81dd10c1 0x21fc42981f10edd 0x1dcc0f888569dc3 0x3b960f8877a9dc7)) (q (w 0x1f42750cea10fc5 0x3b9e3d8878f0396 0x22da3c1c1d50f05 0x7ac3ba4ee59dca) (w 0x1c5a507ca0f0f32 0x361c2e94ee98116 0x1e0e0e787828ba7 0x214c3ea81d90edd)))) (q (q (q (w 0x3bb61fe89249dd7 0x21643dd81cf0fb5 0x42c0a54997932e 0x17b45954eef81be) (w 0x2f1e1f28bc69de3 0x2162779c3310ced 0x25ba74cca0f1d32 0x380c42945078a0e)) (q (w 0x248e49188629c07 0x1ea277aca370795 0x3b9c3c1878503c2 0x27a64f4888c8f07) (w 0x3b9e25b84bd15a1 0x3bde3d481e50ec5 0x22e277cce0310fd 0x1f3277dc7c303d2))) (q (q (w 0x338a77ec82903ba 0x3c064cd8eff8bda 0x3c0e42989bb0fa9 0x123476dcedb1ded) (w 0x2b4477384089def 0x28c6518888a8813 0x34866908a070bd5 0x35066198d411645)) (q (w 0x1022703ce0706d1 0x1744602440994ce 0x8d42e883511812 0x1af43e64c058682) (w 0x25fc26a46bd9ade 0x16762f8859c92ff 0x35aa604c95d1815 0x14b26b5c1b511e2)))))) (q (q (q (q (q (w 0xedc13c4d6f8856 0x364e6c987709dcf 0x2f8a782c0850371 0x2904239808d16d6) (w 0x335e0138cd69e0f 0x3212784ced917c5 0xbfc6a24c85896e 0x69a785cae31b52)) (q (w 0x158c6a04f0d80da 0x3c3e17f83569a83 0x2b4e23a8ad312d5 0x55c63c88eb036d) (w 0x165c64284e29e23 0x834642c1170a16 0x26f608d89bc841b 0x2ed2607c121181d))) (q (q (w 0x173e327864d0b9e 0x6da5dac0cd0359 0x240924f1382ae 0x5412c4f158006) (w 0x9662528ab0802b 0x91c2e483431685 0x2d0e3128ae28687 0xd7264bc559192d)) (q (w 0x17c467a4f1797fa 0x6d278dc2c51e33 0x2ee078812f0176 0x1baa078c0e70dd5) (w 0x2de40a94f1d8af2 0x2de40a54f1f834e 0x3c8e05881ae9e43 0x373a792c1550375)))) (q (q (q (w 0x5bc0d34dcf8aee 0x2bdc6574f2780da 0x10c42f985e295ef 0x9845fd83f09e53) (w 0x2fee2e685b907f2 0x3cae34f86811af1 0x215a535ca6b09c5 0x74c3c74f2d97da)) (q (w 0x3cc6223846c9e5f 0x219a799c98114d1 0x318438c4f358c36 0x353430d8f3298c3) (w 0x29a630d8a689e67 0x3cde08e81190fe9 0x26d279cc97f0375 0x14ca79dc2db02ae))) (q (q (w 0xbec3354f3d8936 0x135279fc6270c9a 0x1d246454be997d2 0x3d0632f87e68e93) (w 0x2b8a386c70d0a65 0x11542214f43989e 0x260e4c189fc9e8b 0x156a7a3c2db1095)) (q (w 0x2b5227bc4f70dda 0x2ed42a0455b92be 0x3dc40f46ed82ea 0xa241b54bb58f1e) (w 0x28dc7614f49851e 0x3b0e2b98b52946f 0x3d2e2bb82070b2d 0x7f60fe84891919))))) (q (q (q (q (w 0x3d362bb81f70b2d 0x199a646c4871919 0x105c6714f4f9596 0x3d4e2d88a6e9ea3) (w 0x2e3a7aac6251595 0x2e5411f4b8f8bf6 0x1c344934adb95b6 0x2d0c7a94b9582ca)) (q (w 0x33fc2c64f5395c6 0x3b841ae86e50e3e 0x28447a9876f10fe 0x214c6b085fb1c6a) (w 0x2b8c3138adb1686 0x16c45e78da9063e 0x14ba67fcae31686 0x262c3354e358936))) (q (q (w 0x1c7c2c688b49eaf 0x24b442f83c70dca 0x33fc23f847b06ee 0x3d6e6f08bce9eb3) (w 0x330c1e482b51976 0xddc23f847b125a 0x3d7411d8f5a9ebb 0x24b42c687230dce)) (q (w 0x3d6a7aec47b08fe 0x3d6418f8f5d1166 0x1c943dd4f5988f6 0x2f3a7adc8591086) (w 0x266c7aacce31eaa 0x16445e74f5d88ee 0x3d647ae459188ee 0x8dc67d8bce9eb3)))) (q (q (q (w 0x35ac4204cfb9eb2 0x3d7617d864c9eb3 0x39847ac4f5f8c4e 0x39845658cf89cc3) (w 0x163439186a50c4e 0x3bc52786bc9597 0x293c56588b4949f 0x193425b834d067a)) (q (w 0x3d7c2c88f570cd6 0x8f4313865f179e 0x24b423b8cfb0472 0xcf667f847f08f6) (w 0x3d3c1b1c5b106c5 0xcf619e85490b23 0x15241bb81f116b9 0x22cc4cd87771976))) (q (q (w 0x19422d8c85d12f6 0x35da32fc5d119d6 0x11fc23d85b11eba 0x197e33286630cbe) (w 0xa4c2cf8a1311a5 0x3d5232fc65f0cc7 0x11fc23d85b108ee 0x164667f85910cbe)) (q (w 0x16c62ee845315d9 0x164667f85911109 0x197e07981d514bd 0x293e56f84170b6d) (w 0x2a4252fcdf710a5 0x73c3da4acb83aa 0x2bb60ac8b9c95bf 0x7a5aec3bd0fad))))))) (q (q (q (q (q (q (w 0x364c0db4b9d9dce 0x2d7400f4ceb8fae 0x3b9a00fc3c31b6e 0x7e00f8855076a) (w 0x33ee2438c331cf5 0x252a67fc3bf1d91 0x162a4a5c03b0226 0x1d0444d4d778a9e)) (q (w 0x3b26013814a9b6f 0x37ca6fac39b1be9 0x15242c64df38156 0x3d3e06f81a69dcf) (w 0xc0a7aac2b10625 0x16cc324430385f6 0xb7e15d82de9eb3 0xb4611a823905a1))) (q (q (w 0x3c3e3248f0f0c9d 0xc527aec3b504f1 0x7ec4b642dd85ba 0x3d8619389ba9ebf) (w 0x209400f87950d7a 0x12244b74f638fae 0x80c67d4f658d96 0x25bc2338ce899f7)) (q (w 0x1cc454a85bd07e2 0x1ffc2e48dc504be 0x19a422a8399073a 0x3d9e2f688951436) (w 0x131c203802f029d 0xfc42338bd11ec6 0x2a542de84531b26 0x9a413382b50e62)))) (q (q (q (w 0x8d42e48dc504be 0x9e444d8f67112a 0x8fc3218b4e880f 0x1bac1678ef08c87) (w 0xe643158b4f99c6 0x17b444a86430ffe 0x21547b38407047e 0x167c2f183bd076a)) (q (w 0x226c11f85ed04f2 0x130c44a8b4e880f 0x226c2f686690cda 0x97c7a885bc8c57) (w 0xdbc31585c91b8a 0x226c2f68895076a 0x2b6a315c27904fe 0x17b43368cc116f2))) (q (q (w 0x190e11f859f046a 0x167c11f862b080d 0x18ae0aa8cea880f 0x7c1948d3513b1) (w 0xb7c43d4b4f913e 0x7c3ad86e70792 0x12d40bd854485bf 0x107c2a78523111e)) (q (w 0x36ac571889106aa 0x19642a486191e86 0x2d3c44e82df0cba 0x17642f887ff0766) (w 0x167c11f88950bce 0xb7e1bb8855113e 0xece6d58c071b51 0x33d450887310eaa))))) (q (q (q (q (w 0x2bac52a4545913a 0x245423d8bcf138e 0x1d74308849710f6 0x276c27586dd0a92) (w 0x34d43178bf1078e 0xb7c2a286350652 0x166444a801f06ee 0x215444f859f047e)) (q (w 0x14a4026800085bf 0x33ac30880a50b1a 0x1a3438f80ff01f2 0x1b946da869b0eba) (w 0x1f5c6c986dd0dc6 0x1dc467f82bb12aa 0x21ac3fe88911b6e 0x166413c835f003e))) (q (q (w 0x3d7442a88250652 0x224464b84071a6a 0x227c44d801f1666 0x3d7442a88250652) (w 0x18aa000c4071a6a 0x7c13c8375077a 0x176c3aa8cf4809b 0x184c16a804d04fe)) (q (w 0xd7436e869b0eba 0x8fc2cc801f0ee2 0x20947ae82df10aa 0x444e83b304f2) (w 0x1d0444d859f080e 0x15245d3404d9136 0x21ec6bb858b111e 0x1dc41ae86e50e3e)))) (q (q (q (w 0x2b8c44884eb0e82 0xc7c02686191e86 0x7c000889d0766 0x167c11f889b112a) (w 0x3d7442a8407113e 0xef46c98f62809b 0x226c2e28907069a 0xb3c20382790b3e)) (q (w 0xaec0268239046a 0x1367ae88550ee2 0x1d0402680011139 0x35243db40019136) (w 0x15242a78559111e 0x2965ac8ace809b 0x22745b08bfb0c91 0x181432b86190c36))) (q (q (w 0x11c400088950bce 0x1c6c4c9889f112e 0x11ec448801f0b1a 0x16ea16fc89b10f6) (w 0x251c3ff85c90492 0x1e52124c0e301d2 0x255436c88550402 0x2de45bb889d1a6a)) (q (w 0x55412481a5035a 0x119c13f853108b2 0x17742ef842b087a 0x1b9c4ac88f905be) (w 0x163439187190e3a 0x7c052888f0a9e 0x1dc45e78001104a 0x225c23d889108fe)))))) (q (q (q (q (q (w 0x11dc44a8eff113e 0x226c44c827910f6 0x14c40ac8b5c8493 0x10ac21c888f0767) (w 0xb7c38c85dd12b2 0x9243db85590b1a 0x225400f8eff113e 0x11ec44884770002)) (q (w 0x9e444c889b10f6 0x1c644ac83b28493 0xece00f85510b1a 0x153c2dd82df1b4d) (w 0xe7c6fa889f0b92 0x119c44783b30f6e 0x413c842b0872 0x226c43d847b1122))) (q (q (w 0x9261248899112e 0x17b416f804d113d 0x224444c82490bba 0x226c13c887b08f6) (w 0x1ab435f40018002 0x27f431b8c8a809b 0x1c4c3648103195e 0x126c387873b12fa)) (q (w 0x13b427886f28493 0xb7e686858e84f3 0x279a1d9c61b1015 0x954009828b05e2) (w 0x4c41e580bb025e 0xafc77940138372 0x2ee1e483c7057a 0x36ea12ac3b90fc9)))) (q (q (q (w 0x33dc2a042bd86ee 0xe7470042bf8a7a 0x4c1e342f18732 0x46c09086ee8027) (w 0x213419488388243 0x22ac0b2884a880f 0x14c671088588a53 0x1802227c44f0b4d)) (q (w 0x270214fc29f0cca 0x2bb22a2c2330bf6 0x257c74545bb9afe 0x180616d8d7b0bb7) (w 0x2e0a315cbd10b21 0x1252317c9fd12e6 0xa4c2ef4635883e 0xde411546378cda))) (q (q (w 0x262c5dd8a1a8d5b 0x1cba35fc477179e 0x33c4ce46e38872 0x1cbe0ff8cee8e27) (w 0x23a2247c5c3091d 0x7fc03d45c38872 0x1d061f28eec8e63 0x1dc619380f31375)) (q (w 0x1e5619381d51801 0x5240a684271495 0x1ff615a8dc4884f 0x2763758bcf0139) (w 0x2f023ffc1730349 0x3c8a28ac5150a36 0x298432740b5816a 0x3c12325c64b0c4a))))) (q (q (q (q (w 0x36b4092480b83b2 0x1ac426848258a12 0x14c60ea85308d63 0x21ee71187990fb6) (w 0x30cc24182070689 0x22467968854868b 0x1efc3bc838f13c9 0x22e244ac85f11b2)) (q (w 0x345c32648979cca 0x144c6f0489d97be 0x2096412864c8a27 0x22ca44fc6470fb5) (w 0x2dc49649479bd6 0x3244520499d8392 0x27943bc49e79902 0x122525c85f0fc2))) (q (q (w 0x348a037c00300de 0x243252ac9c3068e 0x1474327490d80fe 0x29bc2914a61868e) (w 0x36ac6d484bf083e 0xc20545239976 0x2b3e229846c8817 0x133a2edc5db1555)) (q (w 0x3ad43ea4aab892e 0x2bb62b48bbc95d7 0x3d5a599c8f91bdd 0x162a5a7c3e70c4a) (w 0x13cc2c74b5d89e6 0xf9c24f8c64974f 0xa562d7829497bf 0x2fee0fd85610b2d)))) (q (q (q (w 0xf5a600cea3132d 0x1daa603c2c7069e 0x3b6c3d887d1039a 0xfb61f583ec9923) (w 0x1642084c1130211 0x4ac29845918682 0x325e13f8cb68a63 0x2d4a105c20b180d)) (q (w 0xb2c1a14b538ad2 0x301e0fa8f268687 0x115a5a7c3ef169d 0x26dc75c445788c2) (w 0x1dc60ea8770936f 0x1ba65bccbb16f1 0xfbc5ef406f8466 0x2dd66c38b7487df))) (q (q (w 0x3c425efc99b19c5 0xd043154ce3839e 0x145628e85148c57 0x190a247c3e7091d) (w 0xfa43a046438b56 0x123e1f5848e8e83 0x21415d88ed036d 0xd3c1a4800691db)) (q (w 0x2fee28e8bfa99d7 0x1f32677c4f31291 0x25345ae4a1d943a 0xc72d8c6c929b) (w 0x321c6408c9b07fe 0x2db64748b6c98db 0x1eea67bc2090b2d 0x2f442224cff82b6)))))))))) (q (q (q (q (q (q (w 0x25ec5378481096a 0x25ee24d8672888b 0x1102686c7d90fce 0x17c112444188a6) (w 0x3a4c4214d3580b6 0x389c74387989a93 0x1cce399852e9af7 0x209a6bfc5ef0b61)) (q (w 0x6ba6c3c79701e6 0x62e0c8818b00ae 0x21326c9ce0b0351 0x1f526d3c78d066a) (w 0x16c0c84db79cae 0x378650e87e69b77 0x2382203c4071039 0x37d641988630652))) (q (q (w 0x2e0a4e2cd7f1389 0x42c74d4e0b8652 0x395e47f8eee9c43 0x362743c54f1119) (w 0xe3c4274e938216 0x6a24dcc9b90f5e 0x3a1c43e418b8316 0x2b261bf8ac89d0f)) (q (w 0xa562ee82950bc9 0x1fd274bc43b1d2d 0x135275ac18302fe 0x219a4bbc31512ee) (w 0x3ae62a4854f1436 0x12ba776c3bf1259 0x2cfc2f14ef3823a 0x3c1602280c6967f)))) (q (q (q (w 0x1dd2788cb711701 0x34bc3dd885903ca 0x3c8e28c864e9a5f 0x3c9e01c81f90295) (w 0x3cb63c283350fcd 0x24fa08fc11f1aa9 0x12241a24d5582f6 0x1ffe06f87fe868b)) (q (w 0x123a7a8c0391745 0x120c52b8ce1091a 0x1e0c54e4f5788fa 0x1f927aec7d10f52) (w 0x3d8e3ef896f16f6 0x1f443c283351eb9 0x1d8c15d88129ebb 0x1f7c642820d0392))) (q (q (w 0x872106c3b70fa2 0x1844061821f009a 0x126c68683b30a5e 0x1f5a026c7e70fb2) (w 0x1f64198804d041a 0x1d4c3ae8959060e 0x1f441c787e713ae 0x12343f2404d876e)) (q (w 0x134061c3c71db6 0x275c3ad86e71eba 0xedc3e8838f13da 0x3d8c3f387e90f52) (w 0x30cc4b78a670a92 0x12dc4b5404d8fbe 0x8764ae89a6841b 0x3482409c47d1db5))))) (q (q (q (q (w 0xe3c67e495d85b6 0x1f3c0618cfc990b 0x1ea402687cd12ba 0x1b9c53387d91866) (w 0x1f9c2a489d70eb6 0x25bc3f487e516f6 0xed46f040c38fbe 0x33f464280c299fb)) (q (w 0x2dec3f3895d0f9e 0x1f6402687cd0fca 0x1ea44b787e914ce 0x1363f087df1866) (w 0x1ef2061c3471b59 0x25b43ef8777039a 0x3c144b74c85955e 0x8d411b834f154a))) (q (q (w 0x33f62b9856f0aee 0x1de43da81cd0fa9 0x175a642c577190a 0x8ec1198421176e) (w 0xb6c4f88c8a8843 0x54417e814a93e3 0x5646b487ae976f 0x36b642e896e9a43)) (q (w 0x3b6e2bb87bd12dd 0x34866b18d211081 0x214a407c80f0369 0x322a6b1c7b506fa) (w 0x1ce436889a71432 0x1e5c19388569433 0x207c0ec87669e0b 0x3d8e06984ae9ebb)))) (q (q (q (w 0xb9c06a80cb034d 0x376e6ed88268197 0x215c4568ead0f2d 0x1234648488f911e) (w 0x1f940e787c29d5b 0x3da652b8b229ecf 0x13e63f384f90f09 0x295a7b5c4eb1aed)) (q (w 0x2bac4294f6d87da 0x2fb44d78c0a95d7 0x3d9445d49af8936 0x7940f487a50efe) (w 0x18da466c8cd03c2 0x117467a46378bea 0x3dc61f58bce9edf 0x1eea6bfc49d1afd))) (q (q (w 0x26d43ed4f7383c2 0x2d4c5e84f759052 0x239e5d688e69eef 0x163a7bcc7230b1d) (w 0x14c62c2853109fe 0x1a943648f55126d 0x1e3c07985310e46 0x14c651b881f10ca)) (q (w 0x299a49bcaf306d5 0x97c6b24af38912 0x10a212fcca319ea 0x7643f2442984e2) (w 0x1f327aac8630efa 0x33ec7974f5d9eba 0x33ea797c85d0ed6 0x7540ec875f0eee)))))) (q (q (q (q (q (w 0x92476e4f2f9e5e 0x186c64542498936 0x28ae51587229ef7 0x71a298c5310fa1) (w 0x6aa7bec08f021a 0x2403680eb0602 0xcec14e8cc281d7 0x5244a581a70316)) (q (w 0x44c01c81ff01ce 0x2dca180cdcb076e 0x1f443c78e2309ea 0x39c6f683009297) (w 0x252c089803903fe 0x215c0b2847d10b2 0xc061db87d11072 0x33161db8cc510bd))) (q (q (w 0x55c4a5847d10b1 0xedc66287d10f62 0xeec41c83bf10aa 0x3aac430494b876e) (w 0xefc04888550602 0x246c4a583b70776 0xc061db87f510ba 0x3cd24a5c1650a65)) (q (w 0xa0c48189c91a7e 0x3bb443285e309e6 0x11ec2e2860510b2 0x2f742e0885510c6) (w 0xeec3fa830110be 0x3cbc43149c9876e 0x126c5ca8eed1922 0x2724215843910ae)))) (q (q (q (w 0x2141dd883910aa 0xc041df87d10ed6 0x100c2df823f076e 0xedc3fa885f0496) (w 0x215625a814a8603 0x1e024e4c4f3099d 0x25ee3b9877f12f6 0x33166528c030b2d)) (q (w 0x37b63be80850fc9 0x310411f8ae111a5 0x1417382390506 0xd1c089831d0006) (w 0x2dc417c4e238776 0xc744e180051c46 0xbe61dd83470226 0x354432684c707e1))) (q (q (w 0x2b3c52a8b71029e 0xc401483470226 0x1e8a17cc2f90046 0x29563f285291596) (w 0x211c565c5c517b9 0x2dcc3d14e239096 0x26ea5b9c7e51172 0x3d5418f8f3581ea)) (q (w 0x193406187e50f46 0x2ef451488e7092a 0x140018301173a 0x2445658d8900fe) (w 0x31745ac8915076e 0x100c50580971d2a 0x2f742d685cb0776 0x32a061cae1047e))))) (q (q (q (q (w 0x117c18e82830472 0x109428882151882 0x127c5a2850907e2 0x31745ac89150186) (w 0xeec0488097004e 0xc11f8a0b1d2a 0x2b84201824b076e 0x2f742d68acb0b96)) (q (w 0xc7248a5a8187 0x14a45b940cb95c2 0x21ea212c7e5112e 0x30da52dc3b7077e) (w 0x23b43e189b106ee 0x14a46f68ce3185e 0x212c45587e50efa 0x11f44b58f551472))) (q (q (w 0xc045ee85ad076e 0xeec1df8003000a 0x16b656580c30196 0xbe443d84251739) (w 0xeec1df83b70b5a 0x30e56580c30196 0x2352065c0850f01 0x229a212c47b0186)) (q (w 0x26c63f085ad985e 0x296c2c7831f0da9 0x217445989c31976 0x303c2758b6b0a22) (w 0x1b562388425076e 0x22d45ce84f50f3d 0x18ac64e88d89387 0x11c471188d30ef2)))) (q (w 0x163c39186e708fe 0x296c69189c3116a 0xc002830105f2 0x30c21286d50776) (w 0xc063738c9c85f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(10,16616688727486171559200523809223426057),(14,12619041168280206852168),(15,14362001441),(36,435805674616520401644369838214),(38,1013431425616298014),(41,240188176272918695816980611104),(50,76473450484243692306800785),(52,12953460790),(55,53199119357152700186869899),(62,435806883542358030672054009992),(78,1085492868750229647),(79,1121516168412782793),(82,71032804604059206840443037),(89,139103523512508),(90,8117414166479464726673),(93,7870367244415686452791706793541649),(97,1121523314701295751),(98,111838700131437836789006420),(99,534854176828936409132123234440),(100,8117414157133615882380),(101,1134986279256317967),(104,98416425255046),(117,4462655047742850250367179798225035),(118,534854175943384603354314457224),(120,8892357550564976009361),(132,824242854582894622),(143,968374535332282392),(144,1080982120351064202),(179,122407096840672632358789126),(180,2434136759790973803798492227059736),(181,188022327369750),(190,1080966725577695366),(192,8855369487924423942278),(197,4462669911486872350414054800654482),(198,7822338331537795268742),(223,8302007727800959885463),(224,85222285762590),(246,7084198295981418356761),(254,9335079445721628532881),(258,66498041368780108440174737),(261,869298093518168209),(262,1026944424931385551),(267,80273610948643),(269,1342104577746755594),(270,1562782060006268954),(271,2900067),(272,91819019944070),(273,94018043199622),(274,1026941125121343642),(275,124804368777350),(277,14905419600110310195234),(278,92918531571846),(279,95117554827398),(280,99515601338502),(287,1917155),(292,36573400654127493898756127),(294,100066833784966),(295,126456052375686),(298,16107708446),(300,8523382168583599734931),(302,125732122414916735919767560),(303,9187564045975429071030),(316,123314123386405015691821122),(317,7504798598752325002636946477219874),(321,102266125508746),(322,128655344107691),(326,1396182408629731369),(330,1058470170803470504),(333,129206173704365),(335,130307833176253),(338,777520038636113978410867769393),(350,57123921881760154756759566),(351,66499000698567076326113426),(360,131954281717937),(366,1396146123604934675),(367,3579078226250094084118),(369,102266796671155),(370,100067639189650),(371,102266662445202),(372,102266796662930),(375,14020088496554242416693),(376,1139542659805175976),(380,1121528812259434631),(384,15975443353523980599313),(385,136904768463029),(389,117570471193471488694116358),(395,1121528813870399704),(405,117570471175457090184601610),(411,2028399433919380983149711151349784),(414,76473745654660274002067614),(415,869296444452053046),(416,139104932995265),(417,8892371075658583056529),(418,1121521666641600657),(429,1116998273120780440),(430,1441187618644819985),(432,1000367381845464068608345047074),(433,1139547611366039759),(440,1139539913039519931),(473,4612231004015582208029),(496,1058470170803519626),(497,14794739153262386675778),(502,16175079629),(503,1139531116678127770),(506,179225227747334),(508,1121523315976560841),(515,9150449853955188408377),(516,569521335145023207765188395208),(517,1035945575932190859),(524,75264524642109967430238414),(525,8523413693231168536710),(528,9335156015162772258989),(531,564567458592767445992035500180),(532,128102769434758),(534,2804242887868810346502),(535,1013430327044595917),(544,128657491869899),(546,76473450434699700440080590),(547,128657491845258),(550,4021727996733640753158),(551,4021809071424283148322),(552,15200603556079129411596),(555,130306826485965),(556,111611974123661),(561,7564011834922329391252),(565,71032730763035317487394954),(583,1080982672120594589),(590,1085496717980950733),(596,119861331779735),(600,226505905635360),(617,3579064714900315308054),(635,168796671290074395025922142542957067337753),(636,9150296712869919252510),(643,9335079445721964552407),(649,1139547610023633080),(650,9335110972568892022937),(652,1121521666642092236),(655,1121523314298642585),(656,76473708761182573084483798),(657,75264524642103368145567896),(658,9150593986187239162008),(660,1080983769818849307),(664,74960485185573317100970048),(667,14832787611),(674,9335169526511208628397),(685,11621840609843316252698),(687,8302021236950171861131),(691,66196547657538609962229900),(705,9335156008563756302517),(712,139104932995288),(717,118211795427475),(718,1085497817761079469),(719,1884387),(720,129757607059595),(721,8892199940522547437706),(722,197919140020264),(723,4021732510230617849890),(724,74959267578856266007511130),(726,69521277971243006419009567),(728,1062978719844090062),(733,37782289539703984942719001),(737,1058466322848489614),(743,75264524628593670587252920),(745,9187577558973267247304),(746,1117020816129196200),(747,136355549880488),(749,37781108803955435071840278),(757,11585118278274758623261),(763,8670987640872774353051),(766,139104060121269),(767,1080994218401956012),(768,4611951761044053139481),(769,1135039063399170220),(772,65288672696703320975310984),(782,1117019163707097185),(785,14942159955973048975366),(789,9335174030111171969228),(790,138555110105305),(791,37781330205429911982964758),(792,136355885252788),(793,138554908508340),(794,1080987070435524752),(795,1139539913509404845),(801,1139543212111134889),(803,9298140884736309698590),(805,76473745614134474224230584),(815,2398324453952576544793),(816,963853886832238615),(817,1139543212312469677),(824,14351864145614343323654),(825,1666400589724663858),(826,14499438098204019736582),(827,14315123789751604543522),(828,15089733908562725388294),(829,14499591230488700059682),(830,15089887040847405711394),(831,37783396411922746716946464),(832,3449143),(833,3481903),(834,3514655),(835,3547451),(836,37782916774058281973399612),(838,3481873),(839,7121262966551994310710),(840,3547409),(843,3547417),(844,11806461178465904492561),(845,3383583),(849,1121530462063755417),(850,3547423),(851,1026944420635943057),(852,14794739135668052885538),(853,3187043),(854,1000285777286429109445917474850),(855,14942313105852063088706),(856,4280040989702083723286),(857,80273610948675),(859,3383599),(860,14942159955973921456143),(861,3383607),(862,963870386419859479),(863,9335137998015148286159),(864,1860019085455581206),(866,121508719665298),(868,3547447),(869,1026944424863801489),(871,1860019635412721690),(872,3416379),(876,13872496542762679066649),(877,711649014735487006),(881,8670996659618042208395),(883,3547457),(884,126453636219014),(885,132506453704849),(886,8117553784115227156620),(887,131951194357894),(888,702641815480746012),(889,15052993570294320398402),(892,1139539913509396685),(893,9298276004824792498293),(894,1085492869623160989),(896,3383639),(898,29319845736440270485192726),(899,3514711),(901,1085497268139204777),(902,1292583126337929242),(904,3514715),(905,120960977133715),(906,1121523864993988761),(907,128652659474566),(911,3514721),(912,986405980031377547),(914,11806208973589243494429),(915,1950094376806252576),(919,65289410557456870878118033),(920,61661563205473305934012554),(921,27808651527870649867649038),(922,4464634531228745654297),(923,1670904189352116284),(924,3416435),(925,3449203),(928,118210990121095),(929,1950089428668399638),(931,3088737),(932,35062206468091818094813210),(935,29319808829440772280672285),(936,9335151511563212128460),(938,864792845160382608),(939,27808651491856696322809878),(940,66497856833787026402869393),(942,3383667),(946,123617277192009961460531234),(952,2398324453952106733582),(961,864778000343957537),(964,68915413320603656676008073),(970,2398324455051618361358),(981,445875056015392774),(997,8412728729038447386839),(1014,819735405792378934),(1016,837749804301860922),(1018,864771402066083904),(1019,10588976081698453446681),(1021,113259496685702),(1022,9335137998015349202993),(1023,56826413324833400894414988),(1024,981864992377716826),(1026,1008886590141939808),(1027,36574286084320138514333728),(1029,1288065229636419601),(1031,27808651527870649867649046),(1033,8301967165164052029473),(1035,9298240006267967611082),(1037,1135006073687965820),(1042,616567892340979451651708567686),(1055,8265105217604838694970),(1058,837768498281513018),(1066,64383085141138172070232200),(1085,1008911880251703329),(1095,931005870987166365753912754266),(1096,103371201321342811081539606),(1097,37782510941183409924595729),(1098,76170813002772444426264598),(1099,1080987070233772121),(1102,1121516168144158866),(1103,9298167939323516395550),(1106,981883686357368922),(1120,126455918198952),(1126,9335169459979681013789),(1128,124806650757288),(1139,8670996655769617293516),(1140,113813011112078),(1141,2629919),(1142,2398346963154150572049),(1143,1117024664016846937),(1144,10551947470165694996502),(1145,770202407363797126),(1146,7084401006901038776476),(1147,1292568830941724704),(1148,3449209),(1149,1697892797673570336),(1150,8264979067335235330075),(1151,1026940026482163865),(1152,26599578134303431016497166),(1153,4464634540575601393696),(1154,4464634536726706454560),(1155,76171514199765411257778348),(1156,1035947773545144347),(1157,2892063),(1158,1589849285690908694),(1159,3088695),(1160,3383611),(1161,9150404801458388541468),(1162,1058466873409683663),(1163,9150666051479267909830),(1164,8523422700980246069390),(1165,125358554341521),(1166,1080983767806124125),(1167,11179118752074287013902),(1168,86441553801713007995387935),(1169,1080969474154668091),(1170,8412683683694915035271),(1171,10551947470165694996494),(1172,86441775180659589822799886),(1173,8412692695292820635790),(1174,1008911880251637793),(1175,932354533937037328),(1176,11437526296992653131814),(1177,11806479192865622130736),(1178,14430052502),(1179,37783211921946417352228890),(1180,139104596893867),(1181,2629947),(1182,9298276025712023183453),(1183,8412728727934975844506),(1184,1139543212648317130),(1185,19647258394216945615552526),(1186,3121505),(1187,1031447472856350753),(1188,36574286124867380446691360),(1189,12765556771658043711519),(1190,11843354684208932642848),(1191,37782510941170765541015584),(1192,1292563883072299030),(1193,157786428899360),(1194,11806461178466844016657),(1195,76171182131347190535807180),(1196,3383643),(1197,1589821252104241226),(1198,4612231004014038671389),(1199,2580767),(1200,37783211917454912755327005),(1201,716156463526002742),(1202,1134987379708313724),(1203,1026944424931451087),(1204,9335079445721628926112),(1205,125359426797775),(1206,9335079445721024561305),(1207,1139536065151606984),(1208,1589806406616612896),(1209,2629943),(1210,1445686270402805782),(1211,26297162157928486757777430),(1212,1292563883072208918),(1213,916151800548384049512738865168),(1214,3449175),(1215,1292580927314640918),(1216,3088727),(1217,1292565532406898710),(1218,1292563332980850710),(1219,7896026205551691227270),(1220,1666395639909113906),(1221,1139536064883155144),(1222,1396148323769171990),(1223,9150593984536427307062),(1224,1544788004408139807),(1225,3416445),(1226,9150593972441799458873),(1227,1008911880251736097),(1228,14315123807345938333762),(1229,16980418748),(1230,554655172533157426116802183201),(1231,986407080079843475),(1232,864778549428609088),(1233,11806208971389213605905),(1234,18136064257745605194104854),(1235,1414163272303042586),(1236,12618009843415447429145),(1237,1139543212178546909),(1238,3416411),(1239,27808651554922486080708630),(1240,69521278119894779873943584),(1241,16913277052),(1242,26296202859679909463449626),(1243,990912328639283339),(1244,1135009371148263485),(1245,19647110820264355939139598),(1246,972895731307700371),(1247,203426094669906),(1248,9150670557827942449320),(1250,9335137998015014060238),(1251,1135030266030686301),(1252,12618117935304398225478),(1253,138554573168812),(1254,131956429463696),(1255,3039553),(1256,14020088509750865256508),(1257,8080646800016091431062),(1258,1116998273120780461),(1259,1711436585998450748),(1260,37783211994006760236449824),(1261,37783211921949166198521888),(1262,2842935),(1263,3039543),(1264,9298244509318241558704),(1265,3121463),(1266,292766963208470545),(1267,8523364149784292212875),(1268,1135020366264541245),(1269,299616551934913580619228512281),(1270,1135043456143368222),(1271,3088755),(1272,35062206468091268137672726),(1273,455612715245090992391564951686),(1274,1117021363333701687),(1275,8265127720761850642528),(1276,571996609764109550677930729494),(1277,1445688469694636058),(1278,1396148323836420118),(1279,1445687919737495574),(1280,1116976274834137143),(1281,19647258443765338347929626),(1282,1085492868750631116),(1283,3121467),(1284,129207784136843),(1285,1058466322848465038),(1286,72846488503903778604712080),(1287,1008889889078911009),(1288,1121528813870096557),(1289,1139543212648317098),(1290,203426093613106),(1291,13651730155005782278194),(1292,1032518465439075042392178876442),(1293,1139544862318485724),(1294,7084369466306188484638),(1295,1666385743700254775),(1296,9335079442422691348680),(1297,136355885293748),(1298,68916704763853643288092819),(1299,139104060407989),(1300,134704537428114),(1301,1589803657770450986),(1302,1117027413601517748),(1303,3579078226246335963158),(1304,138555109785717),(1305,1058466323049865370),(1306,1040455769877454919),(1307,1116998272919207993),(1308,131951059542065),(1309,1116998270905163831),(1310,68917073721254765286047891),(1311,65289853522512868277403784),(1312,1040449725315760270),(1313,1058469622188712090),(1314,16443482301),(1315,1058469622188785869),(1316,7084252354570109820987),(1317,8486367051905931640854),(1318,8412710711340798935190),(1319,1044962122311319758),(1320,118211594494102),(1321,8412701704141543784598),(1322,708174246064032567532456697921),(1323,1026944424662982860),(1324,7084401006900703273116),(1326,8080646800015419990166),(1327,1117005970171936825),(1328,1121523865665069209),(1329,1026942225236975816),(1330,16913473737),(1331,1026944424931451080),(1332,13872514559909296537625),(1333,8154442784060074016914),(1334,8412728725735952531601),(1335,132506453811412),(1336,1135044010866049236),(1337,123709555318944),(1338,123709823721632),(1339,139104059367485),(1340,3121495),(1341,990912329109119178),(1342,1697889498870243350),(1343,119310837670039),(1344,29319845722916825407553568),(1345,7637843847213575487627),(1346,209463475404832),(1347,136905573990569),(1348,14631493833),(1349,27506309415035391927640086),(1350,1292586425544015904),(1351,1026919682631098536),(1352,10551929440923711389721),(1353,227808473500905415388657041430),(1354,15503794342),(1355,1121520016703504534),(1356,139104597278893),(1357,16926990841650492131688462),(1358,11806479192865420607517),(1359,849303339624973870246088081440),(1360,188572754444320),(1361,1135044011470029001),(1362,1026944424662892697),(1363,157786428866592),(1364,3579064684661128249358),(1365,1540347076943732806),(1366,564565645462391544464620978314),(1367,711654513233231905),(1368,1040449725517127830),(1369,12765709902292852490266),(1370,29319845736440270149648410),(1371,4280086028447740739658),(1372,900821639964467334),(1373,1139539913509298381),(1374,1544765462205054998),(1375,1121530462130839705),(1376,16926990841650492131721238),(1377,3579064684661128249366),(1378,1085494518957400233),(1379,55616491349509745386070151),(1380,37782916774043986778521632),(1382,118761685926023),(1383,113813212414094),(1384,8486475169637500305608),(1385,75264487735110471641653455),(1386,10551929453568162258970),(1387,931024605758134528723592339478),(1388,542278793642921171429886263318),(1389,9335174030110903435433),(1390,1121523315976364201),(1391,927827289507635231),(1392,1040455772629557383),(1393,1121530463808970968),(1394,1139547609419391129),(1395,1058466873409683661),(1396,11437373169657520209951),(1397,927847086959034401),(1398,1139531116610969805),(1399,8670983144970466771151),(1400,1040450275608510671),(1401,1026944424931451025),(1402,10551929440373620023313),(1403,6937292252650342671580691286982687),(1404,120960977551387),(1405,76473745632148873740386504),(1406,10552235715936553009183),(1407,75264524642109967228846280),(1408,118761685434451),(1409,7708108006276379231926934898696224),(1410,12765709898993713274909),(1411,1139543212648267957),(1412,1139547061006074068),(1413,3039579),(1414,544757697290793403921059741836),(1415,29319845722916825340444701),(1416,127558852821031),(1417,13873572905823675023437),(1418,972895731106177177),(1419,1139536064882999453),(1420,8560329705972183736487),(1421,203424885522482),(1422,1139547061006074073),(1423,11806461196059701379097),(1424,981903480452710598),(1425,1040451375187288265),(1426,1085494518957662409),(1427,203433408626738),(1428,1121523315976626377),(1429,132506990485680),(1430,8412683683694915084441),(1431,1044962120432017577),(1432,972895730301067417),(1433,127243907094933251748798519),(1434,9335169526511544533204),(1435,8412584596254762442891),(1436,8892199941622528737425),(1437,37783211944481459865616416),(1438,47153494035810483368894497),(1439,8707921659766699933834),(1440,1058466873409265803),(1441,9335174030110903435477),(1442,1040450275608019079),(1443,3579082699059637731350),(1444,990912328907784394),(1445,8892357587952868188320),(1446,203424885801042),(1447,1139547609620979900),(1448,65288783476248604570755208),(1449,1139547061341610189),(1450,235851754471456),(1451,1414224295265525810),(1452,1026942225773822109),(1453,1040450275608092807),(1454,12987052816778924843040),(1455,4612172460517417549853),(1456,1044962122311057576),(1457,193528609906720),(1458,1121523315238314134),(1459,990912328639144093),(1460,1085496717980852429),(1461,1121521666105204940),(1462,8744783628215493673102),(1463,1040450275608289415),(1464,1121521666105114777),(1466,1135044010866090200),(1467,76171514199764864455123160),(1468,15302631641),(1469,9298280541963484430557),(1470,9335174029561080512725),(1471,1139539913106604205),(1472,1121523865061171353),(1473,11806479192865622130720),(1474,11806479192865622065184),(1475,1139547610493149365),(1476,1139539913106481325),(1477,1139544861982810317),(1478,138554908508349),(1479,1139543211641249949),(1480,1139539913106366621),(1481,1121523315305275561),(1482,27506087995559712257204238),(1483,864788446711185552),(1484,309514329630174497402702397472),(1485,5050916748228279694518374927654944),(1486,14362820694),(1487,1040455772025569414),(1488,1121530462130856089),(1489,53199119357155448965939336),(1490,1008905284121591904),(1491,1585333595798167584),(1492,139104127008798),(1493,1044962122311327951),(1494,1058466323519676623),(1495,1121515068766748853),(1496,9335151509361906786461),(1497,1058459725174284427),(1498,7084369463005371957271),(1499,7969808679346279465096),(1500,1139544861915488429),(1501,1103511116020621519),(1503,8412701696994047139994),(1504,76473708734157127096631496),(1505,9298167906338033598497),(1506,64383048328715367900954771),(1507,1008927827197239452),(1508,10551929453568162258958),(1509,1139544860908855453),(1510,100066833784975),(1511,132506453704911),(1512,9335137998015148269772),(1513,1589806406348177440),(1514,1085497268072095913),(1515,9187564043226314367183),(1516,226505905602592),(1517,235851754438688),(1518,1044962121035997319),(1519,139104060244156),(1520,69823509840560302735933586),(1521,8523368657784717525126),(1522,1044962120431968425),(1523,1040449725315375251),(1524,1670883296013762582),(1525,1121523315305160857),(1526,1540281106246066198),(1527,5903674262249538740366),(1528,37783396371375504784556064),(1529,27808651550416138681237526),(1530,65894427130827613953769618),(1531,8154447287659701821638),(1532,1139547609419407541),(1533,9335174021314004639897),(1534,176478126538784),(1535,9335174031760506552548),(1536,626465367804920604102992543777),(1537,1121521666642092239),(1538,136905372475561),(1539,8117283551094550700171),(1540,11621863147636018077725),(1541,12765561280206010277917),(1542,116009685147786),(1543,972895730905047175),(1544,57128644878783260614418486),(1545,76171514199766513923932342),(1546,14564114486),(1547,16980484302),(1548,6715331001493094449206),(1549,1013428126947156118),(1550,96723215973965195295293472),(1551,74960116147105199498666038),(1552,8412692694743064821902),(1553,8412683685340961161351),(1554,1116992771535577142),(1555,123615100291544634567647238),(1556,11806479223652350337056),(1557,114859759342597481028821024),(1558,14315123796898967068706),(1559,4612095881731566207007),(1560,122407096840658888262115334),(1561,1026944424931295389),(1562,29319808829428677921341469),(1564,14905419607257672720418),(1565,819754099772031030),(1566,1666456665086435410),(1567,29319808829438023770046493),(1568,15772262570),(1569,100059853537310),(1570,819708462119526417),(1571,3772978823959819992306895168987158),(1572,123708951150646),(1573,120960977551507),(1574,106115086336030),(1575,1121528813669064921),(1576,37783396371375504717447200),(1577,29319845736440270149992480),(1578,27506309415048039130251290),(1579,7121294492848293650486),(1580,7637771781922016583734),(1581,544755278406032920444406988938),(1582,837756402579759239),(1583,10551947455322220896270),(1584,194070379642930),(1585,711654512695975969),(1586,9335079442422691332250),(1587,68916852369334729495330955),(1588,9335137998015349203089),(1589,616564265231091863081573466134),(1590,69823878815974173909311670),(1591,1008919579853389968),(1592,1396148323836420134),(1593,981902929555538066),(1594,67707778714526292569571424),(1595,5903674262249538699403),(1596,11806208973588706598929),(1597,66499000662499789755531306),(1598,1008920122427449393),(1599,968361341193633816),(1600,1040455773166624934),(1601,8412701699742960402574),(1602,626467181415060476934984171553),(1603,8523413693780991590534),(1604,1058470171944542378),(1605,13651113082135461191735),(1606,9335137994166656237728),(1607,15369691343),(1608,864778000343892001),(1609,8892262994215865516200),(1610,1139523967503401105),(1611,1085496717980688557),(1612,65288783458239153595138196),(1613,127008760782983),(1614,11806479192865621934097),(1615,986405979695562898),(1616,963870386017198219),(1617,1121528813870399654),(1618,1026944424931352733),(1619,8412728726288862544029),(1620,9335174022963675127968),(1621,129207784546474),(1622,113260302041103),(1623,12617969311018801094687),(1624,8670996655768945770638),(1625,927843788424183835),(1626,12987070831177165439005),(1627,132505983983792),(1628,26296202859679909463449614),(1629,16175112368),(1630,810742502202261534),(1631,7084252339176946802713),(1632,1139547061005811892),(1633,864790096045736000),(1634,9187505493131348148381),(1635,65289410570967669760229511),(1636,1139539913509134509),(1637,9298172442926029996188),(1638,9150566928848098377817),(1639,8265123232005697019962),(1640,1139543212648366256),(1641,8301958174457740894356),(1642,8523368657784315363511),(1643,119861197004935),(1644,8043753311868604825746),(1645,1134986279055695888),(1646,127006881923171),(1647,1135028616763613340),(1648,125359426797713),(1649,19647221500728248306376718),(1650,990912328102027403),(1651,1058466873409249419),(1652,123159598186640),(1653,8412584594056007590023),(1654,9298140877039728304144),(1655,36574286124867380379582496),(1656,65289410719586457463455889),(1657,869298093518282912),(1658,1121528814205984944),(1659,1013430876934512797),(1660,1139547610761617589),(1661,1085492869622636697),(1662,76472860120860096462061721),(1663,8264843959346414444571),(1664,1139544862318485692),(1665,972895730301067431),(1666,1062978719843827884),(1667,9150422813659485626426),(1668,916110691609533257084695805986),(1669,1117015863091470423),(1670,916150590515489564037988368414),(1671,1117015867252736089),(1672,963883580156289113),(1673,4612208495364367941682),(1674,1053965472469549145),(1675,134704805863570),(1676,7121294485151041167390),(1677,8892199937224012447774),(1678,132506251935759),(1679,3615971714397513334806),(1680,8043618172539943247899),(1682,896308694488260742),(1683,9298240006262598221958),(1684,1116991675178483832),(1685,1139539913106628796),(1686,1026944424662982863),(1687,1008911880117420065),(1688,103371422700298189270614038),(1689,900812294585450633),(1690,1026941124986658955),(1691,1103500670391722134),(1692,6715326496793754263686),(1693,128103306305670),(1694,623996741022914030708003848340),(1695,1139547061341356205),(1696,8523422706478744264861),(1697,1026919682631073959),(1698,138554908500148),(1699,138554572218485),(1700,8265006138415116664865),(1701,106114953126033),(1702,12618117932005862875158),(1703,544755279439118145865691332752),(1704,16711753912),(1705,75263934283211826116313222),(1706,8412728727936787808413),(1707,1135044010865787060),(1708,1121521114201645228),(1709,810742502202212376),(1710,128654941454504),(1711,1008927826391924880),(1712,113261778665640),(1713,927847086824071227),(1714,9187564043226314096808),(1715,3039519),(1716,711654509138894875),(1717,86445058993852977741291542),(1718,7896044219949998620695),(1719,1558357077675171922),(1720,1035911480870166551),(1721,1008893188151312417),(1722,810742502202146832),(1723,12987070831177367224352),(1724,11437373169657520111647),(1725,8264852999535111446559),(1726,968367938397724810),(1727,1085496717980844237),(1728,2398328948755641057297),(1729,1135039057962213437),(1730,1080983767805583387),(1731,8043600154838469697559),(1732,131954281414705),(1733,1080969476101775532),(1734,1121509569329463449),(1735,1414162721943117850),(1736,86446239810705911780081696),(1737,5111711971772808855189187672096916),(1738,20771215915288153484462613428554760226),(1739,123617129618052973334986786),(1740,56825306493165181198278795),(1741,203423812059234),(1742,1585335794821455904),(1743,1058466873409659027),(1744,10588696840927222906902),(1745,173179591688224),(1746,10588723865274370228250),(1747,9150422813657874776121),(1748,1121528813870317752),(1749,1121530463808970936),(1750,9335065932722649694272),(1751,1085496716705767594),(1752,1085496717511073962),(1753,215421213946507966182341214239),(1754,292764764185214993),(1755,981897980947972123),(1756,1418650926796947470),(1757,8043618172539877081231),(1758,240186664156269352916145717279),(1759,4612122900030191558685),(1760,37782510941167465194053654),(1761,76472675437228434505547921),(1762,9335137998015349260457),(1763,8412728728487885799577),(1764,76473450448211049077776560),(1765,981886983952621703),(1766,12765583798204147130397),(1767,9335079445719749492893),(1768,9187564041576979857568),(1769,8707655931444491026493),(1770,1589803657770491930),(1771,132507057832109),(1772,1121528813869506649),(1773,8043618185727237677083),(1774,1058466322847522843),(1775,66498483964537087903039633),(1776,9150449851754554531870),(1777,55617266144289887205113992),(1778,76472675473257231524511897),(1779,986401578629161094),(1780,1044962121572728967),(1781,1031429878388105249),(1782,131951999713295),(1783,113643491624268673533354039),(1784,8154420235271450837128),(1785,564566248043512752387610779791),(1786,1117024661869609017),(1787,1117005969499889721),(1788,65289853400915678606860424),(1789,810742502202245148),(1790,75263491412736369298186390),(1791,66498779238544706291048588),(1792,131953476337832),(1793,927847086824366113),(1794,13651032017342168522807),(1795,37783396389387154447810586),(1796,1135035763588341853),(1797,96718677800160054364004384),(1798,8043645193034236928064),(1799,75264524642111066270523545),(1800,139104395731117),(1801,1139535513248047272),(1802,436899193714614286),(1803,10551974491763392094230),(1804,6862837367096501084191),(1805,131953543487632),(1806,1008893188419747873),(1807,37782510941167465126871057),(1808,64986551913254707258335368),(1810,9150422813660022513722),(1811,711654513232846881),(1812,9335137998015349399721),(1813,1117005967486885977),(1814,9298275991627162722397),(1815,1135020366264803421),(1816,5829855727767865974814),(1817,9298122867041077305433),(1818,1558296054712688666),(1819,1008919579114848289),(1820,1080949682677227553),(1821,465519862336850895076083253388),(1822,869295894763380881),(1823,8670987648569691291786),(1824,8043649714780571410522),(1825,9335137998015013798060),(1826,9298140900131283918875),(1827,86446239720610821031845910),(1828,1022435325195247754),(1829,8117553796212875042955),(1830,8117553796213210931354),(1831,9150666051479267893455),(1832,8560329700476840386743),(1833,9039945047492867580111),(1834,1040450275608486038),(1835,564565645203929936007949082760),(1836,86446239810705903323439126),(1837,69823878775441777262977166),(1838,1117027412192166038),(1839,564558995374124356240726499467),(1840,86446239720617418101612566),(1841,8670987639219748421766),(1842,1080981568514433113),(1843,7896044216647773003834),(1844,8043483056850581823504),(1845,76473708761173775380611253),(1846,11585046203638290464813),(1847,1085492869623161051),(1848,1058466322848464911),(1849,9297870667660967288857),(1850,1080950782457741345),(1851,67706967192906584519057504),(1852,1085492869623128217),(1853,8892357587952867737753),(1854,188030850195478),(1855,1035947771532107803),(1856,92368641532038),(1857,9298167937122211668057),(1858,128652524380175),(1859,1135026966690013277),(1860,11584825526706189361181),(1861,11585118260681968443421),(1862,1117024664017354841),(1863,9150593984536695742522),(1864,9150566911255912357917),(1865,64987511238522682488291475),(1866,8670996655768946147482),(1867,8412701699742826209419),(1868,1008911879848984609),(1869,55616380669045303061651592),(1870,63475689917244338323857497),(1871,56825306493165181198278796),(1872,1053965470993203233),(1873,1139531116342124698),(1874,1035933478015475745),(1875,58034269170230913495998497),(1876,9335169526511544582330),(1877,8670956116773820285063),(1878,8892344059007882985505),(1879,9335137998015013822650),(1880,309521583406471141105158324253),(1881,309521583406471141105561198624),(1882,8080538682834816122944),(1883,8892371093803612315831),(1884,604187585622731814663048880192),(1885,8412728727938667274447),(1886,176479401689170),(1887,702645114417717281),(1888,927825094242934871),(1889,1139547061341659341),(1890,7637672709877644050571),(1891,1080947483116838945),(1892,65287897906425678936473735),(1893,7969961829224621981831),(1894,1013430876867133593),(1895,1013430876934234265),(1896,8634116676221385752710),(1897,131955624083656),(1898,16107429946),(1899,129207784546506),(1900,118761685377159),(1901,1139534415615557660),(1902,12765561280206010277919),(1903,27808651527885493341773846),(1904,1008919579114733601),(1905,8043645186437167136801),(1906,1053965467771215905),(1907,193528878342176),(1908,8633792379110902849670),(1909,927847086958968865),(1910,1008911881929359393),(1911,65289927079803932852248712),(1912,1139543212648112304),(1913,8043730763080048722055),(1914,96723215973969593341706272),(1915,8892344040316050350113),(1916,1008919579114831905),(1917,1080987066340745249),(1918,8264961087019841667105),(1919,9335137998015148130492),(1920,1139543212648104124),(1921,510089330454341530720602865678),(1922,8043645190834743615543),(1923,616563963442885807079053992070),(1924,8523368657784717566090),(1925,9298280541963484332243),(1926,66496823744058005491163275),(1927,75264192533143952200892568),(1928,9187523509178924015769),(1929,10551803340134145040398),(1930,963857191877664907),(1931,3579064702804747878417),(1932,9187564045425672847533),(1933,9187564045425672822929),(1934,9335137994166387318929),(1935,4624844999929863632463913146220680),(1936,68916925899574505666412680),(1937,9187523509180333392056),(1938,1288114707659669518),(1939,65287861012938631364616327),(1940,1139539912234213546),(1941,10588822942266880737311),(1942,9150296712868308394014),(1943,72846082531392026856136735),(1944,8634058125027579117706),(1945,37783396384898398025883670),(1946,215421213946476432188386779150),(1947,7932964730244871307328),(1948,26297162157915291007500302),(1949,26296313544650700127199261),(1950,1558295504688332826),(1951,1139547609688113333),(1952,9335137963375833579550),(1953,9187577559523090268385),(1954,995415378242396298),(1955,131953878032435),(1956,1414190210337841178),(1957,1139534415279661201),(1958,1139534415279677597),(1959,66496823744058005826723980),(1960,435807185773817442327222927495),(1961,9335174030110903509208),(1962,1080969474289565729),(1963,1026944424528289937),(1964,9187577554025263595719),(1965,792349332072929274772731658272),(1966,7084369466307731963937),(1967,9335079445721024553113),(1968,160948829608150700196339302414),(1969,119861130453143),(1970,1139536065151049873),(1971,1080950782457028641),(1972,69823878811472223750684873),(1973,12987485177736650776608),(1974,1085492869623128279),(1975,1121528813870227632),(1976,132506453663949),(1977,8264843959344669401113),(1978,4543710409148386094868209466605594),(1979,76473708761182573352935641),(1980,237501021880352),(1981,111830250545357214578073655),(1982,5903674260600472608903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2c1e382b51ba5 0x30c17c88d4884b 0xbe619d8de28187 0xeba19dc4bb10a9) (w 0x335236ac66b1532 0xffc02d8e95083e 0x2ada42ac4391482 0x73c3de49c38936)) (q (w 0x165c536804d10ba 0x142c64881c90912 0x265a52dc9970f06 0xedc565cc9108fa) (w 0x2ef62f885e296e7 0x19ca61bc3bb1371 0x18bc36e84cd0eba 0x2a4e18f8a9299ab))) (q (q (w 0x71a691c3ff0b79 0x24626e9c16f0116 0x23446514de38126 0x182c5d54e239a86) (w 0x3e0613a836c9eff 0x321c5e6802d1845 0x2b3c1f84bcd9902 0x374e0fa8dd2959f)) (q (w 0x2b3e1ff8c8f159d 0x32647cf5909bd 0x24f27acc3a1074a 0x2d2a7c1c549160e) (w 0x13cc65a4f859cde 0x121c5338e7a996b 0x3e267378dd09f0f 0x3c5a7c5c6e31c7d)))) (q (q (q (w 0x3c5e0f7833509fe 0xe3405f81630029 0x6e40db80a71856 0x1a444c9835d0792) (w 0x1c8c38d86e70d4a 0x21415d854f0b1a 0x3a2c4af8f12802b 0x1a466e48a1a817f)) (q (w 0x3bfa615c20f1b8d 0xca46de4ef19de2 0x2ff65fe8b849f1b 0xec2135c26b17c9) (w 0x56c3d84be59422 0x3e461f38bce9f1f 0x3e4e3d1847b0f25 0x1e4a7cac5770b2d))) (q (q (w 0x301a7cbc7a308fe 0x13040754f9981d6 0x3812075c16f180e 0x3e5c5074f9b8b32) (w 0xa9616d82a49f3b 0x21fa7cbcf971ae5 0x3e863ea8f9f9552 0x1f9c3bf81db1175)) (q (w 0x1e8c07b88329f47 0x32342838b4a9f4b 0x32342b084448a0f 0x39e4646444588f6) (w 0x3e9e1dc87e29cf3 0xedc7d4c23f1825 0x3eb60798f929f57 0x21227d7c5610a81))))) (q (q (q (q (w 0x2c642dc4fb1876a 0x373e1d48dce9633 0xe061c082d906d1 0x28627d9c3b51a09) (w 0x40c0004fb58a92 0x39ee1078e7a9f6f 0x5947028d670375 0x2ce46b94fb98206)) (q (w 0x18b41824b398392 0x3ab675689968c5b 0x2b7c4294fbb90c6 0x21f4617883c95bf) (w 0x3e745da4fbd911a 0x3e743c74fbf81ee 0x1de40ec885e9f83 0x295652a88629f87))) (q (q (w 0xa8c0d582810321 0x18043da4fc58192 0x22343c98823107a 0x16ec3e146018faa) (w 0x238c3d188ab1066 0x117c6a745bb8fca 0xbf617e82fb035e 0x3942118d330299)) (q (w 0x1d7a699c23516a2 0x1e127e3c76303aa 0x3f1e7e381eb03b2 0x392a7e4c0e71a9d) (w 0x1fa2725c43b16b2 0x3a1c4a44fcb8712 0x2bcc3654fcd9462 0x248e491884a95e7)))) (q (q (q (w 0x22ea0f6c1ef03d9 0x30242f54e919d22 0x19ac2fc85828bd7 0x22b22c1c23d0cda) (w 0x1962604c8a109e6 0x22b2503c367140e 0x6440d54fcf9262 0x37343e24fd18192)) (q (w 0x26140dd4fd39176 0x3f561078fac930b 0x1f8a7cec1ef1f39 0xcfa7ebc7c103a2) (w 0x1fda3acc3a90eb2 0x13923fbca910936 0x14245e044e58a6e 0x1492548c3eb07ca))) (q (q (w 0x744626452587ca 0x29ee53d8b489783 0x3f661f584351691 0xfac21a85691691) (w 0x3f767b287669fb7 0x24fa034c06907ad 0x1a27efc1f702e2 0x7743c5881f06a6)) (q (w 0x78c4144fe183ae 0x20b458b896f0f5a 0x75c0f78c429fc7 0x77c24487669fcb) (w 0x3f9441485770f5a 0x20a27f1c78b1fc6 0x7a40f28fdd9fba 0x7347ee4fe7905a)))))) (q (q (q (q (q (w 0x207c626882d03a2 0x3f8e7f18fdd9fce 0x1eb42bb8c451051 0x3c744194c459fc6) (w 0x1eb46228767105a 0x31644434c459fc6 0x50406f8b911746 0xd243ac833f0d1e)) (q (w 0x3bf440f83a900d2 0x20b47b28c450392 0x30647a787ec8eb3 0x2ae055808b011e) (w 0x3166073891b1045 0x99c0a44fe3905a 0xeac1d689631876 0x2dc7f181af180e))) (q (q (w 0x2cc7934fe78156 0x71c60c8199033a 0x2ac7f3806d12c6 0x379461d40ab905a) (w 0xe401f8c191b86 0x31140e487590156 0x2ac7ee87ac8157 0x20a460a81fc8157)) (q (w 0x1eb40e581e30f9a 0x2ce055878b105a 0x7bc4148c151e95 0x2ac3c583b9103e) (w 0x373c40f41e38166 0x1f340eb81d51052 0x2ac3c580b303c6 0x334a055c1c9105a)))) (q (q (q (w 0x165c0348aa50286 0x76c1d4878b1052 0x20b43e68f5d03a6 0x2ac3b38c450392) (w 0x3d320f1c3b90167 0x207c0f88829182a 0x2ac3b380b303c6 0x20a460a8ece8167)) (q (w 0x79c3c587cd03c7 0x2cc3d681df039a 0x2ae62280ab0ece 0x2ce3d68bc11051) (w 0x79e3b3847d1045 0x1f343d680b3039a 0x7940f340b38772 0x2cc40f81e91052))) (q (q (w 0x3df477e40b38f5a 0x37c1eb87ed103e 0x1b40e4819f0332 0x30540a941e78166) (w 0x2c605881c903ce 0x2c45528df919c1 0x2cc0e4882d08be 0x79e1d0868e8163)) (q (w 0x207c77e8c0712c5 0x5245bc80b503ce 0x2cc0e4882d02a6 0xa5c1de83b083cf) (w 0x1a9c62c81e683fb 0x72441680b1016e 0x316405941e78166 0x9c3f64759905a))))) (q (q (q (q (w 0x311602d80cf1783 0x2c43ac8f1f0292 0x79c05981c9105a 0x2dc3758d8a8163) (w 0x6647be87ec83cf 0x7244b1814b01be 0x1d66059806d182a 0x207c3ac86a71df9)) (q (w 0x2cc4168075067e 0x2f0405b47598162 0x30ec1d8826702ee 0x69c0d780cf05f6) (w 0x20b41a2857113aa 0x2f0605980ab0392 0x3a7c61dc2970761 0x5bc05b83bd0c12))) (q (q (w 0x2f0477e89630116 0x2cc05581c90786 0x2c409a8759182a 0x2dc62281a48c13) (w 0xd241a7868f18ae 0x2f0609a80b30392 0x20b44b18ce11df9 0x1d645e0881f0c12)) (q (w 0x2344114c458162 0xa5c0f34c45988a 0x3bf40868c191d3e 0x182462280b719c2) (w 0x20b409a8bc1103e 0x1d6405880b30392 0x2c47f1814a8163 0x2c60598c150392)))) (q (q (q (w 0xbec1ac40ad815a 0x20b435380b283cf 0x275c53c8bec8c13 0x29143268835183e) (w 0x301c2a48b59104e 0x4cc08889630002 0x71c077813d0276 0x315c40f8efd1832)) (q (w 0x20dc0e4882d06ee 0xe402080b30156 0x20a405680b1007e 0x36644b147598c12) (w 0x72460c81c70266 0x2b405880390166 0x4ec03440ad8eb2 0x18240568efd103e))) (q (q (w 0x1a605887590392 0x263c2c487470c79 0x30940a6831f09c6 0x2ac41b8c150a6e) (w 0x2b43e68fe1106a 0x1a42a486091052 0x7243ac80b3034a 0x1d419f84268267)) (q (w 0x724416813300ee 0x2b477e881f0166 0xf5a034c0690c12 0x72407281410d1e) (w 0xcfc1eb41338166 0x1a40d78075015e 0x2b477e881f0266 0x72405886090eb2))))))) (q (q (q (q (q (q (w 0x30542cb40698166 0xee43e681db1052 0x2b603487670392 0x207c7ae81f103c5) (w 0x2b60348767015a 0x7c44148cfb1065 0x1d9c059882d103e 0x76c626413380d2)) (q (w 0x208c65287671052 0x2b403480b3105a 0x7ac62140698266 0x30cc244876703a6) (w 0x2cc0e4882d0b2e 0x2b660a80690f16 0x1e2c0568fe51051 0x34b467b406980d2))) (q (q (w 0x11ec41140ad994a 0x82466240b39066 0xe7c22e866c8267 0xcfe5bc859083c7) (w 0x2844331445d8476 0x117622e85fb0cda 0x117469f82970a89 0xca415283c48a8b)) (q (w 0x1a1c36486e711ba 0x2a6430c863a8c13 0x1d3446e8dc90652 0x17041bb823b0c12) (w 0x34fc14b85fb0c1a 0x2124708886108ba 0x182622e8d3f073a 0x117469f839d0781)))) (q (q (q (w 0x2132331ce11060e 0x109440386dd0d9e 0x11140a68d0f10a6 0x31940aa81bd0386) (w 0xc1c11c83590cc6 0xe741bb8e110466 0xa4c7bb86bf053a 0xfc425c84c70c32)) (q (w 0x17ec3488b2b16a6 0x34fc14b823b0c12 0xc1c52f429d88ba 0x7242228ef88cc7) (w 0x12e426f8663053a 0x3ddc2d9869107e2 0x183430485df0d7e 0xa5c14985451656))) (q (q (w 0x11745a98d3f075a 0xa762fd823b1c22 0x11fc45489f11079 0x54c0778021008e) (w 0x8e41ac8001029a 0x223a1acc233060e 0x1aec383874517da 0x343c7df89fd0d8e)) (q (w 0x40e483591a92 0x2f3c4434359860e 0x2f1a22ec3e70476 0x11741ac4545875a) (w 0x8ec6468e11053a 0x151458443598392 0x11761f385fb1a7e 0x12146974545853a))))) (q (q (q (q (w 0x8e431883f11762 0x182670885fb0476 0x198e43288cd0f89 0x2ec4697847f110d) (w 0x151430484c70d1f 0x323470885fb06b2 0x1a3a1acc1c90476 0x8ec6468e110bf6)) (q (w 0x11741ac86190392 0x72414e823b191a 0x11761d68d3e86b3 0x288c54c823b16f1) (w 0x33021acc23906b2 0x3be21cec239073a 0x32342a2cd2f08fe 0xeb41498c4117a2))) (q (q (w 0x384411d83591a7e 0xa4e2fd839d0392 0x15121acc57307e1 0x8ec28383a7075a) (w 0xa4e1498d3f0392 0x34bc194847f10a5 0x72411d8e790cc6 0xa4c1d38a3b075a)) (q (w 0x7a442142939a7e 0x15121d3c8390f5e 0x151614983ad0682 0x18260e489ab1ba1) (w 0x1516149823b0a8a 0xb147788cf511a5 0xd042a2823b1a5e 0x2e3a2a2c5fb0526)))) (q (q (q (w 0x198e11d848b162e 0x2e3c2bd8b710b21 0x8ec0f78fc10d1f 0x1a4614983410a8a) (w 0x8ec58b847710a5 0xa4c1a085450d22 0x1b3c5c888608d9f 0xa4c1a085450d22)) (q (w 0x21643478a0e8d23 0x8ec2a286630d22 0xa4c30482930682 0x8cc6b245458476) (w 0x8ec19f8b8e8c13 0x1d3c3e7433f88ba 0x1ebc4208843107e 0x53a22ec3070002))) (q (q (w 0x31c43e7414f8852 0x332446946639af2 0x9ea347c59f108e 0x1c9419083250652) (w 0x1b4c488873b0dba 0x202445f837d134e 0x194c73f87bf10be 0x384419f8545050e)) (q (w 0x9ee34782db053a 0x2f1a347cf8f10ad 0x8fc77f866d090e 0x17ec11d86091422) (w 0x26ac2c688428d23 0x18ec30c86670a92 0x1b8437288f90e3e 0x21342038839078e)))))) (q (q (q (q (q (w 0x2282367c60d0b82 0x269c2c6873b99fe 0x1b7437289110e3e 0x16340ad8dd48e8f) (w 0xf1c7ad88570f62 0x56c45647478e8e 0x269c34789130652 0x26542c687230d0e)) (q (w 0x15244d583070e8e 0x34fc1bb82970d9e 0xa7419f8691073a 0x17ec2a28e1104f6) (w 0x18ea3a3c3070476 0x297c445885311f6 0x18342e0847b0e9f 0x1a4469f8377052e))) (q (q (w 0x384413d829d067e 0x186418385fb0a8a 0x22823acc7471532 0x1b4c45688571666) (w 0x3f3a403c9a70e92 0x1d741b38989055a 0x307436e86bb1222 0x11fc00088070d1e)) (q (w 0x18643ac874f1ca6 0xb6c3a38b1d1532 0xa5c30685c10d9e 0x1a4469f839d06ee) (w 0x17ec11d830704f6 0x384419f8545053a 0x53455c8df084f7 0x17a432e429d898a)))) (q (q (q (w 0x24b44a386ea867f 0x32ec375439d8af2 0xd3c0064545859a 0x266c347c4270692) (w 0x1ec06f81a5019e 0x2ac14985451ae6 0xe741db83410752 0x240e485790af6)) (q (w 0x1f7c0e887bc873b 0x9243d745459166 0x1f1408587b7076a 0x38434746918682) (w 0x1bac2b287b90d22 0x92422e46918a92 0x1a3c085801f076a 0x3842b288a11176))) (q (q (w 0x35ec34886eb03a2 0x387424285450a92 0x2ac1a082930392 0x1a461ce8997076e) (w 0xed422e84f3135d 0x1f64077810b003e 0x1bac07085650d1e 0x3d043ed87a91c4e)) (q (w 0xa4c2a284850d22 0x38741db83410156 0x15240e4839d132e 0x33ac01c815281c3) (w 0xd241a7800a873b 0x54c1d1878888bb 0xe7436d845d07ae 0x389c37584bd098a))))) (q (q (q (q (w 0xb342a280e10fb6 0xd0414981c91c3a 0x13164cb83b70156 0x2c138c27102a5) (w 0x1b141d18cb70c1a 0x159622e83d70cca 0x199640281d10de1 0x1bac6f8802700f9)) (q (w 0x35ec2b286650072 0xb340558293098a 0x38742a283b70682 0x131607081c9132e) (w 0x3bc41eb8ceb0e2d 0x76c0074545859a 0xb241eb468f900a 0x3943478ceb000e))) (q (q (w 0x6442a2807b034a 0x15ec2b680e10392 0xa4c26283b50752 0x6461db80ab0682) (w 0x23fc0a9841d1641 0x2c07284270252 0x11742b283f10592 0x3840e481910006)) (q (w 0x13142bd856d0af2 0xedc05583410526 0x131478e8d728323 0x20120c8c1910a8b) (w 0x1bac4964691822a 0x13142bc81910d8b 0x13142bc86c48323 0x107459081288d8b)))) (q (q (q (w 0xd245a88427007a 0xedc1f88d1b01ca 0xf5c67586da8d9f 0x107c36745658aca) (w 0x151405582930aca 0x1b141db83410752 0x3840e4819107e2 0x13142bd856d0af2)) (q (w 0x37ac1d4899a81c3 0x38626280e11166 0x6461db8cf30499 0x6c42bb80e11171) (w 0x13162448aae8527 0x35ec4b781b11af6 0x72c3de45458362 0xa4a0e5c5450f3a))) (q (q (w 0x3843d181cb03ae 0x72e0d881cb0aee 0xa4e3c283b91f81 0x9542bb83b901c1) (w 0x172c2dc42558396 0x347c1f8859910be 0x28dc096824110ba 0x27f418a83271e0a)) (q (w 0x34c2096c2db060e 0x21fa2a2c89103de 0x38142cc88b507f2 0x343c45988a107e2) (w 0x1c1c39c854509ea 0x3efc09686c70d86 0x1a2096c01f060e 0x352409683f9877e)))))))) (q (q (q (q (q (q (q (w 0x15e42b6857b0526 0x15dc12a887b0396 0x9541de887a825b 0x214a096c577025a) (w 0x217442c81ed1236 0x7b62bc85771f82 0xfc2149c11918e9 0x7b40f788b31512)) (q (w 0x15ec09682551f82 0x4b62bb85790ada 0x21620f6c1ef1ee5 0x7b67e081ed197e) (w 0x36b40ef84890ed5 0x4b40f687b10f1e 0x1e740f087bc84ab 0x95475f81ed19c2))) (q (q (w 0x95609681ed0ade 0x131402645458772 0x131609681cb0a8a 0xee42a2ce270fb5) (w 0x9540e5812d098a 0x34bc1dc8e1c825b 0x35d40f28dfa8397 0x25a444442559986)) (q (w 0x13161ac851b090e 0x4b40e48255046e 0x9561dc81cb0ade 0x8f42b2c96d1111) (w 0x15bc11e8359090e 0x72409681cb04aa 0x8f411d84c4847b 0x72c2b7812d0392)))) (q (q (q (w 0x8ec7088564847b 0x32440e5812d0392 0x9244224255847a 0xd246948cbd114a) (w 0x386c1eb435986a6 0xed41ac80c70746 0x108c6428f69003e 0x15bc2a483e9090e)) (q (w 0x72467e85730ac2 0x32441db80ab025a 0x72c2c98255047a 0x1340e687768157) (w 0x8f40558edb12de 0x11f444140ab8396 0x2ac09680c79eca 0x1f0c0e888b88397))) (q (q (w 0x9561228314847b 0x38411ec23d0fc9 0x7a43df40e18396 0x30021acc8b510be) (w 0x55455443a39f5e 0x5d40bc87ec87d3 0x15963228a22898b 0xb8a2b7c4b5094d)) (q (w 0xd34422459385ee 0x31c44ef8e048c8b 0x1b3e39b8f7a8d8b 0x1fd239bc4b7094d) (w 0x7c43fa4747967a 0x1cf23a7c00f100a 0x30fc3e1475996aa 0xec0a447779096))))) (q (q (q (q (w 0x248c10e8dcc8077 0x1e2642587c31066 0xf2a3cecd1110fd 0x126c4d447b7863e) (w 0x1ef649e88ba8f73 0x2a8a3efc329078d 0x219a20ccaff0832 0x1f7a3f6c9b91492)) (q (w 0x142c58a4807929a 0x32ec6498882905b 0x8de464823b046e 0x16bc11d85ab1f65) (w 0x70211bc8c5046e 0x8ee03f80ef1e4a 0x2342d5cea71009 0xc7c44e45af925a))) (q (q (w 0x70464f84ae907f 0x9c06986db00be 0xc64729864c8383 0x3c5c3f3823710aa) (w 0x1f4436d8763023e 0x1f8401381c109b2 0x1f9242ec3b701a6 0x217411f488397ae)) (q (w 0x47c78b87e71106 0xedc3e887e10382 0x30c27c411f8ec6 0x12ba0e0c6db0212) (w 0x260431f44f98e42 0x3cb42e0876389a2 0x7040618bdd0fce 0x125c0778f15024a)))) (q (q (q (w 0x1f5c1db87d101a6 0x11ec3f241c18fc2 0x13cc1f984d290bb 0x47c49687e708da) (w 0x3bc3f2847f1c1e 0x1f6c3f087d7076e 0x42442e8f630876 0x25aa084c2370382)) (q (w 0x256c2c641c1846e 0x69c3d4855109a7 0x11b4215805900c6 0x137424b811f042a) (w 0x34c26c8c0f0db6 0xedc42e887b0fb6 0x1f6425b84bb022e 0x1f9423f8109093e))) (q (q (w 0x223e11b8bce9107 0x1b6c441843b0959 0x42406984d9181e 0x1f6c08f846c9167) (w 0x42426e88b310ba 0x42611b88831236 0x23408fcbe30dd1 0x136460780d308da)) (q (w 0x235442a88da9107 0x303c5e780991642 0x215611b888309b2 0x22da459ca1b186d) (w 0x231645487c11c2a 0x163442c88b31285 0x69c4628a1b138e 0x1c641db8215092a)))))) (q (q (q (q (q (w 0x238224ac1b90d36 0x26ec18f8335104a 0x12547c9847b10c6 0x125608b83b701de) (w 0x215c42c8e150f61 0x16c02a8494904b 0x127c25d84b9096e 0x220c42a83e707d6)) (q (w 0x42406984d9181e 0x69c648449580fe 0x39a42c648b38392 0x69c4128c7d0576) (w 0x362438c847b042a 0x22cc0dc84950d36 0xedc077805b00aa 0x1fc0848883022e))) (q (q (w 0x215425b84bb093e 0x220c26c8c0f0132 0x594386411788da 0x1dcc3b48e47042b) (w 0x234c21e86e8892b 0x2f8c68189e68e1b 0x136460781170e1a 0x854478482581a6)) (q (w 0x209402f8098842b 0x209608b84d9181e 0x22744f3861d1171 0x34c23e847f0636) (w 0x23418c84d9181e 0xc6608b843b104a 0x45c18c8be30e19 0x45e06984d9181e)))) (q (q (q (w 0x9c18cca0b11a5 0x49608b80d3024a 0x34c09281130dd1 0x44e08b80d3095e) (w 0x9c2df8a0b047d 0x89c18dc4af024b 0x45c06981130b7e 0x158c6e34113981a)) (q (w 0x16bc236461d846e 0xedc21d8b730c3a 0x69a30ec1c90006 0x12ba412c05900c6) (w 0x854421461d8c3a 0x45c25748559142 0x13cc480488381a6 0x237423d807f116e))) (q (q (w 0x12d45d088db08da 0x125c07784ab1452 0x10ec0848f150c3a 0x44c44184f9173a) (w 0x327a30ec11701a6 0x10ec30e8a0b00b6 0x34c08b81131106 0x3bc57c81b48227)) (q (w 0x3a5c5b941178876 0x1c243528237022e 0x12ac1f384b709aa 0x125c07784f9173a) (w 0x137406983f30212 0x7fc78641098226 0x13e60ee8862822f 0x12ba30eca390791))))) (q (q (q (q (w 0x44c26e80d30212 0x220e26e84ae8213 0x1c5a459c0d30226 0x38fc38b48c59962) (w 0x42445982270776 0x4260698113005e 0x4a4013802f0631 0xb4092810901a6)) (q (w 0x4240698129005e 0xc6674188e48227 0x1fb63f689b91071 0x3872459caa109a1) (w 0x12dc62d48c998b6 0x13cc49e48cd87d6 0x25f438c84d10b1a 0x391c42a869f0d36))) (q (q (w 0x23260e488c891e3 0x23ee3ba8ced0b19 0xbc236842b09a5 0x264426844d3804e) (w 0x34c08984ae928f 0x25362a784d28227 0x1f6c3ec864709a5 0x2e544a6884e89a7)) (q (w 0x333441f89fc92b7 0x163c4ad88271082 0x1a6c04286810e32 0x391c42a84950d3e) (w 0x9c236842b01de 0x48c6b984d309ba 0x125c08980d30212 0x215c7828d80892b)))) (q (q (q (w 0x3d8241fc8270ee6 0x219c4adc0850576 0x258e3d388370f02 0x1dd43cc895b10b1) (w 0x20fc4b1894d1052 0x286c2698495076a 0x3bc0918d73139a 0x34c68b8109092e)) (q (w 0x136426e8b21096e 0x255449e44958226 0x173c4ca858d1d72 0x1632269c237063e) (w 0x20da2e7c8591d72 0x1fac4108829002a 0xaec4dd84d31056 0x1a6c36e87190b9e))) (q (q (w 0x11b200ac0850372 0x33b421e858d121a 0xed400a800f0eea 0x134e59083eb1a2e) (w 0x14ba2e7c201034d 0x210a41fc9c71a42 0x269a486c58d1dbe 0x20a442a88430a56)) (q (w 0x39144d3884e8a57 0x2434295854f106e 0x20fc100818b06ee 0x26b438c88fb002a) (w 0x391c34e869b0da2 0xfac2698d17092e 0x5659084b70976 0x2b8c5cf8c3d1159))))))) (q (q (q (q (q (q (w 0x6e434e8739114e 0x22bc21e846d00fe 0x345c24b80151002 0x2d3200acb21139a) (w 0x1d745718b9f13da 0x27342c687190fc2 0x125c00a87db0c8e 0x173a00acd171642)) (q (w 0x10f4236805b00aa 0x134e34786da80ab 0x1564968e1d00aa 0x15400a8a1b1399) (w 0x4240778495022a 0x12dc25d80d31a2e 0x44c26c84dd1642 0x15650d86ee802b))) (q (q (w 0x179c21583770d11 0x1fc42ef85e506ea 0x153c4078edf02aa 0x2014400805512ca) (w 0x35f436d822701a2 0x345c24b80ef022a 0x137459084b701a6 0x238a02ac11309b2)) (q (w 0x125c45588b9129a 0x154091801508fe 0x199a068c0d30212 0x12565be8c810bb2) (w 0xed4197801310c5 0x1e8c29488e102c6 0x20cc46388751022 0x1a5c4ac85330fca)))) (q (q (q (w 0x1c8c38c86e70d4a 0x10ac47780ef0b1e 0x22e401388ab08da 0x11fc23680d1092a) (w 0x125c02a8123004e 0x12dc0698d170212 0x44c26c84dd1642 0x1f2009cc0d002a)) (q (w 0x2ee433583cf0752 0x48c43d8021004e 0x2f2c75340218392 0x45436d88050cca) (w 0x11fc69340218042 0x540098021022a 0x136426e8b21096e 0x34c08481131a2e))) (q (q (w 0x1f940eb87a28043 0x4c00a802108fe 0x2ecc00a847f1172 0x4e08984dd002a) (w 0x1c8c35281b91751 0x15b470e88b90b1a 0x152412682331396 0x167c2a185e3152a)) (q (w 0x1b8c02d805d1a6a 0x8dc505807f0872 0x88c11385e4802b 0x9c5e7891b002a) (w 0x4c24f8a0b0872 0x137408480d301de 0x234a009c2370226 0x321c12740159902))))) (q (q (q (q (w 0x4c11f8109005a 0x8fc08980150226 0x8dc48d40138026 0x8678486e8802b) (w 0x44c26c80d3004e 0x15475d8f3080ab 0x8dc009811309ba 0x1f606986ee80bb)) (q (w 0x218a068c01308f6 0x1f943be83cf9b6a 0x11f418f83d3092b 0x28dc24a43d388f6) (w 0x16ea24ac47b08fa 0xf4c326849519ee 0x176423d85970cce 0x34408a88d51902))) (q (q (w 0x25ac23d8a630972 0x154505846d08ea 0x125c0778c0d00ba 0x44c26e84d90212) (w 0x30aa02ac2370026 0xf3a02ec237041a 0x11ec3f2877d1bea 0x48c02e80ef08fa)) (q (w 0x34c08480550006 0x4e42cb405d8026 0x25ac24f84b7113a 0x4c08984d900ba) (w 0x42402a80030246 0x6fa009c23701a6 0x8dc009896b096a 0x1761df801280ab)))) (q (q (q (w 0x114445e85e71981 0xdc0358a9d032a 0x1a5434586f301ba 0x1aa433d867d060a) (w 0x36c25982d5017a 0xddc14582f3082a 0x4c4097831104ae 0x1a5c3648ef50fbe)) (q (w 0x1c2438086190dce 0x22ec26887350ec6 0x125c0778d0b06b6 0xc9c458886f1006) (w 0x44414879910b2 0x4606984cb024e 0x10e425a85910ea1 0x12bc2558aed0a6a))) (q (q (w 0x34c02a88bd1452 0x18bc1de8842806f 0x154414801301de 0x132c008803700ba) (w 0x20a442c83270856 0x4602a879900ba 0x10f411f8b9f1169 0x408e84dd0526)) (q (w 0x17402a80130022 0x4c08e8c868023 0x343c459403780ba 0x15424b80ef0002) (w 0xdc386406b80ba 0x1ac08e80d3047e 0x2b8c46940378026 0xdc44784b50972)))))) (q (q (q (q (q (w 0x10e47b140378022 0x47a06dc03701a3 0x10f425480db023a 0x4c06980370872) (w 0x4c08e807c806f 0x17476888d280fb 0x1f421e8013023a 0x494223407d806e)) (q (w 0x49c650802f005a 0x36e03e80d300ba 0x12ac51483e70ba5 0x42411b8c208213) (w 0x4c04b801100d6 0x36c0698127005e 0x4602e807d006e 0x1f40088439095d))) (q (q (w 0x4600983b901a6 0x4c008811101a1 0x4408884ae806f 0x1c5a035c0d30026) (w 0x434035843b01a6 0x460098011006e 0x4c0e181c51905 0x1ae0088037846e)) (q (w 0x1f603580d31105 0x47423680950041 0x1ac254807d095e 0x4600980d30022) (w 0x70c0e288c5095d 0x4c02e86e9190e 0x8611b80d3044e 0x47460680d30635)))) (q (q (q (w 0x1ae0098021005e 0x1f60698ef30025 0x1f429d8cb111a5 0x25c017846d00d6) (w 0x8611b80130042 0x246c53184bb1049 0xee474c81ed08f2 0x15465084dd08da)) (q (w 0x25400881c900ba 0x4611b80130042 0x4c00881111ec5 0x4421d80368023) (w 0x141449540118042 0x151a009c23709b6 0x2362010c43b02f2 0x229c42387791c3e))) (q (q (w 0x210a01bc7e1116a 0x250401b40559c32 0xed423f859f11a6 0x8dc5788021015a) (w 0x4457888d48043 0xde1db80030252 0x209c40e8dc1106d 0x1ae3e680691052)) (q (w 0x440778021006d 0x861db80030252 0x117400582710e15 0x173c1d083a5053e) (w 0x3e441f880e7034a 0x18c2198059006e 0x48c1008021087a 0x8611b83b70006))))) (q (q (q (q (w 0x8dc03982011e3d 0xdc02d8012806f 0x4dc09f813d11fe 0xc09181290042) (w 0x2224010c237076e 0x16611b8b36806f 0x1f6174856d1a79 0x1c52068c2371ead)) (q (w 0xfc24840d38ba2 0x339c59140db808a 0x39c0d0824f07e2 0x23fc06d815304e6) (w 0xedc38589e10bde 0xf5c1d48cfb0006 0x8dc100834f0592 0x36c2e4888481b7))) (q (q (w 0x2e7c2d081a481b7 0x23fc28785d500e6 0x181c5a88a7f0a22 0x8dc07280030852) (w 0x2de403981ae8213 0xc0238b5111fe 0x12b2039c23701ca 0x54c20e84df00fa)) (q (w 0xf941f3850f1a9e 0x394084871500e6 0xed416682c30016 0x16410083b71cbe) (w 0x2ef44434073846e 0x1c40d2806300c2 0x164039813508ba 0x804010803701b6)))) (q (q (q (w 0xedc00181290246 0x4543fd4021846e 0xa8450640378042 0x17c4443406380f2) (w 0x18c0d7845b141a 0x33ac1d28ba319f6 0xedc01b8129004e 0x8dc09d81350402)) (q (w 0x3204460406387a2 0x1c6a188d10252 0x8dc1db82c300e3 0xd241db807080e7) (w 0x4541174071846e 0x36e2ce89c080fb 0x126c34089fd1081 0x42672388f10d3e))) (q (q (w 0x18ec31f861b0631 0x1b244fe80548227 0x4247d181130e9a 0x1f644f689c280ab) (w 0x62c035854900aa 0x16f42e0823f1416 0x11fc000859901b6 0x270202ac46d0856)) (q (w 0x9c02a85bf1bae 0x1f4094802d005e 0x1c41d28e11076a 0xd24031847b00e6) (w 0xedc100813506a6 0xbe18f802101de 0x221202acb691afd 0x18e11b83eb179e))))))))) (q (q (q (q (q (q (q (q (w 0x2a3c46884530bc1 0x1ae11b85ef17aa 0x8bc0178b451fb1 0x3245868fc50502) (w 0x116c1eb83b90546 0x1ac16183a500f2 0x18c5ea83b507d6 0x121417e406b8bde)) (q (w 0xe8411c845b07ae 0x178c2d0828280e3 0x116c30581ab16c2 0x2f541db845308be) (w 0x1c41d082390bde 0x18e03183b500d6 0x25b2035c23707e1 0x8dc4b74071846e))) (q (q (w 0x1f611b88fe80e7 0x289206dc2371315 0x8dc4924109846e 0x47e11b8a568227) (w 0x29ba091c2371559 0x8dc4954125846e 0x4de11b8518824f 0x3209cc2371549)) (q (w 0x8dc005400d846e 0x1e11b80068017 0x2dda09dc2371409 0x8dc57d413d846e) (w 0x65611b8b6a827f 0x2d2a0d0c23717a1 0x8dc5bc41bf846e 0x83611b8b588387)))) (q (q (q (w 0x2dc2127c23717fd 0x8dc6274271846e 0xa2e11b8c028503 0x2cb2149c23714a5) (w 0x8dc58b429f846e 0xbce11b8c668547 0x246217ec2371845 0x8dc112431b846e)) (q (w 0xd6e11b8c82844b 0x33821e7c2371441 0x8dc4b343d3846e 0x10ce11b8a4c87e3) (w 0x3292032c23700c9 0x8dc3654447846e 0x125611b86a688a3 0x383a254c237151d))) (q (q (w 0x8dc72d44af846e 0x136e11b8a6c89b3 0x28f226ec237177d 0x8dc74a4519846e) (w 0x14ce11b8a668a57 0x3d0a29dc2371865 0x8dc375459d846e 0x174e11b8f068b77)) (q (w 0x3c22eac2371e41 0x8dc78e40f1846e 0x181e11b8f1e8bdf 0x3232204c2370811) (w 0x8dc67d4665846e 0x29611b80a48cf7 0x109a344c2371ebd 0x8dc35f4427846e))))) (q (q (q (q (w 0x1a3e11b8e6e8d17 0x1b8a353c2371be5 0x8dc31546a9846e 0x1afe11b8d428c57) (w 0x272325c2370c95 0x8dc636409d846e 0x1b8e11b893e8d97 0x1452375c2371951)) (q (w 0x8dc5b64515846e 0x1c3611b8cea8e17 0x355239ac2371e21 0x8dc7914763846e) (w 0x200611b8f6c8fe3 0x3a5a1a2c2370689 0x8dc7b84803846e 0x20fe11b8cb0904b))) (q (q (w 0x2f3242ac23716f5 0x8dc7784883846e 0x22c611b8e22913b 0x378a459c2371eb1) (w 0x8dc6e348c5846e 0x23c611b8c2a91df 0x3e2a47fc2371f0d 0x8dc7c4490d846e)) (q (w 0x239e11b88e69233 0x3e1248dc2371eed 0x8dc6e84925846e 0x24fe11b8e7a9257) (w 0x2bca283c2370a0d 0x8dc6a04941846e 0x111611b8444929b 0x1bf24aac23715a5)))) (q (q (q (w 0x8dc72546fd846e 0x258e11b8a9092b7 0x2b24b3c2371fbd 0x8dc65340ad846e) (w 0x4ce11b813292d3 0xe724b5c2371cad 0x8dc22e439d846e 0x8de11b87ca88bb)) (q (w 0x1f2e57880111ca9 0x6543e5496d90d6 0x1f24c0c47112df 0x5d40d4498b88e2) (w 0x15245a34991841a 0xad41bb889c9337 0x26ae19483cb0fbe 0x287a4d7cbad111d))) (q (q (w 0x252a1efc3dd07be 0x25b24a5c3dd07b6 0x36bc0dd88e70206 0xb6c1b68275055e) (w 0x21a439f86870d4a 0x1cf4388894b10da 0x223a4b6c87307be 0x26e65198543096e)) (q (w 0x21b421c896d02aa 0x1cf438888691296 0x26e24b6c87307be 0x1f2a4dcc8730872) (w 0x39c479c49af935e 0x21ac35981030806 0x5540c389af030a 0xf741ec88691372)))))) (q (q (q (q (q (w 0x1ace4b6883b10e6 0x2144dcc47f0ed9 0x21bc49f87909383 0x202c0ed81d310a2) (w 0x15244e081b91372 0x1c2435283d917e6 0xf6c26581031cfa 0x132e359886d07ba)) (q (w 0x21bc43d854f18a5 0x68403e811f10f2 0x11c427583dd07b6 0x132c43587cb076a) (w 0x25b441d81b110e6 0x132e43486b310da 0x1ecc43685491815 0x7ec33d88ff1d9e))) (q (q (w 0x24cc43c46b387ba 0x2144638827b0552 0x2e0418f834d1162 0x21dc2e28da917d6) (w 0x1e44359886f09e6 0x133c0b584eb01ee 0x132c3e983dd07b2 0x1c1c39f86c90dce)) (q (w 0x5ae1ef873d0e22 0x1ace3e584710341 0x21e42a7847b10dd 0x26bc436852d0d66) (w 0xf6c0b5886b10d2 0x1cf4388887307ba 0xef441d416b87be 0x5ae26587d302d6)))) (q (q (q (w 0xf7e2f281551f01 0x1f2a0b5c16b10e1 0xf644e444cb8a12 0x11bc08f480b87ba) (w 0x5ae0b5887490f3 0x208249fcf6b1605 0x21d24b6c16b077e 0x21dc3c883471b52)) (q (w 0x133c40584eb09ea 0x20841ee83d910d6 0xdf474443d982d6 0x25f418d83d88f23) (w 0x2e54077870f00fe 0xf741ed82151296 0x21444b687d303ba 0x21bc0b58821076e))) (q (q (w 0x11fc43a43db90e2 0x25b43e980850eda 0x6d40aa8a3287bb 0x137202ec0ef00ba) (w 0x1ecc0aa870f88ee 0x1a941ee8f13036e 0x21d44d783d90e12 0x7741ed886d0872)) (q (w 0xedc428896d0fa6 0x21c4437816b1042 0x48c2a043d99076 0xf644344123886a) (w 0x5ae0b588210776 0x21ca1ecc1c30f95 0x1404093416b82d6 0x21a21edc3ff0f96))))) (q (q (q (q (w 0x5ae0b5887508f6 0x1c40f1867b0925 0x78e2bb8a75018e 0xf1a1eec5cb1e1d) (w 0x6da3b6c1b511d6 0x18a403547b391ee 0x255c21c8ed68fa7 0x208625282929017)) (q (w 0x20ee2a18c4b0311 0x262428c09705f9 0x26bc5208cd708fe 0x1e0c0688fc690d3) (w 0x12845e2486b90f6 0x1dac0e987d090db 0x195a437cfc70f1e 0x21c62a78d77128a))) (q (q (w 0x1e0208dc11b04b1 0x75c0e988bd01a2 0xd72439c7e91ce6 0x382c42541eb83d6) (w 0x238c431883311c2 0x21de077831a90eb 0x1aec6bc83130002 0xac415583cb0dba)) (q (w 0x36245e948eb80fe 0x141445c80150b1e 0x472a84eb0a16 0x3bc07981030f46) (w 0x26ea47bc8330786 0x23dc4a2c1b912a2 0xf0c6fa883311d6 0x7d45f748eb91aa)))) (q (q (q (w 0x127c25f8ad091ef 0x3ac21f3cb8d07ce 0x47c31a44bf8ab2 0x18d623684df011a) (w 0x280a48bc3ff122d 0x3c4c4a5c2ab055e 0x212c3f281551b4a 0x3d9c0c289230f86)) (q (w 0x25460ba817f10c6 0x255e45c89410ef9 0x40c4b6cda115a9 0x964419889b05b6) (w 0x5544a88889076e 0x212c0bf87e5019e 0x255a0c2c8d5030a 0x1f9473a81d1039a))) (q (q (w 0x5d40c282598f86 0x1cb42d2418582fe 0x7042c688b88b4b 0x255e1dc886292a3) (w 0x22e43be809903e2 0x140e0847912a2 0x1a1c5ab49518012 0x238c39f85e30712)) (q (w 0x36c30b87c308ae 0x25442cc84dd00d6 0x152442580091c7e 0x14d41ad84a3092e) (w 0x16646304389830a 0x38fc1ec84970712 0x2446d8d9f1466 0xe2642582db030a))))))) (q (q (q (q (q (q (w 0x1404c883f11b5 0x115e1de81850012 0x115e22b84a30029 0xefc419838911a9) (w 0x236c41f809908ae 0x540c28009000a 0x28cc46d43898946 0x22240c2c1850712)) (q (w 0x3f64251806a8713 0x1e4222bc20d0a82 0x1c9229ace1712be 0x56c3c4479193fe) (w 0x7cc0fd87c31172 0x118c138415b86be 0x37c06c814d0b26 0x25a428d853a88c7))) (q (q (w 0x125404d851b91de 0x2e7a04dc009000a 0x16640e3846b88d6 0xef44258e0502b6) (w 0x1424d88db11aa 0xee41c488ab0012 0x1d7444d8833020e 0x7e404981c682b7)) (q (w 0x6a439b846283f3 0xd741bb831f1bea 0x26c45c81f10792 0x1b7463c87c301be) (w 0xef40e3884b02b6 0x7e451c877d0712 0x26e08383b910c6 0x22e448e815b0961)))) (q (q (q (w 0x26c0e481f303f6 0x235204dc8890712 0x199a0adc1071caa 0x37c0f981a708ca) (w 0x18644718549123a 0x1c7c31e8d770b16 0xd7437086e511f2 0x22e44708df503e2)) (q (w 0x13ac285807d0a22 0x22240fc877d02b6 0x218c1c488ab0136 0x26e1df81070772) (w 0x7ec2cb8515110d 0x247447188b90d12 0xe2445585490aa6 0x56e04d816d0f86))) (q (q (w 0x22ac16d849b0bd5 0x23521aec84b0712 0x238c1ae889b17ce 0x5f40fd888900e2) (w 0x26c0b687c3000a 0xd760ad83bf1066 0x269a231cefb12ad 0x218c4918efb1b46)) (q (w 0x56c1ae88b90772 0x5b442583bf1066 0x1404d815502fa 0x1c2419387428137) (w 0x212c4d4886305b6 0xef44198fa50772 0x126c04d87a3077e 0x56e1c488ab1136))))) (q (q (q (q (w 0xb6c1938abd17d9 0x212c43184eb02fb 0x7dc1de83b912d2 0xc9c0f5435d9066) (w 0xefc7d2835c83d7 0x26c3d183891156 0x226c0ad88b91112 0xd7623e888882b7)) (q (w 0x225c71c83bd0eed 0x126c04d835d1172 0x56c1c488ab1136 0x255c19387908ccf) (w 0x3b54419877d03be 0x26c3d183bf1f4a 0x56c33387c31136 0x321c24b8b1a82b7))) (q (q (w 0x218a333c8d51562 0x1df41dc86e703d6 0x235433388c50e7e 0x22241de884b05b6) (w 0x56c08c83bf1066 0x26e04d87a3000a 0x212a0adc2030a35 0x146e3f288ab185e)) (q (w 0xedc43183890136 0x37b43d946678776 0x222239bc7e51472 0x26c002809907b6) (w 0x13da3bbc8d50012 0x25f422584d109de 0x3d434f8edf042a 0x22ac463849b14aa)))) (q (q (q (w 0x5ac3d1884b0fca 0x226c0688776842b 0x161404d8389042a 0x199c1dd83b70326) (w 0x80c03888888327 0x1c633388e30326 0x7543d184951ea9 0x218c04d87e500e2)) (q (w 0x2042164071876e 0x14a40dd8f3d0106 0x20e08188ab1022 0x351c1ca8df50c79) (w 0x20c0b981e30352 0x1c0435289ad0e8a 0x126c65787090e06 0x226c47084490aea))) (q (q (w 0x13ac285851d0272 0x1f941c488ab0172 0x37c03888330136 0x20e24a877d0406) (w 0x80c04189691111 0x2e622388888107 0x4e608f846f1111 0x4e42cb894d11a9)) (q (w 0x5540718c5a8273 0x1a9457a846f0382 0x13ac5f687091112 0x4e444d80b90b2e) (w 0xe2445580090efa 0x1f940418fad0f46 0xd7403888330136 0x81c6da877c8173)))))) (q (q (q (q (q (w 0x1e8c1048863064e 0x20cc0418fad0172 0x1c604d87e500e2 0x222423e809908d9) (w 0x3cf426a842b07e6 0x24002849b0107 0x25f434e89ad1156 0x1c46c281b50d3e)) (q (w 0x2e604d87e50712 0xf6c08f84830131 0x226c46a88890f96 0x26c00480050172) (w 0x7341ae877c8173 0x1f9403887c30172 0x2f8c46a40b98136 0x247d6850b1112))) (q (q (w 0x1f9405c81031136 0x146a05cc0050136 0xedc43188e31ece 0x20cc1dd83890136) (w 0x23b209cc0710172 0xedc4318f671246 0x1c46c280b91066 0x1e8c063877d0712)) (q (w 0x4e404d87e501ea 0x64e05c88330776 0x1a7c4d6897d0105 0x126c0c981b50d3a) (w 0x36144558009000a 0x218c7b383890fca 0x1c405c8833076e 0x245c46940838136)))) (q (q (q (w 0x47c4b1823f110e 0x20c44d81390a12 0x15cc28c88888327 0x20c44d80090242) (w 0x4e609c80b91066 0x20cc0c989bd07a5 0x78e041889b0172 0x64c10881390b2d)) (q (w 0x20cc1db80710136 0x2222038c1e30172 0x1c42cd80b98382 0x30ba038c0831136) (w 0x5ac311408383ba 0x64e0b586788273 0x1aba0f1c16b07c5 0x5ac4cc420382d6))) (q (q (w 0x8560b586f2840f 0x19d21edc16b0ce1 0x5ac61843e382d6 0x14e0b58052888f) (w 0x1ae2225c16b184d 0x5ac195446f82d6 0xc2e0b5830a8657 0x9e20b3c16b02cd)) (q (w 0x5ac6ca427982d6 0x13be1af8b9c82d7 0x35ea17fc2ff0ac9 0x2401044f78362) (w 0x13de27b85448043 0x3eaa28cc5851f39 0x11ec4aa451b8682 0x159637e892a8a8b))))) (q (q (q (q (w 0x1f2a2bac3b71d39 0xb9c18e462397c2 0x9be2eb823504de 0x30c46a824b17ba) (w 0x175e45583bb030a 0x6da333c2ab1405 0x3d9c4918da51296 0x327c3f2815502f2)) (q (w 0x212c1db8863077e 0x175c377843b0776 0x21822ebc8ab030a 0x19c63f1877b11da) (w 0x237433ac3471b51 0x163c27584f31a2a 0x2e7464e86e50e3e 0x11ec5208ee5116e))) (q (q (w 0x223a33cc3b710c2 0x3bc64f8ab1093e 0x16c04a87e313ca 0x237c430837f0cf2) (w 0x10ec23f83b70012 0x19e623f877b1092 0x1f2c44784b505e5 0x1c8433c42f387fe)) (q (w 0x3cbc648467985e6 0x19e446946af925a 0x1dd447687da8cf3 0x23b43f446b990b2) (w 0x1d82379c8670f02 0x1ec237ec76916be 0x1ea23bbc83916be 0x1ddc47687cf16be)))) (q (q (q (w 0x179c35c86f30dfa 0x16843f68c9108f6 0x1c8464f815502f2 0x1aa41df859f05e6) (w 0x10ec004847f0cf2 0x60c3f242f3876e 0x554476877c8cf3 0x1742eb46798cf2)) (q (w 0x235446d8da51482 0x10ec293884b0fca 0x60c02d815505e6 0xbcc43183b70fda) (w 0xedc0c18acb076e 0x1f0c671877c80bb 0x1f942ebc8631096 0x1fc04680951b12))) (q (q (w 0xd6a37ec3b705e6 0x17602e86fd0876 0x256c1f283f70c69 0x24d4401435b8876) (w 0x2464f835b0022 0xbcc02e81790876 0x24d406d405d8776 0x327c2a385430022)) (q (w 0xbce02e843b0012 0x36c1fb841f09bd 0x19e4431435b8a6e 0x223c00a8bdf06ee) (w 0x127c52d88e90e16 0x10ec1ad853d0022 0x5e402e83bf076e 0x19c21adc2f300b6)))))))) (q (q (q (q (q (q (w 0x24343a8847f1d5a 0xbdc17d831d0b6a 0xedc33586d506ee 0x2bb40bc8155077e) (w 0x102c2368b490972 0xd6c02e853d0022 0xbcc02d843b0776 0xd6c47480da86b7)) (q (w 0x17421d82f300b6 0x40c4bf8ad480bb 0x14f453d8f0a85e7 0x532205c85506b7) (w 0x12d425d833b1572 0xb6c74280be8b6b 0x20c442487e30f82 0x1aa446940bf91be))) (q (q (w 0x150c1ec86358b3e 0x10ec0048c9f0876 0x11fc23d8e1c8ce3 0x964338818302f2) (w 0x19e6338818302f2 0x1a1c4d38ba91f95 0x2d7c3ed46d58e7e 0x125c1e78aef0fd2)) (q (w 0x179c38586d50c2e 0x1f8c35485e30b32 0x23a4030815505b6 0x10ec02e87cd0cf2) (w 0x1f3c0bc87a900b6 0x1aa633881870306 0xf3c24b82f31061 0x11b41f988e902aa)))) (q (q (q (w 0x290400086a90cf2 0x17402d843b0c6a 0x11fc05f46d58ce2 0x61c0bc86d511b6) (w 0x17433886790306 0x22f416d85da817f 0x15245a387bb1086 0x125c1e7891515de)) (q (w 0x5e40aa810305e6 0x11b41f988e9030e 0x290400086a90cf2 0x1842f1870b00ba) (w 0x19c402d843b017e 0x1a2c41942f38c6a 0x31244148b5f106e 0x179c17987ad103a))) (q (q (w 0x61c33c80bf0bc6 0x174338806102f2 0x2434469405d8876 0x1746cf8e6280c3) (w 0x2fe625805d044e 0x21cc3d3850b14e5 0xfac00a41878392 0x61c45e81db0f02)) (q (w 0x25920c3c88d0fd2 0x39c066806b07fa 0x942cd8964819b 0x334397814b00d6) (w 0x7245e184e709c6 0x72426d818700fa 0x2fd2066c8730f4e 0x15c421184171dde))))) (q (q (q (q (w 0x22f467b85630a76 0x7640ed87c710ce 0x1f40668781039a 0x7240c388730f4e) (w 0x28240e340cd8fd2 0x7661f88596830f 0x23fa179c32915ad 0x1441b441fb83f6)) (q (w 0x12543d143fd86ce 0x3d540ee81d51172 0x10ee43187e51ece 0x197224ac9fb0791) (w 0x1b1a26dc3871e92 0x75c188857197b6 0x75c5ed463581e6 0x15343078ab48cbb))) (q (q (w 0x1a541ed81e302c6 0x2f425980dd0d26 0x4c40978415002e 0x3de200bc2eb03ae) (w 0x18fc18980170d2e 0x19743a586c70db2 0x13fc0eb80f30c6a 0x222c1978792802f)) (q (w 0x37621c80be817b 0x4be3ea847f0fc9 0xee4098c12b1ae6 0x218a175c58503ae) (w 0x7bc175885308fe 0xbac1dc8e9885d7 0x161409581d70262 0x1df40ed87e48263)))) (q (q (q (w 0xd241a78d7485d7 0x12c0aa88c8882b 0x91409c8df106da 0xd8407780c1055a) (w 0xa344fe8c710ce6 0x1d1436486870eba 0x1704073863b0e9a 0x27b43068471111e)) (q (w 0x227414385f10fd2 0xf4465e87e71d02 0x72418f834906a6 0x1f543e487dd1ae6) (w 0xed43e782db0fc6 0xee468c83b700d2 0x33c03d81a48183 0x8414186db1b5e))) (q (q (w 0xb0c68d80e513e6 0xed40e480c107ae 0x34643f187d51ae6 0x130c447407b8772) (w 0x3941828daf1a9e 0xf5c1618d1b0506 0x83448a40c18006 0x1d743398d0d092e)) (q (w 0x44c31d80010e8a 0x2cac30684710b82 0x38442f887e913da 0xd4c38683d10fce) (w 0x100c17480c1063e 0x72468c807b000a 0x1f843f187d51ae6 0x1a41da87cf05b6)))))) (q (q (q (q (q (w 0x203dc3b9076e 0x1d744868bab1a1a 0x196468987530b32 0x27b42f383d706ee) (w 0x2f541a78c050fd2 0x1ec16485c91b8a 0x1f8c3f087cf05b6 0xedc03481c90faa)) (q (w 0x1ee1dc8d73076a 0x24342db897b125d 0x344c3a985990eba 0x1dec16d861b0cb2) (w 0x1e043b4876f0ef2 0x179c1eb8fa306ee 0x37145ea834f120e 0x72411982c90b92))) (q (q (w 0x35cc1da83b700d2 0x3063bc877b0772 0xa1e1d283a11ae9 0x11c469981c31a9d) (w 0xb0c6ba830581ca 0xa1c6b981c907ae 0x184c4f7863a8587 0xd862cc82db19b6)) (q (w 0x1dcc67682490001 0x17041b0890d1106 0x3e8c44e85f10c1a 0xc7c1a983d1082a) (w 0x1da406082870586 0x76c3bd87790ede 0xed46b982eb00f6 0xedc03485850772)))) (q (q (q (w 0x306156836680f7 0x1ee03d83b918c5 0x1ec43181f10ef9 0xef41df846a850f) (w 0x6a43aa8cb68587 0x10a40f389d50296 0x27cc23485bd0b8a 0x233444742eb849a)) (q (w 0xbac11a82e301b2 0xb8e0b680df038e 0xef41df800f020e 0x381424d8be885d7) (w 0x2c444bb43618b32 0x177416d849b0c0a 0x7c1e8c3f306c2 0x71c520846d01de))) (q (q (w 0x2540b7843d1dc6 0x1dec69781c900ba 0x1da41df80690ef2 0x24b4143876f077a) (w 0x341220ac58500f6 0x1714302814913aa 0x11ae2df85b70046 0x12ce7028b0b1e79)) (q (w 0x7c0aa846b0b32 0x71c073842b1dc6 0x223c2368a0b0226 0x25c201810d08e2) (w 0x1a43b4841505d6 0x1dbc3bc83bf077a 0x4c47e081c90ef6 0x161403d8d2f125a))))) (w 0x10ac2594113850e 0x11b400f815510ae 0x25c42881c71d56 0x175c8390392)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,14161666199),(9,8006855315719552426126),(10,14228775057),(11,20106601917395090494755535584776912921),(14,12619041168280206852168),(15,14362001441),(16,869281600038428811),(23,4888538615254234703797827417596050),(27,532376483693578539124063920274),(29,55616823422429918951276679),(36,435805674616520401644369838214),(38,1013431425616298014),(41,29319845736440270485209120),(42,132506923581645),(44,869298643206905995),(46,14698537099),(48,1035952173807689914),(49,72846451574386283672502429),(50,9335137998562219237521),(52,12214255649),(53,14228750536),(55,53199119357152700186869899),(56,16107970707),(57,139103322218696),(61,106112536551457),(62,119311441690777),(65,4612122917623384465439),(77,16107430035),(78,132505379520655),(79,1121516168412782793),(82,8670956116774760177821),(85,1139532212229767201),(86,1013428127551463581),(88,6715303973296984735777),(89,15100985398),(90,8117414166479464726673),(92,16107970772),(93,7870367244415686452791706793541649),(94,1117005967486558263),(95,8670960626971927199878),(96,1414163272303001639),(97,136903090692231),(98,111838700131437836789006420),(99,139103321661585),(100,8117414157133615882380),(101,1134986279256317967),(102,76170259447324546872344609),(104,123709487816849),(105,9187564034427402395801),(109,139103053766856),(110,1058466873409659014),(112,1139532212364083233),(117,544759207414955676838015410315),(118,534854175943384603354314457224),(120,1085453832127946897),(132,7933045819780329840787),(137,79171347030032),(139,66496713050082214595928203),(141,8523382168583600005267),(143,123709622509772),(144,1080982120351064202),(145,4766911016672049768654339180806282),(146,16175079636),(147,977397681265098894),(150,139103053217825),(151,10604388382),(152,6509830169),(153,1121520016166494365),(155,136904298930380),(156,1823976541990764550),(157,132505379922124),(158,9298280541963484373208),(159,9335174027361318961352),(167,576945347090337350419834077318),(173,123708950945945),(179,14942272559708702466054),(180,2434136759790973803798492227059736),(181,2535548817784198423395765091368994),(190,225331686727996967114009419798),(192,8855369487924423942278),(194,131956093870227),(195,71032730551344142352498827),(197,4462669911486872350414054800654482),(198,7822338331537795268742),(200,869298093384007814),(201,1841990940500246534),(202,136903762043084),(208,1139543212648243404),(223,1085491220020125856),(224,15101231311),(225,1810649),(229,1139534415615197217),(236,1013430327178813600),(241,1805998431794724936),(243,9150449855604658192552),(245,1441187618577653777),(246,1008911880117485601),(252,7637668203529170501777),(253,1085491219952558233),(254,9298023808193999020191),(257,1824012830304206920),(258,66498041368780108440174737),(259,1747451636638908488),(261,869298093518168209),(262,121510733349021),(266,1837523629186318408),(267,80273610948643),(269,1342104577746755594),(270,1562782060006268954),(271,2900067),(272,91819019944070),(273,94018043199622),(274,120410080870554),(275,124804368777350),(277,14905419600110310195234),(278,92918531571846),(279,95117554827398),(280,99515601338502),(283,1013431426891849943),(285,157240565883023),(286,1080987066475708449),(287,1917155),(292,36573400654127493898756127),(294,100066833784966),(295,1139547611298889960),(298,1396146124410241031),(300,1080984317696639009),(302,125732122414916735919767560),(303,9187564045975429071030),(309,127006882013353),(311,614090803631746002596245192850),(312,136903761952921),(316,15052993577442018517068),(317,139104395567159),(320,136905372737753),(321,102266125508746),(322,128655344107691),(323,131951059804193),(325,136904298930383),(326,1396182408629731369),(329,986406529988247702),(330,1058470170803470504),(333,129206173704365),(334,4482947376886669760739649415938182),(335,968386083359547545),(337,139103053611165),(338,94912114091322507130232881),(350,57123921881760154756759566),(351,66499000698567076326113426),(353,581901642269072127897782796422),(360,131954281717937),(366,1396146123604934675),(367,3579078226250094084118),(369,1477498575026685817715327936128765651057938550095076212870),(370,100067639189650),(371,102266662445202),(372,102266796662930),(373,2620619347529446335060518496424164310311690273),(375,14020088496554242416693),(376,1139542659805175976),(377,931024605758134528724196319254),(380,55315034689386229911437448),(382,968387729405624455),(383,16443449529),(384,15975443353523980599313),(385,136904768463029),(386,40047192297329618604506262866301755536),(389,14351832620417824284678),(395,1121528813870399704),(396,9298276029016866521177),(397,1040449725315334286),(405,14351814606019314769930),(411,2028399433919380983149711151349784),(413,7859263322892843270280),(414,76473745654660274002067614),(415,14020088496555383291949),(416,139104932995265),(417,8892371075658583056529),(418,136904298438801),(428,1035951072483704865),(429,623997044324473765218188181706),(430,16107970705),(432,68609897962403275251048470),(433,1139547611366039759),(440,1139539913039519931),(448,1414162722144362522),(452,16107921555),(462,534848433988481306033139097735),(465,76472638710391065552306209),(467,8265006138415385100321),(473,4612231004015582208029),(487,1139531116342493384),(488,40047760311266805059727057806923587606),(489,15101231249),(492,127008425828559),(493,1751918947952836614),(494,616563963000100890667562369176),(495,94909347827387610566189106),(496,1058470170803519626),(497,1769933346462318598),(499,76171366576266080935329981),(500,5718927560394475298830),(502,16175079629),(503,1139531116678127770),(504,123709890977999),(506,179225227747334),(508,10670751777),(510,1414163272303001611),(515,9150449853955188408377),(516,69521536658088626178605256),(517,76171514199764863851086026),(524,76171514199764864320848078),(525,8523413693231168536710),(528,9335156015162772258989),(530,792352958149339777467081490464),(531,66800678634040638034854036),(532,128102769434758),(534,2804242887868810346502),(535,1013430327044595917),(537,995413729243398294),(541,131954281529377),(544,128657491869899),(546,1139543211977171104),(547,14942272545964605792262),(549,15089702383366206349318),(550,4021727996733640753158),(551,4021809071424283148322),(552,123709823328401),(555,71032472540144030755012755),(556,111611974123661),(558,869296444452053131),(561,1080987066542817313),(565,22016489064316014295882724073135996532718189052039),(567,1823976542863245327),(583,1080982672120594589),(586,19647258443769187041280026),(590,1085496717980950733),(596,98967590625448),(599,9187564043225039036569),(600,226505905635360),(607,37783396411920545747304477),(610,8080493645739030790198),(613,1121523315909517519),(617,67705675727151245697269793),(620,8523373161384681005198),(621,114859537981668596111482906),(622,986399382491603098),(626,8154433776309922652310),(631,14362001467),(635,1008893188419813409),(636,1080969470195015711),(643,1139543211977138336),(649,1139547610023633080),(650,1139539913442271385),(652,83569393803297),(653,1121528814071767233),(655,1121523314298642585),(656,76473708761182573084483798),(657,75264524642103368145567896),(658,1117015867454496920),(660,1080983769818849307),(661,1058466322848481434),(664,74960485185573317100970048),(665,123709890977992),(666,29318849468124207614500886),(667,14832787611),(669,123709890822301),(674,1121520017106198735),(685,11621840609843316252698),(687,8302021236950171861131),(690,1121528813467205789),(691,66196547657538609962229900),(695,119861331804371),(696,170980568399904),(698,63475468542804654927126617),(705,9335137989766931775669),(712,139104932995288),(713,103916332564659),(717,118211795427475),(718,1121530463808970977),(719,1884387),(720,129757607059595),(721,8892199940522547437706),(722,224307419086888),(723,4021732510230617849890),(724,74959267578856266007511130),(725,67706930159792552986853409),(726,69521277971243006419009567),(727,554659706595276793534137548833),(728,1062978719844090062),(730,527426234951974958342899630214),(733,16174973073),(737,1058466322848489614),(743,66498041229166870657138828),(745,75264155635160452833616006),(746,8154181540642708160648),(747,594269254159215470281847201806),(749,37781108803955435071840278),(757,37782326473739374294351901),(759,1139543211708227729),(763,8670987640872774353051),(766,139104060121269),(767,1080994218401956012),(768,76169927532049603195273368),(769,1135039063399170220),(771,455610297282775803939853009032),(772,9187564043226314096813),(782,11806997150253881720864),(785,8523377664983972364434),(789,1139547611097555148),(790,623996741207381471445099364500),(791,37781330205429911982964758),(792,136355885252788),(793,138554908508340),(795,1139539913509404845),(801,1139543212111134889),(802,75262495293066586417733690),(803,9298140884736309698590),(805,9335174025161289031864),(815,2398324453952576544793),(816,963853886832238615),(817,93698613920545754631823398),(818,1139543211977146528),(819,19647258443762039141908495),(825,1666400589724663858),(826,9187564043225643016345),(827,14315123789751604543522),(829,132506251927705),(830,15089887040847405711394),(831,37783396411922746716946464),(832,3449143),(833,3481903),(834,3514655),(835,3547451),(836,1139534414675697817),(837,1139543212648259791),(838,3481873),(839,132506252452059),(840,67707778687504694805348448),(844,11806461178465904492561),(845,3383583),(849,1121530462063755417),(850,3547423),(851,65590129379347033610133647),(853,3187043),(854,1000285777286429109445917474850),(855,8892195421527541555231),(856,4280040989702083723286),(857,9335137998015349579983),(859,3383599),(860,554655171869011563774338138138),(861,3383607),(862,963870386419859479),(863,98967590600871),(864,1860019085455581206),(866,29622040279825436851494950),(868,3547447),(869,8523413693781327339702),(871,309521583221999196218746953783),(872,3416379),(876,13872496542762679066649),(881,1013430323420307610),(883,3547457),(884,126453636219014),(885,1139547610023583904),(886,8117553784115227156620),(887,131951194357894),(888,702641815480746012),(889,623979814068992874561851883546),(892,1139539913509396685),(893,9298276004824792498293),(896,3383639),(898,29319845736440270485192726),(899,3514711),(902,869296444452053127),(903,8892317045659408769178),(904,3514715),(905,120960977133715),(906,1121523864993988761),(907,128652659474566),(911,3514721),(914,11806208973589243494429),(915,1950094376806252576),(919,65289410557456870878118033),(920,61661563205473305934012554),(921,27808651527870649867649038),(922,1121523864255864985),(923,72541378996559126928293914),(924,3416435),(925,8265123215508995792923),(928,118210990121095),(929,1950089428668399638),(931,58034195383254618657792033),(932,35062206468091818094813210),(935,67706930105748257946779681),(938,864792845160382608),(939,27808651491856696322809878),(940,203965917265952),(942,3383667),(945,1013430325232271517),(946,123617277192009961460531234),(950,19647258430245742634549270),(952,2398324453952106733582),(961,864778000343957537),(968,19647221536770239666298902),(970,2398324455051618361358),(974,1008923978100834393),(981,445875056015392774),(985,19647110820264355939172366),(987,1441253589946597408),(988,12618009845614806229017),(990,9298276029017134923869),(997,127008090284239),(1001,1121531011081502901),(1007,11806461178467179749408),(1014,1135012671697158205),(1016,1121523865665241272),(1018,864771402066083904),(1019,36573363742594709521121305),(1021,113259496685702),(1022,9335137998015349202993),(1023,56826413324833400894414988),(1024,132506252419287),(1026,1008886590141939808),(1027,299610809352780439751368302624),(1029,9298240006267967594703),(1031,27808651527870649867649046),(1033,8301967165164052029473),(1035,9298240006267967611082),(1037,1135006073687965820),(1040,986406526230118547),(1042,16174932173),(1046,1013428127752511641),(1053,66499000662538279307149450),(1055,1058466322848104590),(1058,837768498281513018),(1066,1135044011470151901),(1070,123708950954014),(1076,596758131850819801752100126858),(1077,7932964729695182004257),(1078,64987621918987124745617555),(1079,864778000075456545),(1080,37783211994024354503131168),(1082,792357796619945127609552519200),(1083,1040449725315268631),(1084,123709622509775),(1085,1008911880251703329),(1089,8523413693780991590568),(1095,16174973135),(1096,103371201321342811081539606),(1097,37782510941183409924595729),(1098,76170813002772444426264598),(1099,1080987070233772121),(1102,1139543212648005808),(1103,9298167939323516395550),(1106,981883686357368922),(1112,9187564043223227007144),(1113,869298643206906003),(1120,126455918198952),(1122,8523364149783822516369),(1126,527426233476221922196874985610),(1128,124806650757288),(1139,1058466323519627468),(1141,74962256185607572202717215),(1142,2398346963154150572049),(1144,1013430876330533017),(1145,770202407363797126),(1146,7084401006901038776476),(1147,5866771763054372855950),(1148,3449209),(1149,106394770294026689950515216),(1150,8264979067335235330075),(1151,1085491219952566425),(1152,26599578134303431016497166),(1153,4464634540575601393696),(1154,4464634536726706454560),(1156,1035947773545144347),(1157,2892063),(1158,1058470171944542394),(1159,3088695),(1160,3383611),(1161,9150404801458388541468),(1162,1058466873409683663),(1164,1121528813467689120),(1165,9335169526511544525017),(1167,11179118752074287013902),(1168,86441553801713007995387935),(1169,1080969476168712253),(1170,1085491219953016992),(1171,10551947470165694996494),(1172,86441775180659589822799886),(1173,1121528813467697312),(1174,1008911880251637793),(1176,11437526296992653131814),(1177,11806479192865622130736),(1178,14430052502),(1179,37783211921946417352228890),(1180,139104596893867),(1181,2629947),(1182,9298276025712023183453),(1183,517287690242628605853346771535619414253600),(1184,123709756219537),(1185,19647258394216945615552526),(1186,19647110851789553330733070),(1187,29319698144469982288011286),(1188,36574286124867380446691360),(1190,1040455223813529757),(1191,37782510941170765541015584),(1193,157786428899360),(1196,3383643),(1198,4612231004014038671389),(1200,37783211917454912755327005),(1203,123709756268701),(1204,1013428677307007133),(1205,64987289796530653948436616),(1206,215419400520862529296460365846),(1207,1121523315238363340),(1208,1589806406616612896),(1209,2629943),(1210,1445686270402805782),(1211,26297162157928486757777430),(1212,1292563883072208918),(1214,3449175),(1216,1121528813870309583),(1217,1292565532406898710),(1218,16624574865262352122691598),(1219,7896026205551691227270),(1220,1666395639909113906),(1221,1085486821638004889),(1222,1396148323769171990),(1223,9150593984536427307062),(1224,66196068168295132548989075),(1225,3416445),(1226,9150593972441799458873),(1227,1008911880251736097),(1229,8153897747337743384598),(1230,554655172533157426116802183201),(1231,986407080079843475),(1232,864778549428609088),(1233,11806208971389213605905),(1234,18136064257745605194104854),(1235,1414163272303042586),(1236,12618009843415447429145),(1237,792358098593123057195991621664),(1238,3416411),(1239,8892389116448727556303),(1240,69521278119894779873943584),(1241,16913277052),(1242,26296202859679909463449626),(1243,990912328639283339),(1245,19647110820264355939139598),(1247,203426094669906),(1250,9335137998015014060238),(1251,1135030266030686301),(1253,138554573168812),(1254,131956429463696),(1255,3039553),(1256,14020088509750865256508),(1257,8080646800016091431062),(1258,1116998273120780461),(1259,1711436585998450748),(1260,37783211994006760236449824),(1261,37783211921949166198521888),(1262,2842935),(1265,3121463),(1266,292766963208470545),(1268,1135020366264541245),(1269,299616551934913580619228512281),(1270,1135043456143368222),(1273,455612715245090992391564951686),(1274,1117021363333701687),(1275,8265127720761850642528),(1276,571996609764109550677930729494),(1278,1396148323836420118),(1280,1116976274834137143),(1281,19647258443765338347929626),(1283,37783211994004011390222378),(1284,129207784136843),(1285,1058466322848465038),(1288,1121528813870096557),(1289,1139543212648317098),(1290,203426093613106),(1291,13651730155005782278194),(1292,1032518465439075042392178876442),(1293,1139544862318485724),(1294,7084369466306188484638),(1299,139104060407989),(1301,1589803657770450986),(1302,1117027413601517748),(1303,3579078226246335963158),(1304,138555109785717),(1305,1058466323049865370),(1306,1040455769877454919),(1307,1116998272919207993),(1308,131951059542065),(1311,65289853522512868277403784),(1312,1040449725315760270),(1313,1058469622188712090),(1314,16443482301),(1315,1058469622188785869),(1317,8486367051905931640854),(1319,1044962122311319758),(1320,118211594494102),(1324,7084401006900703273116),(1326,8080646800015419990166),(1327,1117005970171936825),(1328,1121523865665069209),(1330,16913473737),(1332,13872514559909296537625),(1333,8154442784060074016914),(1336,1135044010866049236),(1337,123709555318944),(1339,139104059367485),(1342,1697889498870243350),(1344,29319845722916825407553568),(1345,7637843847213575487627),(1346,209463475404832),(1347,136905573990569),(1348,14631493833),(1349,27506309415035391927640086),(1350,1292586425544015904),(1353,458065623187141105205698052118),(1354,15503794342),(1355,1121520016703504534),(1356,139104597278893),(1357,16926990841650492131688462),(1358,11806479192865420607517),(1359,849303339624973870246088081440),(1361,1135044011470029001),(1363,157786428866592),(1364,3579064684661128249358),(1365,1540347076943732806),(1367,711654513233231905),(1368,1040449725517127830),(1369,12765709902292852490266),(1370,29319845736440270149648410),(1371,4280086028447740739658),(1373,1139539913509298381),(1375,1121530462130839705),(1376,16926990841650492131721238),(1377,3579064684661128249366),(1378,1085494518957400233),(1379,55616491349509745386070151),(1380,37782916774043986778521632),(1382,118761685926023),(1383,8523364152535823220878),(1386,10551929453568162258970),(1388,542278793642921171429886263318),(1389,9335174030110903435433),(1390,1121523315976364201),(1391,927847086823841823),(1392,1040455772629557383),(1393,1121530463808970968),(1394,1139547609419391129),(1395,1058466873409683661),(1396,11437373169657520209951),(1397,927847086959034401),(1403,6937292252650342671580691286982687),(1406,10552235715936553009183),(1408,118761685434451),(1410,12765709898993713274909),(1411,1139543212648267957),(1412,1139547061006074068),(1413,3039579),(1415,29319845722916825340444701),(1417,13873572905823675023437),(1418,972895731106177177),(1420,1044962122311057585),(1423,11806461196059701379097),(1425,1040451375187288265),(1426,1085494518957662409),(1427,203433408626738),(1428,1121523315976626377),(1431,1044962120432017577),(1432,972895730301067417),(1434,9335169526511544533204),(1436,596754805902741702082668199969),(1437,37783211944481459865616416),(1439,8707921659766699933834),(1440,1058466873409265803),(1441,9335174030110903435477),(1442,1040450275608019079),(1444,990912328907784394),(1447,1139547609620979900),(1449,1139547061341610189),(1450,235851754471456),(1453,1040450275608092807),(1454,12987052816778924843040),(1456,1044962122311057576),(1457,193528609906720),(1458,1121523315238314134),(1459,990912328639144093),(1460,1085496717980852429),(1463,1040450275608289415),(1466,1135044010866090200),(1471,1139539913106604205),(1472,1121523865061171353),(1473,11806479192865622130720),(1474,11806479192865622065184),(1475,1139547610493149365),(1476,1139539913106481325),(1477,1139544861982810317),(1478,138554908508349),(1479,1139543211641249949),(1480,1139539913106366621),(1481,1121523315305275561),(1483,864788446711185552),(1484,309514329630174497402702397472),(1485,5050916748228279694518374927654944),(1486,14362820694),(1487,1040455772025569414),(1489,53199119357155448965939336),(1490,1008905284121591904),(1491,1585333595798167584),(1493,1044962122311327951),(1495,1121515068766748853),(1498,7084369463005371957271),(1499,7969808679346279465096),(1501,1103511116020621519),(1502,1085496716369961130),(1508,10551929453568162258958),(1516,226505905602592),(1517,235851754438688),(1518,1044962121035997319),(1522,623997044324473749823011897524),(1525,1121523315305160857),(1526,1540281106246066198),(1528,37783396371375504784556064),(1531,8154447287659701821638),(1532,1139547609419407541),(1533,9335174021314004639897),(1534,37782510927659966658904096),(1538,136905372475561),(1539,8117283551094550700171),(1540,9150593986729276547159),(1544,57128644878783260614418486),(1545,76171514199766513923932342),(1546,14564114486),(1547,16980484302),(1549,1013428126947156118),(1550,96723215973965195295293472),(1554,1116992771535577142),(1556,11806479223652350337056),(1558,14315123796898967068706),(1559,4612095881731566207007),(1562,29319808829428677921341469),(1564,14905419607257672720418),(1565,9298023808194401697969),(1567,29319808829438023770046493),(1568,15772262570),(1571,3772978823959819992306895168987158),(1572,123708951150646),(1573,120960977551507),(1574,106115086336030),(1576,37783396371375504717447200),(1578,27506309415048039130251290),(1582,837756402579759239),(1583,10551947455322220896270),(1588,9335137998015349203089),(1589,616564265231091863081573466134),(1591,1008919579853389968),(1592,1396148323836420134),(1593,981902929555538066),(1595,5903674262249538699403),(1597,66499000662499789755531306),(1599,968361341193633816),(1600,1040455773166624934),(1603,8523413693780991590534),(1604,1058470171944542378),(1605,13651113082135461191735),(1607,75264635322574959376261330),(1608,864778000343892001),(1610,1139523967503401105),(1611,1085496717980688557),(1612,65288783458239153595138196),(1613,127008760782983),(1614,11806479192865621934097),(1615,986405979695562898),(1617,1121528813870399654),(1621,129207784546474),(1622,113260302041103),(1625,927843788424183835),(1626,106390084357094681826557981),(1627,132505983983792),(1628,26296202859679909463449614),(1632,1139547061005811892),(1635,65289410570967669760229511),(1637,9298172442926029996188),(1638,9150566928848098377817),(1639,8265123232005697019962),(1640,1139543212648366256),(1642,436943330768311068062866956005191537016864),(1643,119861197004935),(1644,8043753311868604825746),(1646,127006881923171),(1647,1135028616763613340),(1649,19647221500728248306376718),(1650,990912328102027403),(1651,1058466873409249419),(1652,123159598186640),(1655,36574286124867380379582496),(1656,65289410719586457463455889),(1658,1121528814205984944),(1659,1013430876934512797),(1660,1139547610761617589),(1664,1139544862318485692),(1666,1062978719843827884),(1667,9150422813659485626426),(1668,916110691609533257084695805986),(1672,963883580156289113),(1676,7121294485151041167390),(1678,132506251935759),(1681,1044962121573064870),(1682,896308694488260742),(1683,9298240006262598221958),(1684,1116991675178483832),(1685,1139539913106628796),(1687,1008911880117420065),(1691,1103500670391722134),(1692,6715326496793754263686),(1693,128103306305670),(1695,1139547061341356205),(1698,138554908500148),(1699,138554572218485),(1701,106114953126033),(1702,12618117932005862875158),(1704,16711753912),(1705,75263934283211826116313222),(1707,1135044010865787060),(1708,1121521114201645228),(1709,810742502202212376),(1710,128654941454504),(1711,1008927826391924880),(1712,113261778665640),(1713,927847086824071227),(1714,9187564043226314096808),(1715,3039519),(1716,711654509138894875),(1717,86445058993852977741291542),(1718,7896044219949998620695),(1719,1558357077675171922),(1720,1035911480870166551),(1721,1008893188151312417),(1722,810742502202146832),(1723,12987070831177367224352),(1729,1135039057962213437),(1730,1080983767805583387),(1731,8043600154838469697559),(1732,131954281414705),(1734,1121509569329463449),(1735,1414162721943117850),(1736,86446239810705911780081696),(1737,5111711971772808855189187672096916),(1739,123617129618052973334986786),(1741,203423812059234),(1742,1585335794821455904),(1743,1058466873409659027),(1744,10588696840927222906902),(1746,10588723865274370228250),(1747,9150422813657874776121),(1748,1121528813870317752),(1749,1121530463808970936),(1752,1085496717511073962),(1753,215421213946507966182341214239),(1754,292764764185214993),(1755,981897980947972123),(1756,1418650926796947470),(1757,8043618172539877081231),(1758,240186664156269352916145717279),(1759,4612122900030191558685),(1762,9335137998015349260457),(1765,981886983952621703),(1766,12765583798204147130397),(1769,716158662482206859),(1772,1121528813869506649),(1773,8043618185727237677083),(1774,1058466322847522843),(1775,66498483964537087903039633),(1776,9150449851754554531870),(1778,76472675473257231524511897),(1779,986401578629161094),(1780,1044962121572728967),(1782,131951999713295),(1783,113643491624268673533354039),(1787,1117005969499889721),(1790,75263491412736369298186390),(1791,66498779238544706291048588),(1792,131953476337832),(1793,927847086824366113),(1794,13651032017342168522807),(1795,37783396389387154447810586),(1796,1135035763588341853),(1797,96718677800160054364004384),(1798,8043645193034236928064),(1800,139104395731117),(1801,1139535513248047272),(1803,10551974491763392094230),(1806,1008893188419747873),(1808,64986551913254707258335368),(1810,9150422813660022513722),(1812,9335137998015349399721),(1813,1117005967486885977),(1814,9298275991627162722397),(1815,1135020366264803421),(1816,5829855727767865974814),(1817,9298122867041077305433),(1818,1558296054712688666),(1819,1008919579114848289),(1821,465519862336850895076083253388),(1822,869295894763380881),(1824,8043649714780571410522),(1825,9335137998015013798060),(1826,9298140900131283918875),(1827,86446239720610821031845910),(1828,1022435325195247754),(1830,8117553796213210931354),(1831,9150666051479267893455),(1832,8560329700476840386743),(1836,86446239810705903323439126),(1838,1117027412192166038),(1840,86446239720617418101612566),(1842,1080981568514433113),(1843,7896044216647773003834),(1845,76473708761173775380611253),(1846,11585046203638290464813),(1850,1080950782457741345),(1851,67706967192906584519057504),(1858,128652524380175),(1859,1135026966690013277),(1861,11585118260681968443421),(1862,1117024664017354841),(1863,9150593984536695742522),(1864,9150593986731289845789),(1865,64987511238522682488291475),(1868,1008911879848984609),(1869,55616380669045303061651592),(1871,56825306493165181198278796),(1872,1053965470993203233),(1873,1139531116342124698),(1874,1035933478015475745),(1876,9335169526511544582330),(1877,8670956116773820285063),(1879,9335137998015013822650),(1881,309521583406471141105561198624),(1882,8080538682834816122944),(1883,8892371093803612315831),(1884,604187585622731814663048880192),(1886,176479401689170),(1887,702645114417717281),(1888,927825094242934871),(1889,1139547061341659341),(1890,7637672709877644050571),(1891,1080947483116838945),(1892,65287897906425678936473735),(1893,7969961829224621981831),(1894,1013430876867133593),(1895,1013430876934234265),(1897,131955624083656),(1900,118761685377159),(1902,12765561280206010277919),(1903,27808651527885493341773846),(1904,1008919579114733601),(1906,1053965467771215905),(1907,193528878342176),(1908,8633792379110902849670),(1909,927847086958968865),(1910,1008911881929359393),(1914,96723215973969593341706272),(1915,8892344040316050350113),(1916,1008919579114831905),(1917,1080987066340745249),(1920,1139543212648104124),(1921,510089330454341530720602865678),(1922,8043645190834743615543),(1925,9298280541963484332243),(1927,75264192533143952200892568),(1929,10551803340134145040398),(1931,544988885588058129),(1932,9187564045425672847533),(1933,9187564045425672822929),(1939,65287861012938631364616327),(1940,1139539912234213546),(1941,10588822942266880737311),(1945,37783396384898398025883670),(1946,215421213946476432188386779150),(1947,7932964730244871307328),(1948,26297162157915291007500302),(1949,26296313544650700127199261),(1950,1558295504688332826),(1951,1139547609688113333),(1952,9335137963375833579550),(1954,995415378242396298),(1955,131953878032435),(1958,1139534415279677597),(1959,66496823744058005826723980),(1960,435807185773817442327222927495),(1961,9335174030110903509208),(1962,1080969474289565729),(1971,1080950782457028641),(1975,1121528813870227632),(1978,4543710409148386094868209466605594),(1981,111830250545357214578073655),(1982,5903674260600472608903),(1983,8892371099301170503857),(1985,614091105937131996633853861981),(1990,299610809168213914324107051039),(1993,15100739608),(1994,1139534415279685789),(1995,1008893188150403096),(1996,4462655047742924050855373231497355),(1997,13651612981694099316791),(1999,67707446353311963594047502),(2000,67707446668594723902668814),(2001,9150593953747551846433),(2002,1080963976328306711),(2003,15705055262),(2004,9298280541963685781686),(2006,1013393482733314071),(2008,15705055290),(2009,1062978719843885228),(2010,1032518460753602047669952765978),(2011,963870379506655255),(2012,29622040279825436784189454),(2013,864778000343236641),(2014,76170370343981557553037343),(2016,1008911879848075288),(2017,1035933477075427359),(2020,4462657536922256616090412386558096),(2022,5111781304273764267995602778259488),(2024,4462669911486872350414054800588938),(2025,856729468851143229779579912251),(2026,8301904116411758010391),(2027,1053929184693067809),(2028,1058466873409716429),(2029,1139539913039593677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166417582e3044d 0x24b40e48a8300d2 0x214c77683bd1a5e 0x11a40e342e3925a) (w 0x7244968d2f02da 0x1fd44d08c7685d7 0x214c171840305d6 0xb8e697892d0392)) (q (w 0x71a0c3c095030d 0x61c3fa816d0586 0x11aa0c3c1c90806 0x2e7c1de888f01ce) (w 0xb8c4298eed030e 0x61e697892d0392 0xef423683d11071 0x17404a843d10ae))) (q (q (w 0x1fd400f885301de 0x43c083811100d2 0x217c4308187021a 0x24b4143811303e2) (w 0x4c42c2807b1f82 0x43e2cd85ba812b 0x129c74f859301b1 0xf941f5807708ae)) (q (w 0x18ac5f2411381be 0x69c21382fb03ce 0x15bc06c41879d3e 0x5240a582f508ae) (w 0x1d4054800d0916 0x37c0878113030e 0xfc353814a821f 0x37c1df88f7021e)))) (q (q (q (w 0x41c1de87b502da 0x27f44f189d6820f 0x3632087ca5f1116 0x29140878dab1422) (w 0x20f4446854906ee 0x69c1de80ef0bde 0x1b46e980f1034a 0xefc03487b502de)) (q (w 0x72408387fb0392 0xdfc70340f19f82 0x222c4468e87020f 0xbfc17d8d8d1a02) (w 0xb6c0728bb70292 0xe416582c5000e 0xb6c083410f907a 0x145c4468e871116))) (q (q (w 0x6640358f011e4e 0x2dc2458485033a 0x20f43da8171021e 0x3df405883bd02aa) (w 0x23c0868039077e 0x3f0442981e901e2 0x72404a85850262 0x15e440b40b19112)) (q (w 0x7c1f98c0706c2 0x444455846d01ce 0x17421e801501de 0x24c1df80691ba6) (w 0x31c2078c3bd1096 0x52479e831f13ba 0x90400f88ab0856 0x282c236815501ce))))) (q (q (q (q (w 0x3df400a8033053e 0x1bbc201810d0072 0xef4425809b01e2 0x24c1df806908e6) (w 0x3f044318efb0392 0x2c404a85850262 0xce04a80b108fe 0x1f3a058c4f90fc9)) (q (w 0x6ba078c83903ba 0x54a083c075075a 0x1c12086c35504e2 0x36e41b6410f8a9e) (w 0x61e53e863c8227 0x79e3e5852511cd 0x227a0f4cf471065 0x2b02143c5490cda))) (q (q (w 0xb0e16d832f01e6 0xb8e4d3893b0fbd 0x1e32175c55116a9 0xbd64268e2513d6) (w 0x5e0798a2f002d 0xbee1d582a30b05 0xbfe42b81651071 0x16c21b0c10b0d21)) (q (w 0x3c642f8859f08fe 0xf4616087a10f46 0x356c1a583a11671 0x35cc1e887a3180a) (w 0x4c42c28f968697 0x3e4c3cc43d18772 0x21fc23f88b8882b 0xf5c71e8e7688d3)))) (q (q (q (w 0xf461e8846888d7 0x129e43f8d231169 0x39d21e8c0d107a1 0xee41e884f7091a) (w 0x14ec2b18a8887a3 0xf446b98aaf0967 0x6fc44444f78772 0x35cc05684f709f3)) (q (w 0x7241dc83d1155e 0xf46544853a815b 0x12ce28584b30b2d 0x1e044ae83b50ed1) (w 0x1f0c0e6877f0ee6 0x337c02684930a8a 0x142c2cb81cb14e6 0xedc03480ad0966))) (q (q (w 0x2b425982590392 0x7343da41cb8392 0x121c23d804d0ede 0x12cc28585970396) (w 0xd720e5c1c9015a 0x8b20e5c1cb091a 0x22220e6c1150042 0x54403e848508e6)) (q (w 0xfc1a78e21039a 0x6320e6c1c9015a 0x11743868077126a 0x50409a8ba3016e) (w 0x5061eb818b01ce 0x41e06f81070019 0x1b403583f70141 0x36ec27381ab00ee)))))) (q (q (q (q (q (w 0x39c0a181351db2 0xd24083818b0282 0x206a050c3a907ae 0xf5c0d5834900ea) (w 0xe841d2881a820f 0x16c08580cc831b 0x3240a042599b76 0xd2440d825900ea)) (q (w 0x2840c683d7020e 0x2860e480ad039a 0x3f44064805b0281 0x229402dc0750356) (w 0x41e72083d70692 0xd245d283a500b5 0x284083854f08d6 0x7340e480ad0396))) (q (q (w 0x50c76c405b8a92 0x28603a822f035e 0x6bc07385bb0ddd 0x3bc4c1823a820f) (w 0x2a40cc807d0296 0x1c34422810700ee 0xf5c1a4831f0142 0x2972054c17902ea)) (q (w 0xbc6d883e100fa 0x1c3425486ef0e2e 0x5d4056834911a2 0x3d44117410782f2) (w 0x5d40bc80a9020e 0x15240e683b700d2 0x2b40e483d700b6 0x1ac20b84e68153)))) (q (q (q (w 0x1dc0738143026a 0xf5c05481ab040a 0x2a62a481c9015a 0xc8c19682890b4d) (w 0x1d4c1b3863d0cb2 0x1cfc3ae86870e8a 0xb6c69486fb0ce6 0x41e24b8d450d46)) (q (w 0x1c5c6f38bbb1719 0x230209ac3a90d46 0x1bec31c85c10b72 0x1b4c47c81351a52) (w 0x41c2a08155134e 0x155c10b8587079a 0x211400386bf174a 0x164459818d11a2))) (q (q (w 0xddc1d483a1074a 0x1a42a4805b0152 0x7340e580ad076e 0x1a1c060831480b7) (w 0x381c3ad81b30d92 0x1a416d80a993ae 0x22c41f340c1876e 0x2e3438b8bbb1a4e)) (q (w 0x41e00383530d46 0xb6c08380a91a51 0x164459818d108a 0xea41d083a51a32) (w 0xedc03480ad06ee 0x3582054c05b039a 0x1c4688717121a 0xf5c1a481cd08ba))))) (q (q (q (q (w 0x41e05681c90152 0x1d045d1820d0141 0x832050c22f0072 0x840bc81ab126a) (w 0x2b408380750142 0x2860e480a907ae 0x37c4c8850f19e1 0x2b405480a10216)) (q (w 0x51c27140a18392 0x3f4474f85d501ae 0x42c06f800d00ea 0x29ac0c540a98012) (w 0x3362083c18b0386 0x2a408380e70286 0x3802083c3d70692 0x454010802f045e))) (q (q (w 0xf5c1a480a9020e 0x2840e681c9015a 0x1a1415881ba805f 0x269c16d86d7134a) (w 0x2a642280ef02ca 0x21140b2821d1db9 0x14440608d28820f 0x2a4083849709c6)) (q (w 0x3464720818d108a 0xddc1d483a1074a 0x1a402d80a1005e 0xed40e680ad076e) (w 0x16e08a8ac6805f 0x6942bd80d50c59 0x2bc288807d0192 0x3940858e21029a)))) (q (q (q (w 0xa8c174862c8143 0x5340d785110a1e 0x284118802100da 0xedc1a480e500b6) (w 0x72405683b51a96 0xe846a5405b805e 0x138a017c02f00b6 0x11a202dc0ed147e)) (q (w 0x1ed2050c1cb03a2 0xbc05087c308fe 0x127c264402f825e 0x3422050c549138e) (w 0xc1443f40a9851a 0xf5c11c823505a6 0x38740e483490742 0x2be05681cb005e))) (q (q (w 0x4e18d80130f95 0x2be017807b015d 0x454386803b000d 0x42c01084d28077) (w 0x72c0178e1d015a 0x3561da8dca8183 0xd3c0a4826907ad 0x25ac692810881db)) (q (w 0x35c076800d00f2 0x15c06a80c109a6 0x2b40e481a9035e 0x2bc0e5802f1c3a) (w 0x98c04a84a680af 0xec21488b301ab 0xbc70e8057074a 0x72405680af0396))))))) (q (q (q (q (q (q (w 0x134c06a805881db 0xe9401d842901da 0x72c0178e1d00ae 0x3b60e480ad015e) (w 0x30407683cd0291 0x72402b83a50076 0x72c0178e1d015a 0x5d42694057815e)) (q (w 0x1372076ce1d02f2 0x11407685cf08b2 0x3041e689f30292 0x2b40e483a50076) (w 0x2bc0e5802f1c3a 0x274c035404580ae 0x1f40a5803d004a 0x3b408a803b00f2))) (q (q (w 0x15c02281a9035e 0xbc70e80ad0392 0x331a012c0af0396 0x139a01dc50f022a) (w 0x3040a5803d883a 0x724106850f0076 0x72c0178e1d015a 0x143c01e4045804a)) (q (w 0xf406a8046807b 0x72c01780ad0852 0x3040e485d50182 0x138201ec025015a) (w 0x1f42be84e5119a 0x454001840108b6 0xec6af803b0546 0x7240128045007a)))) (q (q (q (w 0x72c0178e1d015a 0x39c447887e804b 0xbc70e80ad004a 0x96017807b0396) (w 0x1fa201dc3fb00d5 0xf645e878103b6 0x72c017807b1171 0x2c2c3394025804a)) (q (w 0xee4012402f8a5e 0x25c60d8ee0804b 0x474012808f0056 0x1de40f888b48057) (w 0x2d6c204404590be 0x11e3a0850b1d9e 0xac02bc2fd1109 0x5c477c4079823a))) (q (q (w 0x11c03c840518e6 0x72401581c705fa 0xae08e8005004a 0x14dc0b884f903d9) (w 0x940e481c709b2 0x8dc27c4047896a 0x11c04780971d32 0x2d6c01580250392)) (q (w 0x4742028c7309d2 0x25c442402b800a 0xac08e80570056 0x1dac0ef87b08057) (w 0x3a9445a40479d7e 0x1e6078884280af 0x1e0c056c0d110dd 0x142c29d8596815f))))) (q (q (q (q (w 0x724437892d1922 0x306211802b004a 0xe443d80d10f05 0x30601580250182) (w 0x3560158025015d 0x158c29d84ad1d95 0x52c00280e70b2e 0x72406a850b022a)) (q (w 0x454285805b0182 0x30400281c901aa 0x39c2dd843a80b7 0x21ec06081150296) (w 0x724012892d132e 0x38da060c02b00b6 0x3b628280d5802a 0x16c43d892d0182))) (q (q (w 0x14fa015c0250056 0x16aa02dc4a502ea 0x265c015805b19ca 0x9471b405b804a) (w 0x9401585ab00ba 0x83403e872e8183 0x15ac060810b01be 0x24b44cb887b00b6)) (q (w 0xe8c066405b804a 0x2408584a502ea 0x306012899710f6 0x3042d5805d1c6d) (w 0x30ea060c0250056 0x1b408b81ab01ca 0x10405b841717ee 0x10dc2b3807d00d6)))) (q (q (q (w 0x21ec0e4806d00be 0x194c012892d132e 0x834020896a819b 0xbdc6c940f18ad6) (w 0x129474980f10352 0x72406685ab01be 0x24b44cb887b0056 0x16aa066c653004a)) (q (w 0x304066817902ea 0xac012899700b6 0x158c0e48ecc80b7 0x16c01280ad00b6) (w 0x1e0c4a08c90815b 0x16c05680250183 0x4640bf882080b7 0x3362b18540815b))) (q (q (w 0x24941e98ebf10c5 0x940e485970aba 0x157c75f87f481e3 0x3c4280811f07a6) (w 0x44406680ad0056 0x3e4a066c0250526 0x3ad437881e1105a 0x94066818302e2)) (q (w 0x1fea066c0ad0056 0x8b40f28d7508fa 0x3ad43788231045e 0xac012818302e2) (w 0x25046ba40f1815a 0x8b40f281e11ab6 0xac3788231045e 0x105c1124107815a)))))) (q (q (q (q (q (w 0x142c0e3805f09ce 0xf4c75f405f8222 0x41e0e4810700be 0x3e4c0ef83d30ed5) (w 0x41c3d887f500be 0x724056802b004a 0x33424f80f10dc6 0x7e43fd405f8392)) (q (w 0x7bc0078fc118fe 0x9440287f503e2 0x16c02f80ad0056 0x4446e98ee0801f) (w 0x21fa066c05d004a 0x1747e080f18262 0x17c012800f019a 0x1d1c402400f80b6))) (q (q (w 0x34bc08881c70116 0xac012800f03da 0x16c02f81c9015a 0x5c43a389f6801f) (w 0x2b402f800f0306 0x3e015802500b6 0x1ac23980251df1 0x4446978a510b36)) (q (w 0x63c06b802503da 0x7e477c405b801e 0x7b40888d2f00b6 0x23141ac405b804a) (w 0x7b40888d2f1c06 0x5477c405f804a 0x282056c0251a5e 0x118c388852f1436)))) (q (q (q (w 0x125c25b84bb0972 0x269c27188b70dae 0x1eec1be80ad0a0a 0x55402f88591142) (w 0x22c1df81c700d2 0xe9c697811100b6 0x3c01281c903da 0xa14148806e80b7)) (q (w 0x22c036811100ce 0x3cda02fc16f1ba6 0x19e01281110a32 0x141458a84a10ff5) (w 0x164c0d440a18056 0x38c06c8433015b 0x14643fa816d0942 0x940e480670142))) (q (q (w 0xfac02d83bf0056 0x4c47e040a188d2 0x374c083c111019b 0x11a402d80250142) (w 0x11a401281068143 0x231447b86e8820f 0x24c08381099ba6 0x28602d802b0142)) (q (w 0x41e049802b0211 0x15f2084c16f1f31 0x19c084812d08b6 0x332033c1c90222) (w 0x5b47a740cd804a 0xac0e487fb022f 0x4b603b8dd3002a 0x89c11185e10e2d))))) (q (q (q (q (w 0x3a7c59f88868263 0x1184098816d01be 0xac066812d1e8a 0x28400a80671ba6) (w 0x33602d8077001e 0x284033893500d5 0x19e066805b001e 0x16c033810710fd)) (q (w 0x3f0400a80f080cf 0x9405080670222 0x2860b78ec480cf 0x3b8401283d90089) (w 0x947704045804a 0x16d403540cd80ce 0x72414f84e307ee 0x41e03e81110056))) (q (q (w 0x41c3a7845f022d 0x44402280cd0142 0x72402d80671d32 0x2e2022c02b004a) (w 0x16e02283eb07da 0x47c033c3d10b2d 0x24d425b806a8143 0x3e4a05cc111105a)) (q (w 0x9405080b9008e 0x16c0e4811f0b2e 0x2222023c045001e 0x11f40228047091a) (w 0x3eea022c045008e 0x11401280d11ece 0x7240334047891a 0x21bc648850b001e)))) (q (q (q (w 0x3e0128045008e 0x38da023c0b11171 0x3e0228025001e 0x15a02dc25302d1) (w 0x24b4239807d0f96 0x3c022802510f6 0x21bc0ad8c9080af 0x3c02b806788fa)) (q (w 0x377a007c045004a 0x166c271806b01ae 0x692022c10b01be 0xdd202bc0e5072e) (w 0x9f41dd80b185ca 0xe6c3ff85ab02ee 0xac0e4823900ea 0x24b44cb887b001e))) (q (q (w 0x3b443d40b9804a 0x38da066c025125a 0x54c133899d0b5e 0x21ec01f80090392) (w 0x39c06a40d1925a 0x24b401580cd01a2 0x265c0bb80570016 0x724007802510f6)) (q (w 0xfc2ea40cd8172 0x37c02b81a7001a 0x3342d581730216 0x21ec007802b0392) (w 0x2e4012892d132e 0x34170886c80af 0x37c397803f00d6 0x1f44b581730216)))))))) (q (q (q (q (q (q (q (w 0x15c03680770b56 0x21ec4cb892d0172 0x3c01580250392 0x3409580ae801b) (w 0x11f4429402b804a 0x28202bc025001a 0x142c53980af8ec6 0xac7c980571922)) (q (w 0x940e4800f001a 0xac77b8f668057 0x142c53980af001a 0x3c01281c910d6) (w 0x3c1de802b001a 0x1fec64386e8801b 0x31ca007c3bf044e 0x5c408e8885080a))) (q (q (w 0x23c17e81f5038e 0x2222007c00f023a 0x16ec08c88f70126 0x16ea012c00f0942) (w 0x12f4056402b81c6 0x7d401580d90b76 0x138c0b683bd077e 0x24c01288890232)) (q (w 0x3e007811911ee 0x960fa81c301d5 0x34ec327826d1e1d 0xb2c3058f0e8057) (w 0x16ea015c02b016e 0x12ec0844057896e 0x15c047c1f5180e 0x15e0078dd30222)))) (q (q (q (w 0x11a44458e2b1f99 0x28dc151820d001a 0xefc0078dd30222 0x1bc1d840938772) (w 0x2b604581f503fa 0x2b450d844100bd 0x15040d584c701d2 0x16ec23f8093180e)) (q (w 0xef40fa80570916 0x444036816f0772 0x9202bc00f1ba6 0x15a012cdd30222) (w 0xee41df81f50056 0x444036808b0006 0xae00780251ba6 0x23c247856d0959))) (q (q (w 0x15e6e980090022 0x42424787cb11a9 0x137c20b805f8546 0x38ec0128c3b00ae) (w 0x374c088800902de 0x17a02bc06d03ea 0x12405b83b10086 0xc71d805700de)) (q (w 0x22c0b7806d004a 0x374c08881f50012 0x8d41688048804b 0x1b4088802b004a) (w 0x3c001808b1ba6 0xe0fa83bd0772 0x3b94443847f11b5 0x181a007c58510c2))))) (q (q (q (q (w 0x9606f8e9b019e 0x9e0138ee90251 0xae0738015110d 0x2dc01280270292) (w 0xb1c01f800d076e 0xe941d08d5d069e 0x1b3a012c1c9001e 0x12d42a088a91c12)) (q (w 0x3400f841f00d6 0x21241bb83b71062 0x3c1d488df072a 0x1dc0a9810d11ba) (w 0x940d1819f033a 0xe946ae834f007e 0x9600781c90742 0x9e1eb82cd11b5))) (q (q (w 0x72403a8d5d0692 0x10e00780250416 0x3c01281c9004d 0x212408189fc8093) (w 0x20c40b781770fc6 0x3b245d14057863e 0x1b2402b87170072 0x15240e185890e46)) (q (w 0xedc0e48e9f035e 0xd4c46e84f30086 0x3574160800d003e 0x9410580490692) (w 0x20c2015c02b001e 0x5542a483b71526 0x22a408180271d3e 0x21240b681750fc6)))) (q (q (q (w 0x37c3ff80c91d3e 0x72401280430056 0xedc418800d003e 0x75c7d34025801e) (w 0x9600780250f42 0x943bd81db1f4d 0xee47eb4025801e 0x221a007c00f004a)) (q (w 0x221a012c8d30f96 0x141411f83b70d96 0x3822012c8d3004a 0x3b7c34e85491432) (w 0xed4424892102ca 0x40c00788a90936 0xedc41880251132 0x25b2013c3b90fc6))) (q (q (w 0x9444c8103001e 0x212416d83b90fc6 0x17fa015c3b71062 0xa8423286310682) (w 0x6ac336866b01ce 0x8041d48de50352 0xac0aa81570f82 0xae42483b90fc6)) (q (w 0xc545ae838500b5 0x1a0438c89a70702 0x1a7434f869b0da2 0x1f040ab8e171e76) (w 0x203401585490ada 0x4ac1e1800f1186 0x1f8c01288990206 0x212416d80270772)))))) (q (q (q (q (q (w 0x16a013c3b71062 0x136c18a8b5d0706 0x264c3408719134e 0x1a7434f869b0da2) (w 0xb6c0818ad5136a 0xe1c19f81e28057 0x10e19c81690d9a 0x10e02182ed05dd)) (q (w 0x162c12984ed09e2 0x1c644fe831516ba 0x1a7c34d89930d02 0x1ac2024c2db0d3a) (w 0x15e24c861f09da 0x1b2402dc2b10629 0x3c278858b0e46 0x20c401288990206))) (q (q (w 0x17e1dc87e3076e 0xc54036cb550d8d 0x2a1402f804304a6 0xf0c09580491792) (w 0xb6c01388df00ae 0x9444c81031092 0xedc41883b90fc6 0x10e40688c3001e)) (q (w 0x8ac18a80190271 0x275c39183870d92 0x10c5ae832d0646 0x5840248bc9150a) (w 0xf0c095802b02ba 0x212416d802711be 0x1f8c01288990206 0x3c1db88310772)))) (q (q (q (w 0x2ba200cc80d1186 0xb6c007801900da 0x1f8c1db88311092 0x6601288990772) (w 0x203413c80890895 0x1f8c01288991186 0x15c4574402b8772 0x32e44da802b05b6)) (q (w 0x20c442482db001e 0x22641dc87e3076e 0x237c00c8557004a 0xac56a4043804e) (w 0x1f8c1db8831001e 0xae01288990772 0xac34f868100b5 0x20c4081884905b6))) (q (q (w 0x22641dc87e3076e 0x237c00c8557004a 0x1b1c02d402b804e 0x40c007802b17b6) (w 0xee43f180251132 0xedc418884905b6 0x155c13c858e8057 0xedc12288308093)) (q (w 0xe1c1c1867c80af 0x12402b844b134e 0x1a0438c831504a6 0x1a7434f869b0da2) (w 0x64021802b1792 0x212416d802711be 0x40c00788c3101a 0xedc41880251132))))) (q (q (q (q (w 0x661da83b90fc6 0x9646d851b11a5 0x3c36084ff17b1 0x1e8401288dd065e) (w 0x961db88310032 0x3ec2013c61b1291 0x3cc7d34025804a 0x1e841db8831004a)) (q (w 0xddc3ef40198032 0x1c8c30c86e70cd6 0x27f2012c58f120a 0x92015c00f0ae2) (w 0x9600c8861001e 0x237c021c61b1209 0x960078549004a 0x216202bcbed1159))) (q (q (w 0xbfc3fb405b8a62 0x153c029405f90ae 0x25f417984d080db 0x213a037c8f90d02) (w 0x3b7a045c841021e 0x214a047c49b0a9e 0x107c78040939f7a 0x2be62387cc815b)) (q (w 0x228205bc08b1085 0x1bc02b40b991fa 0x25f4448805792fa 0x382c4d588ae8193) (w 0x32445688570dc2 0x33627781031516 0x170431f890f18e1 0x356081898c81a3)))) (q (q (q (w 0x1fca06cc3890ddd 0x186c0368b3b06fe 0x40c04740e389e6 0x263c27983190fce) (w 0x3ae0818a8a81d3 0x2f22003c0070835 0x8d416740ed9e56 0x22746808065145a)) (q (w 0x34a2032c5ed1a7e 0xeac1d683c90ffa 0x2342083c06506ee 0x269a084cb8f144e) (w 0x219441a88e506fe 0x43e33d87b0821b 0x2fc2088c48d0d5d 0x22b43cb8ccd066a))) (q (q (w 0x222c4d58822822f 0x382c446411990a6 0x214c41e888b1046 0x36941578928823b) (w 0x3c0415a83771406 0x2cc459185b319a2 0x4a64e284eb1c56 0x280c3da837700c9)) (q (w 0x3e7c15582af186a 0x2e72095c87f10a6 0x214c09584f30252 0x222c0d88db7107a) (w 0x3642094c88710fe 0x19b424683771b4a 0x3b0c0d086650b2a 0x36dc0948887182e))))))) (q (q (q (q (q (q (w 0x4a60d88853107a 0x184415a87270e7d 0x42430c83771b8a 0x333c50d866d0257) (w 0x210c74780530a92 0x16642f687ef1072 0x3692096cb9d0936 0x594493873314ee)) (q (w 0x130c239857e8263 0x194680866d0ec2 0x214501837706fa 0x17b409882ab055e) (w 0x99c64c413582ca 0x2c2426381091b8a 0x152475c8e0d01de 0x1e3c27980531516))) (q (q (w 0x1fcc42c886500be 0x148424d812d026a 0x17b475486b3173a 0x594554405f8252) (w 0x51e3e584eb0283 0x51c0a4c47f1d09 0x5240a04147916e 0x2e7445b88dd09e6)) (q (w 0x4a402f8849028e 0x397202fc12908f6 0x2c94151866b05f6 0x2e740778065047e) (w 0x26d456083771ac6 0x208c52f82db05c6 0x214c41e8db71116 0x19ec6b541298362)))) (q (q (q (w 0x15c34d8e8f1a0e 0x26ac08186dd0dc2 0x2e7441c884d103a 0x219427980cc80af) (w 0x1acc09a881f10b2 0x2e7402b847b0936 0x15e02f81290d66 0x3cc238807d0f19)) (q (w 0x1f2c1ff84eb13f2 0x251a066c81d109a 0x2e7408188431d1e 0x3345ce849b08f6) (w 0x4a441c881d080e 0x33602b823f00be 0x181435f8cb7144d 0x2eac60a85c904f6))) (q (q (w 0x8fc3e58f7f1902 0xb6c1948f74826b 0x1ab20a3c98f09e6 0x4e405d869906f6) (w 0x1c8c04086e707b6 0x50423f8ba70ece 0x20ac3f580fb0202 0x51c0758a8b1052)) (q (w 0x3aa040c1650362 0x207c42c80bb89e6 0x2e7423d88dd0102 0x4a402b80cd026a) (w 0x11242d3405780be 0xe2c6d3833300fa 0x153c59d828f1292 0x11ec275884310e2))))) (q (q (q (q (w 0x17e42687ef0f96 0x1fbc4218e8f00d9 0x35b47994081973a 0x2040ad878d1b4e) (w 0x2e7424d89610f5e 0x213430d81b100be 0x15c0498839109e 0x219461788e480bf)) (q (w 0x11fc0658aa88103 0x13ac0b28c2f0197 0x30bc45e40cd8f96 0x11fc3b540cd819a) (w 0x216443388930253 0x11ec3e584eb019a 0x13cc07180ca819b 0x1fb4379413582ca))) (q (q (w 0x22f43d3847d0cf6 0x51e0b281b1185e 0x219c3c783b3021d 0x1fdc09a814710b2) (w 0x5940668b9d0936 0x15c049805f0102 0x17e4c587a680af 0x1e3a040c2211901)) (q (w 0x1acc45440cd81ea 0x1c8c15d8726821f 0x3c045d3877306ee 0x215c450847708fe) (w 0x22a423d8135915a 0x15c43e810f173a 0x4c282809c821f 0x1f2c23d88a1022e)))) (q (q (q (w 0x1dcc1808722813b 0x22b4450847f174e 0x21041bf809d173a 0x43c45781b108f6) (w 0x15e02b885710fa 0x2eac275824101a1 0x2b7a04ec7cb1902 0x6c45758e370cf6)) (q (w 0x17b40848ea881a3 0x43e23f86ae8213 0x15e02b80d10362 0x222208bc5490491) (w 0x1f2c747414780ae 0x15c425414b89d6 0x5a603f8aa882a7 0xc6c520843d1c91))) (q (q (w 0x1f44798f2882db 0x5020b7c7cb19ae 0x4a0a0c8b91d1a 0xcd43d1814102de) (w 0x1df446d8737010a 0x520b7c1650362 0x1f2c1ff84e9096a 0x1fc04681410242)) (q (w 0x2360b68e4e802b 0x103c4d6833304b9 0x3cf462a822b0822 0xf6c103837b06f2) (w 0x3ec501842d0272 0x21c044854b0a9a 0x2a2c15582af0562 0x3a340a0849b00a6)))))) (q (q (q (q (q (w 0x236c00a808d173a 0x204446388e302de 0x5661781651172 0x13ac27987cb1739) (w 0x15c00a88e081f7 0x15c4558153028e 0x175c0ad87a2802b 0x1cdc51c8085066a)) (q (w 0x23840b281b10efa 0x51c00a815308fa 0x5602b88ab00ae 0x540a3805711d5) (w 0x48643c87ca802b 0x5402b81b10875 0x50623e8f54802b 0x4c0a3c4eb02d1))) (q (q (w 0x5443141538f96 0x159c2dd401580ae 0x1f202bc1ff00ea 0x1040a684dd086a) (w 0x33a4584404181ca 0x4e203ac5ed0ada 0x87c15987290036 0x125c30a861106ca)) (q (w 0x275c2a4801b8a82 0x57435b875d1326 0x1b7436f815502c2 0xdfc64e88ed13ca) (w 0x1ed403a8a31111a 0x222c3b782bb19c6 0x540d88cad0ff2 0x15d44814075907a)))) (q (q (q (w 0x334415f85c10e26 0x12e464a8297171e 0x286c583866d0c32 0x17b424580db00d6) (w 0x6a0a6c88b16a6 0x250c0aa816102ba 0x1d7435b869b036e 0x31200dc3c90dba)) (q (w 0x112c39586ff0092 0x6c04482af06d6 0x1c7c32d85490aaa 0x1b94488875d1326) (w 0x149c1e486dd0dbe 0x30a4227401b86fe 0x264c36e86590cb6 0xbe2024c69d0d36))) (q (q (w 0x2e7402b8d610082 0x4e41a181ff0202 0x2c7c61c831f0f26 0x1fe44408c291706) (w 0x113a020c0ef06fe 0xd9c32c865b05b2 0x1b7436f89111326 0x5840ae8cb30082)) (q (w 0x1240db81b902aa 0xae415b82ab054e 0x28c4446837f0036 0x1fe4445887f029a) (w 0x6c441e80751102 0x6c41e0401b802a 0x4e435a401b8036 0x12617188228083))))) (q (q (q (q (w 0x15e673812309b9 0x26200dc01b1111 0x55441f8c9f000a 0x10e40d8877f11da) (w 0xdfc4d7847f00ba 0x16426868b11ca 0x2fc5ee85c11205 0x1fb433f40758872)) (q (w 0x186c03a8549041a 0x13740aa80ca80eb 0x6da062c68b0872 0x152458789530556) (w 0x3143e3883b02ae 0x2e742798075109e 0x1740d889af0d16 0x3c4a062c43908ee))) (q (q (w 0x152449b82af1b4a 0x6c43dd883b02ae 0x48e30d884306fe 0x13740aa847f0d71) (w 0x22f4421837f0246 0x1423b868b018a 0x5402e84390362 0x1fc1f440058036)) (q (w 0x13ac287852b018b 0x2360f387cb011a 0x3aaa091c00511c1 0x36464f80c5818a) (w 0x13cc02e84390712 0x14091808d173a 0x1445c80150036 0x1a2c2ad810c800b)))) (q (q (q (w 0x14d43e284dd02aa 0x26bc16d8b9d0206 0x1442688351176 0x6c00a843908ee) (w 0x2b6434f8afc811b 0x26bc5ce810300de 0x43621c814b103a 0xb6c19481551369)) (q (w 0xdfc3f6883709ba 0x19fc40388368247 0x150a091c12309e6 0x13cc2a480bf018a) (w 0x26bc3458b9d0246 0x10e423b8005021a 0x236046801b002a 0x22f4062c1030c5d))) (q (q (w 0x26544d7868b173a 0x6c04688431052 0x144758005002a 0x55456140058036) (w 0x2e74279810315b2 0x23600288528037 0x2e7443384f300e9 0x218c4d784770d16)) (q (w 0x54046885910ca 0x5540a9410d800a 0x48e3e5850f0a56 0x43440f805b0036) (w 0x1442c88650362 0x1600a808d0872 0x14cc092849f0a79 0x1fea00dc8011d6e))))))))) (q (q (q (q (q (q (q (q (w 0x10fc08f899f16de 0x14444801b086a 0xcd479a401b802a 0x338c3da867b0f26) (w 0x3474246876f0576 0x2e74445883d0362 0x6e44480050036 0x1c4c69c867b0311)) (q (w 0x150456684e3136e 0x4941f58501093e 0x33c0a7408d8d1e 0xafc62e860d13aa) (w 0x65c52c8211075e 0x12e4263848d0a82 0x2cd450d8b070cda 0x33e22285ed1236))) (q (q (w 0x1eb448980c50f8d 0x3140ab8048818b 0x18bc44640498fda 0x19ec0598a370cc2) (w 0x1a3c41e80cf0092 0x140468b9d1116 0x222400d81b1002a 0x367c23d826e8037)) (q (w 0x92c5ee89150022 0x23ac21c83f1017e 0x54002801b08f6 0x218a024c8530037) (w 0x1400d804908f6 0x140d88e36800b 0x4401c833a8037 0x83448a80bf1692)))) (q (q (q (w 0x5400d843908f2 0x265c43d800d0392 0x460d88005125a 0x3baa00dc1b10221) (w 0x114201cc0050362 0x30401c8aeb0ac6 0x4400a80050362 0x440d8801b0282)) (q (w 0x464438005800a 0x174640811b0441 0xca404e401b95c2 0x2e9a01cc7cb182a) (w 0x40418540498e46 0x30b415581b70372 0x1bb43988de4811b 0x1f046ae81750ada))) (q (q (w 0xf241bb837d1a7e 0x12437386a5011a 0x2b8438b8ac516a6 0x2e1204ec05d047e) (w 0x12437386a5011a 0xcc43d0809d11be 0x8fc00d8b9d066a 0xf2c1bc808c813b)) (q (w 0x12437386a5078e 0x6c5ce8849013a 0x230c40688dd047e 0x1dfa00dc8db116e) (w 0x1446e404988fe 0x10e021884e811b 0x20c204ec0051091 0x44046801b0652))))) (q (q (q (q (w 0xaa059c015000a 0x22dc41884f30206 0x1b9438f8ba68183 0x2e7405980c0818b) (w 0x5400d809d0072 0x1411f8011011a 0x5600281b11d42 0x40c27981571585)) (q (w 0x23623f892c8037 0x218204ec4a31c99 0x4200ac005002a 0x1446d801508f6) (w 0x56c23e886e8023 0x442cf8ea8802b 0x6b2059c01111a6 0x228c33b40c181ce))) (q (q (w 0x2352067c1650616 0x2212059c0b30022 0x44423410d8022 0x46e23f87808223) (w 0x16b4059801111b1 0x167c03081110022 0x222a059c10d0022 0x19ec3cf410d88f6)) (q (w 0x11ec44241118f7e 0x496215846c823f 0x195c07f804f0899 0x6d40db836d1566) (w 0x1a9434387110ea6 0x153c39f873d0eba 0x44059885e809f 0x4e623d88588167)))) (q (q (q (w 0x2aa2088c1111169 0x53603f8ed909d6 0x53e0da815515b1 0x22d20abc1550ed9) (w 0x57605981dd0022 0x3f0a0b0c0d111a9 0x440ae816108fa 0x43c42940118166)) (q (w 0x6c4059801110c6 0x93c31285ba8023 0x140c5a140b38bda 0x5762e285bb149e) (w 0x19b20b0c62500d5 0x5a61bb89230546 0x3c2c0b6c4350329 0x5be42a85410a86))) (q (q (w 0x379c0b9c24b1bd1 0x2dfa0bbc5c502de 0x17cc5c54179887e 0x23420bfc1950c82) (w 0x267c5fc822702f2 0x173406d817f16de 0x205c2a141798b96 0x18dc5fc8d60831b)) (q (w 0x17340bc817f01b6 0x192c59741798b96 0x16846b08d590be6 0x2e1c21f854316fe) (w 0x267c0b68c4a82ff 0x5fc56e829482db 0x2e1c0b687fb087e 0x39420b6c17902e6)))))) (q (q (q (q (q (w 0x5e40b680db0a1a 0x55402b8cb282db 0x390c148889c80af 0x2a8a0b9ceaf1426) (w 0x8fc0ae41798a1a 0x31aa0aec5c50166 0x137c0778241092e 0x172c1fd8b650b7a)) (q (w 0x19340cd88f482ff 0xfbc24f84c90bea 0x1ac09f8625169e 0x1be4594813f81b6) (w 0x89a0c7c6f9032a 0x2b342618713136e 0x65e24f8c8f09c6 0x65c53885cb00d5))) (q (q (w 0x28425b8580832f 0x3f54271859714e6 0x82437140a181de 0x33e1c380ce8333) (w 0x138c273849f0075 0x2020cdc07d0077 0x242c0a74081844e 0x1f2c2818ace833b)) (q (w 0x68e1db8830833f 0x1bdc20684970039 0x112c3d684dd1466 0x6dc789810102aa) (w 0x1c6435287010372 0x68c21c8ba70e46 0x263c41a87eb173a 0x20da00ec585076e)))) (q (q (q (w 0x35c3d683cf097e 0x170c20184c50312 0x68c21c8a0b107e 0x20d44c7801d00fe) (w 0x161402e81b1076e 0xdb46ee8616803b 0x35e48682ad0b32 0x1ce434080d50032)) (q (w 0x2f2434e869f0da2 0x40600e82db173a 0x100c0aa899b017d 0x6421c8a0b107e) (w 0x74081810100fe 0x3124414401d973a 0x11ec46d4101876e 0x151a0c4c01d116e))) (q (q (w 0x184c24b859907be 0x3520d1c4390c2a 0x1b4439c868101ae 0xb6c5e4869d0d3e) (w 0x1eec3688e8a81af 0x36c106869d117a 0x55405f8ad507e2 0x282c41f85c30806)) (q (w 0x62421c80d700fe 0x2e7400e810105b6 0x2e9c279819c803b 0x33dc41d40d78872) (w 0x210c52383f111ce 0x6c4424843901ae 0xedc40e810300ba 0x7600e884d173a))))) (q (q (q (q (w 0x32045d582651105 0xedc00e823f0203 0x26bc09088b88313 0x89403f81551552) (w 0x62421c841f1416 0x743e584eb07fe 0x13cc5538bc8803b 0x1a143838af68313)) (q (w 0x122c18a820d0d8e 0x1ed40c48cad0562 0x6c08182db09e6 0xedc44488231116) (w 0x20f45ce801d0362 0x83c47f401b803a 0x6961db8822833b 0xb0c0aa81991965))) (q (q (w 0x222c43f819d0f26 0x222a0ccc1b11112 0x6640d241a79d82 0x6e00e801b107a) (w 0x19620ccc01d1111 0x1b444c983871cda 0x6e454d869d1b2e 0x10d413a8c7a8357)) (q (w 0x1ed42b588871b62 0x2d4c518888d097e 0x3bc07987930336 0xedc41182db1116) (w 0x1cac39c8b26835b 0xb6c0dc81ab0d3a 0x66c02280368357 0x834100848500fa)))) (q (q (q (w 0x15c0da40378916 0x122c363820d0d0a 0x6ac65682b1062a 0x28c444684bf0f6a) (w 0xb6c44587f91102 0x6640d683b71046 0x7444381b10036 0x2a540168190808b)) (q (w 0xec44e8e6b07aa 0x38a40d08d611c26 0x1145a9827b1d52 0x208c0cc801b110e) (w 0x64a022c01d076e 0x129410a87fb0096 0x66c5a284e30892 0x220407780f901fe))) (q (q (w 0xdc656404b8ff2 0x22346df81ab0f6a 0x1fe444081b11462 0xedc41182db1116) (w 0x39ac1268a94806f 0x66c6b08e13022a 0x2d4c13d8ea91c52 0x12c0cc8887006e)) (q (w 0x38ac44584fd09f6 0xedc411804509d6 0x7441e801d0036 0x253410481be806f) (w 0x10541618cb3008b 0x208c445887f033a 0x6c01b8889076e 0x7441e801d0362))))))) (q (q (q (q (q (q (w 0x761db88328037 0x7445580bb11c1 0x54c3d1401d973a 0xde29488e10586) (w 0x12e08581150101 0x184c457861b1159 0x1f2c01b8c1480af 0x212c00d83b7003a)) (q (w 0x39844e38a8c803b 0xea47e440378b0a 0x223c238847f1c22 0x153c3d688370402) (w 0x1af455a8c3f0a92 0x209c6ed80af0936 0x6c41db881d131e 0x1dca040cb9d0b0a))) (q (q (w 0x62404280af88fe 0x2342075c0eb115a 0x9ec7548e291f06 0x13cc24d80e91dbe) (w 0xedc00c80eb1812 0x20408185850362 0x3a65ce801b003a 0x3a4420814b05bd)) (q (w 0x6c5ce80810206 0x223a040c01d0b0a 0x3a63e58ab1096a 0x186c1978a7d0db1) (w 0x22b43cb88af01d7 0x153c197805e8217 0x5943ab8ac1127a 0x21a4025842b0216)))) (q (q (q (w 0x3a407780370042 0x6435984eb0362 0xedc3e58c1505b6 0x42e040801d0036) (w 0xdc17a80210095 0x213c077861b0a9e 0x6c400c86b301d2 0x1f2c60a84eb003a)) (q (w 0x210442683b70102 0x2a200ec01b0216 0xc8c39183870d92 0x3f342c5867f009e) (w 0x22047438a31111a 0xb6c43e888b0ff2 0x3942bd8426806f 0x38a46b081090bfa))) (q (q (w 0x3e401b827b0bda 0x1e4c100888701de 0x6c0d88db70586 0x20f444583b71046) (w 0x3962027c01d1112 0x6c46db883d1b42 0x384c39e8a168103 0x38a44e282eb0b32)) (q (w 0x13c01b87b50bda 0x6c46db887d110e 0xb6c04080f91112 0xedc411801b107a) (w 0xfc02c4037803a 0xcec25b87fb0316 0x1ac2cd80e70b6a 0xfe271820100c6))))) (q (q (q (q (w 0x1b5c027c2af06d9 0x1ed42a882eb0e66 0x2d142718497007e 0x3bc01b84eb1646) (w 0xb0c5ce87930102 0x21f46db82db0176 0x221c41e88231116 0x6c0d883b71112)) (q (w 0x45c478401d803a 0xb0c09087a3173a 0x14a4455884b11c2 0x6c1db88b91066) (w 0x11ec4144037803a 0x11ec45b403f876e 0x18e23d88a080b3 0x269c64586551179))) (q (q (w 0x1a74368873908f6 0x59424d89211dbe 0x391a031c10300c6 0x186416686131ace) (w 0x16647098669113a 0x18c2f68e291d52 0xfc16d80590206 0x18e00d801d006e)) (q (w 0x1e643dd802106c1 0x22ec45e82c312ba 0x3a409088a10172 0x6c40318b9d0d66) (w 0x7401b803f00b2 0x11ec421403f8036 0xde00e8037007e 0xfe050850b1f59)))) (q (q (q (w 0x21fa02cc0371111 0x69200ec037003a 0x40c0404063806e 0x18c16d80370036) (w 0xfc7ea85068143 0xb6c0508b9d0102 0xdc00d801d00c6 0x6e01b883d00b2)) (q (w 0x116c0aa814d1fb1 0x273454a8ed3044a 0x89c75580910052 0x10e448681851172) (w 0x20ea00ec05d11b6 0x236c21c83f10266 0x6c0d8801d00ba 0x3ed447140379112))) (q (q (w 0x126c047869d1dbe 0x67a01fc1031242 0x2e743e5809f028e 0x14a4455884b007e) (w 0xedc01b88b91066 0x144c0e0403f8036 0x26d42ed831f11c6 0x4cc5ce87c30206)) (q (w 0x14a442581e90242 0xdc00d83b71066 0x245201bc889007e 0x209442a88e71e16) (w 0x209c0478836807f 0x33c1b340599052 0x90c457862106da 0x184c10c82ad048a)))))) (q (q (q (q (q (w 0x16416d80d51c0a 0x1a7c36887390d02 0x1cd435e8e470d3a 0x6c41db8b9d104a) (w 0x22a02cc47f0682 0x1cd44218e670d7a 0x26045ce882500b2 0x11ec01f8b610b32)) (q (w 0xd040d883b70a36 0x6c01b8c050b8a 0x9c40e18fd880b3 0x31ba050cb8100c7) (w 0x176467a8a65059a 0x19542c540bb8682 0x1ce438c89a70c26 0x55434e869b0da2))) (q (q (w 0x1e7405d8ad9029e 0xd04446859910fe 0xedc411810305b6 0x33c1048918819f) (w 0x40c2ed87b50142 0x30142e28b61173a 0xdc1a0888d110e 0xedc41182db0036)) (q (w 0x36c2050c059107a 0x339c0358f6f0b46 0x36fc29e87b5093e 0xb6c446887f0176) (w 0x215441e83b71046 0x180205dc34102f2 0x28405d819d008a 0x6c41db8b61110e)))) (q (q (q (w 0xdc60285c50682 0x2e02022c0590036 0x3cc5ce87930a22 0x208c16d80810206) (w 0x16402283b7107a 0x6e00d80370b8a 0x72452388e703b1 0x2447554037801a)) (q (w 0x61445c86ef00f6 0x236c00d805d006e 0x1c0c50c88e2806f 0x3a3445c8bed0a9e) (w 0x74c3d140458a92 0x11423e88f10efa 0x14a445582490a92 0x40c01b884b11c2))) (q (q (w 0x3400f83b700d2 0x49c0a840458036 0xb401180291bfa 0x25da011c5bf173e) (w 0xa60818f390562 0x1cfc15886c901a9 0x8c2cc8e051f72 0xd2c1a9802907e6)) (q (w 0x22e411e849b03ae 0x212c0f485291156 0x3400f81c90362 0x1141db801b00d2) (w 0x154c2f54023806e 0x22ac3e188e30936 0x4cc42581e9005b 0x11401b80230dd6))))) (q (q (q (q (w 0x6c006801f0392 0x22da011c889076e 0xab44c2400f801e 0x186c63d8155010a) (w 0xf410684dd0eea 0x11fc70e80951f46 0x10e423b868b007e 0x3400f81030362)) (q (w 0x3c1db806905b6 0xe7201bc0230036 0x6a43fd84b5074a 0x340e484570a82) (w 0x6ea01ec0e719ce 0x1b0c34286d1009e 0xaf41eb40458d8e 0x35418f82ad0562))) (q (q (w 0x554027c04513fa 0x8347ec806b007a 0x74416687b50916 0x3c443f879300f6) (w 0x7c08181c9006e 0xedc03482db001a 0xde00d8023001e 0x7c08181c9009d)) (q (w 0xedc03482db001a 0x13e23f8022807b 0x3ee41f9824119b9 0x114042802901aa) (w 0x228405c87750936 0x3400f8103012a 0x6c1db806905b6 0x36dc01e4029806e)))) (q (q (q (w 0xdc01482cd009e 0xa600d80230362 0x76c3b4847f1079 0x8c00d80291086) (w 0x2f40d381868053 0x24640ce888b1462 0x7c0e4847b088a 0xde1db8069001a)) (q (w 0x35415682b10225 0xf616d8103008a 0x6c401b847b1b6e 0x7c1db80690206) (w 0xa4011801b001a 0xde23d883c8037 0x6e01180290036 0x235200cc019116d))) (q (q (w 0x243448440238036 0x1a8a014c59f110a 0x65403583531a6e 0x5e44428b690f3e) (w 0x40c5ce80f301de 0x6400d859f02e6 0x2c04017404f8046 0x236446b854f00fa)) (q (w 0x24345b488a70f3e 0x3cc5ce804f110a 0x5cc16d80ef0206 0x6401480230b3e) (w 0x1b446c7402f8036 0x6d4022869d062a 0x6416d8029005e 0x6c1db882f0036)))))))) (q (q (q (q (q (w 0xa600d8028805f 0xbe00d802f1169 0xa401e4045801e 0x1a4006801f008a) (w 0x211a014c02f076e 0x2212014c0290036 0xa4011847b0036 0x4143d58e048037)) (q (w 0xa600d87e48047 0xbe1dc80190d16 0x68a01ec01b0fc1 0x1c8c38c86870eba) (w 0x2e743f389ed174e 0xb6c01e89af007e 0x6400d80290f9e 0xee4017801b0fb6))) (q (q (w 0xf62f68fb2805f 0x2e7414384f300a5 0x167c71486b31c26 0x1f643ed87c9007a) (w 0x6c1a087e70bda 0x1e1201ec02904f6 0x3bc01080eb0096 0x1f644ae87a901d2)) (q (w 0x116279806c8043 0x1f3c3e48021173a 0x38c2010c01b0fb2 0x2e7441280530e6a) (w 0x843f389810b8a 0x1fa43ec87c90fc2 0xf444f801b0fca 0x6400d87db005e)))) (q (q (q (w 0x6c62640198772 0x327a00cc3b70032 0x260048183087e 0x8616d8e0500ad) (w 0xbe252871309c5 0x6400d83b90fa9 0xa61dc80288033 0x22ba01ec09f033d)) (q (w 0x132025c7a70f72 0x159449589191996 0x36006801e809f 0x1f6c00c812f0129) (w 0x58432640198036 0xee400c401f8b96 0x1e46880068033 0x13ac27a87cb0001))) (q (q (w 0xa423d801880af 0x661dc801b0faa 0x6e00c80110fc1 0x281a014c1670455) (w 0x17942ee82750bce 0x3aa446a40598872 0x1c04555407b8b3e 0x282c38c83cf07e6)) (q (w 0x13cc21c8ba70b86 0x6442f4081812e 0x1f1c0628724813f 0x274445340a18652) (w 0x167c16d861b00b2 0x382c1bf86df1326 0x27c03d88d9108e 0x221202cc8b5110a))))) (q (q (q (w 0x235402c809508fe 0x165a02cc8d7116a 0x1ee0e48f9501c2 0x16602c811f11a9) (w 0x21ba04fc0190781 0x1ec28e81370906 0x19e00c806680f7 0x2e60fb828b12d1)) (q (w 0x49205dcabb0c55 0x1354296807f07e6 0x1a9438089590372 0x215a05ec7230e32) (w 0x24fa047c859011e 0x244438f86dd0ea6 0x3dc05b40cf8dae 0xc1c000878d1cce))) (q (w 0x3dc3a140b79086 0x12c3d38709064e 0x35627a87048097 0x33c1b382a7129d) (w 0x229c16d837f0a9e 0x211c42f88b511b2 0x642cf80bb00c2 0x2cc05911aa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,1008924524702572689),(2,9150643533478849101855),(3,69823362217048873356296358),(4,1058466323317907595),(5,98967590600843),(6,704545),(7,15705309217),(8,136352328269855),(9,1040449725315358862),(10,8301967183855884673057),(11,20106601917395091675351671446889029657),(12,1581242),(13,136354878406814),(14,594281042588193023938628157471),(15,76473745618639723924390072),(16,916151800548384024223971500087),(17,7504716884734581536206069640085514),(18,70726624996421941483470903),(19,37783396411922746716913696),(20,2028466283285891480484579008274438),(21,70725739512155312933494806),(22,76171182054747505103953970),(23,990912329042026643),(25,8671010151721199214625),(27,132506252165178),(28,571996610391686210433418010683),(29,8523382169133892862102),(30,9187519000082476818574),(31,76171514199767063679688911),(32,1346594981489491974),(33,623977999314992702189753270304),(34,37783396411922196893810720),(35,1080987068757426209),(36,1117025212631547920),(37,5111707007921105747417748923146290),(38,1013431425616298014),(39,76171514199761561356320798),(41,29319845736440270485209120),(42,132506923581645),(43,8523328107238746955801),(44,71032878413553498874896416),(45,74961665822243225328615488),(46,14698537099),(47,76171218943764496542302232),(49,9187537015030876389529),(50,76473708761182570936762525),(51,1013423728095379489),(52,12214255649),(53,14228750536),(54,37782510941183411803668512),(55,127243907022870158676254742),(56,16107970707),(57,139103322218696),(58,188590255636314907936464411699361031122184630807756832),(60,8265006138415519318049),(61,9335174021312192692257),(62,119311441690777),(64,42041602275235127607966811267321749536),(65,4612122917623384465439),(69,5111707018195979049429719476076566),(70,8892339563656874541089),(71,37222805922677997732929732550957719574),(73,76170370343984864208093215),(74,9664471073),(77,16107430035),(78,66499000712089422831763603),(79,12483739806),(80,41873846230168722984933908082871164960),(82,8670956116774760177821),(84,61483082651646043185059892269592969250),(85,1139532212229767201),(86,1139543212648243388),(87,1085487370855989264),(88,56826413423925238221193362),(89,9335174030111172001937),(90,8117414166479464726673),(91,5111721883152174010411797308694560),(92,1121520016166215837),(93,9335174030111171952847),(94,7160203125073955357503323803738134),(95,8670960626971927199878),(96,66498779238543056822280332),(97,136903090692231),(98,1445722007349682208),(99,139103321661585),(100,8539508527291192037298493272285206),(101,5111763969785642894612092976095258),(102,7084234319280879165463),(104,1085480772779122719),(105,9187564034427402395801),(106,29319845736439717038333974),(107,4766908537161725260207902129643542),(108,131956093304966),(109,139103053766856),(110,1058466873409659014),(113,475406758481997947758157717536),(118,26296202859673312393682958),(125,8523328109439380889689),(128,1040455773166624950),(131,435603471524802271035065061741330371715104),(134,136355616923768),(135,8892262994214589308959),(136,1085493960476164120),(140,6490997545790706143291931220164640),(141,1135039611141062672),(142,792357796619792005222221922336),(144,127008694264015),(145,4766938251352914051496491885002783),(148,1085481322535190544),(149,189339458024678531891439141770923914436525014890586144),(150,189339732056234169641573486248859875980351241728770080),(152,5132033964928503271775722572865550),(154,344406966280501671423401432826361439510560),(155,136904298930380),(156,1085481322535452736),(157,132505379922124),(158,9298280541963484373208),(159,42041886268587288869232917222859997370),(160,8855450579109082808353),(164,1085496166948528143),(165,74961924220789191112073274),(171,46848273857043228877119510),(173,123708950945945),(174,9335174030110903353489),(176,1139547611365736648),(180,76473413590740151993581629),(181,2535548817784198423395765091368994),(182,626472924181683596333447495863),(183,623997044324491785664011624602),(185,1139543212648317114),(187,41875732783974291113243305813325832349),(188,1135044011470020809),(190,225331686727996967114009419798),(191,75264155639668450440003639),(192,8855369487924423942278),(198,76171182131347190535766170),(199,5132066194896352052690998905012410),(202,136903762043084),(203,623997043955520868795530535116),(205,8523382168583398432918),(207,9187518998432672448654),(208,1139543212648243404),(224,15101231311),(225,1810649),(245,1441187618577653777),(246,1008911880117485601),(253,1085491219952558233),(257,1824012830304206920),(269,1342104577746755594),(271,2900067),(272,91819019944070),(273,94018043199622),(275,124804368777350),(287,1917155),(295,1139547611298889960),(298,1396146124410241031),(303,9187564045975429071030),(309,127006882013353),(312,136903761952921),(317,139104395567159),(320,136905372737753),(321,102266125508746),(323,71334888480496226650529822),(330,1058470170803470504),(333,129206173704365),(334,4482947376886669760739649415938182),(338,94912114091322507130232881),(366,1396146123604934675),(371,102266662445202),(376,1139542659805175976),(385,136904768463029),(395,1121528813870399704),(396,9298276029016866521177),(405,14351814606019314769930),(411,2028399433919380983149711151349784),(414,76473745654660274002067614),(418,136904298438801),(429,623997044324473765218188181706),(433,1139547611366039759),(440,1139539913039519931),(452,16107921555),(494,616563963000100890667562369176),(497,1769933346462318598),(502,16175079629),(504,123709890977999),(506,179225227747334),(508,10670751777),(510,1414163272303001611),(515,9150449853955188408377),(517,76171514199764863851086026),(522,10201333784),(524,76171514199764864320848078),(528,9335156015162772258989),(530,792352958149339777467081490464),(535,1013430327044595917),(547,14942272545964605792262),(552,123709823328401),(567,1823976542863245327),(586,19647258443769187041280026),(590,1085496717980950733),(599,9187564043225039036569),(600,226505905635360),(607,37783396411920545747304477),(613,1121523315909517519),(622,986399382491603098),(650,1139539913442271385),(655,1121523314298642585),(657,75264524642103368145567896),(660,1080983769818849307),(661,1058466322848481434),(712,139104932995288),(718,1121530463808970977),(719,1884387),(722,224307419086888),(723,4021732510230617849890),(724,74959267578856266007511130),(737,1058466322848489614),(745,75264155635160452833616006),(763,8670987640872774353051),(769,1135039063399170220),(772,9187564043226314096813),(782,11806997150253881720864),(785,8523377664983972364434),(789,1139547611097555148),(791,37781330205429911982964758),(793,138554908508340),(795,1139539913509404845),(801,1139543212111134889),(802,75262495293066586417733690),(803,9298140884736309698590),(805,9335174025161289031864),(815,2398324453952576544793),(817,93698613920545754631823398),(818,1139543211977146528),(819,19647258443762039141908495),(825,1666400589724663858),(826,9187564043225643016345),(827,14315123789751604543522),(829,132506251927705),(830,15089887040847405711394),(831,37783396411922746716946464),(832,3449143),(833,3481903),(835,3547451),(836,1139534414675697817),(837,1139543212648259791),(838,3481873),(839,132506252452059),(845,3383583),(853,3187043),(855,8892195421527541555231),(857,9335137998015349579983),(859,3383599),(861,3383607),(863,98967590600871),(866,29622040279825436851494950),(868,3547447),(883,3547457),(887,131951194357894),(892,1139539913509396685),(896,3383639),(899,3514711),(903,8892317045659408769178),(904,3514715),(906,1121523864993988761),(911,3514721),(914,11806208973589243494429),(924,3416435),(925,8265123215508995792923),(932,35062206468091818094813210),(938,864792845160382608),(940,203965917265952),(942,3383667),(946,123617277192009961460531234),(952,2398324453952106733582),(961,864778000343957537),(968,19647221536770239666298902),(970,2398324455051618361358),(985,19647110820264355939172366),(987,1441253589946597408),(990,9298276029017134923869),(997,127008090284239),(1001,1121531011081502901),(1007,11806461178467179749408),(1014,1135012671697158205),(1016,1121523865665241272),(1027,299610809352780439751368302624),(1029,9298240006267967594703),(1031,27808651527870649867649046),(1033,8301967165164052029473),(1042,16174932173),(1055,1058466322848104590),(1066,1135044011470151901),(1070,123708950954014),(1079,864778000075456545),(1082,792357796619945127609552519200),(1083,1040449725315268631),(1085,1008911880251703329),(1095,16174973135),(1098,76170813002772444426264598),(1099,1080987070233772121),(1102,1139543212648005808),(1103,9298167939323516395550),(1112,9187564043223227007144),(1120,126455918198952),(1122,8523364149783822516369),(1128,124806650757288),(1139,1058466323519627468),(1141,74962256185607572202717215),(1142,2398346963154150572049),(1145,770202407363797126),(1148,3449209),(1149,106394770294026689950515216),(1152,26599578134303431016497166),(1158,1058470171944542394),(1160,3383611),(1165,9335169526511544525017),(1167,11179118752074287013902),(1173,1121528813467697312),(1174,1008911880251637793),(1176,11437526296992653131814),(1177,11806479192865622130736),(1180,139104596893867),(1186,19647110851789553330733070),(1188,36574286124867380446691360),(1203,123709756268701),(1207,1121523315238363340),(1208,1589806406616612896),(1209,2629943),(1210,1445686270402805782),(1212,1292563883072208918),(1214,3449175),(1216,1121528813870309583),(1219,7896026205551691227270),(1220,1666395639909113906),(1223,9150593984536427307062),(1225,3416445),(1226,9150593972441799458873),(1227,1008911880251736097),(1233,11806208971389213605905),(1236,12618009843415447429145),(1237,792358098593123057195991621664),(1238,3416411),(1239,8892389116448727556303),(1240,69521278119894779873943584),(1241,16913277052),(1245,19647110820264355939139598),(1247,203426094669906),(1251,1135030266030686301),(1253,138554573168812),(1255,3039553),(1260,37783211994006760236449824),(1261,37783211921949166198521888),(1266,292766963208470545),(1268,1135020366264541245),(1270,1135043456143368222),(1274,1117021363333701687),(1280,1116976274834137143),(1284,129207784136843),(1285,1058466322848465038),(1288,1121528813870096557),(1289,1139543212648317098),(1290,203426093613106),(1293,1139544862318485724),(1294,7084369466306188484638),(1299,139104060407989),(1301,1589803657770450986),(1304,138555109785717),(1305,1058466323049865370),(1306,1040455769877454919),(1313,1058469622188712090),(1317,8486367051905931640854),(1327,1117005970171936825),(1328,1121523865665069209),(1330,16913473737),(1332,13872514559909296537625),(1336,1135044010866049236),(1344,29319845722916825407553568),(1347,136905573990569),(1349,27506309415035391927640086),(1354,15503794342),(1355,1121520016703504534),(1356,139104597278893),(1358,11806479192865420607517),(1359,849303339624973870246088081440),(1361,1135044011470029001),(1371,4280086028447740739658),(1373,1139539913509298381),(1375,1121530462130839705),(1380,37782916774043986778521632),(1389,9335174030110903435433),(1390,1121523315976364201),(1393,1121530463808970968),(1394,1139547609419391129),(1395,1058466873409683661),(1410,12765709898993713274909),(1417,13873572905823675023437),(1420,1044962122311057585),(1425,1040451375187288265),(1437,37783211944481459865616416),(1439,8707921659766699933834),(1440,1058466873409265803),(1444,990912328907784394),(1449,1139547061341610189),(1456,1044962122311057576),(1457,193528609906720),(1459,990912328639144093),(1460,1085496717980852429),(1466,1135044010866090200),(1471,1139539913106604205),(1473,11806479192865622130720),(1474,11806479192865622065184),(1475,1139547610493149365),(1476,1139539913106481325),(1480,1139539913106366621),(1481,1121523315305275561),(1483,864788446711185552),(1484,309514329630174497402702397472),(1485,5050916748228279694518374927654944),(1486,14362820694),(1491,1585333595798167584),(1495,1121515068766748853),(1498,7084369463005371957271),(1502,1085496716369961130),(1508,10551929453568162258958),(1517,235851754438688),(1518,1044962121035997319),(1525,1121523315305160857),(1526,1540281106246066198),(1533,9335174021314004639897),(1534,37782510927659966658904096),(1540,9150593986729276547159),(1544,57128644878783260614418486),(1545,76171514199766513923932342),(1546,14564114486),(1550,96723215973965195295293472),(1554,1116992771535577142),(1558,14315123796898967068706),(1559,4612095881731566207007),(1564,14905419607257672720418),(1567,29319808829438023770046493),(1568,15772262570),(1572,123708951150646),(1576,37783396371375504717447200),(1583,10551947455322220896270),(1588,9335137998015349203089),(1589,616564265231091863081573466134),(1591,1008919579853389968),(1603,8523413693780991590534),(1604,1058470171944542378),(1607,75264635322574959376261330),(1608,864778000343892001),(1611,1085496717980688557),(1613,127008760782983),(1615,986405979695562898),(1617,1121528813870399654),(1621,129207784546474),(1622,113260302041103),(1626,106390084357094681826557981),(1632,1139547061005811892),(1640,1139543212648366256),(1642,436943330768311068062866956005191537016864),(1643,119861197004935),(1652,123159598186640),(1655,36574286124867380379582496),(1658,1121528814205984944),(1660,1139547610761617589),(1664,1139544862318485692),(1666,1062978719843827884),(1672,963883580156289113),(1678,132506251935759),(1685,1139539913106628796),(1687,1008911880117420065),(1699,138554572218485),(1702,12618117932005862875158),(1704,16711753912),(1705,75263934283211826116313222),(1707,1135044010865787060),(1708,1121521114201645228),(1712,113261778665640),(1714,9187564043226314096808),(1716,711654509138894875),(1718,7896044219949998620695),(1719,1558357077675171922),(1720,1035911480870166551),(1723,12987070831177367224352),(1729,1135039057962213437),(1730,1080983767805583387),(1731,8043600154838469697559),(1732,131954281414705),(1739,123617129618052973334986786),(1741,203423812059234),(1742,1585335794821455904),(1748,1121528813870317752),(1749,1121530463808970936),(1752,1085496717511073962),(1753,215421213946507966182341214239),(1754,292764764185214993),(1755,981897980947972123),(1758,240186664156269352916145717279),(1766,12765583798204147130397),(1772,1121528813869506649),(1776,9150449851754554531870),(1782,131951999713295),(1783,113643491624268673533354039),(1787,1117005969499889721),(1791,66498779238544706291048588),(1792,131953476337832),(1794,13651032017342168522807),(1814,9298275991627162722397),(1815,1135020366264803421),(1817,9298122867041077305433),(1818,1558296054712688666),(1819,1008919579114848289),(1826,9298140900131283918875),(1842,1080981568514433113),(1843,7896044216647773003834),(1859,1135026966690013277),(1862,1117024664017354841),(1864,9150593986731289845789),(1868,1008911879848984609),(1873,1139531116342124698),(1874,1035933478015475745),(1877,8670956116773820285063),(1881,309521583406471141105561198624),(1886,176479401689170),(1889,1139547061341659341),(1891,1080947483116838945),(1895,1013430876934234265),(1900,118761685377159),(1904,1008919579114733601),(1907,193528878342176),(1914,96723215973969593341706272),(1920,1139543212648104124),(1921,510089330454341530720602865678),(1922,8043645190834743615543),(1925,9298280541963484332243),(1927,75264192533143952200892568),(1931,544988885588058129),(1932,9187564045425672847533),(1933,9187564045425672822929),(1940,1139539912234213546),(1951,1139547609688113333),(1952,9335137963375833579550),(1955,131953878032435),(1958,1139534415279677597),(1961,9335174030110903509208),(1975,1121528813870227632),(1981,111830250545357214578073655),(1990,299610809168213914324107051039),(1997,13651612981694099316791),(2000,67707446668594723902668814),(2002,1080963976328306711),(2004,9298280541963685781686),(2011,963870379506655255),(2013,864778000343236641),(2022,5111781304273764267995602778259488),(2025,856729468851143229779579912251),(2029,1139539913039593677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16446a847f0129 0x16646a847b116a 0x3402030c9b110bd 0x3dc317409586ee) (w 0x16444240cf864e 0x3861f880be80b3 0x3b3a073c5151e99 0x2ae28a80c70156)) (q (w 0x1acc4d580c50001 0x287407d8c510fd2 0x1f443e783070fce 0x31600c8059000a) (w 0x218a074ccd518a1 0x3ec5ed40eb8032 0x36241e588890dca 0x2312078c8b90032))) (q (q (w 0x1f0c3c8888901de 0x143f280f10006 0x212c194801900b2 0x90451a400381d6) (w 0x24c42678f9b1bde 0x1aec380875d11f2 0x1b12078c6dd0dc2 0x30b4355821f0552)) (q (w 0x3c43ef83cb06f2 0x3c619482db0936 0x2437780811111 0x314447180f11156) (w 0x22e400180011d1a 0xca440888c70136 0x16400287e5060e 0x2384075884b0032)))) (q (q (q (w 0x20609088888007 0x3e9454f8d4d1155 0x39c27589670f46 0x3e92084c5771e9a) (w 0x1f0c3c888890d12 0x42619483070212 0x42447180e910e9 0xc1c19480810002)) (q (w 0x6402c80050fca 0x3ac001884b05b6 0x39c055400391c2 0x2ae01988b88103) (w 0x6402c80050fca 0x11f476340e78006 0x10e464f40818102 0x1a1c152893281d3))) (q (q (w 0x4261bf86e70d92 0x22ac085c5991219 0x42439f89890c26 0x222404088e31a8e) (w 0xca4073884b05b6 0x6402c80050fca 0x23840758003001a 0x1b243ae80a88007)) (q (w 0xe0c1c387230e32 0x215c30d8b3b1aee 0x1fcc35989af10ce 0x1cf2040c2db10b6) (w 0x1a2c42b8e0517b6 0x6441c81730b32 0x1c3a054c05901f6 0x1ec4073c43902e2))))) (q (q (q (q (w 0x219c07184bf10ae 0x3ec04080010152 0xc183885910a6 0x143e888651072) (w 0x214a040c01900b2 0x6404080a988f6 0x4b442040818006 0x640b986b30d16)) (q (w 0x20f40a58043107a 0x6442684071086 0x186404a83668087 0x1d744988613055a) (w 0x26ac36e86bb1222 0x41c7e9409585b6 0x1cfc39e86e70e22 0x4456849b1c0a))) (q (q (w 0x25444586b30d16 0x10c04081730b32 0xc1c02c80190006 0x1f6c06287d481c7) (w 0x31600c8059000a 0x24441b382ad1261 0x223436e837f0d76 0x44e1838019023a)) (q (w 0x22f402f8f170235 0xca43e584eb18a2 0x3c407388ae822b 0x206446783190142) (w 0x2861838001117a 0x424266873f0ce5 0x40508c510c5e 0xc1c1948113022a)))) (q (q (q (w 0x28606282db00b2 0x2e646bb82a71455 0x1f2c4d784eb115a 0x3aaa073c37f1116) (w 0x16a429540f1812e 0x149c02e847701e2 0x24441fe8022822b 0x42436e80fd0e7e)) (q (w 0xdfc16d8b830c5e 0x30b42f48ac88047 0x1cac35582030cfa 0x1d6401040fd8e52) (w 0xc9419080fd043e 0x14c27684f10046 0x408a88ad0f7a 0x22ec44588e501ce))) (q (q (w 0x31405088151196 0xc1c02182db01c6 0x86040800300b2 0x252021c003006e) (w 0x276a04ac1730b32 0x11ec08940a18a92 0xc02182db012a 0x8408680210102)) (q (w 0xcc42140218006 0x952021c01900f2 0xcc42c4079820a 0x11fc71b40818fa2) (w 0x19439d4095925a 0xab41e2836d06ee 0x228416d86c50552 0x1a1c4ca887f0d16)))))) (q (q (q (q (q (w 0x22847cd873f0dce 0x254019887f0d16 0x340b985990102 0x1400180210086) (w 0x31618380590032 0x3dec309810b1141 0x22f430d81090e7e 0xca404a803310fe)) (q (w 0x31404082db001a 0x1401080030086 0x22ea021c01900b2 0x1402187e70066) (w 0x10e010801900b2 0x199201bc003006e 0x1f52040cec30342 0x4243a6409588f6))) (q (q (w 0x11ec3c9888d14d2 0x21f2062c32903f6 0x42439f898908f6 0xca406289b30c36) (w 0xb6c00680950152 0xdc08681c90102 0x1400180210086 0xa2001c01900b2)) (q (w 0x1e41b3836904ee 0x2b92002c6bb1222 0x2aec4b7400d84e2 0x6540bf813e8043) (w 0xa602c80030032 0x323a01bc307013d 0x1ac3128a99096e 0x193a021c1951646)))) (q (q (q (w 0x19a200fc271003e 0x189c1d5800d0be6 0x2066b785e280f3 0x10d43368b41167d) (w 0xa204ac5f30ad2 0xc00c818f0b32 0x3c4377402980b2 0x24054c8890136)) (q (w 0x2601b80950052 0x192a010c0211111 0x17342dc85b704c2 0x39947d2817c812b) (w 0x3804455800d0f46 0x34142f980951096 0x407580590006 0x58449c40c5860e))) (q (q (w 0x2d842ef84550b96 0x8cc2fa8637052a 0xc1c01080c50472 0x86004800300b2) (w 0x26c01e81c50c45 0x31600180591112 0x1e44688b6317d5 0x26a46e687a30f86)) (q (w 0x1cf438387110e3e 0x212c455849b1c0a 0x16406280010b32 0xdc00480210006) (w 0x3b9c5c84079860e 0x1c4438f8dcd0f86 0x22ac24d8e050e7a 0x31400080791096))))) (q (q (q (q (w 0xc1c00480210b32 0x214a004c8b9006e 0xddc43f858f12e2 0xd8c6d484eb015a) (w 0x2cc15a824f0eaa 0x171413d85ed19a2 0x16400180190012 0xc1c01983c08013)) (q (w 0x8600480590032 0x6441c8f9b10ad 0x8601088b880f3 0x2cc12783631dc1) (w 0x2401085c50bda 0x2602c80030032 0x1afc14a8439000d 0x18dc09b80951e7e))) (q (q (w 0x642b086f9031e 0x16fc2338442800f 0x2e00586bf052a 0x1924010c5cb00e5) (w 0x25400586271e7e 0x17cc682400b826e 0x2d82003c0070016 0x1c11986370042)) (q (w 0x289c2f981368017 0x2a5403540219e7e 0x1fc454382610c4a 0xeba04ac5cd026e) (w 0x290c695803702e2 0x2c00c88d1012a 0x242b08021060e 0x184a056c00300b2)))) (q (q (q (w 0x198c36187391e8e 0x2a545fd831f0482 0x172c787864f0002 0x10d403581370052) (w 0x2a645bf86190c4a 0x1584056823304f6 0x2400585990032 0xa618380590006)) (q (w 0x1cc09b800d07b9 0x2b646880210ae6 0x16400180950011 0xdc05c8888812b) (w 0x8d469583af07da 0x2c05680950ae6 0x6418380590006 0x35a43a440958012))) (q (q (w 0x3c3c43e884b1d9e 0x18941bb84210382 0x2e4454c866d0c32 0x17d413d82330032) (w 0x2540218001026e 0xc004800b0052 0x2222005c30700b2 0x24005807308ea)) (q (w 0x2dfa005c09504f6 0x254005857308a6 0x180c68240098012 0x2824110400b8012) (w 0x21540ca816f005e 0xfc2db84190062 0xc00585c51946 0x632005c0590012))))))) (q (q (q (q (q (q (w 0x2c24e84350bee 0xa0c2f1400b8012 0xa6444805d0872 0xa2017c195032d) (w 0x14f2018c0090c06 0x102a021cf0b027a 0x125441e40958bb2 0x5543f681ed10a6)) (q (w 0x12d42608541016a 0xc0c3148ae304e2 0xb2c42a806b11a2 0x33d45328491056a) (w 0x2c018803f0b8a 0x6402c80030012 0xc018802f012a 0x2e00580590012))) (q (q (w 0xa600489cb0051 0x2b9c5a484d704d5 0x121442a8043172e 0x10d40148db11ede) (w 0xc00c800b07d6 0x2afa005c00900b2 0x12c45e402984e2 0x22ac61787e4805f)) (q (w 0x212c018c86311c6 0x12e00480438032 0xc8419280050961 0x153c1bf82db0046) (w 0xf404b8180800b 0x238c45580050002 0x204446388630136 0x6445c804b1096)))) (q (q (q (w 0x240018059060e 0x2ac00c80468047 0x8e02c80190046 0x1912025c00b1112) (w 0x2dc1388da917d6 0x2604412800b0012 0x25602c80030096 0x22c204bc54f1735)) (q (w 0x9c46d48beb069a 0x2ae01788668137 0x1e3c5da854f01a9 0x12056c85910ae) (w 0x1e5c3cc879b0f0e 0x26c05580ad019e 0x209404a800105b6 0x2418380191302))) (q (q (w 0x164001804b0016 0x25678584e2800b 0x2ae00280091119 0x26c28883eb14e1) (w 0x3a1c5cd40ad8b8a 0x2ac429883d10fe 0xc02c8019000a 0x16025800b0012)) (q (w 0x209404d847f1d31 0x21fc0198e368017 0x6402580050016 0x8a002c00300b2) (w 0x1f92005c059003a 0x8c02e800b0152 0xc7c37384248017 0x9c42c68da90e46))))) (q (q (q (q (w 0x213c42080b70a9e 0xfc00c88391086 0x260441285f10012 0x2c78c82910532) (w 0x7600280590006 0x215c03c854f0eb1 0x12e00c885910ce 0x1cfc6d486e70f6d)) (q (w 0x22bc0178f9b04e2 0x3044e3402f85b6 0x1e65cd80970f2e 0x1d7403c8e051141) (w 0x2e1424a86dd02aa 0x12c017837f019e 0x442a8599003a 0x223c30482b50532))) (q (q (w 0x3c645088981104a 0xc183800b007e 0x2e002800900b2 0x2a0443f401d9112) (w 0x6bc02587ed138e 0x14440a281430002 0x18cc2758dab06ae 0x12446748db114e2)) (q (w 0xb1414c829110aa 0x28445328609056a 0x2c00e85c51e32 0x16400183070032) (w 0x1411982390012 0xc01f80ea8017 0x1f9200ec0590012 0xfc00e81dd0066)))) (q (q (q (w 0x164004800b0006 0x16401f88b90032 0x222400ec0090006 0xb14637829a805f) (w 0x740178f1914ca 0x1400480590006 0x3a646ff8d2e803b 0x223c23f829910aa)) (q (w 0x640118f191422 0x1400480590006 0x7600e800b0392 0x50c6d540239112) (w 0x33a40d7863314e2 0xa6442a8e991a5e 0x171478c8a11058a 0x2c0e4801d0046))) (q (q (w 0xc00c80050472 0xf02002c00900b2 0xfc42a18597037a 0x642178439026e) (w 0x64018400b8996 0xc002800b0012 0x76425830700b2 0xb6c00e80b90059)) (q (w 0x132c00080091096 0x16400180050016 0x547dd400b860e 0x7943be401d8032) (w 0x218c05c847d0f86 0x1400c800b00ce 0x2e002847b0006 0x6442940239112)))))) (q (q (q (q (q (w 0x2764446402d8016 0x1fb41338cf50bce 0xdc76781f71e1e 0x36a4495831f005a) (w 0x16741408b750c32 0xc1c00c80230b8a 0xc002800900b2 0x2dd4495400b8016)) (q (w 0x8c016c5c50502 0x24002800b0392 0x12aa001c0590006 0x3a8c0d484bb01be) (w 0xc46d40058ada 0x2e28887ca8013 0x8e00c800310c1 0x6400880030fc5))) (q (q (w 0x7cc0b88004805f 0x14c3d083771152 0xe400080f7100e 0xc1c11f802b004a) (w 0x1646e89f5101a 0x1b9438f80250b15 0x3ec00287c10e4a 0x22dc42489f511ba)) (q (w 0xc00c88d3110e 0xc007802f0046 0x9623d8886800b 0x160048003000a) (w 0x98400f81950a45 0x359458c85f915b6 0xae2e285b904be 0xaa017c00311a5)))) (q (q (q (w 0x140018307047e 0x1692002c02f0012 0xc42440318eca 0x27d407d8c508067) (w 0x221c45b88df11ba 0xc00c80230066 0xc007802f000a 0x3e0048003004a)) (q (w 0x5d4238809d0275 0xc1838fa88047 0xbc004800f000a 0x25bc1f2819e8007) (w 0x6545d7806a800b 0xc417400982f2 0x3c1df801a801f 0x1fa43238eb28037))) (q (q (w 0x286a012c6b3135e 0x152414387a90256 0x4d424d8053187e 0x5cc2f6868b0b32) (w 0x1f6c07d8025173a 0x1f3c3e887c90fca 0x64008801b0fce 0x1f642a480dc805f)) (q (w 0x1fa41bf806d0cfe 0x3ec0128b9d005e 0x1f243e887e50fb6 0x4400d87e70f9e) (w 0x4442e40258032 0x1d432340338032 0x2f741bf867f0b8e 0xbc01280fb0fd2))))) (q (q (q (q (w 0x6c3f280330fb6 0x1f343e887cf0fce 0x1f8c00c80110006 0x1f9404680190022) (w 0x1f9423d80190022 0x20ca012c0190022 0x941df802f8006 0x20dc2a48eb28067)) (q (w 0x3c421c868b017e 0x9440e8019103e 0xc41a801b01f6 0x18444e78c1c806f) (w 0x166430c847f06ee 0x1eb40b98a1b00ca 0x126c2a888370a92 0xdc413806d00a6))) (q (q (w 0x207c60a87cb173a 0x6c07d87eb0032 0xc4148003106a 0xefc012401b8066) (w 0x20c200dc01b0067 0x941df801b0006 0x6e01980031892 0xc00d803300d1)) (q (w 0x8fc2c88c128037 0x11e404c4025982a 0x10e405f80db0b86 0x174c479403380ba) (w 0x25bc01e84311e52 0xd1c00f40378066 0x1e8c07a8a8a8073 0x199c098403d912e)))) (q (q (q (w 0x3ca42f9827502d2 0x126c01e851f0072 0x212c3f288ab0a52 0xcc01b8b9d01d6) (w 0x6c04f80c30032 0x17406c403391aa 0xe600d809f0186 0x22e447180831155)) (q (w 0x212c07580390066 0x354c18e40338fca 0x356470082471726 0xb9c21e8b7f000e) (w 0x1cc01080710dde 0x235423a809f0186 0x382003c0330036 0x6c04f80c30872))) (q (q (w 0x8400380428043 0x77445c40078066 0x863f2800701d6 0x5600e80151025) (w 0x236c00c80070042 0x1c05d88d8800f 0x211c030801b0b3e 0x234c2cf8019121a)) (q (w 0x86412862a803b 0x17ec50883630cdd 0x8fc6518add0d7e 0xcf45c381c30042) (w 0x8c3e040338b8a 0x218446f8b9b0ab2 0x88442a8849116e 0x17411f8ca30b6e)))))))) (q (q (q (q (q (q (q (w 0xcc2e280c3007e 0x6c04f8007003a 0x399c04540238032 0xe65ce88431ada) (w 0xf643380cd011d 0x22f47228e330195 0x2ba021c01b1302 0xdfc3cb80f513ca)) (q (w 0xe401e8043185e 0xcc4c08b9d095e 0x6c04f8007003a 0x1f8400ec0230032) (w 0x227c01f87e28047 0x1f4401987e91736 0x743e780230fb6 0x1c04f801b0032))) (q (q (w 0x23200ec00708f6 0x5400e80070032 0xefc003c019003a 0x164200ec02f002b) (w 0x8e001801b182a 0x20dc04b803f104d 0x207c00d8023001e 0x3e001881d0032)) (q (w 0x20a40078025105d 0x5400d801d0006 0x1c1fc801d08f6 0x3e44480078006) (w 0x56244804d08a1 0x6400880070fa9 0x6e00388848023 0x7600c800710a5)))) (q (q (q (w 0x13ac011cdb71f41 0x221c411859102da 0x3c0ae8cad0006 0x3f6c0114025800e) (w 0x221c2c8862b09d6 0x6c007815d195a 0x6c01280070022 0x19d468840238022)) (q (w 0x1c411800f09d6 0xad45fe40258006 0x941ad85d919ea 0x38bc2a481770832) (w 0x208c43f888d1736 0x7401188870126 0x1c0018019107a 0x8e007801b0022))) (q (q (w 0x9600380031045 0xbe24081371ea5 0x2a5c0778db50edd 0x36a4785848d063e) (w 0x8c01780070a12 0x7400780110036 0x150418f81568067 0x36a4785837f01ea)) (q (w 0xa0441e87930d1e 0xcc5ce888d0126 0x94530802f003a 0x442e280070032) (w 0x1f54011800f0036 0x1ec027401d800e 0x39403b81ae8047 0x355c42a82710606))))) (q (q (q (q (w 0x21ec4cb83471b52 0x7403481c90032 0x1c0ae85c50006 0xb4008800f0036) (w 0x740e4800702ba 0x6e007801b0022 0x6449686af0045 0x7400d81c9001e)) (q (w 0xefc411400f8022 0xe00780070006 0x219442c8cb510cd 0x3e1af8002800f) (w 0xa008c3b50005 0x9fc00140198732 0x760bd80028037 0xa011c3750005))) (q (q (w 0x3c10d4025873e 0xb61dd8002801f 0xa017c3bd0005 0xdbc001403386e6) (w 0xf61b880028073 0xa021cb890005 0x33e4001404b9822 0x13e5b38002809b)) (q (w 0xa02cc0a50005 0xbc40014061992e 0xe058800280cf 0x263c41485590cfd) (w 0x1a641a88370f5a 0xc3a036c32901d9 0x3302038c2d70642 0x167c50985ed0072)))) (q (q (q (w 0x2212039c8d311aa 0xd5406940758176 0x234a03cc00100ef 0x23542cf807300ea) (w 0x3cc4bc81b880e7 0xc6209803080eb 0x28cc3948447114d 0x19cc3098497043e)) (q (w 0x1ecc36e830d0eba 0x91415483cb1376 0xca430d8809110a 0x129476c822280f7) (w 0x322441f805d11ce 0xc431e40839466 0x1b743a287df0c76 0xe344ed40318652))) (q (q (w 0x444195854f0cee 0x317c038816301e6 0x20c45381b70372 0x2da403d806d0002) (w 0x1a6c194859f110a 0x236430d80310d76 0x1de2036c809117e 0x20e042807188fe)) (q (w 0x217c460825100da 0x184039888511ae 0x1f8400888d50b3e 0x23ea045c8d3105e) (w 0x2212046cd1d08fe 0x35c2038c08500e2 0x29a03cc10300f2 0xd61648273006a)))))) (q (q (q (q (q (w 0x9c410f8a150ca1 0x1e543b2879f0e56 0xc7c01a885f1496 0x94445f88090622) (w 0x1a7439c87790ba2 0x1a84346869f0d02 0xd2047c0710372 0xc244dd885f06a2)) (q (w 0x6e4350868d011e 0x174412082a900f2 0x1c4442847f0ef2 0xacc13a8022806b) (w 0x217c52582bb06ee 0x1a0c18a82d50022 0x6e434f86a10d02 0x11fc3bc803500f2))) (q (q (w 0x23644608071110a 0x22c02a806100e6 0x234c3f0859f11aa 0x7540884023905e) (w 0xd642f8ea5039e 0x1f8401188d50022 0x193455187d28047 0x1e7c02ac34d04e2)) (q (w 0x217c3f082b10ee2 0x1c62cf888516d2 0xaca004c0090001 0xd340048083123e) (w 0x167c5b4865f0f3e 0x1f84011888500e2 0x2600888d510be 0xa43cf832700e9)))) (q (q (q (w 0xaac5b4888f0c52 0x242cf88850552 0x217c3f088d50046 0xab432f40098022) (w 0x32ac02a879f054e 0x8c2cf800904ea 0x4442f87e111aa 0x242f6804c8013)) (q (w 0xaca004c8d50046 0xf2c36e86b700f6 0x20fc04640298652 0x22143f0807f010a) (w 0xca41e586e50e3e 0x144020800e809b 0xa411480f901fe 0x13403681b90f66))) (q (q (w 0x23541e586dd0d36 0x235c19487e11012 0x2364008885f0012 0xae4155806c801f) (w 0x217c3f088d5001e 0x2600488d70022 0x2274780848b172d 0x167c00480191426)) (q (w 0x4446a8023046a 0x3e07c82dc8013 0x264698009105d 0x2400880350fc1) (w 0x5ac71a400991aa 0x4444538d7709e2 0x23b444a838f003a 0x55405181eb1346))))) (q (q (q (q (w 0x217c46c88bf1012 0x1c6436e869d135a 0xaa418940238d36 0xa607983270ee2) (w 0x18ec01882570795 0x235c30d8329006b 0x1b74014879f00aa 0x1a7c34d88f90d02)) (q (w 0x236445f8809036e 0x22145b4801110be 0x20c2cf800902aa 0x186c0184041910a) (w 0x401187788063 0x235c03c807708fe 0x1a04014879f0062 0x20240db869f0d36))) (q (q (w 0x221442f88d9117e 0x2304041825102aa 0x18400888850082 0x20bc3f080090b3e) (w 0xcc509402391aa 0x8c00488d50b3e 0x52446d400991a6 0x326c6434023910e)) (q (w 0x40c3d080010026 0x21844fa894501e6 0x236c0158011110e 0x1f8c11f80090046) (w 0x11ec3ed40239062 0x1f5435987d7174e 0x3d044d586e50e3e 0x8c00887d104f6)))) (q (q (q (w 0x462019c7e50012 0x1060dc869b0dba 0xee5a9891b0075 0x317c3da802500c9) (w 0x46443e86dd0d36 0x40c000803b0022 0x24008804101de 0x3582012c0230066)) (q (w 0x122c780801918d2 0x9ec0048025195a 0xe462040198046 0x18943218d5100d6) (w 0x57412782cf0eaa 0x640158cf50b8a 0x8c008827b0bda 0x178a00cc8890012))) (q (q (w 0x10c2fa80030a72 0x2fac0338e010036 0xe1c48271001a 0x25bc01b803d19ad) (w 0x44431400d800a 0xa015c021004b 0x152404040039fb6 0x380400d80430bea)) (q (w 0x2fb42758ae517d6 0x1e8c00188ab0936 0x26b4340897d0052 0x40c5e4869d0d3e) (w 0x36f445c40038002 0x1e8c00f80c7063e 0x11cc15882ab0cbe 0x8401580031bda))))))) (q (q (q (q (q (q (w 0x24011800d0002 0x23ca001c0190066 0x48c66b8f2908e6 0x16c42c801300fa) (w 0x48400180330022 0x6400487cb0046 0x2401186b311d6 0x3600180190066)) (q (w 0x7e43284f30271 0x7c48080850251 0x9434588570936 0xc00c80230022) (w 0xcc00680010206 0xc4758018803f 0x3a42010c01f0066 0x1f140ac880f08f6))) (q (q (w 0x26ac45681070936 0x445e4869b0dba 0x25cc77a40258206 0x280415882ab0626) (w 0xca44ba89aa8057 0x9404282b10092 0x40c00f80210d16 0x64001800d0002)) (q (w 0xe00480230066 0xcf4419400d9046 0x440018c15001a 0x1524025866c8033) (w 0x1fac414898f00a6 0x1a2c413847b0002 0x6401188330bda 0x3054004800d0f96)))) (q (q (q (w 0x144404a40038006 0x3c6414c8424801b 0x2b418f801b0be2 0x1b7401487930e2a) (w 0x171434f869b0d02 0x3cc00687928033 0x3600c81b901de 0x13c18f8a9d0f69)) (q (w 0x223409e8f0b1b52 0x3764308401980c6 0x6443e849b17da 0x25f436e80290f26) (w 0x1a7c34d87390d02 0x40c5e485990d3a 0x214c00680010832 0x44429400d8022))) (q (q (w 0x1a6c15c80308033 0x22041e181b91e06 0x1b7401a401f8ff2 0x8634f869b11f2) (w 0x13742a189e90141 0x22340cd83e5086a 0x125c75e83ca8047 0x13ac1c584e31872)) (q (w 0x21fc2a78fcd13b6 0x1ed4394867b043e 0x8c43e8c5f088e 0x28c444687f91102) (w 0x3edc0db81551116 0x3cc07f87930042 0x28c4445801f01de 0x22043fc888d1bee))))) (q (q (q (q (w 0xc004800d0032 0x26a006c7d51112 0xaac32f87931e36 0x214c44484850562) (w 0x3465680090022 0x138c10f8d9a803f 0x11bc07784eb0e52 0x23e400783130c7a)) (q (w 0x1b7437086bb0eba 0x444298a5f0796 0x36ca007c88b0ff2 0x4008885314be) (w 0x28c415882ab001e 0x1f540068003003e 0x11cc6c4400d910e 0x2c4b787a30ee2))) (q (q (w 0x24430e400b90c6 0x742018d8308da 0x202c1c480e9044e 0x22e2007c43900ba) (w 0x2c143e18d9d02b6 0x1e8c00788ab0936 0x1a0436e87190052 0x1a7434f869b135a)) (q (w 0x23ac00580011792 0x2e46d88e310c6 0x4c007c02b00b5 0x240068121000a) (w 0x100c113401380fe 0x17440583891416 0x135438084b0803b 0x153c02984f107ea)))) (q (q (q (w 0xd141f188b90dea 0x2240438d8502be 0x22ac24d81031022 0x153c23e88b8803f) (w 0x22ac24d801f101e 0x140008103003a 0x238c4318ded11d6 0xc006800b00fe)) (q (w 0x1600888db0012 0x22f44728327002d 0x233c02f8867115e 0x9a005c4eb1032) (w 0x361c20a87a50a9e 0x16c500894501e6 0x13ac005847100fa 0x26bc09087cb1302))) (q (q (w 0x24001800d000a 0xc5c4df8ae28017 0x5e24d8bed09d6 0xc7c78282710c9d) (w 0xfc00b8857128a 0x1ce408185c5104a 0x2f2434f897d0d3a 0xc6403788e4802f)) (q (w 0x239c14e401d90ce 0x223c4c380bf0426 0x20fc201847f08e2 0x10e423b80591416) (w 0x1e00387b0803f 0xca44ca8e2d0961 0x11dc02c8007128a 0x1a6c38c810308f6)))))) (q (q (q (q (q (w 0x1e00080171792 0x367442c89951289 0x1a6c38c801d1812 0x2f2434f81030192) (w 0x5c003847b0002 0x34002800b0002 0x4a003c0090006 0x1fc006800910ee)) (q (w 0x4e23f875e8017 0x9c4030859918d5 0x2bc24d80130136 0x209401f81290cbe) (w 0x4e00081030b8a 0x2423d801f001d 0x3e005807f001a 0x219c45e8f8d11c9))) (q (q (w 0x21640228864802f 0x22b200ec7f310ae 0x23200fc8a11f1a 0x36ca010c085017a) (w 0x126c01087bd0652 0x40c00b801d003e 0x40c009800f08f6 0xac4155800b0002)) (q (w 0x340028007010a 0x18e2003c0090006 0x44003400b84b6 0x21844fa8944800f) (w 0x21844fa8dbc801f 0x3c15882ab116e 0x304c08080010206 0xc002847b047e)))) (q (q (q (w 0x44004800d000e 0x2c4a003c7e5000b 0x96c6cb85a70e5a 0x195c31c82ed0726) (w 0x264c47c867f1292 0x1ea438d871d0ab2 0x1f9c02c84f3174e 0x11dc3eb87db13da)) (q (w 0x344d7847b007e 0xc3f487dd0f92 0x3e00380050012 0x27b43f38de11291) (w 0x443ed889f09d6 0x2409087cb1302 0x1c002800d0006 0x10ac5de4013801e))) (q (q (w 0x166430c801b156e 0x2b8c3c280178136 0x13ac02b8825062e 0x227c02280530fce) (w 0x1fa43e4800d0fb6 0x126c00380090006 0x3c3ec80130fae 0x34003847b000a)) (q (w 0x208c002c0050fc6 0x360028832800f 0x23e4677800b066d 0x15641c783930722) (w 0x1eb403480f50e3a 0x263c02c80d7174e 0xfc23b8835184a 0x441b882b0fd6))))) (q (q (q (w 0x2e4148c150f96 0xc5c57180170f15 0x14c41a8057104a 0x209c2a780450936) (w 0x20dc3f588290016 0x11ec60a87cb0002 0x1f34003800d1062 0xb40048003000a)) (q (w 0x641e180d08003 0x2001c0011112 0xa002c011008e 0x4400280010282) (w 0x140878000800b 0x1f94001c0110006 0x24b423f87d4800b 0x1e0018001000a))) (w 0x263c180151921 0x2433d848d10dd 0xc0008007000a 0x2f0022))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h57 h59 h61 h95 h97 h104
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u53 := (R u63 (R u55 (R u23 Z2821 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u39 := (R u63 (R u55 (R u23 Z2826 23) 55) 63)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3998,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z815,Z1790,Z2804⟩,⟨⟨Z302,(R Z4106 u39 39),Z302,Z302⟩,Z1059,(R u104 Z2051 104),Z3333⟩,⟨Z530,(R u82 Z1331 82),Z2250,Z3716⟩,⟨Z658,Z1506,Z2380,Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z859 65) 82),(R u104 (R u98 Z1837 98) 104),(R u57 Z2972 57)⟩,⟨⟨(R Z352 u87 87),Z4124,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u82 Z1121 82),Z2094,Z3464⟩,⟨Z558,Z1395,Z2270,Z3763⟩,⟨Z716,Z1538,(R (R Z2539 u97 97) u121 121),(R Z3935 u53 53)⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z917,(R Z1899 u97 97),Z3111⟩,⟨⟨(R u1 Z421 1),(R Z4142 u51 51),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,(R u98 Z2158 98),Z3572⟩,⟨Z605,Z1427,(R (R Z2325 u111 111) u125 125),Z3849⟩,⟨Z761,(R u95 (R Z1600 u87 87) 95),Z2647,(R Z3956 u53 53)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4074 u53 53),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z998 82),(R u98 Z1948 98),Z3221⟩,⟨⟨Z489,(R Z4163 u56 56),Z489,Z489⟩,Z1267,(R Z2218 u111 111),Z3616⟩,⟨Z632,Z1452,Z2358,Z3896⟩,⟨Z789,(R u34 Z1719 34),(R Z2749 u119 119),(R Z3975 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4005 u51 51),(R u65 Z28 65),(R u65 Z28 65)⟩,Z819,(R Z1795 u97 97),(R u104 Z2901 104)⟩,⟨⟨(R u23 Z317 23),(R (R Z4110 u39 39) u56 56),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1083 18),(R u104 Z2055 104),Z3341⟩,⟨Z541,Z1343,Z2255,Z3724⟩,⟨Z665,Z1510,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z890 18),(R u98 Z1841 98),Z3007⟩,⟨⟨Z380,(R Z4128 u53 53),Z380,Z380⟩,(R u55 (R u23 Z1136 23) 55),(R Z2112 u97 97),Z3489⟩,⟨Z564,Z1401,Z2283,Z3773⟩,⟨Z720,Z1542,(R u34 (R u18 Z2561 18) 34),Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4060 u53 53),(R Z191 u66 66),(R Z191 u66 66)⟩,Z953,Z1905,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4146 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1226,Z2166,Z3579⟩,⟨Z612,Z1432,Z2329,Z3861⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),Z2680,Z3961⟩⟩,⟨⟨⟨Z247,(R Z4079 u39 39),Z247,Z247⟩,(R u82 Z1008 82),(R u104 Z1991 104),(R (R Z3225 u125 125) u128 128)⟩,⟨Z504,(R Z1287 u121 121),(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),Z2363,Z3902⟩,⟨Z793,(R u98 Z1737 98),Z2773,Z3980⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4009 u56 56),Z88,Z88⟩,Z824,(R u34 Z1803 34),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z333,Z4115,Z333,Z333⟩,(R u82 Z1103 82),(R u104 Z2059 104),Z3399⟩,⟨Z545,(R (R Z1364 u31 31) u59 59),Z2259,Z3739⟩,⟨Z670,Z1519,(R (R Z2461 u40 40) u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u53 53),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),Z1881,(R Z3015 u121 121)⟩,⟨⟨(R u104 Z395 104),Z4133,(R u104 Z395 104),(R u104 Z395 104)⟩,(R u55 (R u23 Z1148 23) 55),(R u34 Z2125 34),Z3496⟩,⟨Z590,Z1407,(R (R Z2300 u47 47) u61 61),Z3817⟩,⟨Z724,Z1548,(R u98 (R u82 Z2587 82) 98),Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,Z970,(R Z1929 u40 40),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1230 u87 87),(R (R Z2193 u47 47) u59 59),Z3591⟩,⟨Z616,Z1438,Z2333,Z3868⟩,⟨Z781,(R u95 Z1637 95),Z2691,Z3966⟩⟩,⟨⟨⟨Z281,(R Z4091 u51 51),Z281,Z281⟩,(R u82 Z1012 82),(R u104 Z2040 104),Z3317⟩,⟨Z513,(R u18 Z1305 18),Z2228,Z3639⟩,⟨Z648,(R u95 Z1476 95),Z2368,Z3907⟩,⟨Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2965⟩,⟨⟨(R Z347 u87 87),(R Z4119 u53 53),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1114 82),(R u57 Z2067 57),Z3445⟩,⟨Z551,(R u95 Z1373 95),Z2266,Z3758⟩,⟨Z702,Z1533,Z2488,Z3931⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u82 Z910 82),Z1892,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z406,(R Z4137 u56 56),Z406,Z406⟩,(R u23 Z1187 23),(R u98 Z2151 98),Z3539⟩,⟨Z597,Z1420,Z2311,Z3835⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R Z2642 u119 119) u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z984 18),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z455,(R Z4157 u51 51),Z455,Z455⟩,(R u57 Z1242 57),Z2200,Z3596⟩,⟨Z622,Z1442,Z2345,Z3878⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),Z2732,Z3971⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,(R u23 Z1037 23),(R u104 Z2044 104),Z3325⟩,⟨Z524,(R u82 Z1323 82),Z2233,Z3670⟩,⟨Z653,Z1501,Z2374,(R Z3912 u51 51)⟩,⟨Z808,Z1778,Z2793,(R Z3993 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3999,(R u65 Z24 65),(R u65 Z24 65)⟩,Z816,Z1791,Z2805⟩,⟨⟨Z305,(R Z4107 u39 39),Z305,Z305⟩,(R Z1070 u87 87),(R u104 Z2052 104),Z3335⟩,⟨Z531,(R u82 Z1332 82),Z2252,Z3718⟩,⟨Z659,Z1507,Z2381,Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4038 u39 39),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z862 65) 82),(R u104 (R u98 Z1838 98) 104),Z2991⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1126,Z2097,Z3465⟩,⟨Z559,Z1398,Z2271,Z3764⟩,⟨Z717,Z1539,(R u34 (R u18 Z2551 18) 34),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z186,Z4056,Z186,Z186⟩,(R u23 Z922 23),(R Z1900 u97 97),Z3112⟩,⟨⟨(R u1 Z423 1),(R Z4143 u53 53),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,(R u98 Z2160 98),Z3574⟩,⟨Z607,Z1428,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨(R u95 Z762 95),Z1606,(R (R Z2670 u51 51) u56 56),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4075 u56 56),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z999 82),(R u98 Z1949 98),Z3222⟩,⟨⟨Z492,(R Z4164 u56 56),Z492,Z492⟩,(R Z1283 u121 121),(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z633,Z1455,Z2359,Z3897⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),(R Z3976 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4006 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,Z820,(R Z1796 u97 97),(R u104 Z2904 104)⟩,⟨⟨Z328,(R Z4112 u39 39),Z328,Z328⟩,(R u18 Z1087 18),(R u104 Z2056 104),Z3352⟩,⟨Z542,Z1349,Z2256,Z3733⟩,⟨Z667,Z1513,(R (R Z2458 u47 47) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),Z1852,Z3010⟩,⟨⟨(R u104 Z383 104),(R Z4129 u56 56),(R u104 Z383 104),(R u104 Z383 104)⟩,(R u55 (R u23 Z1139 23) 55),(R (R Z2114 u97 97) u121 121),Z3491⟩,⟨Z565,Z1402,Z2285,Z3774⟩,⟨Z721,Z1545,(R u98 (R u82 Z2577 82) 98),Z3942⟩⟩,⟨⟨⟨Z194,(R Z4061 u56 56),Z194,Z194⟩,Z963,(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,Z2170,Z3582⟩,⟨Z613,Z1433,Z2330,Z3863⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),Z2681,Z3962⟩⟩,⟨⟨⟨Z262,Z4081,Z262,Z262⟩,(R u82 Z1009 82),Z1997,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),Z2223,Z3632⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),Z2364,Z3903⟩,⟨Z794,(R u98 Z1739 98),(R (R Z2776 u53 53) u56 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4010 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z827,(R u34 Z1813 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z335,Z4116,Z335,Z335⟩,(R u82 Z1107 82),(R u104 Z2060 104),Z3412⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2261,Z3741⟩,⟨Z671,Z1520,(R u104 Z2472 104),(R Z3928 u39 39)⟩⟩,⟨⟨⟨Z139,(R Z4046 u56 56),Z139,Z139⟩,(R u82 Z906 82),Z1882,(R Z3016 u121 121)⟩,⟨⟨(R u104 Z398 104),Z4134,(R u104 Z398 104),(R u104 Z398 104)⟩,(R (R u23 Z1150 23) u31 31),(R u34 Z2137 34),Z3509⟩,⟨Z593,Z1412,(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨Z725,Z1552,Z2623,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4067 u39 39),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z972 18),(R u104 (R u98 Z1932 98) 104),Z3177⟩,⟨⟨(R u65 Z447 65),(R (R Z4153 u51 51) u53 53),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1231 u87 87),(R (R Z2195 u47 47) u59 59),Z3593⟩,⟨Z617,Z1439,Z2339,Z3873⟩,⟨Z782,(R u95 Z1638 95),Z2696,Z3967⟩⟩,⟨⟨⟨Z282,(R Z4093 u53 53),Z282,Z282⟩,Z1021,(R u104 Z2041 104),Z3318⟩,⟨Z518,(R u18 Z1306 18),Z2229,Z3641⟩,⟨Z650,(R u95 Z1487 95),Z2369,Z3908⟩,⟨Z804,Z1746,Z2787,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R u57 Z2966 57)⟩,⟨⟨(R Z349 u87 87),(R Z4120 u56 56),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u82 Z1115 82),(R u57 Z2076 57),Z3460⟩,⟨Z554,(R u95 Z1384 95),Z2267,Z3759⟩,⟨Z703,Z1534,(R (R Z2511 u51 51) u53 53),Z3932⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u82 Z912 82),Z1893,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u23 Z1190 23),(R u98 Z2152 98),Z3540⟩,⟨Z599,Z1423,Z2320,Z3837⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4071,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),(R u104 (R u98 Z1942 98) 104),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z459,(R (R Z4158 u53 53) u56 56),Z459,Z459⟩,(R u57 Z1248 57),Z2205,Z3613⟩,⟨Z628,Z1443,Z2355,Z3879⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),Z2733,Z3972⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4103 u39 39),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1048 u53 53),(R u104 Z2045 104),Z3327⟩,⟨Z525,(R u82 Z1325 82),Z2235,Z3671⟩,⟨Z654,Z1502,Z2375,(R Z3913 u53 53)⟩,⟨Z810,Z1780,Z2794,(R Z3994 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1792,(R u104 Z2897 104)⟩,⟨⟨(R u23 Z308 23),(R (R Z4108 u39 39) u51 51),(R u23 Z308 23),(R u23 Z308 23)⟩,(R Z1071 u87 87),(R u104 Z2053 104),Z3337⟩,⟨Z532,Z1337,Z2253,Z3719⟩,⟨Z663,Z1508,Z2435,Z3919⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3003⟩,⟨⟨(R Z377 u40 40),Z4126,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u23 Z1130 23),Z2103,Z3467⟩,⟨Z560,Z1399,Z2275,Z3765⟩,⟨Z718,Z1540,(R u34 (R u18 Z2557 18) 34),Z3938⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,(R u23 Z934 23),(R Z1901 u97 97),Z3113⟩,⟨⟨(R u1 Z426 1),(R Z4144 u53 53),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,(R u98 Z2161 98),Z3575⟩,⟨Z610,Z1429,(R Z2327 u125 125),Z3858⟩,⟨(R u95 Z767 95),(R (R Z1628 u31 31) u64 64),Z2678,Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4077,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z3223⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R Z1285 u121 121),(R Z2220 u123 123),Z3618⟩,⟨Z634,Z1464,Z2361,Z3899⟩,⟨Z791,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),(R Z3977 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4007 u53 53),(R u65 Z31 65),(R u65 Z31 65)⟩,Z821,Z1799,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z330,(R Z4113 u39 39),Z330,Z330⟩,(R u18 Z1089 18),(R u104 Z2057 104),Z3395⟩,⟨Z543,Z1355,Z2257,Z3735⟩,⟨Z668,Z1515,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R (R Z1875 u39 39) u53 53),(R Z3012 u121 121)⟩,⟨⟨(R u104 Z386 104),Z4131,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u55 (R u23 Z1142 23) 55),(R (R Z2115 u97 97) u121 121),Z3493⟩,⟨Z584,Z1403,(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨Z722,Z1546,(R u98 (R u82 Z2583 82) 98),Z3944⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4063,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z964 u87 87),(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1228,Z2174,Z3585⟩,⟨Z614,Z1436,Z2331,Z3864⟩,⟨Z779,(R u95 Z1633 95),Z2682,Z3964⟩⟩,⟨⟨⟨Z275,Z4083,Z275,Z275⟩,(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),Z2224,Z3635⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),Z2365,Z3904⟩,⟨Z795,(R u98 Z1740 98),Z2781,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4013,(R u1 Z90 1),(R u1 Z90 1)⟩,Z828,(R u34 Z1815 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z341,Z4117,Z341,Z341⟩,(R u82 Z1109 82),(R u104 Z2063 104),Z3417⟩,⟨Z547,(R (R Z1367 u31 31) u59 59),Z2262,Z3745⟩,⟨Z690,Z1529,(R u104 Z2476 104),Z3929⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u82 Z907 82),Z1886,Z3071⟩,⟨⟨(R u104 Z399 104),(R Z4135 u51 51),(R u104 Z399 104),(R u104 Z399 104)⟩,Z1182,(R u98 Z2145 98),Z3524⟩,⟨Z594,Z1413,Z2307,Z3830⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1583 95) 127),Z2636,(R Z3949 u39 39)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z982 18),(R u98 Z1936 98),Z3196⟩,⟨⟨(R u65 Z449 65),(R (R Z4154 u51 51) u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3594⟩,⟨Z618,Z1440,Z2341,Z3874⟩,⟨Z783,(R u95 Z1640 95),Z2697,(R Z3969 u39 39)⟩⟩,⟨⟨⟨Z287,(R Z4095 u56 56),Z287,Z287⟩,Z1023,(R u104 Z2042 104),Z3319⟩,⟨Z519,(R u82 Z1316 82),Z2230,Z3644⟩,⟨Z651,(R Z1498 u125 125),Z2370,Z3909⟩,⟨Z805,(R (R Z1769 u39 39) u51 51),Z2788,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R u57 Z2969 57)⟩,⟨⟨(R Z350 u87 87),Z4122,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u82 Z1119 82),Z2086,Z3462⟩,⟨Z556,(R Z1391 u123 123),Z2268,Z3760⟩,⟨Z705,Z1535,(R Z2537 u97 97),Z3933⟩⟩,⟨⟨⟨Z176,(R Z4053 u39 39),Z176,Z176⟩,(R u82 Z914 82),Z1894,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R u98 Z2154 98),Z3543⟩,⟨Z600,Z1424,(R (R Z2323 u111 111) u125 125),Z3840⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1595 95) 127),(R (R Z2645 u119 119) u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,Z995,(R u104 (R u98 Z1943 98) 104),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4160 u53 53),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u57 Z1251 57),Z2211,Z3614⟩,⟨Z630,Z1445,Z2356,Z3881⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3973⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4104 u39 39),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1057,(R u104 Z2046 104),Z3328⟩,⟨Z528,(R u82 Z1328 82),Z2240,Z3697⟩,⟨Z656,Z1503,Z2376,(R Z3914 u56 56)⟩,⟨Z812,Z1781,Z2795,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,(R Z1794 u97 97),Z2898⟩,⟨⟨(R u23 Z314 23),(R (R Z4109 u39 39) u53 53),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1076,(R u104 Z2054 104),Z3339⟩,⟨Z539,Z1341,Z2254,Z3722⟩,⟨Z664,Z1509,Z2448,Z3920⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z3004⟩,⟨⟨(R Z378 u40 40),(R Z4127 u51 51),(R Z378 u40 40),(R Z378 u40 40)⟩,(R u55 (R u23 Z1133 23) 55),(R (R Z2111 u97 97) u121 121),Z3488⟩,⟨Z562,Z1400,Z2276,Z3771⟩,⟨Z719,Z1541,(R u34 (R u18 Z2560 18) 34),Z3939⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4059 u51 51),(R Z190 u66 66),(R Z190 u66 66)⟩,Z952,(R Z1903 u97 97),Z3117⟩,⟨⟨(R u65 Z434 65),(R Z4145 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u98 Z2163 98),Z3578⟩,⟨Z611,Z1430,(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨(R Z772 u111 111),(R (R Z1629 u31 31) u64 64),Z2679,Z3960⟩⟩,⟨⟨⟨Z244,Z4078,Z244,Z244⟩,(R u82 Z1007 82),(R u104 Z1985 104),(R (R Z3224 u125 125) u128 128)⟩,⟨Z498,(R Z1286 u121 121),(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),Z2362,Z3901⟩,⟨Z792,(R u98 Z1736 98),Z2753,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4008 u53 53),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z822,(R u34 Z1802 34),(R u57 Z2922 57)⟩,⟨⟨Z331,Z4114,Z331,Z331⟩,(R u18 Z1094 18),(R u104 Z2058 104),Z3397⟩,⟨Z544,(R (R Z1363 u31 31) u59 59),Z2258,Z3737⟩,⟨Z669,Z1516,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),Z1880,(R Z3013 u121 121)⟩,⟨⟨Z391,Z4132,Z391,Z391⟩,(R u55 (R u23 Z1145 23) 55),(R (R Z2116 u97 97) u121 121),Z3495⟩,⟨Z588,Z1404,(R (R Z2299 u47 47) u61 61),Z3813⟩,⟨Z723,Z1547,(R u98 (R u82 Z2586 82) 98),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z969 u87 87),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1229 u87 87),(R (R Z2191 u47 47) u59 59),Z3589⟩,⟨Z615,Z1437,Z2332,Z3866⟩,⟨Z780,(R u95 Z1634 95),Z2690,Z3965⟩⟩,⟨⟨⟨Z276,Z4085,Z276,Z276⟩,(R u82 Z1011 82),(R u104 Z2039 104),(R Z3229 u128 128)⟩,⟨Z512,(R u18 Z1303 18),Z2227,Z3637⟩,⟨Z646,(R u95 Z1475 95),Z2367,(R Z3906 u39 39)⟩,⟨Z796,(R u98 Z1742 98),Z2782,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4014,(R u1 Z91 1),(R u1 Z91 1)⟩,Z830,(R u104 (R u98 Z1826 98) 104),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z344,(R Z4118 u51 51),Z344,Z344⟩,(R u82 Z1113 82),Z2064,Z3439⟩,⟨Z548,(R u95 Z1372 95),Z2265,Z3756⟩,⟨Z700,Z1532,(R (R Z2484 u111 111) u128 128),Z3930⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4049,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z909 82),Z1887,Z3087⟩,⟨⟨Z400,(R Z4136 u53 53),Z400,Z400⟩,(R u23 Z1184 23),(R u98 Z2148 98),Z3536⟩,⟨Z595,Z1415,Z2309,Z3833⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1586 95) 127),(R (R Z2641 u119 119) u123 123),Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4069,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4156 u51 51),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),Z2198,Z3595⟩,⟨Z621,Z1441,Z2343,Z3875⟩,⟨Z784,(R Z1658 u128 128),Z2699,Z3970⟩⟩,⟨⟨⟨Z288,Z4099,Z288,Z288⟩,(R u23 Z1025 23),(R u104 Z2043 104),Z3321⟩,⟨Z522,(R u82 Z1319 82),Z2232,Z3651⟩,⟨Z652,Z1500,Z2371,Z3911⟩,⟨Z807,Z1777,Z2789,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z840 1) 18),(R u104 (R u98 Z1836 98) 104),(R u57 Z2971 57)⟩,⟨⟨(R Z351 u87 87),Z4123,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u82 Z1120 82),Z2091,Z3463⟩,⟨Z557,Z1394,Z2269,Z3762⟩,⟨Z714,Z1536,(R (R Z2538 u97 97) u121 121),(R Z3934 u51 51)⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u82 (R Z916 u66 66) 82),Z1898,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4141 u51 51),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u98 Z2157 98),Z3559⟩,⟨Z601,Z1426,(R Z2324 u111 111),Z3841⟩,⟨(R u95 Z756 95),(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4073 u51 51),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R u104 (R u98 Z1944 98) 104),Z3220⟩,⟨⟨Z486,(R Z4161 u53 53),Z486,Z486⟩,Z1256,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z631,Z1447,Z2357,Z3895⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3974⟩⟩,⟨⟨⟨Z300,(R Z4105 u39 39),Z300,Z300⟩,Z1058,(R u104 Z2047 104),Z3331⟩,⟨Z529,(R u82 Z1329 82),Z2242,Z3706⟩,⟨Z657,Z1504,Z2377,Z3916⟩,⟨Z814,Z1789,Z2802,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
