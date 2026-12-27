import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1974385) (lf 141838208024582) (lf 141838208024582)) (node (lf 56628540203047) (lf 113259898847256) (lf 56628540203047) (lf 56628540203047)) (lf 4353710854812276670486) (lf 1769687)) (node (node (lf 792713258540826760) (lf 2039929) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686315) (lf 1294366) (lf 11879686315) (lf 11879686315)) (lf 106115288703129) (lf 1810525)) (node (node (lf 10671595675) (lf 974911) (lf 10671595675) (lf 10671595675)) (node (lf 96218677297294) (lf 136351656640566) (lf 96218677297294) (lf 96218677297294)) (lf 532543) (lf 15101264080)) (node (node (lf 35736342749201) (lf 3342697) (lf 35736342749201) (lf 35736342749201)) (node (lf 132504104607913) (lf 136353267253326) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 136355549880488))) (node (node (node (lf 5033385995) (lf 132506722107568) (lf 5033385995) (lf 5033385995)) (node (lf 100067236446375) (lf 131951596797976) (lf 100067236446375) (lf 100067236446375)) (lf 101167352135830) (lf 66526963769431)) (node (node (lf 47830836371463) (lf 136905574121688) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685025453) (lf 131951999451166) (lf 12685025453) (lf 12685025453)) (lf 136902151184537) (lf 6510338127)) (node (node (lf 3468267126628559306766) (lf 1056889) (lf 3468267126628559306766) (lf 3468267126628559306766)) (node (lf 35737416572945) (lf 126456722931776) (lf 35737416572945) (lf 35737416572945)) (lf 516127) (lf 4353927053985891008550)) (node (node (lf 53328528777241) (lf 100065222246416) (lf 53328528777241) (lf 53328528777241)) (node (lf 450611) (lf 136353804124246) (lf 450611) (lf 450611)) (lf 1695886) (lf 925805))) (node (node (node (lf 25840603766799) (lf 8121147495) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524455) (lf 105563585773596) (lf 12416524455) (lf 12416524455)) (lf 35737953558553) (lf 136904298930391)) (node (node (lf 118209782161559) (lf 70376529690684) (lf 118209782161559) (lf 118209782161559)) (node (lf 4058562945784431853582) (lf 131953073193006) (lf 4058562945784431853582) (lf 4058562945784431853582)) (lf 34088216248346) (lf 6375989279)) (node (node (lf 10671538318) (lf 8658034801) (lf 10671538318) (lf 10671538318)) (node (lf 106114751783081) (lf 1753174) (lf 106114751783081) (lf 106114751783081)) (lf 4722659250934311682080) (lf 1908841)) (node (node (lf 53328528744465) (lf 117657408552976) (lf 53328528744465) (lf 53328528744465)) (node (lf 12148170901) (lf 131956831289446) (lf 12148170901) (lf 12148170901)) (lf 62127843434513) (lf 7584211023))) (node (node (node (lf 113811198828687) (lf 974935) (lf 113811198828687) (lf 113811198828687)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (lf 106115288719529) (lf 123159866687640)) (node (node (lf 972878684850667668) (lf 1056879) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (lf 499741) (lf 4722803383716452892704)) (node (node (lf 53328528793629) (lf 8657969217) (lf 53328528793629) (lf 53328528793629)) (node (lf 106114751766673) (lf 2031736) (lf 106114751766673) (lf 106114751766673)) (lf 12953551024) (lf 132506789404841)) (node (node (lf 1482921) (lf 136349106503696) (lf 1482921) (lf 1482921)) (lf 16443220149) (lf 132505178595473) (lf 909359)))) (node (node (node (node (lf 11275468937) (lf 132506789224625) (lf 11275468937) (lf 11275468937)) (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 101717107859607) (lf 14497276054)) (node (node (lf 936845489248256140) (lf 4722911483303528562776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12684992683) (lf 113260301500446) (lf 12684992683) (lf 12684992683)) (lf 136902151184565) (lf 6510321693)) (node (node (lf 103914386186381) (lf 909407) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450033) (lf 1572928) (lf 1450033) (lf 1450033)) (lf 4362592287) (lf 843875)) (node (node (lf 53328528793617) (lf 83572547584016) (lf 53328528793617) (lf 53328528793617)) (node (lf 132504104607889) (lf 123159664394326) (lf 132504104607889) (lf 132504104607889)) (lf 4058707078566841466894) (lf 60480388087850))) (node (node (node (lf 95118293082253) (lf 991349) (lf 95118293082253) (lf 95118293082253)) (node (lf 126455515512999) (lf 136349643374616) (lf 126455515512999) (lf 126455515512999)) (lf 101167352037526) (lf 53332287348761)) (node (node (lf 47832447049751) (lf 136905574121656) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 136350046027806) (lf 15906349229) (lf 15906349229)) (lf 9150418326558640242840) (lf 6510338079)) (node (node (lf 3468267126628559273998) (lf 1056881) (lf 3468267126628559273998) (lf 3468267126628559273998)) (node (lf 62126769446929) (lf 131954281152576) (lf 62126769446929) (lf 62126769446929)) (lf 4228309039) (lf 1900775)) (node (node (lf 53328528777233) (lf 105562780467216) (lf 53328528777233) (lf 53328528777233)) (node (lf 1474739) (lf 126458870415456) (lf 1474739) (lf 1474739)) (lf 1712209) (lf 1941676))) (node (node (node (lf 96217938927759) (lf 8121147479) (lf 96217938927759) (lf 96217938927759)) (node (lf 15637749927) (lf 1277980) (lf 15637749927) (lf 15637749927)) (lf 66524816023607) (lf 123709622509721)) (node (node (lf 118209782210711) (lf 70376529559612) (lf 118209782210711) (lf 118209782210711)) (node (lf 4058562945784431820814) (lf 105565330604086) (lf 4058562945784431820814) (lf 4058562945784431820814)) (lf 1548349) (lf 1843297)) (node (node (lf 87421510402190) (lf 8658034785) (lf 87421510402190) (lf 87421510402190)) (node (lf 106114751783057) (lf 1835104) (lf 106114751783057) (lf 106114751783057)) (lf 106115490054320) (lf 66528037642343)) (node (node (lf 53330676293657) (lf 123154966773776) (lf 53330676293657) (lf 53330676293657)) (node (lf 16443154611) (lf 136354877866086) (lf 16443154611) (lf 16443154611)) (lf 62128917192721) (lf 7584210991))) (node (node (node (lf 95668115996815) (lf 974903) (lf 95668115996815) (lf 95668115996815)) (node (lf 385067) (lf 136349911810076) (lf 385067) (lf 385067)) (lf 106115288719513) (lf 136354006220952)) (node (node (lf 972878684850667656) (lf 1056831) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 96768768688294) (lf 123157516910646) (lf 96768768688294) (lf 96768768688294)) (lf 106115557138589) (lf 123709890961617)) (node (node (lf 18144022437905) (lf 8657838145) (lf 18144022437905) (lf 18144022437905)) (node (lf 132504104607917) (lf 123159127523406) (lf 132504104607917) (lf 132504104607917)) (lf 12953518256) (lf 136905372803241)) (node (node (lf 1482925) (lf 85772107743256) (lf 1482925) (lf 1482925)) (lf 1499191) (lf 132506252353681) (lf 7449927759)))) (node (node (node (node (lf 11275534473) (lf 132506990739632) (lf 11275534473) (lf 11275534473)) (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (lf 100617327796375) (lf 1761430)) (node (node (lf 1237015) (lf 4722911483302723125304) (lf 1237015) (lf 1237015)) (node (lf 11611234445) (lf 123155906297886) (lf 11611234445) (lf 11611234445)) (lf 106115288604825) (lf 15101304989)) (node (node (lf 1302559) (lf 778303) (lf 1302559) (lf 1302559)) (node (lf 62126769446959) (lf 113262583201856) (lf 62126769446959) (lf 62126769446959)) (lf 516151) (lf 4353927054535982596166)) (node (node (lf 53330676293663) (lf 85771570872336) (lf 53330676293663) (lf 53330676293663)) (node (lf 8855234388183685070992) (lf 126458199326806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1704143) (lf 60479716802602))) (node (node (node (lf 1171471) (lf 2007220) (lf 1171471) (lf 1171471)) (node (lf 126456052383911) (lf 86871887822876) (lf 126456052383911) (lf 126456052383911)) (lf 100617260679318) (lf 66526426882073)) (node (node (lf 100615985504407) (lf 136905573990584) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 1425454) (lf 1433647) (lf 1433647)) (lf 34088887402522) (lf 6376054863)) (node (node (lf 10671571094) (lf 1056865) (lf 10671571094) (lf 10671571094)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (lf 4228309023) (lf 15571148966)) (node (node (lf 53330676293661) (lf 1179664) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622771) (lf 131956428636256) (lf 12416622771) (lf 12416622771)) (lf 62128917192783) (lf 925807))) (node (node (node (lf 113810124972175) (lf 8121147447) (lf 113810124972175) (lf 113810124972175)) (node (lf 15637815465) (lf 113260167282716) (lf 15637815465) (lf 15637815465)) (lf 66524279136281) (lf 136904298930329)) (node (node (lf 100066162573463) (lf 70375992688700) (lf 100066162573463) (lf 100066162573463)) (node (lf 4058562945234340462606) (lf 1490998) (lf 4058562945234340462606) (lf 4058562945234340462606)) (lf 4362575901) (lf 4722803383716721393696)) (node (node (lf 18144022470673) (lf 8658034753) (lf 18144022470673) (lf 18144022470673)) (node (lf 132504104607919) (lf 1884262) (lf 132504104607919) (lf 132504104607919)) (lf 106115490054320) (lf 13282196226605859799080)) (node (node (lf 53330676293649) (lf 126453501706256) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685090997) (lf 136355548954736) (lf 12685090997) (lf 12685090997)) (lf 132506252353743) (lf 909415))) (node (node (node (lf 113261375783055) (lf 7986798679) (lf 113261375783055) (lf 113261375783055)) (node (lf 1409195) (lf 100066161770526) (lf 1409195) (lf 1409195)) (lf 136902151184567) (lf 1810587)) (node (node (lf 1269787) (lf 974959) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 126456051843126) (lf 96768768688270) (lf 96768768688270)) (lf 106115557073053) (lf 15101296856)) (node (node (lf 35736342749209) (lf 3326211) (lf 35736342749209) (lf 35736342749209)) (node (lf 132503030833297) (lf 126457662455886) (lf 132503030833297) (lf 132503030833297)) (lf 56630687948871) (lf 131957033582760)) (node (node (lf 12081004712) (lf 86871619387416) (lf 12081004712) (lf 12081004712)) (lf 4353710855362368126998) (lf 131955422773392) (lf 7449927727)))) (node (node (node (node (lf 2885902347) (lf 132506990543024) (lf 2885902347) (lf 2885902347)) (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 101167352135846) (lf 1777753)) (node (node (lf 47830836371475) (lf 136904835801273) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218155) (lf 126454441230366) (lf 15906218155) (lf 15906218155)) (lf 136902151184553) (lf 6510338135)) (node (node (lf 2287540397372235497486) (lf 576525630872207422) (lf 2287540397372235497486) (lf 2287540397372235497486)) (node (lf 62125695688721) (lf 123158187999296) (lf 62125695688721) (lf 62125695688721)) (lf 516143) (lf 4353927054535982596134)) (node (node (lf 35736342732825) (lf 86871082516496) (lf 35736342732825) (lf 35736342732825)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (lf 13960339598) (lf 1941613))) (node (node (node (lf 17043571204107) (lf 991351) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879653543) (lf 100066027552796) (lf 11879653543) (lf 11879653543)) (lf 1515577) (lf 66526963769369)) (node (node (lf 118208171548823) (lf 136904768684216) (lf 118208171548823) (lf 118208171548823)) (node (lf 4058562945784431853606) (lf 126455514972206) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 34088887336986) (lf 6376054815)) (node (node (lf 10671571086) (lf 1056833) (lf 10671571086) (lf 10671571086)) (node (lf 97318524526737) (lf 1687630) (lf 97318524526737) (lf 97318524526737)) (lf 4722659250934311747616) (lf 1892518)) (node (node (lf 35736342700049) (lf 113259361976336) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058227) (lf 136354475212896) (lf 12685058227) (lf 12685058227)) (lf 53331750412305) (lf 7584211047))) (node (node (node (lf 113811198713999) (lf 974951) (lf 113811198713999) (lf 113811198713999)) (node (lf 15637881001) (lf 123155772080156) (lf 15637881001) (lf 15637881001)) (lf 106115288719541) (lf 136354476007638)) (node (node (lf 1253401) (lf 1056887) (lf 1253401) (lf 1253401)) (node (lf 97318524477583) (lf 113261912113206) (lf 97318524477583) (lf 97318524477583)) (lf 532541) (lf 4722803383716721328160)) (node (node (lf 35736342749213) (lf 8657969249) (lf 35736342749213) (lf 35736342749213)) (node (lf 132503030849681) (lf 1966192) (lf 132503030849681) (lf 132503030849681)) (lf 12953551032) (lf 136905372803303)) (node (node (lf 1417385) (lf 131951059927056) (lf 1417385) (lf 1417385)) (lf 16443187381) (lf 123709085573265) (lf 909391))) (node (node (node (lf 114910844559503) (lf 7986667575) (lf 114910844559503) (lf 114910844559503)) (node (lf 1425579) (lf 105563719991326) (lf 1425579) (lf 1425579)) (lf 136901614297241) (lf 1802394)) (node (node (lf 2080612379) (lf 974943) (lf 2080612379) (lf 2080612379)) (node (lf 96768768655502) (lf 131953610063926) (lf 96768768655502) (lf 96768768655502)) (lf 103915929829532) (lf 15101296848)) (node (node (lf 53328528793625) (lf 3350935) (lf 53328528793625) (lf 53328528793625)) (node (lf 106114751733905) (lf 131955220676686) (lf 106114751733905) (lf 106114751733905)) (lf 7047028807) (lf 136355080093864)) (node (node (lf 1368103) (lf 1245208) (lf 1368103) (lf 1368103)) (lf 4353710855362368028694) (lf 4353854988144777674774) (lf 7449731119)))))
set_option maxRecDepth 65536 in
private def p2400953 : Prog := (q (q (q (q (q (q (q (q (w 0xbde0f781f105b9 0xbe617881f3055d 0xbe40f781fd0561 0xbee04081c885f3) (w 0xbf6178817304e9 0x6e217fc09303c1 0x7d4178430182d6 0x87c160430383da)) (q (w 0x85415c43058426 0x2c215cc30505d2 0x18413940b18136 0x74c112427380ca) (w 0x19409b814e860b 0x21c0e64307849a 0xc2e017804c8613 0x56a0a8c14102a1))) (q (q (w 0x69c168430d81c2 0x3340ac41a785a6 0xb1c08982ee861f 0x33403e43118576) (w 0x83c166431381a2 0xacc10a82cc862b 0x93412482ee862f 0xabc0eb82b08633)) (q (w 0xc6e06d8158855f 0xc7615081af05a1 0xb82151c1f70545 0x81218fc2ab0362) (w 0x7e4158432183be 0x26c09742b183da 0x3a4096412f8272 0xc960f582048647)))) (q (q (q (w 0x8d2193c09b0169 0x82c119423583d2 0x286050809c8653 0x552195c07f01fd) (w 0x1e4070832d827e 0x20405a432f80ee 0xcce089829e8663 0xcd6161811305b1)) (q (w 0xcde16981a9059d 0xce612282430661 0xcee08a80e901f9 0xa4219ec0190559) (w 0x3dc106433f8272 0x2c207bc229045e 0x5a4006833d018e 0x5dc0ba826d05ae))) (q (q (w 0x8a6122824302ca 0x5921a0c01902d1 0x3d40ac434382ea 0x6b4168434582b6) (w 0x83c1234347859e 0x95612a814e8693 0xd2e0e9818f0449 0x7121a6c0df02b5)) (q (w 0x68c0da41c583a2 0x87610e8246836b 0x41a1a7c10f02b5 0x2140e643518116) (w 0x72c17f81ce86a7 0xd5617c824685ff 0x88a1abc09303b9 0x9460e9821104a2))))) (q (q (q (q (w 0x8b21acc24b048d 0x50c183435b823a 0xd760a28100860f 0x91a1a5c2530695) (w 0x974000435f843e 0x51c097400184be 0x976108834a825f 0x54212fc1f5048d)) (q (w 0x9c0004151826e 0x562000c04b0052 0xac0254027827a 0xd2e10582508053) (w 0x56c0ab80a901c9 0xd8e10c824686c3 0x8ba1b2c217048d 0x38c0ac422f823a))) (q (q (w 0xda6032814e86cf 0x6da1b5c0e302b5 0x4740aa416d82da 0xdb6020804c836f) (w 0x43408580ed01d5 0x436094815a81db 0x4a60fd81f1055d 0x104157c015009d)) (q (w 0xdc608e815686df 0x72a1b9c0ab02b1 0x834115437583ae 0xde607c822a86ef) (w 0x8ca1bdc0eb020d 0xb402842338346 0xdfe0fb82b686fb 0x3021c0c0d70179)))) (q (q (q (w 0x56a050c0bf0142 0x55a05fc0df024a 0x9a060c13b0242 0x4ec0ab402781b2) (w 0x49604d81e28243 0xb4a0f1c32b039d 0x5420d5c2a10356 0x1fc08040cb8196)) (q (w 0x6ac1a083368203 0x73c04980888657 0xcc0d340898396 0x22416a43838356) (w 0xe0c15a8339070b 0xcf404d800d0656 0xcdc0d381850356 0x69c0b48336834f))) (q (q (w 0x2440758108834f 0x6ae076808b00f2 0x1e403b808f0659 0x9aa195c1070116) (w 0x9ae163829f00c6 0x46c19bc1450569 0xcf60a282b28673 0x22e02880190115)) (q (w 0xce60a083390585 0xcf21c1c0330309 0xe0c19b433d8282 0xe26009826c870f) (w 0x8aa1c5c12702b5 0xe36106835786ae 0x5dc0b3c01702cd 0xe4608e8106871f)))))) (q (q (q (q (q (w 0xb421c9c3390071 0x67402743958706 0xb62027c187037a 0x56c08e827f031a) (w 0x64009817d01aa 0xe540c381c1009e 0x13e0a482a1066e 0x3e40cec0a900f9)) (q (w 0x474116815702b6 0x6240c68284872f 0xa2c0c582ee831b 0xe0c174418d831a) (w 0x63c14142858556 0x63c13e428385c6 0xa141418383054a 0x61c0278397031a))) (q (q (w 0x56a027c3370292 0xa16068827d8232 0x5041618337009e 0x63414182e8809f) (w 0xa0e0198182831b 0x13e0a3804f0559 0xec02880130005 0xb408580830672)) (q (w 0xe19c8187067a 0xe4c08480f100f9 0x3340688187005a 0xc15a833902b6) (w 0x13c0a28147055a 0xee0a482a08007 0xd0416740038006 0x99c03a82a4809f)))) (q (q (q (w 0xfc097414584e6 0x2c60fc80b0825f 0xab2114c229034d 0x7fc0944267802e) (w 0x5160a2826a8253 0xca20a8c24f02a1 0x92c11a426b8492 0xa60d78028846b)) (q (w 0x32a0b6c25702d9 0x9241a440cb84b2 0x8ce126823284af 0x212cc2530371) (w 0x8540f14001835e 0xa60a68028835f 0x4920a6c1a902d9 0x85c12f412583f2))) (q (q (w 0x9940b7829482db 0x2ec053809c82df 0x46408b807c814f 0x5060a082c28353) (w 0x3aa0f1c0ef0211 0xd140a0421581de 0x9ce08e815a84bf 0x2ec102808703be)) (q (w 0x1f419b80a30156 0x5040ac814104be 0x77e0a0833704fa 0x77c12fc1470559) (w 0x28e051815883bf 0x50214ac08706ad 0x732171c33704e6 0x8ec18241cd83c2))))) (q (q (q (q (w 0x5020f0c0030482 0xcdc0d480bb0146 0x3bc0a940a38282 0xcdc051810706f6) (w 0x78415540a38282 0xa9c0ef82a905c6 0x52419b80a3010e 0x50205dc141069e)) (q (w 0x97413f414982b6 0x6a616b82d505b2 0xb4c0be819b0381 0x22c0d480510026) (w 0x21c0878339070e 0x40c0ef82e30106 0x2ec19b80a30292 0x28e10582328117))) (q (q (w 0x142045c08b04bd 0x21c0e640bb8026 0x90411d82228207 0x47416c41498006) (w 0xdea0cdc3370282 0x6fc16941a980f2 0x4e411a81a10346 0x34c100834102fa)) (q (w 0x66c03e81210526 0x504066803b01a2 0x97a066c08b04be 0x1420bec08b0626) (w 0x5f408b810b016e 0x97c045803b066e 0x57402740b78282 0x9040bf825f0076)))) (q (q (q (w 0xc12280b7004a 0xcdc12f808705aa 0x13e0e982d48007 0x2dc019800305a1) (w 0x522001c03b066e 0x33402780cd0416 0x5040688003039a 0x22c10080cd0442)) (q (w 0x21c0e7400384be 0x50406a82d68077 0xe001808b04be 0x712027c1a30299) (w 0x70c092408b82ba 0x3a410d80fc816f 0x1ac0348262819b 0x1ae001835880d3))) (q (q (w 0x91a068c0030259 0x4c1c040fd8006 0x5740fd8162824b 0x1ae0f6806a825b) (w 0x53a061c0c302a1 0x4dc0a0c24f0006 0x53609e807c8293 0x3420a7c02506b9)) (q (w 0xc19140d18272 0x5f6062815082c7 0x71c0e4815f03a9 0x4e609c816282bf) (w 0xda20bdc17b037d 0x2c011417f84b6 0x66e00183648017 0xd4a0b6c00302d9))))))) (q (q (q (q (q (q (w 0x3d40834097812e 0x9408541a381de 0x2d605a804b00fe 0x4740eb80d506a1) (w 0x706089828e837f 0xbea0e2c1f906c5 0x7b416f415d82ba 0x92c17641c783ee)) (q (w 0x736042837a8393 0xba2005c0dd0015 0x57206ec219041e 0x70414d415d843e) (w 0x85c10c82e48383 0x75602c829083a7 0xaf2055c0ab0409 0x5ba0efc21b042e))) (q (q (w 0x3920b7c1b9036a 0xb5a03dc07900f6 0x63c17040e583e6 0x1c413241e18502) (w 0xe2a034c06904f6 0x464186421981be 0x8ce0d1837a843f 0x2c20a9c0d902a5)) (q (w 0x54a058c011018e 0x4ec03e4153827a 0x8d60a9813b82ae 0xa4a11dc11d06c1) (w 0x8ec11a812f825e 0x474056835106ea 0x3ac07783708477 0xb6211dc23b0483)))) (q (q (q (w 0x8ec0fc814704ae 0x96e10b806a8477 0xbd20d1c1a302ad 0x73212dc2f304b6) (w 0xc0410441cd80f2 0x1e402f837b0126 0x82611d811901c2 0x2de13b81e9016d)) (q (w 0xbf405b8011064d 0xd341c6825b04b2 0x82417c805f028e 0xdec03f80ad039a) (w 0x2de11d811900f2 0x4402580250355 0xdec049822f04f2 0x4640e68079015a))) (q (q (w 0x4640a3834d030e 0x17c11d80b7031e 0x83c10b82f28127 0x91a0c7c247016f) (w 0x23c0aa41ab83f2 0xa82083c10706a2 0x8540ab40938126 0x76419241e986a2)) (q (w 0x536060814c83b3 0xdc2104c06304d9 0x5340ab421581f2 0x24c13f812f029b) (w 0x4405a412f839a 0xdac131401180c6 0x3e40db40118022 0x2c4173406380f6))))) (q (q (q (q (w 0x254086407b84e2 0x2d60608377029a 0xcb2086c38d06f5 0x53603c807701be) (w 0xa220dbc0eb06a1 0x26c10b806b0022 0x7e40498147050e 0x2c413a4011825e)) (q (w 0x87403d40b185e2 0x23c058810b0062 0x4fc0fc815501c2 0x63a03dc07900ee) (w 0x4bc0fc8147016a 0x1ec0f440b18022 0x440978147015a 0xdc40c740118162))) (q (q (w 0x5341a881b701de 0x51c05680b10022 0x46150812f03f2 0x51c0fc82570515) (w 0x4408e811b0126 0x1ee06e81aa8023 0xc008838306ea 0x56c07081b68127)) (q (w 0x5940b740b18242 0xd6c11581870406 0x6dc077815501e6 0x2b4058832b065e) (w 0x46c001818e8237 0x7e405680b100d2 0x5cc14c40938126 0x2c60dc81b504ca)))) (q (q (q (w 0xc05680b706a9 0x4841b081cd021a 0x83208dc093015a 0x2c40c3822d00c6) (w 0x24c08d8069015a 0x1a603480b080c7 0x1a40c382830319 0x46c00881b300c6)) (q (w 0x86409d40638126 0x73411a406982a6 0xb64105825105aa 0xe0c168818b00d2) (w 0x18c13f836b05ae 0xcc0cc40698022 0x4fc07c81e3045a 0xce1b8815b01b2))) (q (q (w 0x4cc14980a305b1 0x18c034803302ae 0xe2019c1b30022 0xe0c07580f1032e) (w 0xe605a802d0212 0x42414980e701a1 0xb401c804d007a 0xce00881b30066)) (q (w 0xe606d80ab02b1 0x95a002c0050041 0xc03d40218006 0x1a609e831a80c7) (w 0xe0c019811d00c5 0xbc13f40118022 0x18e00181308067 0x6fa03dc1ad0259)))))) (q (q (q (q (q (w 0x7ec0ae409383b6 0x2ae08e83768147 0x5fa058c0030199 0x37c13e40b58286) (w 0x1e404a80aa819b 0x3e4049822a812b 0x1ea049c11d01de 0x7ec16f407b82e2)) (q (w 0x3f2055c2f705e2 0xc1a440d18606 0x3541a2807c81b3 0xc3a06fc21f055a) (w 0x2dc06840e7827a 0x3ae10880fc81a3 0x342010c2b10041 0x8616c80210076))) (q (q (w 0xb3a06cc1f901b1 0x36416c40ef8686 0x7dc16e40d9855a 0xc841b980de81e3) (w 0x36406a80ad050a 0x8606c803b0042 0x1200dc01b02d1 0xe22002c0bd014a)) (q (w 0xb4203ac2c300ea 0x2960c381890306 0xa3205ec1d5053d 0x2f605e806d00ca) (w 0x36616180650541 0xb5206fc1f50591 0xb54075811b83ea 0x3c60fa80f081d7)))) (q (q (q (w 0xb72036c06d0525 0xb7a090c2a70362 0xb3a096c2a90362 0xd2a097c2a10362) (w 0xf40234131830e 0x9b4012805b001a 0xa8413f8169033e 0x9140b28177030a)) (q (w 0x592023c1a70326 0xc740d380470376 0x602023c31d0302 0x484096831f0262) (w 0x602023c31d008e 0x69c18e805b8322 0xd1c1148047808e 0x69a023c0470706))) (q (q (w 0xd1c023c0470686 0xe0c023812e8243 0x5941a340478242 0xe0c0b2812e8243) (w 0x5d409741218242 0xbfa096c121034e 0x11c09681a700b6 0x90c12280ae825b)) (q (w 0x4b6096831c815f 0x2ba097c3470706 0x9b403f80c70136 0x73c1a082d7055a) (w 0x4840d3817702ea 0x11e023812f025a 0x2c204bc0970399 0xd40c240af821e))))) (q (q (q (q (w 0x31e0d38193008e 0x602090c19105b1 0x9a2063c31d018e 0x8a406340cb8196) (w 0x9419d8032825b 0x91416c8185056a 0x11e0638047047e 0xd1c023805b034d)) (q (w 0x31e1238047825a 0x4b6124824b05e9 0xb0a08ac115035d 0x30c103412f80ba) (w 0x4c6070838a8187 0x3f2099c1f70589 0x15c15240fd808e 0x2f605e82c7052e))) (q (q (w 0x9b209dc1f705b5 0x1dc0ec405580aa 0x1260238048827b 0xb8209fc24d0391) (w 0x11c025414383ee 0x51e02381b88097 0xd7a0a6c04704ad 0x11c0cd4153808e)) (q (w 0x55e023825882ab 0x1aa0acc04706c5 0x11c0b6406b808e 0x5b602381c482bb) (w 0x82008c0470021 0x11c0754021808e 0x11e02380d081d7 0x1f2068c24f0585)))) (q (q (q (w 0x28c16741238246 0xb5415a83430386 0x5be0c080a385a2 0xdd40b781910145) (w 0xdd40f440a3855a 0x28c08e813102df 0x3dc0e1808a8147 0x60416882cf05aa)) (q (w 0x22e1a18239046e 0x56a07bc0d504e5 0x3540538205044e 0x4c404580f7011a) (w 0xe4192408b8146 0x28c06a808b03ae 0x22e09381228073 0x57a046c24b05ad))) (q (q (w 0x6940de40a380fe 0x3de08e810c814f 0x18a091c16b02ad 0x4d40b14063807a) (w 0x4d60c082d08263 0x820abc179040d 0x3d41bc415f8492 0x43410a829481eb)) (q (w 0x5ce10d80fc82e3 0x434115807903b9 0x5fe0fc80fc80f3 0xb5a0c1c165059d) (w 0x21c0b8418b86ea 0x5c60108087823a 0x5c40c6c23306e1 0xd820b8c021023a)))))))) (q (q (q (q (q (q (q (w 0x3da042c11d010a 0x214083835701f2 0x592042c105023a 0x5a40428345003e) (w 0x6740ad401f8042 0x2141b8801f019a 0x63200fc021023a 0x7e00f8021023a)) (q (w 0x8408e82410211 0x23c1b0401f803e 0x5dc0b2408582b6 0x5c400f82ce811f) (w 0x33612582de803f 0x7c066808f027d 0x4640418084811f 0x20e08c808f0352))) (q (q (w 0xd5a00fc12d003d 0x1e2042c11d042a 0x3dc042839101e6 0x4741b0803b023a) (w 0x7e0478083003e 0x60a03cc1170345 0x5ba041c31902ea 0x20c0104085823a)) (q (w 0x7c10f801f010a 0xd0c18c4083859e 0xb3c0ad811d0042 0x7e00f808301aa) (w 0x3aa010c03901a1 0x7f4198403984a6 0x1603b80048107 0x1203bc14b0105)))) (q (q (q (w 0xccc14e4005819e 0x2160af82d88107 0xb42047c24905b1 0x7c094808d02b2) (w 0x3d403c82950322 0x2a403e80f906b6 0x2141b8811d02b6 0x4740ad80950006)) (q (w 0x44169401f810a 0x4600f808d055a 0xa1407981dd0455 0x4401d811d021a) (w 0x21200fc0850722 0x46008801f010e 0xdc200fc2730109 0x36c070807d0126))) (q (q (w 0x460088085003e 0xbd200fc0830555 0x1e615f82cb0226 0x20e16581ef0591) (w 0x15615080550525 0xb0a042c0bf00f9 0x9b202bc29300ae 0x48a043c2c300c2)) (q (w 0x5f416140938312 0x934169409585ae 0x2fe057815a8153 0x23404780210151) (w 0xa82046c0c70043 0x4dc0b1405780ae 0x2a60108172811f 0x51a063c02101f9))))) (q (q (q (q (w 0x8411240cd8042 0x3460108222819f 0x54a06dc0210461 0x840aa40e18042) (w 0x3ce010815881d7 0x5b207ac02102b9 0x8402340f78042 0x86010817e808f)) (q (w 0xb6207cc1f505d5 0xb3c08a81f10316 0x4160fc82ac81fb 0x23206dc1e701b5) (w 0xaf400181f503be 0x41e0f58156811b 0xb0c149806704fd 0x33e0e880ce80cf))) (q (q (w 0xb4a06cc0d905a5 0x31416141098412 0x1d603a82d2818b 0xb0a086c1f1057d) (w 0x4dc19f406d80da 0x45e0068168822b 0x9fa084c1090541 0xad208cc2a1025e)) (q (w 0x31a08ec2a10052 0x61c06741238266 0x4a618180c6819f 0xac00181010141) (w 0xc070410181d2 0x2ce00180b281c3 0x122025c0030095 0xc07f40498006)))) (q (q (q (w 0x4b6001825481ff 0x2097c0030299 0xc07940018006 0x3de00180f681e7) (w 0x3f209fc003064d 0x86c01040038006 0x51e0fb80c681fb 0xaca0a5c0b7018d)) (q (w 0x31a065c2bf0196 0x64137414d83a6 0x1c413640198026 0x244045812a82a7) (w 0x34c002815b068a 0x54c16180130022 0x282002c073006e 0x7dc00280710032))) (q (q (w 0x1f2002c05f0542 0x4f40954013824e 0x1a41b583450026 0x4e008803701c6) (w 0x7fc009836f05bd 0x8a009c2ad03e6 0x5415781790086 0xbe416e80e306ce)) (q (w 0xab40fe81ff0026 0x1600281048027 0x9401580530541 0x26403f835d00c6) (w 0xad40e780e90436 0x6405c81ce8033 0x53c0c2401981f6 0x6416881cf00fe)))))) (q (q (q (q (q (w 0x6610d80e9013e 0x6415a803b013d 0x7dc07782d68033 0x64c01a402383da) (w 0x47201ac1850302 0x940c282d101da 0x27201bc2a10096 0x15403082c301ce)) (q (w 0x2e41a082a1006e 0x27c167801704da 0xb3c08b82cf02d2 0x10e0fd80c6806f) (w 0xde00c82d5006e 0xdc029c21705a9 0x4dc09640198032 0x15603f80b2806f))) (q (q (w 0xad410d8005018d 0x2a415a40058022 0xb4c002827e80bf 0x4407e82b4800b) (w 0x18e056810480c3 0x140c0812f0241 0x7ec00182d480d3 0xb3c0c2802500d2)) (q (w 0x9fc00882b50682 0x12001c061055a 0xe0018011006a 0x602002c193014d) (w 0x21201ac0030326 0x9e00180c1004e 0xa4c150805905a5 0xd40848035004e)))) (q (q (q (w 0xf409c8292804f 0xc2c00882b506da 0xe0018027005e 0x31a013c0a10559) (w 0xc06c4035838e 0x174002827e80b3 0x16400182c30542 0x67a002c00300ae)) (q (w 0xbc0338059834a 0xad2017c003009a 0xe0c16182930262 0xc017803d0082) (w 0x1cc019836c805f 0xbc00182d30586 0x1b4169404d800a 0x140178003009a))) (q (q (w 0x71c09282ac8007 0x16167801903fe 0x31a00cc0870541 0xd04002402f862a) (w 0x4e01980c70026 0x4c1c1821b0569 0x44407f401386da 0xb5401280330102)) (q (w 0x22415680510436 0x5615a8341002a 0xb0c00a800500bd 0x792002c3830026) (w 0x31a003c0070012 0x84c063400981ba 0x1e00380488027 0x3fa00ac0950559))))) (q (q (q (q (w 0x25c081403380fe 0x1360fa82f28093 0xafa02ec083018d 0x13e15b828f009e) (w 0x186166808f0581 0xb840f080310149 0x5940bc801a8063 0x30a034c03b0037)) (q (w 0x1b6105813701b6 0x1c60c080cf0395 0x5c06b800b020d 0xc4168400b82f2) (w 0xada00bc2e10312 0x5ec0434031821a 0xfc135806080fb 0xab201fc1410382))) (q (q (w 0x4bc16c40618076 0x7dc00b80d08103 0x8f418481d10416 0x5e0fc82ad0286) (w 0x5c1bf8113060d 0x5e04081430276 0xba004c0030011 0xb4200bc0170266)) (q (w 0x44c038402f81e6 0x1a2038c20f056a 0x1241584069808a 0x24c036404980d2) (w 0x12403882d10622 0xdc00b82d90102 0x7b416b403785b2 0xde04080370093)))) (q (q (q (w 0x5e400481670209 0xdc0228145002e 0xbb40f68008802f 0xb0c01b8065002e) (w 0x5e18b81228013 0x18201bc20f05b1 0x15a034c08103f2 0x1c6022807d034a)) (q (w 0x6840d28115007d 0x23a01fc0690012 0xfc15a819f007a 0x5e034801700d2) (w 0x5c0b080ef0011 0x2c40358078802f 0x5e00b82fe807b 0xb4401582b90079))) (q (q (w 0x1c403482b50006 0x31a004c009002e 0x52a00bc0b7009a 0x2400b403d8012) (w 0xe60048039002f 0x2401c80f505d5 0x3c40ba806c8073 0xe40048017007a)) (q (w 0x5c181803c802f 0x37c01e40178012 0xc0a00bc009002e 0x3e402b81a500fa) (w 0x240228065007a 0xdd4004c2c3002e 0x5601d8014802f 0x28c0854017802e))))))) (q (q (q (q (q (w 0x12c000802504c2 0x5c07582d48003 0xad201cc05f002f 0xf6054803b8022) (w 0xfe11e81010209 0xa616880290075 0x3401e803f0075 0x12a014c02905a2)) (q (w 0xa40c28025022e 0xb6c0f882ec8053 0x7dc01482ce8077 0x12401e4029807a) (w 0x56c0698108807b 0x4407082b4807f 0x414025c00305a2 0x2bc01f404d8052))) (q (q (w 0xad40158045009a 0xa400182d10022 0xab406a80be807f 0xac02580ef03fe) (w 0xc1688011056a 0xa601f803d0052 0xe12015c0f5054d 0xab4006809b00ee)) (q (w 0xa84008834102d2 0x51c16740298052 0x72014c21b0052 0xd04156401d815a) (w 0xfe1c782ac807b 0xab2022c0bb0559 0x2b400d404b80ea 0x2e00582ac8037)))) (q (q (q (w 0x3dc001c00305a1 0x4401482b4809b 0xb0a014c05d0023 0xfc00c405d8022) (w 0xfe02480a88033 0x1440128033004d 0x1a012c0110096 0x46c0544007801e)) (q (w 0x4419a8024801f 0xf40a140258436 0x3ec0a4801f0226 0x17400880090152) (w 0xa8a00fc0a903f2 0x18c0a280bd0016 0xfc00f8063004a 0x8c00880090152))) (q (q (w 0xdd4007400b8152 0x4a2005c03f0016 0x2c15a400f80a6 0x3c011c061003f) (w 0x2c00880ca801f 0x5141338168804b 0xce005808c804f 0xae00880090055)) (q (w 0x43c0c380010269 0x3406680070192 0x54405a81c302d6 0x46c133826d026e) (w 0xa840c1816900a6 0x4416182d305aa 0xac110820102c2 0x584077801f001e))))) (q (q (q (q (w 0x6011803d001e 0x4401e8019004d 0x1e01080018002 0xdd4019400f806e) (w 0xb2410b80288033 0xb5c000817d0022 0x1fc006813e803f 0x407281cf02d2)) (q (w 0x4026801f803e 0x7a00dc0010036 0x6a00cc00f0032 0x74c003401b8706) (w 0x7c1ba80190036 0x6000804d001e 0x4414e80310071 0xa82003c0010016))) (q (q (w 0x4400081c7002e 0x140274007800e 0x1c000800b004a 0x40058031005e) (w 0x141c18006800b 0x3e0168044800b 0x40e38005005d 0x2c1c182ba800b)) (q (w 0x4002803b005e 0x534023805b000e 0xad2002c0010156 0x2c0088005002a) (w 0x240ca80a6800b 0x36415080570232 0xd2003c0050022 0x400182d90426)))) (q (q (q (w 0x18416a4015800a 0xdf4006801d00f6 0xc136806f04fe 0x3402a4003859e) (w 0x3c1be80c50216 0x162006c11f005a 0x9fc03982d30082 0x1c0018015001a)) (q (w 0xad416b8001038e 0x1400882c30016 0xc00a800d00ce 0xb0c16b81c7000e) (w 0x2c0088005056a 0x14c02140038002 0x1600082cf05aa 0x7fc15080130729))) (w 0xdd4030800905b2 0xc15a82cf000a 0x8800b0002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400953 : (runProg 5 (evenMask 217) (s2400953,get4 s2400953 0) p2400953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h80 h95 h97 h109 h125 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have u62 := (R (R u97 Z4102 97) u126 126)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2859,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z935,Z3928,Z935,Z935⟩,(R Z1367 u155 155),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩,⟨⟨(R Z400 u80 80),Z3071,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u82 Z1103 82),(R u97 Z3968 97),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1432,Z2329⟩,⟨⟨(R u109 Z648 109),(R u63 Z3243 63),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4048,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u63 (R u29 Z1557 29) 63),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨Z785,Z3800,Z785,Z785⟩,⟨Z1226,Z4112,Z1226,Z1226⟩,Z1958,(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z2910 u119 119) u128 128),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z964 u67 67) u81 81),Z3936,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R (R Z1390 u95 95) u123 123),Z2229⟩,⟨⟨Z530,(R (R Z3118 u123 123) u128 128),Z530,Z530⟩,⟨(R u82 Z1113 82),Z3977,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1439,(R u63 Z2390 63)⟩,⟨⟨(R Z748 u143 143),(R u63 (R u62 Z3265 62) 63),(R Z748 u143 143),(R Z748 u143 143)⟩,⟨Z1199,Z4073,Z1199,Z1199⟩,(R u63 (R u29 Z1569 29) 63),(R Z2620 u179 179)⟩,⟨⟨Z790,Z3901,Z790,Z790⟩,⟨(R u57 (R u29 Z1248 29) 57),Z4122,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨⟨Z308,(R u63 Z3023 63),Z308,Z308⟩,⟨(R u82 Z998 82),Z3946,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1400,Z2255⟩,⟨⟨Z548,(R (R u62 (R Z3199 u61 61) 62) u190 190),Z548,Z548⟩,⟨(R Z1153 u151 151),Z4030,(R Z1153 u151 151),(R Z1153 u151 151)⟩,(R (R (R u29 Z1473 29) u61 61) u157 157),(R u63 Z2402 63)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 Z3269 63),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1213,(R u97 Z4082 97),Z1213,Z1213⟩,(R Z1630 u160 160),Z2647⟩,⟨⟨Z795,Z3907,Z795,Z795⟩,⟨(R u82 Z1322 82),Z4154,(R u82 Z1322 82),(R u82 Z1322 82)⟩,Z2021,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z346,(R u63 (R u57 Z3030 57) 63),Z346,Z346⟩,⟨Z1023,Z3957,Z1023,Z1023⟩,Z1425,(R (R Z2271 u100 100) u106 106)⟩,⟨⟨(R Z614 u80 80),(R u63 Z3234 63),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1167,Z4039,Z1167,Z1167⟩,(R u62 (R u29 Z1510 29) 62),(R Z2460 u176 176)⟩,⟨⟨Z781,(R u63 Z3273 63),Z781,Z781⟩,⟨Z1222,(R u97 Z4100 97),Z1222,Z1222⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2680⟩,⟨⟨(R u82 Z907 82),Z3916,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u82 Z1332 82),Z2047,(R u63 (R u53 Z2821 53) 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z2904,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z948,Z3929,Z948,Z948⟩,Z1375,(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,⟨⟨(R Z403 u80 80),(R Z3092 u188 188),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z1107 82),Z3969,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1433,(R u62 Z2345 62)⟩,⟨⟨Z705,(R u63 Z3244 63),Z705,Z705⟩,⟨Z1182,(R u97 Z4066 97),Z1182,Z1182⟩,(R u63 Z1563 63),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,⟨Z1228,Z4115,Z1228,Z1228⟩,(R Z1983 u167 167),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z287,(R u62 (R u57 Z2966 57) 62),Z287,Z287⟩,⟨(R (R Z966 u67 67) u81 81),Z3938,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R (R Z1392 u95 95) u123 123),Z2230⟩,⟨⟨Z531,(R (R Z3119 u123 123) u128 128),Z531,Z531⟩,⟨(R u82 Z1120 82),Z3979,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1444,(R u63 Z2392 63)⟩,⟨⟨(R Z749 u143 143),(R u63 (R u62 Z3266 62) 63),(R Z749 u143 143),(R Z749 u143 143)⟩,⟨Z1202,Z4075,Z1202,Z1202⟩,(R u63 Z1571 63),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),Z4135,(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121)⟩,Z2011,(R (R (R (R Z2804 u102 102) u114 114) u117 117) u126 126)⟩⟩,⟨⟨⟨Z334,(R u63 Z3024 63),Z334,Z334⟩,⟨(R u82 Z1000 82),(R u97 Z3948 97),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1401,Z2256⟩,⟨⟨Z557,(R (R u62 (R Z3200 u61 61) 62) u190 190),Z557,Z557⟩,⟨(R Z1154 u151 151),Z4035,(R Z1154 u151 151),(R Z1154 u151 151)⟩,Z1500,Z2435⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u63 Z3270 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1216,(R u97 Z4086 97),Z1216,Z1216⟩,(R (R Z1653 u80 80) u95 95),Z2652⟩,⟨⟨Z796,Z3909,Z796,Z796⟩,⟨(R u82 Z1323 82),Z4156,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2031,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u63 (R u57 Z3031 57) 63),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z3959,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z1426,(R (R Z2273 u100 100) u106 106)⟩,⟨⟨(R Z616 u80 80),(R u63 Z3236 63),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z4041,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1538,Z2472⟩,⟨⟨Z782,(R u63 Z3274 63),Z782,Z782⟩,⟨Z1223,Z4105,Z1223,Z1223⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2691⟩,⟨⟨(R u82 Z910 82),Z3918,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1341,Z2057,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z2907 u119 119) u128 128),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z952,Z3931,Z952,Z952⟩,Z1381,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩,⟨⟨Z512,(R Z3096 u188 188),Z512,Z512⟩,⟨(R u82 Z1108 82),Z3972,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z1437,(R u109 Z2359 109)⟩,⟨⟨Z724,(R u63 Z3246 63),Z724,Z724⟩,⟨Z1191,Z4067,Z1191,Z1191⟩,(R u63 (R u29 Z1566 29) 63),(R Z2615 u179 179)⟩,⟨⟨Z787,Z3896,Z787,Z787⟩,⟨Z1231,Z4118,Z1231,Z1231⟩,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩,⟨⟨⟨Z300,(R (R (R (R Z3016 u106 106) u114 114) u121 121) u126 126),Z300,Z300⟩,⟨(R (R Z967 u67 67) u81 81),Z3940,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,(R (R Z1393 u95 95) u123 123),Z2233⟩,⟨⟨Z544,(R (R Z3120 u123 123) u128 128),Z544,Z544⟩,⟨Z1129,(R u97 Z4021 97),Z1129,Z1129⟩,(R (R (R u29 Z1470 29) u61 61) u157 157),(R u63 Z2399 63)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 (R u62 Z3267 62) 63),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1210,Z4077,Z1210,Z1210⟩,(R u63 Z1572 63),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z793,(R u97 Z3905 97),Z793,Z793⟩,⟨(R u82 Z1316 82),Z4137,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z2019,(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨⟨Z335,(R u63 Z3025 63),Z335,Z335⟩,⟨(R u82 Z1009 82),Z3949,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1404,Z2268⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R u62 (R Z3201 u61 61) 62) u190 190),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1155 u151 151),(R u97 Z4037 97),(R Z1155 u151 151),(R Z1155 u151 151)⟩,(R u29 Z1503 29),(R Z2458 u176 176)⟩,⟨⟨Z779,(R u63 Z3271 63),Z779,Z779⟩,⟨Z1217,(R u97 Z4092 97),Z1217,Z1217⟩,(R (R Z1654 u95 95) u128 128),(R Z2673 u50 50)⟩,⟨⟨Z797,Z3912,Z797,Z797⟩,⟨(R u82 Z1325 82),Z4163,(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z2045,(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u63 Z3035 63),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),Z3964,(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,Z1427,(R u125 (R u109 Z2312 109) 125)⟩,⟨⟨Z618,(R u63 Z3241 63),Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z4044,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,Z1540,(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨Z783,Z3327,Z783,Z783⟩,⟨Z1224,Z4108,Z1224,Z1224⟩,Z1763,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3919,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R Z1364 u155 155),(R (R Z2060 u100 100) u102 102),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R (R Z2909 u119 119) u128 128),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z961,Z3934,Z961,Z961⟩,(R (R Z1389 u95 95) u123 123),Z2223⟩,⟨⟨Z525,Z3117,Z525,Z525⟩,⟨(R u82 Z1109 82),Z3975,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1438,(R u63 Z2388 63)⟩,⟨⟨(R Z745 u143 143),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z745 u143 143),(R Z745 u143 143)⟩,⟨Z1192,Z4070,Z1192,Z1192⟩,(R u63 (R u29 Z1568 29) 63),(R Z2616 u179 179)⟩,⟨⟨Z789,Z3897,Z789,Z789⟩,⟨Z1235,Z4120,Z1235,Z1235⟩,(R (R (R Z2008 u101 101) u111 111) u119 119),Z2753⟩⟩,⟨⟨⟨Z302,(R u63 (R u57 Z3019 57) 63),Z302,Z302⟩,⟨(R u82 Z997 82),Z3944,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1394,Z2242⟩,⟨⟨Z545,(R (R Z3122 u123 123) u128 128),Z545,Z545⟩,⟨(R Z1151 u151 151),Z4028,(R Z1151 u151 151),(R Z1151 u151 151)⟩,(R (R (R u29 Z1471 29) u61 61) u157 157),(R u63 Z2401 63)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 (R u62 Z3268 62) 63),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1211,(R u97 Z4080 97),Z1211,Z1211⟩,(R Z1629 u160 160),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z794,Z3906,Z794,Z794⟩,⟨(R u82 Z1319 82),Z4139,(R u82 Z1319 82),(R u82 Z1319 82)⟩,Z2020,(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z336,(R u63 (R u57 Z3029 57) 63),Z336,Z336⟩,⟨(R u82 Z1011 82),Z3952,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1421,(R (R Z2270 u100 100) u106 106)⟩,⟨⟨Z565,(R u63 Z3233 63),Z565,Z565⟩,⟨Z1161,Z4038,Z1161,Z1161⟩,(R u62 (R u29 Z1504 29) 62),(R Z2459 u176 176)⟩,⟨⟨Z780,(R u63 Z3272 63),Z780,Z780⟩,⟨Z1218,(R u97 Z4096 97),Z1218,Z1218⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2678⟩,⟨⟨(R u82 Z906 82),Z3914,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u82 Z1329 82),Z2046,(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨⟨Z389,(R u63 Z3037 63),Z389,Z389⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),Z3966,(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,Z1430,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111)⟩,⟨⟨(R u29 Z621 29),(R u63 Z3242 63),(R u29 Z621 29),(R u29 Z621 29)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4046,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R (R Z1551 u93 93) u126 126),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨Z784,Z3613,Z784,Z784⟩,⟨Z1225,Z4110,Z1225,Z1225⟩,(R u34 Z1802 34),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z917,(R u97 Z3927 97),Z917,Z917⟩,(R Z1366 u155 155),(R Z2195 u171 171),(R u63 Z2826 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400953 ok2400953)
