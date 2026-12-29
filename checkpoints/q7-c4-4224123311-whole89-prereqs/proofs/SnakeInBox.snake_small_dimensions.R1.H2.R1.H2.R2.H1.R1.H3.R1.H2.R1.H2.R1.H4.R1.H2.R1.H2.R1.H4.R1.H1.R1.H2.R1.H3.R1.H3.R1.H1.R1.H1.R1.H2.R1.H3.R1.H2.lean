import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 155655) (lf 6241755211) (lf 66528305946681) (lf 11677679662)) (node (lf 1400995) (lf 16443416787) (lf 3408183) (lf 15436636262)) (node (lf 132503030849681) (lf 14832803997) (lf 3309933) (lf 132503030849681)) (node (lf 1581121) (lf 9150634525732254580904) (lf 10201374744) (lf 1581121))) (node (node (lf 1695889) (lf 12322920488879407095878) (lf 2007261) (lf 123157516910646)) (node (lf 56628540203047) (lf 118761685926086) (lf 3547567) (lf 131955220676686)) (node (lf 98968060313746) (lf 123709890961617) (lf 3342709) (lf 98968060313746)) (node (lf 1728707) (lf 1080994217999302828) (lf 1278042) (lf 1728707))) (node (node (lf 954862087250813074) (lf 123709085573325) (lf 8657838145) (lf 1876026)) (node (lf 15637881001) (lf 136903762043093) (lf 3490135) (lf 868442)) (node (lf 66524279136281) (lf 1908965) (lf 83572547584016) (lf 66524279136281)) (node (lf 56630687948871) (lf 62129722695761) (lf 12886237248) (lf 56630687948871))) (node (node (lf 18925436946) (lf 1728595) (lf 3227941) (lf 131954281152576)) (node (lf 11879702695) (lf 8265118743802991411352) (lf 3342691) (lf 16108003440)) (node (lf 136901614182553) (lf 127008761233574) (lf 131951059927056) (lf 136901614182553)) (node (lf 7047094345) (lf 64329148555347) (lf 15436374118) (lf 7047094345)))) (node (node (node (lf 1204363) (lf 7315628109) (lf 13872528070710125068344) (lf 126455514972206)) (node (lf 1384611) (lf 14564368533) (lf 3522871) (lf 16107724912)) (node (lf 106114751733905) (lf 6510338127) (lf 3441009) (lf 106114751733905)) (node (lf 12953518256) (lf 13355938164705535475786) (lf 131951596797976) (lf 12953518256))) (node (node (lf 13892968587) (lf 1712209) (lf 1056879) (lf 12214681654)) (node (lf 100617059377319) (lf 53332287348809) (lf 3260741) (lf 123159664394326)) (node (lf 16443154581) (lf 15101264080) (lf 3449251) (lf 16443154581)) (node (lf 1679555) (lf 7584210991) (lf 15436316774) (lf 1679555))) (node (node (lf 1761433) (lf 132506252353743) (lf 3293443) (lf 933946)) (node (lf 94569476931722) (lf 123709622509721) (lf 3391835) (lf 15033213024)) (node (lf 136901614297269) (lf 61029942616103) (lf 100065222246416) (lf 136901614297269)) (node (lf 98530627489893313900199942) (lf 111225898279995991999184944) (lf 1597603) (lf 98530627489893313900199942))) (node (node (lf 1802397) (lf 63228026216531) (lf 3162407) (lf 13826023502)) (node (lf 35737416622097) (lf 6241869899) (lf 3457383) (lf 16644874360)) (node (lf 9150449853405299277976) (lf 66528037642313) (lf 10200834072) (lf 9150449853405299277976)) (node (lf 14564270279) (lf 1666395641519685682) (lf 16107462768) (lf 14564270279)))) (node (node (node (lf 1597587) (lf 14832771277) (lf 136905641107641) (lf 136351119769646)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3277117) (lf 16644595832)) (node (lf 7084346957107568115856) (lf 1843297) (lf 3539313) (lf 7084346957107568115856)) (node (lf 12953518256) (lf 1941613) (lf 1335452) (lf 12953518256))) (node (node (lf 417811) (lf 62128917192783) (lf 909375) (lf 12885426234)) (node (lf 819750800968704162) (lf 66526426882073) (lf 3408207) (lf 14362165334)) (node (lf 1396149973103861810) (lf 106993846205060452603936802) (lf 3416479) (lf 1396149973103861810)) (node (lf 1876169) (lf 7449927759) (lf 16644276344) (lf 1876169))) (node (node (lf 14429905043) (lf 123709085556881) (lf 3482023) (lf 113262583201856)) (node (lf 129754184655018) (lf 136904298930389) (lf 3318163) (lf 131956428636256)) (node (lf 136901614297257) (lf 13208364209916567371846) (lf 13087408144) (lf 136901614297257)) (node (lf 127008023109831) (lf 132507057856689) (lf 14362632278) (lf 127008023109831))) (node (node (lf 53328528744465) (lf 117661972979906) (lf 3359023) (lf 1597530)) (node (lf 106114751783085) (lf 53332555817045) (lf 3309929) (lf 136354877866086)) (node (lf 2588730) (lf 136905372803303) (lf 10201022488) (lf 2588730)) (node (lf 15638143177) (lf 1675403390463279188) (lf 16644333688) (lf 15638143177)))) (node (node (node (lf 1400971) (lf 61028331806795) (lf 136905573990584) (lf 13087719478)) (node (lf 1876149) (lf 1540282755513507910) (lf 3440961) (lf 13825253454)) (node (lf 63225878470707) (lf 106390194929471084095537232) (lf 3506547) (lf 63225878470707)) (node (lf 680003) (lf 16175177933) (lf 12886179904) (lf 680003))) (node (node (lf 1728659) (lf 53331750395921) (lf 8658034785) (lf 14362001466)) (node (lf 12416524455) (lf 53332287234073) (lf 3359063) (lf 15033172058)) (node (lf 101167352135846) (lf 860261) (lf 3441023) (lf 101167352135846)) (node (lf 1026937276964864194) (lf 62129856913489) (lf 12215148598) (lf 1026937276964864194))) (node (node (lf 48932092911641) (lf 132505178546321) (lf 3375385) (lf 12885729344)) (node (lf 91277957943850287122169894) (lf 123709622395033) (lf 3490145) (lf 15436914790)) (node (lf 136901614280857) (lf 127558852821190) (lf 123154966773776) (lf 136901614280857)) (node (lf 1646665) (lf 132506990739632) (lf 15033720928) (lf 1646665))) (node (node (lf 352291) (lf 7852433491) (lf 3506479) (lf 1876035)) (node (lf 97318524493969) (lf 123709890928797) (lf 3457387) (lf 16107061360)) (node (lf 4362592303) (lf 136904835915945) (lf 113259898847256) (lf 4362592303)) (node (lf 58829979623499) (lf 1117027413064843444) (lf 11677491246) (lf 58829979623499))))) (node (node (node (node (lf 548871) (lf 7315497035) (lf 66527500640313) (lf 123156980039726)) (node (lf 1466531) (lf 14295916693) (lf 3424567) (lf 868419)) (node (lf 106114751766673) (lf 14832738461) (lf 3342701) (lf 106114751766673)) (node (lf 4362543153) (lf 9150666052578913616040) (lf 15369175064) (lf 4362543153))) (node (node (lf 13892968593) (lf 12322920488879339946054) (lf 1941725) (lf 12214640694)) (node (lf 56628003266567) (lf 1777753) (lf 3178821) (lf 13825359950)) (node (lf 16443154611) (lf 123709823844560) (lf 3252619) (lf 16443154611)) (node (lf 1859779) (lf 7584211051) (lf 15033663584) (lf 1859779))) (node (node (lf 1253523) (lf 132505178595533) (lf 3162371) (lf 15435874362)) (node (lf 1400875) (lf 119311441764505) (lf 3539287) (lf 16107044954)) (node (lf 66524816023577) (lf 1941733) (lf 10470162448) (lf 66524816023577)) (node (lf 47834057990151) (lf 62129722695729) (lf 548899) (lf 47834057990151))) (node (node (lf 1286292) (lf 50033618231379) (lf 3260709) (lf 12885835840)) (node (lf 11745452199) (lf 9150562459341049888920) (lf 3359079) (lf 933989)) (node (lf 7084382990303170461848) (lf 1908841) (lf 9664610320) (lf 7084382990303170461848)) (node (lf 7047159881) (lf 64329148424243) (lf 868387) (lf 7047159881)))) (node (node (node (lf 1335435) (lf 761933) (lf 13872528070709319761976) (lf 11677810734)) (node (lf 1417379) (lf 16443482325) (lf 3277113) (lf 933955)) (node (lf 132504104607913) (lf 6376087639) (lf 3457393) (lf 132504104607913)) (node (lf 1581240) (lf 13355938164705535475754) (lf 10201481240) (lf 1581240))) (node (node (lf 1695919) (lf 53331750412365) (lf 1056863) (lf 131953610063926)) (node (lf 127005338443943) (lf 66526963769431) (lf 3293509) (lf 14362124374)) (node (lf 1499191) (lf 123709823844560) (lf 3539321) (lf 1499191)) (node (lf 1745091) (lf 7449960551) (lf 1278058) (lf 1745091))) (node (node (lf 14429905049) (lf 123709085573265) (lf 3326211) (lf 16643981370)) (node (lf 95668988559498) (lf 136903762043081) (lf 3473755) (lf 15369764960)) (node (lf 106115288719529) (lf 57731273252903) (lf 9664151568) (lf 106115288719529)) (node (lf 118211393167559) (lf 111225898279995991998988336) (lf 13825064995) (lf 118211393167559))) (node (node (lf 14765236372) (lf 50033618214931) (lf 3211559) (lf 14362001475)) (node (lf 62126769446959) (lf 6107586635) (lf 3506535) (lf 15435907174)) (node (lf 3959840811) (lf 13282160193960349040712) (lf 10939990040) (lf 3959840811)) (node (lf 15638012103) (lf 1666395090623021106) (lf 933923) (lf 15638012103)))) (node (node (node (lf 106663500726410) (lf 15906513101) (lf 136904835801273) (lf 12214288438)) (node (lf 1876137) (lf 1761367) (lf 3309885) (lf 117661569302606)) (node (lf 8855234388183685070992) (lf 53332555800657) (lf 3359091) (lf 8855234388183685070992)) (node (lf 1597507) (lf 62129722712141) (lf 11678220334) (lf 1597507))) (node (node (lf 679955) (lf 53331750412305) (lf 778303) (lf 548922)) (node (lf 1035923583082487970) (lf 66526963769429) (lf 3440975) (lf 131955757547606)) (node (lf 1396149973103861798) (lf 125359560868002) (lf 3359103) (lf 1396149973103861798)) (node (lf 1745101) (lf 7449927727) (lf 11677319203) (lf 1745101))) (node (node (lf 1761463) (lf 132505178579089) (lf 3514795) (lf 117660629778496)) (node (lf 1433647) (lf 123709622493337) (lf 3375457) (lf 15033319520)) (node (lf 136901614297241) (lf 13208364209916567371814) (lf 113259361976336) (lf 136901614297241)) (node (lf 963883583378350274) (lf 132507057660081) (lf 737315) (lf 963883583378350274))) (node (node (lf 53330676293657) (lf 116562394103954) (lf 3408175) (lf 15033172035)) (node (lf 97318524526737) (lf 53332555817037) (lf 3342697) (lf 16107044970)) (node (lf 2588736) (lf 132506789404873) (lf 105563317338136) (lf 2588736)) (node (lf 1663051) (lf 1675405039932047444) (lf 100067235512366) (lf 1663051)))) (node (node (node (lf 1663115) (lf 61028197556295) (lf 136904768684216) (lf 113261912113206)) (node (lf 1026919682631073954) (lf 1540282755446358086) (lf 3473729) (lf 15369617486)) (node (lf 63225610002451) (lf 106390194929471084095537184) (lf 3228021) (lf 63225610002451)) (node (lf 811075) (lf 16175177901) (lf 1597596) (lf 811075))) (node (node (lf 86321931657363) (lf 62128917192777) (lf 8658034753) (lf 737338)) (node (lf 15637749927) (lf 66526963769369) (lf 3408215) (lf 827482)) (node (lf 1515577) (lf 893029) (lf 3473791) (lf 1515577)) (node (lf 1630279) (lf 62129856913457) (lf 475171) (lf 1630279))) (node (node (lf 10330573028833030774792) (lf 132506252353681) (lf 3162395) (lf 15369502784)) (node (lf 11142328850567662002218) (lf 136904298930329) (lf 3514795) (lf 868453)) (node (lf 106115288604825) (lf 127558852821158) (lf 15369109520) (lf 106115288604825)) (node (lf 5436416071) (lf 132506990543024) (lf 1335397) (lf 5436416071))) (node (node (lf 417827) (lf 6241853525) (lf 3522863) (lf 1597541)) (node (lf 132503030849705) (lf 15101305037) (lf 3506539) (lf 136355548954736)) (node (lf 4228341815) (lf 136905372803273) (lf 117657945423896) (lf 4228341815)) (node (lf 58829979639883) (lf 2039929) (lf 13087653934) (lf 58829979639883))))) (node (node (node (node (lf 548883) (lf 6241787981) (lf 13872528070710125199448) (lf 11677769774)) (node (lf 1859747) (lf 14832836821) (lf 3473719) (lf 1597546)) (node (lf 132504104607917) (lf 6510338139) (lf 3285391) (lf 132504104607917)) (node (lf 4362543137) (lf 59930565173323) (lf 126454038577176) (lf 4362543137))) (node (node (lf 1433739) (lf 14027448519) (lf 16443613405) (lf 15369420854)) (node (lf 10846928735012479320070) (lf 53332287348821) (lf 3195205) (lf 136353267253326)) (node (lf 12416622741) (lf 15101296856) (lf 3375481) (lf 12416622741)) (node (lf 11953940565911115726914) (lf 7584211047) (lf 1278053) (lf 11953940565911115726914))) (node (node (lf 12282175635) (lf 123709085573321) (lf 3187075) (lf 868410)) (node (lf 58827831894059) (lf 123709622509769) (lf 3211609) (lf 933978)) (node (lf 1405189058262908952) (lf 2007269) (lf 10939924496) (lf 1405189058262908952)) (node (lf 56630151012359) (lf 62129454063665) (lf 1597475) (lf 56630151012359))) (node (node (lf 14765236372) (lf 63227757764691) (lf 3309861) (lf 136352327729216)) (node (lf 96768768688294) (lf 9150593986187708924056) (lf 3408231) (lf 1876082)) (node (lf 9150449853405433594024) (lf 66528037642343) (lf 136349106503696) (lf 9150449853405433594024)) (node (lf 7047028745) (lf 1666395641519816786) (lf 1335402) (lf 7047028745)))) (node (node (node (lf 1597579) (lf 14832738507) (lf 136905641238745) (lf 131953073193006)) (node (lf 1482915) (lf 14832803989) (lf 3326265) (lf 1597554)) (node (lf 132503030800529) (lf 6376087631) (lf 3482023) (lf 132503030800529)) (node (lf 1581232) (lf 13355938164705535279146) (lf 136349643374616) (lf 1581232))) (node (node (lf 113261375783050) (lf 44535523155985) (lf 1056831) (lf 12214747190)) (node (lf 127005875314855) (lf 53332287348761) (lf 3342661) (lf 15369683030)) (node (lf 31339772796967) (lf 1859683) (lf 3187075) (lf 31339772796967)) (node (lf 1679561) (lf 7449960527) (lf 16107405424) (lf 1679561))) (node (node (lf 1499283) (lf 132505178595473) (lf 3350935) (lf 12885450816)) (node (lf 15906218155) (lf 119311441666201) (lf 3490139) (lf 126458870415456)) (node (lf 106115288719513) (lf 61029808365639) (lf 105562780467216) (lf 106115288719513)) (node (lf 127007486189767) (lf 111225898279995991730552880) (lf 13825761358) (lf 127007486189767))) (node (node (lf 14765236372) (lf 63228026183699) (lf 3162411) (lf 14362894422)) (node (lf 62125695688721) (lf 12765570287955625001034) (lf 3211625) (lf 131956831289446)) (node (lf 483371) (lf 13282196222757368004680) (lf 95667712540696) (lf 483371)) (node (lf 14564335817) (lf 2007157) (lf 1335410) (lf 14564335817)))) (node (node (node (lf 4765048839) (lf 15906611405) (lf 136905574121688) (lf 105565330604086)) (node (lf 1482925) (lf 12617996333166656897094) (lf 3350935) (lf 13825163342)) (node (lf 1466419) (lf 53332555800609) (lf 3391859) (lf 1466419)) (node (lf 581699) (lf 1639370194860933196) (lf 12215091254) (lf 581699))) (node (node (lf 1220755) (lf 62127843434513) (lf 1720445433782452286) (lf 1597498)) (node (lf 1035927981128999074) (lf 53332287332377) (lf 3457359) (lf 14362230870)) (node (lf 1396149973036711974) (lf 1876069) (lf 3383707) (lf 1396149973036711974)) (node (lf 1876173) (lf 7449731119) (lf 11678277678) (lf 1876173))) (node (node (lf 117659959230610) (lf 132506252353737) (lf 3547567) (lf 12885639232)) (node (lf 26941189349415) (lf 136903762026649) (lf 3440993) (lf 136354475212896)) (node (lf 106115288703129) (lf 13208364209916567142438) (lf 117657408552976) (lf 106115288703129)) (node (lf 1035941177416278210) (lf 132506789224625) (lf 1335386) (lf 1035941177416278210))) (node (node (lf 53330676293649) (lf 1744981) (lf 3440943) (lf 15033983072)) (node (lf 132503030849709) (lf 1567303803656110156) (lf 3391851) (lf 933994)) (node (lf 4362592315) (lf 132506789404841) (lf 10201096216) (lf 4362592315)) (node (lf 50033081294923) (lf 16712114389) (lf 11677417518) (lf 50033081294923)))) (node (node (node (lf 1187979) (lf 100949364644900102929465414) (lf 1121530463204868280) (lf 117659958689846)) (node (lf 1368103) (lf 14564384967) (lf 3506497) (lf 126457662455886)) (node (lf 63225878437907) (lf 106390194929471084095471648) (lf 3277173) (lf 63225878437907)) (node (lf 1630403) (lf 132507057627309) (lf 13825704014) (lf 1630403))) (node (node (lf 99516339626131) (lf 53331750363153) (lf 8657969249) (lf 15033172026)) (node (lf 12416589993) (lf 103972048106303450790821912) (lf 3424599) (lf 1876058)) (node (lf 35737953558553) (lf 958565) (lf 3506559) (lf 35737953558553)) (node (lf 47834058006599) (lf 62129856716849) (lf 1335354) (lf 47834058006599))) (node (node (lf 972878684850651272) (lf 8265082710607389065360) (lf 3178789) (lf 126456722931776)) (node (lf 11142328850567662002214) (lf 136903761928345) (lf 3539297) (lf 1876074)) (node (lf 136902151184553) (lf 1044962122311188646) (lf 126453501706256) (lf 136902151184553)) (node (lf 5973286983) (lf 132506722107568) (lf 1876131) (lf 5973286983))) (node (node (lf 811043) (lf 7852499029) (lf 3195187) (lf 1876163)) (node (lf 106114751783057) (lf 123709890863261) (lf 3539307) (lf 16643981426)) (node (lf 4228341807) (lf 136905372803241) (lf 10201284632) (lf 4228341807)) (node (lf 112163810721930) (lf 66528306077785) (lf 113261375242286) (lf 112163810721930))))) (node (node (node (node (lf 1161964990027153414) (lf 7315529805) (lf 13872528070710125199416) (lf 15369355310)) (node (lf 19596607522) (lf 16443449557) (lf 3506487) (lf 16107044931)) (node (lf 132503030833297) (lf 6510338135) (lf 3375473) (lf 132503030833297)) (node (lf 96718788228421268019740704) (lf 59930564976683) (lf 10201415704) (lf 96718788228421268019740704))) (node (node (lf 1695883) (lf 114363102478534) (lf 16376496348) (lf 126456051843126)) (node (lf 10847144907794593103878) (lf 48934106603545) (lf 3227973) (lf 14362034262)) (node (lf 16443187381) (lf 15101296848) (lf 3424633) (lf 16443187381)) (node (lf 1646787) (lf 7584211023) (lf 1876124) (lf 1646787))) (node (node (lf 1499289) (lf 132505178595529) (lf 3252619) (lf 16107044922)) (node (lf 1342104577880973346) (lf 136904298930391) (lf 3359067) (lf 16643981402)) (node (lf 106115288719541) (lf 1892455) (lf 95667175669776) (lf 106115288719541)) (node (lf 56630687883271) (lf 111225898279995991999184976) (lf 1335363) (lf 56630687883271))) (node (node (lf 14765236372) (lf 63228026200147) (lf 3326245) (lf 13825065027)) (node (lf 1450033) (lf 6241869907) (lf 3424615) (lf 16643981413)) (node (lf 9150418326558640242840) (lf 62129454243913) (lf 10470227992) (lf 9150418326558640242840)) (node (lf 14027399367) (lf 1666395641519816754) (lf 16107044899) (lf 14027399367)))) (node (node (node (lf 1335443) (lf 15906480331) (lf 136905641238713) (lf 11677876270)) (node (lf 1417385) (lf 16443416725) (lf 3244349) (lf 16643981379)) (node (lf 132504104607889) (lf 6376054863) (lf 3506545) (lf 132504104607889)) (node (lf 12953518256) (lf 13355938164155175485482) (lf 1277987) (lf 12953518256))) (node (node (lf 1204243) (lf 53331750412361) (lf 909407) (lf 136351656640566)) (node (lf 127005875364007) (lf 48934106505241) (lf 3211591) (lf 126458199326806)) (node (lf 11437260579666835947558) (lf 63229100089443) (lf 3219847) (lf 11437260579666835947558)) (node (lf 1745097) (lf 7449960495) (lf 1278066) (lf 1745097))) (node (node (lf 1761427) (lf 132506252353741) (lf 3449251) (lf 13087801408)) (node (lf 15906250925) (lf 136903762043033) (lf 3244381) (lf 15033253984)) (node (lf 136902151184567) (lf 61029808365607) (lf 9664225296) (lf 136902151184567)) (node (lf 127008023060679) (lf 132507057856721) (lf 14362001443) (lf 127008023060679))) (node (node (lf 35736342700049) (lf 118211795902611) (lf 3309867) (lf 737347)) (node (lf 62126769446929) (lf 1810525) (lf 3228009) (lf 15435972710)) (node (lf 3959840811) (lf 13282196226605860028488) (lf 100065759117336) (lf 3959840811)) (node (lf 15638077641) (lf 66528306159701) (lf 16643981347) (lf 15638077641)))) (node (node (node (lf 109962438246537) (lf 1695823) (lf 136905574121656) (lf 12214362166)) (node (lf 1876141) (lf 1540282755513507922) (lf 3375425) (lf 123159127523406)) (node (lf 32439284424723) (lf 53332287299617) (lf 3424627) (lf 32439284424723)) (node (lf 614467) (lf 1639371844329701452) (lf 1278010) (lf 614467))) (node (node (lf 1466515) (lf 62128917192781) (lf 8658034801) (lf 13825065018)) (node (lf 11879653543) (lf 66526963769417) (lf 3490127) (lf 136353804124246)) (node (lf 12416639143) (lf 827491) (lf 3408255) (lf 12416639143)) (node (lf 1876181) (lf 1974385) (lf 12214255651) (lf 1876181))) (node (node (lf 1253401) (lf 123709085524113) (lf 3383707) (lf 123158187999296)) (node (lf 61026184060967) (lf 136904298930377) (lf 3473761) (lf 15435874405)) (node (lf 136902151184565) (lf 13208364209366475784230) (lf 9664413712) (lf 136902151184565)) (node (lf 1035945575462789314) (lf 132506990739664) (lf 15033172003) (lf 1035945575462789314))) (node (node (lf 319523) (lf 6241820755) (lf 3457327) (lf 827459)) (node (lf 106114751783081) (lf 15101305045) (lf 3441003) (lf 16643981418)) (node (lf 4362592311) (lf 136904835915977) (lf 13087473688) (lf 4362592311)) (node (lf 58829174317131) (lf 16712114357) (lf 105564793733166) (lf 58829174317131)))) (node (node (node (lf 1433745) (lf 12322920488879407095882) (lf 2007277) (lf 12214550582)) (node (lf 30239724199943) (lf 14430134471) (lf 3522881) (lf 13825294414)) (node (lf 11289668611578869858322) (lf 106390194929471083827036192) (lf 3309941) (lf 11289668611578869858322)) (node (lf 1663171) (lf 15906480301) (lf 14362574934) (lf 1663171))) (node (node (lf 99516339658901) (lf 62128917192721) (lf 8657969217) (lf 827450)) (node (lf 15637815465) (lf 123709622509781) (lf 3473751) (lf 15435874394)) (node (lf 66524816023607) (lf 1876195) (lf 3539327) (lf 66524816023607)) (node (lf 56630151028807) (lf 70926084186217) (lf 12885426211) (lf 56630151028807))) (node (node (lf 6107389971) (lf 8855378520966094717072) (lf 3195173) (lf 12885770304)) (node (lf 11142328850567594852390) (lf 9150593986187843240136) (lf 3162467) (lf 16107044965)) (node (lf 136902151184537) (lf 127558852591782) (lf 9664544784) (lf 136902151184537)) (node (lf 7047028807) (lf 1085497268139327664) (lf 15435874339) (lf 7047028807))) (node (node (lf 1368227) (lf 14832804051) (lf 3359031) (lf 15435874371)) (node (lf 132504104607919) (lf 15101304989) (lf 3244397) (lf 132504104607919)) (node (lf 4228309039) (lf 8855486620552901755048) (lf 123155503644696) (lf 4228309039)) (node (lf 1679437) (lf 66528306077753) (lf 117659421818926) (lf 1679437))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17da37fc33b0729 0x1532380c0ed01de 0x1c06380854701d6 0x8c41d383090439) (w 0xe941d3869c8e07 0x6540cd83508e0b 0x1dc03e83528e0f 0x1c2e0f681b88e13)) (q (w 0x1822386c7010799 0x1832387c6ed0752 0x1c3e38783a50766 0x11d2271c53509c5) (w 0x1c4e27387118a52 0x162238ac2bb0b09 0x1c5e37d86d10576 0x1b3224fc455093d))) (q (q (w 0x149a38ac6f10e2a 0x1c6e24c87198a52 0x142238ec187080e 0x61a38fc5270a52) (w 0xb340dc472181de 0x11c629a8470859b 0x1c8e0bc81770be5 0x149c392c52909a9)) (q (w 0x1c9e2048527863e 0x10d2394c3650809 0x149222bc4570a66 0x14d4269472b8a6a) (w 0x1cbe29a85328e5b 0xc7c398c43509a6 0x138e27185248e67 0x1cd6376823f0ab9)))) (q (q (q (w 0x21c25584d108c9 0x1ce61788737834a 0xd5c39dc45109d1 0x1cbe39785248e7b) (w 0x1cfe39483a5086a 0xe0a395c72b08fd 0x14d428347418176 0x119404347438a66)) (q (w 0x1d1629184fe88cb 0x1d1e043839508c2 0x6941ca8745094d 0x111c2478170872b) (w 0x3620b8c08708c2 0x11c428344478142 0x123e075818688c3 0x10d23a2c23f0b59))) (q (q (w 0x1c418f47498a7a 0x5f42fb474b847e 0x5d40bb86128e9b 0xe8c1d586ec8e9f) (w 0xc1418386a68ea3 0x1aa418586b88ea7 0xd9438647538ea6 0x1d5606280da8e1b)) (q (w 0x1d5e0bc81750be9 0xc7c201c4030799 0x125c2698507030e 0xf7410983d88eb3) (w 0x1d76057835a8eb7 0x17dc30a865d06e2 0x26a3afc6650cc2 0x924194476182aa))))) (q (q (q (q (w 0x1d9602485fe8ec7 0x1d9e02380490c39 0x1da633685d10025 0xac30d476b804a) (w 0x94009476d8be6 0x1dbe2f986190b72 0x12d23b8c4db09b1 0xb6c20e44b58a1a)) (q (w 0x1dd612a83288ee7 0x11e425bc4db096d 0x1de622085a28eef 0x113c241477b8b32) (w 0x131e29a84c6889f 0x18f23bec2ff00d9 0x19523bfc6310882 0x4a3c0c6b90882))) (q (q (w 0x4a2eac6710baa 0x4a3c1c64f0b82 0x4a3c2c5d90cea 0x6e23c3c6350b7a) (w 0xca417d82f7048a 0x7441134789864a 0x14e629c84348f17 0xbec3c6c241064d)) (q (w 0xb64169878f8372 0xbdc0dc47918f12 0x1d823cac2fb0f27 0xb0c166476182b6) (w 0x180401586948587 0xc3418786a6859b 0x1e6622884768f2f 0x1e6e3c280270d2d)))) (q (q (q (w 0x19443cec2410371 0xc2c30f479f8cb6 0xc2c35e47a18c3a 0x177400947a38d5a) (w 0x11fa3d2c1b90bbb 0x1cac099447f8a6a 0x4cc23f84968f4f 0x1eae22984868f53)) (q (w 0x12e23d6c5290979 0x1ebe29284b98a6a 0x16e630c85b90025 0x11dc3d8c50d0a75) (w 0x1ece06e8477886a 0x37422ac45508f5 0x1ed63d684b288f7 0x1ada3dbc0f10319))) (q (q (w 0x1ee6329861d027e 0x188430e82ab0c5d 0x1ef625c84d28f77 0x188432b813f0da9) (w 0x114c26c831c8f7f 0x1f06078809a88a7 0x1d840bf80f10be9 0x16f62de86410c26)) (q (w 0x174635685d10135 0xdaa3b0c4a30349 0x119a3e1c3a90766 0x1f02226c087089a) (w 0x11c4269446781ee 0x1f1601387828f83 0x19423e3c39907ad 0x5fc2fb47c98f8a)))))) (q (q (q (q (q (w 0x1f3601585788f97 0x14c426447cf8ada 0x6e412783228993 0x106c1fa837b0f2a) (w 0x10ec35b47d18832 0x19a434d87948fa7 0x19923eac24904aa 0xc9a3ebc437087e)) (q (w 0x19840dc8795049e 0x1aba3ecc64f0cb6 0x1b523edc6b306e2 0x19923eec437087a) (w 0x1b523efc6570872 0x1f7e3ef84410876 0x1f8631084390c5d 0x1b2c30184670319))) (q (q (w 0xdc430644678bb2 0x1c4424145d98c12 0x1c46082818c8907 0x12ca3f1c19d03ad) (w 0x2bc1af47e58a52 0x1fa613486be8fcf 0xed432847eb8dde 0xd823f7c5f70fdb)) (q (w 0x4a3f8c19d0346 0x4a3f9c5b50bf6 0x1b3a2e6c6690b9a 0x10e437847f5865e) (w 0x1fc05947f78d9a 0xf640f783808167 0xe9437947f987b6 0x136c29e47fb8756)))) (q (q (q (w 0x1b4421c86fa8a7b 0xd1420b47dd8fba 0x7c41ee47fd8682 0x114428547ff83da) (w 0x1bcc1d7860c9003 0xea41d1860a9007 0xaac30848039006 0xebc36748058bfe)) (q (w 0x102a404c603100f 0x3a40c3471f8e3e 0x118623083c89017 0x144a406c5290a2d) (w 0xe441ec45138a6a 0x203e05e81108a6b 0x204630f80a10d7d 0x204e28a85310901))) (q (q (w 0x4a40ac5250815 0xc3435c4817809e 0x14b422148198d2e 0x21c003845d1037) (w 0x207e1f78408903b 0x18dc410c0210a95 0x209615d84089047 0x37a413c5310a29)) (q (w 0x14c42724829818a 0x4fc32f482b8a2a 0x110c003482d8dee 0x1cac2054443888a) (w 0x14c423944458266 0x4f409f858c905f 0x192c06286109063 0x17cc09f85f69067))))) (q (q (q (q (w 0xc141848694906b 0x91c0dc48199032 0x20960a08824906f 0x121241cc0a106ad) (w 0x4fc0c3483b88a2 0x20fe1b2840a907b 0x114628584510935 0x1a42285c71f0799)) (q (w 0xfaa38fc64f027e 0x118406d48418232 0x210e14383f888c3 0x13e228ac82f0a29) (w 0x20ec274482f8a1a 0x2116062838c9077 0x120427ac53109e9 0x211e0a581888a63))) (q (q (w 0x13da424c3d30741 0xe2428bc5170a52 0x145c1c7484b87ca 0x213e1b983d6909b) (w 0xc8a428c0a1025d 0xac3f948538492 0x10cc215872090ab 0x183407485608e43)) (q (w 0x216606980eb10af 0x20fa42bc70110ad 0x504332483f8856 0x194c185865490b7) (w 0x14a629484e690bb 0x194432782450f3d 0x217e02787c88f3f 0x205a430c2850371)))) (q (q (q (w 0xe022e0c5c10c9e 0x218e1eb83db017e 0x219615f82c50371 0x5a2433c2d70371) (w 0x3143184869811e 0x138e271835290d7 0x102223dc47b0a55 0xcbc32f486d8562)) (q (w 0x2f40b1486f8cba 0x4ec1b1841a90e3 0x1954186885e90e7 0x9143ce485d90ba) (w 0x217e12482268f3b 0x10bc050847b107d 0x2ec058447b8866 0x11ec34087f106b2))) (q (q (w 0x18642bb86910282 0x14c02482a3058e 0x68c0ce85c90542 0x3b400680110fe6) (w 0xac3f9885f0d12 0xc2c33680210aa2 0x34008819d0ce2 0x1754185876888f7)) (q (w 0x15dc2b5801290eb 0x67c0d0847a8ad7 0x1a6c18686bc88f7 0x1c40d84a290ef) (w 0x45c40e44a3834a 0xc343634117813e 0x224009481b8d4a 0x175418685cc8113))))))) (q (q (q (q (q (q (w 0x62c05e816690f3 0x9540dc487b831a 0x187c186861a90fb 0x15e4186857c90ff) (w 0xca410883249103 0x6b40d982e31107 0x1a541858692910b 0x53c0c548878f2e)) (q (w 0xc9c0f683249113 0x1abc18586be9117 0x15ec185857c911b 0x1acc18586c2911f) (w 0x224e0f481d29123 0x143a44ac23f063d 0x30420c450f89b6 0x9441934897882a))) (q (q (w 0x10d439784089133 0x1cc6398831a8e5f 0x10d417684c90a6d 0x22760fa84a29137) (w 0x227e0f781e706bd 0x22861c7816f07d5 0xa4614f829d0521 0xf7214fc10b07b1)) (q (w 0x1ef418f48a386e2 0x98c25148a58532 0xb4c0dc426b84d6 0xd8c1ee48a785b2) (w 0x102c455c0e71153 0x219a456c143030e 0x93c43e486785a2 0x13e428684ca90fb)))) (q (q (q (w 0xf641ce81b88997 0x149c20544f98ffe 0x1462286c3650576 0x149e26683e509b6) (w 0x17da26cc50f09b1 0x1eac260450f8316 0x17da457c1310f57 0x1c9418d48b1821e)) (q (w 0x8c41e344bd897a 0x2b41ba835a8e4b 0x22d6117831e9167 0x130245bc0b70165) (w 0x10d229ec4350a7a 0x12b40d245378a6e 0x10d43d884e8895b 0x1ec6025856c89d3))) (q (q (w 0xc6245cc3cf0829 0x1302299c5330e5a 0x8a410e44c189b6 0x22ee18085928e5b) (w 0x14fc244c4a10911 0x504250c4350262 0x22fe0398730917b 0x151a460c1d50541)) (q (w 0x75c11348c38042 0x2316163832283af 0xc8a463c0670b25 0x10d2464c2150426) (w 0x134428f47438e86 0x232e0d283f10956 0x106a466c36506a1 0x233e1bc835b0172))))) (q (q (q (q (w 0xde4468c0ad06b5 0x129e25381a491a7 0xd8246ac1d306b1 0x10523a0c3590e82) (w 0x16d440b48d786e2 0xc0c2c945b58bf6 0x236605d837e902f 0xb92195c2290655)) (q (w 0x69246dc2a10096 0xdbc1a844ab8956 0x230e03a88c291bb 0x1d92299c5330869) (w 0x136c26648df8526 0x136e0bd85f4899b 0x17dc41a81430f61 0x139e3f284e68f63))) (q (q (w 0x1f9619382850651 0x42c41ac0c10311 0x238e0e0821c91c3 0xf5a472c1d10541) (w 0x4f40c348e786e2 0x486041812091d3 0xfe2058c07f0161 0x21419943f9868a)) (q (w 0x74e0ce81d28667 0x322139c1a104e5 0x68413840c98102 0x2d603f80b484e3) (w 0x32a0eac19d03a9 0x67c0fe40cb8102 0xe861a183a083fb 0xe0a1bfc34106fd)))) (q (q (q (w 0xd041c043838682 0x215e0c088568703 0x210a42ac02710a9 0x6744494843868a) (w 0x1ca621b87289127 0xfc21b5c33906d5 0xce41b643f1867a 0xdbe19c836e86db)) (q (w 0x47a1f9c33d07e5 0x1dc052411f80f6 0xe5e19d8396814b 0x29a063c079018d) (w 0x6540e440a780ee 0xcc603e83308393 0x20923e1c3390f85 0xd0c42448258872))) (q (q (w 0x1d2e21e874a9093 0x22522dec14d0b79 0xe943864895887a 0x23ae03c881c8e1b) (w 0x2272452c3071149 0x664135489d832e 0x1f463fe87d084d7 0x1d62286c4390a19)) (q (w 0x112400347598876 0x1e22580068893 0x21a225c45d010d 0x118c043445d88be) (w 0x117e25281a4810f 0x10d20d2c4a90349 0x14ec21a44638a7e 0x129629684de886b)))))) (q (q (q (q (q (w 0x11a222dc52d08b5 0x14b423644698a5a 0x11f6297847c88db 0x117a22ec52f08b9) (w 0x148c277445f8a5e 0x137e291851a8953 0x21a253c523094d 0x14140d240878a0a)) (q (w 0x11262688448834b 0x1232255c4d10955 0x1254003448d892a 0x1fe03f8012800f) (w 0x4a046c08d0025 0x2040094085810a 0x20e04180128103 0x4a045c08b0025))) (q (q (w 0x176c00944958b8e 0x13be2f0801289a3 0x4a282c5ed0025 0x1644009451b8bd2) (w 0x14b62f880128a47 0x4a297c5e50025 0x2c04d40138a8a 0x3e007809a8017)) (q (w 0xcc204dc5c90135 0x1772198c3370336 0xcfc199453b8cfa 0x2160d180848667) (w 0x134224ac1930929 0x19f404d44d18cf6 0x14fe10988488137 0x1412277c68109dd)))) (q (q (q (w 0x1a2428d45058d1a 0x148e2cd85228a37 0x14ba296c6910a59 0x1544009452f8d0a) (w 0x94421b870c8027 0x6ec11345458452 0xeac0fd88e28b23 0x172626484b08b8f)) (q (w 0x5ec2fb814f0be5 0x177622b84968bb7 0x178620487af052d 0x17962fd86070f25) (w 0x218a2f4c289118d 0x6c0fe45ed8732 0x10d2386c2270be3 0x6f42514793905e))) (q (q (w 0xbf444c44a38386 0x21262ee81868f5f 0x1c6e0c3871b0815 0x231e005800f0fe5) (w 0x6340ad8155020a 0x2212471c6070316 0xe22476c053008e 0x1443f948ef89ea)) (q (w 0xf9440684b28fe7 0x23ce0dd821c91e3 0x13aa47ac13b0315 0x7041a882ed099a) (w 0x57446344eb83f6 0x176a47bc60702ae 0x13aa2edc5f50eae 0x17c40eb44eb8756))))) (q (q (q (q (w 0x17860a085e091f3 0x70c47dc1bd1139 0x23fe25584f091fb 0x240622e84ed06d5) (w 0xa541c4882f097d 0x9a40fd81c1065e 0x24162f283249207 0x6e448285e50bd1)) (q (w 0xf322f2c5fb0c0e 0x4ec1ff818f01ce 0x101428385250816 0x22e421349058a4a) (w 0x61c22883cc920f 0x242644185e488a3 0x17ca293c52705d9 0x17942fa817b11da))) (q (q (w 0x242e1b183d691db 0x18241b289050a89 0x141c10e81bb0e82 0x18343a48457096e) (w 0x8a412783ad03f6 0x17ec193860b0666 0x179417d86110c0e 0xa8c30085fd11da)) (q (w 0x1a42c948ed9212 0x243e1cb8388921b 0x226a463c607118d 0x14ca44dc3ad03f6) (w 0x1012299c3a70462 0x1c6419783e106d6 0x13b427f890f0a72 0x226c133845f094e)))) (q (q (q (w 0xf8629b84f503f6 0x1cc276c0490ad9 0xf6c2a3810f0bee 0xc6418d82290466) (w 0x7ec1978388921f 0x6e2488c3910c16 0x140a489c3010606 0x8c410f4915889a)) (q (w 0xeb448cc60d122f 0xc4c10f491b83f6 0x247614180668627 0x15b2486c4231219) (w 0x17fc3b2890f0576 0x1d243b8889b04d2 0xeb4189490f875a 0x1ec4205431383f6))) (q (q (w 0xf5c2a3810f06c6 0x874114823307b6 0x9ca3d8c2a10376 0x1ec448e891f8072) (w 0x14e438c81fb0626 0xbbc1d68749096e 0x1804307890f0b26 0x243e13482968f63)) (q (w 0x1ec248ec5ff100a 0x1d2425b891b121a 0x184429c87ad123a 0x1804307860b075a) (w 0xe642f481b88f63 0x17a630385fb0846 0xc64117822b07c1 0xa1c21343e1875a)))))))) (q (q (q (q (q (q (q (w 0x210c094806c921b 0xf841778593084e 0xedc3d882a30bd2 0x1d2425b87711236) (w 0x1814307860b075a 0x17f430886030bf2 0xc4410b81298c02 0x1ec613082a08bd3)) (q (w 0x2014276c2bb09d9 0x247630885331237 0x9b6003826d1141 0x76448e82f30e71) (w 0x16cc2fc86050bd2 0x17a648f82a083b3 0x73c39cc37306b1 0x246e48d8610923b))) (q (q (w 0x1dc448d83e10c15 0x18442fc86050e92 0xeb430543e183b2 0x6321f0c3e11237) (w 0x17dc2a3891f821e 0x182a490c07300e2 0xf843a484b70626 0x247409443139236)) (q (w 0x17ec48883330c12 0x22c2094c311042e 0x8cc2a383db115a 0x15b4490831f0452) (w 0x1d243b8812911be 0x243c2ff41298c22 0x127c38c84f50252 0x118c29c85370982)))) (q (q (q (w 0xc4c0ec860d0e92 0x73c1ac41299236 0x7ac0f383d683b3 0xf6c0f783d88627) (w 0x4a6094860e87c3 0x1012458c2ef00d1 0x43c0c848df87e2 0x4a609486009223)) (q (w 0xbd625384cf05e9 0xe52253c1bb06b1 0xe561b283c70412 0x80610482010711) (w 0x13ca254c4a909fd 0x7ac1ad44cf889a 0x242c1a8491b86c2 0x247611483d69217))) (q (q (w 0x61a40bc8170371 0x21f41934923892e 0x249e1ac8608924b 0xc92494c1c10529) (w 0x17a2495c925057e 0x24be0d7892d83ce 0x24c60d781cf0bd1 0x23b2499c26107d1)) (q (w 0x70c44e48ed9116 0x24de17f8592926b 0x4a4301821711da 0x23b622685208253) (w 0x151a29ac0e70a69 0x16d42b6801d00e2 0x1d222dac5ff0eca 0x57c0c5445388a6))))) (q (q (q (q (w 0x24e647f836c8ecb 0x106249dc0b106b5 0x61a49ec13b0546 0xdec0dc493f8276) (w 0xb2c16081b89283 0x25161bb83589287 0x23520ecc37703b1 0x24fa4a3c35903d2)) (q (w 0xb540dc493f893e 0x84438542d585ba 0x78c49c42dd850a 0x4dc058470b878e) (w 0x105a1aec35d0172 0x12b24a4c3f70292 0x11b4063494b84ee 0x20341f2446d8896))) (q (q (w 0x6ec381494d8a72 0x253e13082eb0542 0x106a4a8c8cf118d 0x6cc2f2495382a2) (w 0xe9c2ec4955835e 0xdc448c45d98762 0x12dc30181fb0252 0x180430583ad0e92)) (q (w 0x12b413685f492af 0x17e430282f305e2 0x1ec444d426d8b66 0x7140df85ff04da) (w 0xcbc1a881bb0382 0x203427a89570c12 0x183c29c85370a52 0x180430581fb075a)))) (q (q (q (w 0xbb23d8c3630c06 0xe6c4a8494f929e 0xf1c0ef893892a3 0x254430682310e06) (w 0xfec2fc86050722 0x8a44794939868e 0x2464479c3d706b2 0xbcc20a83f71272)) (q (w 0x5ac1f3491985e2 0xe3c2fa841507da 0x2464304832f12a3 0x141c25b880d09ea) (w 0x115c3a485390a6e 0xeb42fd83330c1e 0x180c300860b03f6 0x183248cc7b10252))) (q (q (w 0x24e44a788f391e6 0x17fc49881b903fe 0x12dc266826904ce 0x115c3a4889b0a0e) (w 0x17ec199860f0c0e 0x180430581fb075a 0xfdc1fa89190c06 0x246609487b1082a)) (q (w 0x14dc40684f512a1 0x2464304832f0a72 0xeb430781290f62 0x1ec6300860b03f6) (w 0x6ec0e085e90bfd 0x24e63ca83249233 0x4a41bb89090f61 0xcac253821c9213)))))) (q (q (q (q (q (w 0x12dc134889b05de 0x1ec4484860f0e92 0x182c1d6860103f6 0x2312195c5fb0666) (w 0xd743ca81bb0e5a 0x12dc19585ff1262 0x17ec19986070e92 0x180430581fb075a)) (q (w 0x4a43d889090836 0x237425483968657 0xe240f082070782 0x14a427a821d06a2) (w 0x1d2429c8537096e 0xcac304832f1232 0xeb40fd87b112aa 0x4a41fd86050c16))) (q (q (w 0x109a195c60f0c02 0xf1c177835d8722 0x183428382310a66 0x10342ec837108ae) (w 0x4a419582a306c6 0x1c0c1cf88f2878f 0xd6446981bb118e 0x181c2fd89431292)) (q (w 0x12dc1e3832b0252 0x85c4a344a78e92 0x17ec19983c70656 0x183411483dc8953) (w 0x6ec05b8703043a 0x129c1ac835b1276 0xeb43a484b70952 0xf1c2fd860b0666)))) (q (q (q (w 0xf1c0fd860a878f 0x18321e3c6030c02 0x129e18d85331242 0x180a254c2691251) (w 0x15b422b84d3094e 0x130425485ff059e 0xf1c30483b10e92 0xcac30786010546)) (q (w 0x6fc13644a78252 0xcbc0fd83b1038a 0x182c0fd84a70446 0x14dc25b880d09ea) (w 0x18241d887490a72 0x183c3008603078e 0xec429e84a884db 0x1d242608296878f))) (q (q (w 0x9a430583ad094f 0xa8c13682c70bfe 0x4a430786010656 0x9b6467893a8253) (w 0xd42195c10707bd 0x24dc191453d8e76 0x1c0e0f985908bb3 0x12e4263829505da)) (q (w 0x200c1b88608898f 0xd62396c60b0756 0x1cc28747b183a2 0x23143968730918b) (w 0x15b415186030826 0xa4c2da48c5859e 0x1cc43e388028b6b 0x90c40147c78b6a))))) (q (q (q (q (w 0x23142da87310f8e 0x17f430385fb1286 0x1f1e15186030252 0xf5c2b6839905a9) (w 0x134c18d88031242 0xa8c30385fb098e 0xeac49348c58e5a 0xa540dd860b0666)) (q (w 0x8a418c84d30972 0x9a4253872d118a 0x17f42fd87c70bfe 0xa8c30786030252) (w 0x9a425347c78c02 0x18241978350894f 0x89c3c588c58376 0x239446282a091bb))) (q (q (w 0x9bc42a48c584c2 0x7cc46282ec90ab 0xd9c39b48c591ba 0x107c1eb860d11bb) (w 0xd8c2d985f90c0a 0xf940dc826703fe 0x18242f4832f0396 0x10543d883ed07ea)) (q (w 0x182c19988c506c6 0x4a42fe86070bf6 0x20342948749099a 0x1822479c60f0a72) (w 0xccc39683ab0f62 0x17ec47989098c16 0xc72479c1290bfa 0x8a422b84d30b6a)))) (q (q (q (w 0x23ce30187c711e6 0x17f447985fb1211 0x6ec14d48f38252 0x242609485fd044e) (w 0x110c1b181c706a1 0xfac1f68031082a 0xf92221c32f07ca 0xfd40dc491987e6)) (q (w 0x183412188d7048e 0x182448c83850e16 0x147448482290886 0x182c0fc8761034a) (w 0x17e430286070bf6 0xfec09485fd0b66 0x115c28382a50552 0x14e440685290982))) (q (q (w 0x133417681f3094e 0xe1630782690e92 0xab403984bd0529 0x54c0a7856d0bee) (w 0x18241ac826d0376 0xccc39683ab0836 0x17fc13483850c16 0x183c30185fb11e6)) (q (w 0xab414b43858f8e 0xe161c286008887 0xf2a25ec8e30ad9 0x72c2f4470b89b2) (w 0xeec0c3472d835e 0x1fcc05843bb8816 0xd8405d878b0036 0x17ec19987b103a2))))))) (q (q (q (q (q (q (w 0x24323b0c1290bfa 0x181c2fd88e505ba 0xf3c09485fd10aa 0x7443a082430372) (w 0x1ec43b081ef070a 0x181c09485fd0666 0x248425e47618bf6 0x134c18d88c30bee)) (q (w 0x9a409485fd098e 0x12f630084a71006 0xc6426984b9052d 0x180413484bd0452) (w 0x1d84402860f0bfe 0x1cc225ec3850c06 0x131e30483ab0b6a 0x17f430683651189))) (q (q (w 0x14a43a484cd0252 0x183c30483ab0a72 0xe222dac2a30c02 0xff41c883e505d6) (w 0x1cb42da88c510c6 0x181c30084c70546 0x133419781290bfa 0x14e440685290e92)) (q (w 0x18241d5853709ea 0xc62175c60f0c22 0x134c175822909da 0x184430483ab08ae) (w 0xff61f7873685d7 0x17fc40284a70c01 0x182c30483ab05d6 0x117c25742eb8c1e)))) (q (q (q (w 0x180c25e82ea894f 0x8dc39b42eb870a 0x12be1068860870b 0xf5a25ec36306bd) (w 0x90c1b8878b041e 0x13b61218836898f 0x1e2a2dac0bd07b9 0x6cc16f472d8be2)) (q (w 0x12e448742df835a 0x10523b0c31b09a6 0x12ac28f47c786ee 0x20161fa89068fe7) (w 0x20de1ac81f10e81 0x1462032c28900c9 0xfb421342898982 0x21861e7842690ab))) (q (q (w 0x5861bc81610835 0x61a461c1cd1289 0x125c18f840b078a 0x14e422b87710e32) (w 0x13641e643c58e92 0xa5226cc23f112a 0x22c42c948c584d2 0xc9a175c2eb11c7)) (q (w 0x25543c748f38f2a 0x4a42fe85fb0c0e 0x7a4386478f85d6 0x1e3c486c1ad1213) (w 0x17f417589550f3a 0x1e3e2fd86070252 0xf5c490c40d084d 0x1762494c399124f))))) (q (q (q (q (w 0x17f44aa879d0f1e 0xbac2fd86070252 0x105c1e881888253 0xbae20f839b11ee) (w 0x249c0f88285102d 0xbac1eb86070bf6 0x11042fb84390c22 0x10622ecc43d0c1a)) (q (w 0x176447b878f87ee 0xf5c05f8105118e 0x11042fb82eb07b6 0x10f430684390c22) (w 0x231c1fb841c902f 0xf741cd810b11ee 0x104c0c4441d87ae 0xfdc213494587aa))) (q (q (w 0xa7c08288c7129f 0x17ec16e894507b2 0x6324a2c2eb0c0e 0x41447b495187aa) (w 0x25144a883d90836 0xa2c0dc495785d6 0x17dc4ab88168517 0x183421c86110882)) (q (w 0x1e5240bc603087a 0x255e194832705ae 0x184440b86070bf6 0x171a4acc129086e) (w 0x235430484a90f6a 0x17f42fd860b0666 0x2484304c60f0bfe 0x219c16382dd0426)))) (q (q (q (w 0x181c2fd82a303da 0x24dc19249218452 0x10dc30889591242 0x4a440b86010c1a) (w 0x256621284149243 0x4a440b8937064d 0xafc430860892b7 0xbdc11482a3050e)) (q (w 0x95430385fb10fa 0x256c43e82f7064a 0x180430385fb1242 0xf5a300c129102e) (w 0x1762304c1b9042a 0x184422085f7128a 0x176621e860d0872 0x41447b878f118d))) (q (q (w 0x1074175837d07b6 0xbae1758426883b 0xbaa40bc83b06a1 0x91c0dc83f51176) (w 0x18342ec841d0486 0x10e421e85f70c22 0x4a430385fb0882 0x1e543c642eb8c02)) (q (w 0x17ec20ec2d710ce 0xbac30186010c0e 0x183412483268bb3 0x17643088601086e) (w 0x1e5417586030252 0x10dc3068249121a 0x181c2fd85d90c22 0xbac30186010252)))))) (q (q (q (q (q (w 0x18042fd86070f12 0xd62094c2eb0c06 0x90443342eb86e2 0x8fc38588948bb3) (w 0x7c405f83828c03 0x18a41d6861a8e17 0x20ee0a1862e8f1b 0x1eec15d80490add)) (q (w 0x6e245dc3110c5e 0x16e247bc2fd05f2 0x2486312800f0016 0x18a41d683af0ed9) (w 0x251606480e48edb 0xd6a4adc0ff0319 0x12e440a495d8156 0xfc647683f092bf))) (q (q (w 0xc9a3f9c7f311bd 0x56c0c748df8496 0x258e0aa818a92c3 0x1c6a4b2c1030319) (w 0xe324b3c0eb06ca 0x2ac07241f783ee 0x25ae010861a92d3 0x25b611f82310a92)) (q (w 0x25be0aa815b1241 0x4f43df82cf0afd 0x242e39d890a92e3 0x1e9e05087a7107d) (w 0x1112415c82b07c9 0xd641b08363013a 0x20fe01b8082888b 0x25ce04780f50ff1)))) (q (q (q (w 0x61a4bac45501b5 0x17523d4c13d0f52 0x2ec0584977809e 0x15f24bcc35906c2) (w 0x9c4bb497b80e6 0x3624bec7531032 0x13c3cd497f818a 0x206410b87531303)) (q (w 0x1b3a3a9c97d060a 0x25c43104819818a 0x1c86037872092e3 0xe3a40cc8190c79) (w 0x7c41af497d865a 0x2616027856a9307 0x7441b049878af6 0x262e0e889789313))) (q (q (w 0x152a40ec0a31039 0x4641f4498d81da 0x65425381c8931f 0x129e41383e88393) (w 0x4ba4c8c45501b1 0x1ec436c49938232 0x23a24cac33f0682 0xf5c37048e981d6)) (q (w 0x1524cbc3410686 0x20fc09c40558012 0x266e1b8835a9333 0x22a24cec09d01b1) (w 0x10ac3d448a98452 0x15f23d4c06f0866 0x1e8c3a987a90f22 0x1ea61858671110e))))) (q (q (q (q (w 0x1ea44cfc0210aad 0x267a3d4c30b110e 0xc2c44387a901d2 0x1ea40c586548f53) (w 0x89444347a98616 0xd843388332933f 0x284446830b133e 0x1e524cfc7a9013a)) (q (w 0xc9c18587a30ce2 0x260a4cfc99f0ea6 0x223404e899f039a 0x1e2444387a90142) (w 0x19c444387a30ea6 0x1342ea47a98616 0x1ea618587a90c3e 0x1d4c20ec41d0f11))) (q (q (w 0x1e9e21987a69307 0x1e5243ac04d10e9 0xccc3a041cd839a 0x176436387a7111a) (w 0x19c43d0813b0546 0x224412287a30616 0x1e2444387530492 0x1d4c33887a3044a)) (q (w 0x1e523d0c8870616 0xca419382fb1212 0x1e8c3a987a10f4f 0x1ea41858671110e) (w 0xbfc2d047a190ea 0x22360f587e28f53 0x1f8a448c0d10015 0x9c3d0490983d2)))) (q (q (q (w 0xc2c16647a1910e 0xf9a166c7a10f2e 0xdec1eb4797865e 0x10fc07584608f43) (w 0x267e11a83cc88c3 0x1c8e39187cb0c29 0x1c923e5c8510251 0x11242374725887a)) (q (w 0x2c28240c7818e 0x2c3c3446f8dca 0x5ec3c348518c82 0x5fc26d49a18b72) (w 0x17262e4821e89b7 0x2c040807f01c9 0x3c42849a38136 0x25bc07885f2934b))) (q (q (w 0x16f40a6817b02fa 0x3c4d145bd831a 0x2c00787829347 0x9404649a78cb6) (w 0x26ae01287829353 0x74a3a6c74d0c61 0x2e407249ad9236 0x6ec1b049af817a)) (q (w 0x18540bd86309363 0x16f62de80471367 0x1dba4b9c39b12e5 0x5e44dac0470086) (w 0x1a822dec5bd02ee 0x18024dbc233047e 0x10cc218842d01da 0x1d363ab874c8c03))))))))) (q (q (q (q (q (q (q (q (w 0x164a4dcc87d07b9 0x8fc28649bb82fa 0x1d3c4d9450d80e2 0x268601289a09367) (w 0x2146428817b1241 0x3c490817b0c81 0x1dbe027876e937b 0x26fe0bd805302fa)) (q (w 0x270607280b90169 0x87a4e1c1fb0439 0x13c4d049c583f6 0x14c4df861309b6) (w 0x271e17e806c937f 0x4a4e4c12500c5 0x231a4e5c01f004a 0x189a4e6c9a702f2))) (q (q (w 0x7d413549cf865e 0x27460ae818e83eb 0x274e12882570371 0x105c20c81f111b1) (w 0x27561d483cc91b3 0x3224ebc2310639 0x23c4d789d98032 0x276e1b283c8935f)) (q (w 0x8724eec3b301d6 0x64210ec2950f6a 0xf620c8c0b9016e 0x12dc10f49df86e2) (w 0x278618681fb0e92 0xc8a2dac37d0b69 0xfdc20a49e390fa 0x279e12c81b893cb)))) (q (q (q (w 0x4e441fc029107d 0x20ae415835093d3 0xe0a0eac1d50bd1 0x104e20980c103e2) (w 0xd6a4f5c0c50715 0x1ddc06e49ed86f2 0x178615885e093df 0x75c3f1820d0e19)) (q (w 0x27c648984268fc7 0x1cf6197873d0869 0x27ce32582b10ae1 0x27d631782b10add) (w 0x5740ab87b71241 0xbe40dc81ef0836 0xc942ca86190c4a 0x18724fbc8830652))) (q (q (w 0x188415689f9937e 0x5d430a82a313ee 0x27de0bd817d0be6 0x15bc4fb89f513f1) (w 0xac429649f582f6 0xac12f49f78ad6 0xca40c680ff01fa 0x62a4fcc2a31106)) (q (w 0x53c20d49fb828e 0x944fb876893fb 0x7bc02989fd009a 0x27d4151832913f2) (w 0xaac158857e93f3 0x163415686d493ff 0x14c35b49ff93fe 0x1aa415d857a9403))))) (q (q (q (q (w 0x27fc50080531407 0x27e64fa89f91112 0x26aa500c0f7108d 0x7bc1454a05809a) (w 0xa2e1948883064a 0x27d40ba89f91409 0x6bc0d9825e93f3 0x27fc50186b6940b)) (q (w 0x15e4156869293ff 0x48e09181389407 0x281e15081eb1181 0x282636782ad0b0d) (w 0x282e2c582ad0da5 0x392506c0f10311 0xdc0904a0f8032 0x14c2ff40378272))) (q (q (w 0x27f430882b10243 0x220c19481b903de 0x181c2fd82a312aa 0x180c156812092ab) (w 0x27e43a6856d12aa 0x26ca090c17d13ea 0x4842de818b008e 0x6b445387748243)) (q (w 0x243c14483ea92ab 0x3c297428984d2 0x55c4fac6dd0016 0x7ac20d49f982ba) (w 0xac2e649fd8542 0x18ac118861a9423 0x40c08489209427 0xc9c15f879c942b)))) (q (q (q (w 0x28664328328942f 0x1d5201fc03f00d9 0x10c2dc4a1b875e 0x6b40d982e0943b) (w 0xcce0d18332943f 0x14fa166c2930599 0x11ec3a9453f819e 0x25be0a6896e88f7)) (q (w 0x2872257c19f095d 0xe9c3924a1d808e 0x288612387a08e4b 0x25ca487c30b121d) (w 0x26f44284973812e 0x171e18685c690a3 0x12a2497c1ed125d 0x7b448644a9861a))) (q (q (w 0x25c60c08970921b 0x275a48bc3a7122d 0xe9c4cf49bd887a 0x275e21b89dc933f) (w 0xf1a4eec2cb13f9 0x1e406343c7861a 0x23a60bb88e8818f 0xa2a230c17908c1)) (q (w 0x1ff446c428b8682 0x236604b89f08ffb 0x13e239fc4370e7d 0x10f429944f9812e) (w 0x207603b881c8a67 0x1cf24f0c3ad13c1 0xc3c10e473d8756 0x259e0bc8966843b)))))) (q (q (q (q (q (w 0x13aa45fc441117d 0x10dc48244eb861e 0x22b621d88ac920b 0x1d821cac3a50729) (w 0xc1c2214305860a 0x1d8618588c48887 0x26f2462c309122d 0xebc4f549178612)) (q (w 0x23a621f88e8937b 0x14ca230c3a908c1 0xc3444d45338612 0x240e18789029137) (w 0xe524b3c43f12cd 0x8cc1104395886e 0x2692183c3070382 0x3f40c649a58c82))) (q (q (w 0xf601e806293d7 0x3c407b88510b2a 0x5ec0be85f31366 0x5ec0be85f31342) (w 0xd4a0bdc9b3031a 0xe4c39b49a1865e 0x27f60a3818893e3 0x8cc2ce4a239346)) (q (w 0x3340644a258a86 0x1e0a066c0e5141e 0xd52513c00d0022 0x1340bd43558382) (w 0x28a60ba874d1356 0x4ec0a7840b0c21 0x52c0a388c69457 0x28be0c68a28945b)))) (q (q (q (w 0x28c61a0834307b1 0x1fe2519c1c10439 0xe0a51ac0af0152 0xa6251bc35b1236) (w 0x10b40e0836512be 0x23d42fb495f8866 0x27c251cc17d02ea 0x1024307860b07de)) (q (w 0x18142d983691472 0x135438c817d0bf2 0xc6426b88010796 0x39c21881210866) (w 0xdb226bc42d145e 0x176c0c5436d899e 0x5f40ba85f70c22 0x28b40c544cf89ae))) (q (q (w 0x8fc2a3810309af 0x151c47184ce8a8f 0x5d42fb8a2f02f6 0x24dc44544cf82fa) (w 0x53c4df88850bca 0x17dc0bd818b0b7a 0x5f4267860302ea 0x41426b817a899f)) (q (w 0x5d42fb84cf0c1a 0xf32267c17d145e 0x5ec218842d0a8e 0x5d42fb8a2f01ce) (w 0x28aa2a3c4cf02fa 0x17dc0bd8121085a 0x142438c817d02ea 0x17dc30185470316))))) (q (q (q (q (w 0x5f430684cf02ea 0x5f40ba850e899f 0x143e17f888a8a13 0x53c4df88850bca) (w 0x5ec26785090b7a 0x5f40ba85f71376 0x133c08284d6899f 0x5d42fb8a2f02f6)) (q (w 0x1fc4cc417d82fa 0x135e0158552899f 0x1732284c04d1395 0x142411a802b009a) (w 0x5f4012817d02f6 0x156411a86968a13 0x2c00784ee8a8f 0x176e07b80f10b67))) (q (q (w 0x484218842d0a15 0x4862848a2f01ce 0x1b6432e81470bb5 0x2c007852c8a13) (w 0x53c2f2c6e90a17 0x17de05e80f1028e 0x18160ba89ab02f9 0x1812305c9ad06c1)) (q (w 0x28bc0bd85f7009a 0x3844cc45f782fa 0x5ec0ba8025144e 0x18162fb817d145e) (w 0x62a306c04d0a59 0x1aa22fbc6050bee 0x28a2302c6b9121e 0x5ec09b88e38316)))) (q (q (q (w 0x48409d88e2926f 0x142447141218bee 0x5ec0be8175145e 0x4862fb812106ca) (w 0x48451b80250109 0x13451480f7126e 0x5ec1db85f707f6 0xe3a090c17d145e)) (q (w 0x8a42e3417583f6 0x29422e846a8a13 0x5ec4fd800a88bb 0x3fc37080f701e2) (w 0x484517817d1452 0x238e026851a8bef 0x28a407f817b0bee 0x4860908a2f02fa))) (q (q (w 0x21920bdc10b108d 0x3c042417d85fa 0x28da2fbc33f0016 0x3c03f4847815e) (w 0x1a8a49bc09b0016 0x6224d6c563046a 0x289e0ae89bb81ee 0x243a514c365080d)) (q (w 0x8fc3934a2b8562 0x28be219842d0576 0x28e60f781ed0835 0xd4c466801508b9) (w 0x28f605f8a369477 0x182a51fc26909d5 0x290619980af0056 0x15c2521c1190261))))))) (q (q (q (q (q (q (w 0xb143c44a458242 0x160c4478a478f2a 0x223e44087530aee 0x1f3a524c04d0ad5) (w 0x15aa3e7c3a9074e 0x292e2c1800b001e 0x1a6c007800b0b99 0x293e06580d0949b)) (q (w 0x29461d983af0dd5 0x4a4529c1210be9 0x28fe1978a3e94ab 0xcbc4de851707cd) (w 0xdc449d45178232 0xf9c28a80d894af 0x1a5c0fd86b88a2b 0x4840bf861294b3))) (q (q (w 0x240e1d5890294b7 0x10541fa842513c5 0x26f4298812e94bb 0x4640bf832f0142) (w 0x80c13c88fe8a63 0xfac1f381df06de 0x14c41a98357071e 0x1cec1d9832f018a)) (q (w 0x12044138485105e 0x5fc0508119025e 0x11bc4d289f9090b 0x134424a84ef11ff) (w 0x248409d83fb076e 0x62c0ab815d029e 0x19e447f86d889a3 0xedc268800b066a)))) (q (q (q (w 0x53c490813b07f6 0x13460c5815702ba 0x2694372848513e9 0x3c19a86790db2) (w 0x4ec1fd83b709a2 0x53c0ae81571242 0x53c0698a570316 0x62c0ab815d0bee)) (q (w 0x3fc51889a2829f 0x5740ab814f118e 0x18a20a7c7110316 0x148a19ac613018a) (w 0x3c14784d180da 0xd1409383f90016 0xa7c1ec8427020a 0x12143784679829e))) (q (q (w 0x142c0a3893b0c5e 0x192c34786f70dce 0x4ec19983b70dfa 0x26f43f087928a17) (w 0x23fe19787530a62 0x297e005800f0a45 0x16bc2d588ff0b51 0x24ec5288a5b0b2e)) (q (w 0x4ec1998a5f028e 0x1e1247fc75314aa 0x1e4a530c00b001e 0xcbc3c289bd0872) (w 0xebc090835b09de 0x26c4d2846f00fe 0x494005800f13ea 0x295428588ff00da))))) (q (q (q (q (w 0x3fc29f83270ea6 0xe441a18333017a 0x23fe21c87328f27 0x270a4c9c1211325) (w 0x271430d49c3875a 0x1e4c0c649c58c52 0x19e60a786790736 0x1e4e17f85a70f29)) (q (w 0x2c0094a6384aa 0xaec21c831894cb 0x29863658a6094cf 0x1d4c18c87c101b5) (w 0xbbc18882bb0872 0x1f064fa83af0452 0x17943e08a6314c1 0x269452580c50242))) (q (q (w 0x51c51689f50136 0x39c14f814f029a 0xf5c1ec810501fe 0x12ca3e0c6790846) (w 0x28410f812f089e 0x1b9436c81fb0232 0x1f543ca88770d7a 0xebc114824904aa)) (q (w 0x16ce36c85b2945b 0x10d43cc80d90142 0x28b43a98a610872 0x179442883af018a) (w 0x27d404d89a5118e 0x2844c94a2d9242 0x15c42c5856f0b0a 0x1d24244877114ce)))) (q (q (q (w 0x2944285843908c6 0xc443a98a5514b6 0x120c4c9450b8276 0x1b3406280a101b2) (w 0x1b4c310863d0d9e 0x148a241ca5114b6 0x1e54531c00d0022 0x954534c2ff14cf)) (q (w 0x29ac241860294d7 0x28b404c81550a16 0x41411487c11276 0xf641eb80e701fe) (w 0x19e41778423053e 0x142e199814f0276 0x87a237c00f08dd 0x62a301c0db0eee))) (q (q (w 0x115450d450b8a16 0x2644231467988c6 0x207401983ea8f83 0x26461fb87de8067) (w 0x106a4c7c269131d 0xa2e16d84190516 0x28b61a283410829 0x1baa00cc0191121)) (q (w 0x88410f81c103f6 0x216438086609123 0x18a405086ea94d7 0x1a7a536c0dd1436) (w 0x1bea537c3b5075e 0x2122538c43f0876 0x48431b4849827e 0x29d6507899894e7)))))) (q (q (q (q (q (w 0x29de0e083b10441 0x167a434c09510d1 0x29e633686ad1226 0xfc21c2c3850799) (w 0xfc620584070566 0x3ce07980f90ba1 0x28f207cc2b71169 0x1012203c75d015e)) (q (w 0xe161c282b307de 0x19e245ac97508c5 0xd9451d46798752 0x13a627483529477) (w 0x28f60b583c30715 0xe2a1f8c52507e1 0xdc420b4a7b905e 0x2ae05589ec94fb))) (q (q (w 0x17424f6c36306b5 0x267a53fc0fb01ea 0x27644b44a8181de 0x2766092806c92d3) (w 0xfca01dc03b00c5 0xe6c2e84a8384f2 0x24ce1f68932950b 0xc923b5c0430ed5)) (q (w 0x1282543c92505a2 0x46409e81210ea6 0x1da401a80669513 0x1944e94067804a) (w 0x274a3b4c325064e 0x2a2e192832705a6 0x1742033c0670b3d 0x3d407d837b13ca)))) (q (q (q (w 0x1a4c010855493cb 0x1acc48b8a8d847e 0xc7415189ff13ca 0x61c24e87710636) (w 0x244c177812101ce 0x1cc3a986ad0cda 0x1dac2bd82ff0d52 0x244c21183e093cb)) (q (w 0x4f44f286ad0cda 0x19c30e876b0af6 0x2a224f2c6390ca6 0x15ec35a86b10746) (w 0xbfc4f286b30ed6 0x19c329861d0c72 0xbfc2cf476b8b3e 0x194c3b584410d52))) (q (q (w 0x27640c5406780ce 0x19b401e89a88ed7 0x3c407b85d10b3e 0xc9c29f8426807b) (w 0xf601e80668a7f 0x19a4d4c9af1509 0x28a201ec03d031a 0x55c0c54067886e)) (q (w 0x28a61b1841693cb 0xdba542c28709f1 0x77e1a9835703be 0xf6c3ff82150371) (w 0x1e744338328842b 0x219a1b7c2f905fa 0x2a26193832905fa 0x13b2547c3990371))))) (q (q (q (q (w 0x2a0c1f54a9187ea 0x14841988a8387ce 0x1296225844d094a 0x1284549c3af0d61) (w 0x187409086b50232 0x11043a9803d0bfe 0x1ee432986390d52 0x60c0b680d88f73)) (q (w 0x115424486b51326 0x4841d980a108c6 0x5b635484410ea6 0x4bc0c1897f0949) (w 0x1a9a097c1190242 0x27c232844900be 0x209c22a8489025e 0x1ad4549853708c6))) (q (q (w 0x173c355866b02da 0x1aa422087530242 0x18e432987b907f6 0xf601e85ff0c3a) (w 0x5ca097c89f109d 0x173c35580870922 0xf601e816d8302 0x852248c25b064d)) (q (w 0xbfc0344215850a 0xf43dcc59f0c3b 0x213e2088324807b 0x25fe0a481510ba1) (w 0xaf622f84c50579 0xf6c1ee839d1281 0x117e12989e6873b 0xd8c3ae439d873a)))) (q (q (q (w 0x25060578a74898b 0x27fc45682290e65 0x149424b86b70af6 0x1d4c354844108ae) (w 0x2a4e19783ea93cf 0x1aba4a2ca0f1289 0x1ac401e83ab1482 0x290402389e69483)) (q (w 0x194c01e86390242 0x23642cf4a958d66 0x26a41ec83e1081e 0x19b40a4897f14fe) (w 0xbbc213497f807a 0x10641d582a30e62 0x25241fb87db07a2 0x1acc220812114fe))) (q (q (w 0x1f6e31c86b1007a 0x106c20b8a850ba1 0x14a41a983631292 0x2a435a832f0a72) (w 0x250453a86af013a 0x25fc3588a410fb6 0x48433686b3152a 0x11043a9803d0c72)) (q (w 0xfc23edc6530d52 0xccc51b43f18882 0x25fe01e89af015e 0xfc4294832f1475) (w 0x1abc1b284570a72 0x4ac09085cf0d56 0x18e435b8441007a 0x1ac44bf83f18746)))))))) (q (q (q (q (q (q (q (w 0x1aa43a986530276 0x25fe2ff87db076e 0x1d6411d83850d69 0x115c28385250306) (w 0x19ac35783f106ca 0x1d4c09085cf0d56 0x18e435b86a90882 0xccc20343858746)) (q (w 0xf41db866d1282 0x194c4bf86b1070a 0x11221c2c5ff0fb6 0xf0c1a98351002a) (w 0x2a0c08e816b0716 0x61c22684650a42 0x125c27a88270a52 0xcbc22b85370a72))) (q (q (w 0x1aac33586af0d6a 0xfec22081210b9e 0x4ec35883a30c72 0x200426283cc87e3) (w 0x155424d823f0666 0x48407380f3030e 0xe8c01e84410c72 0x29e421340f38d62)) (q (w 0xccc3ae891b081e 0xfc405780f3019a 0x3ce01e813b0292 0xfdc1bf81f10831) (w 0x8dc4a543f19292 0xa8c22687330e62 0xd8c1b3894d0836 0x2743fe835307da)))) (q (q (q (w 0x173c355866b006e 0x14a435a803d076e 0x18e409086af0a72 0x101c04883f0880f) (w 0xf435786b5065e 0xe8c1db86a90ea6 0xd8441f81d2880f 0x2bc09c83331236)) (q (w 0xe1435880f3080e 0xf433685ff0fb6 0x194c35484410ea6 0xe1606088d081e7) (w 0x80c203c915072d 0xcbc24dc9bd071e 0x173c35583b70d6a 0x14dc27a86af018a))) (q (q (w 0x18e40908753075e 0x19e2262c6a90882 0x48426286b301d6 0x18e435484410ea6) (w 0x80c1cb44c58d62 0x1d4c09088b48bff 0x3141d786a90882 0x9641ee47db8c72)) (q (w 0x244c01f47fd86e6 0xfe201fc6ad0cda 0x2364036c06d051e 0x244c01f85d10736) (w 0xccc4f388b30b3e 0x39c07485550ffa 0x48433686ad0fb6 0x18e435883af007a))))) (q (q (q (q (w 0x48433c403f898a 0xfc35980eb0882 0x1d4c32986390d62 0x126a01fc0f30d52) (w 0x1ad4197853709ea 0xedc09085cf0d56 0x1ac431c80c50766 0x2362262c4410d5e)) (q (w 0x239c18988d51522 0x234c1ac85d10736 0xdc44a4859f0666 0x1d4c33686ad098a) (w 0x2a0a262c03d0d52 0x2074226811d0a42 0x10d4413879901b2 0x19ac35a832f0a6e))) (q (q (w 0x31409085cf0d56 0x3ac1d483fb0d5e 0x118208ec6b10d66 0xddc48984270722) (w 0x17444a483f706c6 0x1ab42cf833311a6 0x47435880c50cda 0x110401e84c50d66)) (q (w 0x118631c87530d52 0x106c0f4891300d1 0x11c424b81870276 0xd6c1ac809d01b2) (w 0x18e4090866d0d5a 0x3ac1d486a90882 0x2a322e7c4c50d66 0x11c428383cd0462)))) (q (q (q (w 0x103c01b809d01b2 0x173c1b1837711b2 0x1aa422081210cda 0x1acc07583a9007a) (w 0x173e31c8095098a 0xda33cc44108ed 0xd8c1e48511127e 0x19e406c809d06b6)) (q (w 0x167c19985cf0722 0x31408e8461012a 0x1acc1d480eb0d62 0x484079803f098a) (w 0x11043a9803d0c72 0x275201fc6530d52 0x1d9a079c3650e86 0x13d41c7411d8256))) (q (q (w 0x15ea230c32f0a6e 0xf401f8073023a 0x115a01fc6530d52 0x1ee401f411d8242) (w 0xed40fd8844807f 0x2a60548036898b 0x1446062899d06b5 0x1e522e7c8670649)) (q (w 0x1fec375467984ae 0xeb435146ab8ea2 0x9a41f446ad8dea 0x24841be862a8ea3) (w 0x1f6e0e088388f73 0x6f4154822f1149 0x20fe1d186c28ff7 0x21161d683a30d41)))))) (q (q (q (q (q (w 0x229631383710c55 0x26dc2a982310ac1 0xed41d9869c9167 0x234605887f0916b) (w 0x20ee418883b0add 0x216e418885b0ae5 0x166213bc27705e9 0x2843d949158882)) (q (w 0x2dc49d47b38766 0x252e11e8736927f 0x11ba25ec1bb0979 0xea4350446f8dca) (w 0x4fc2a4497f876a 0x226c341499d8aca 0x194a4d4c1990cde 0x29da354c6a90882))) (q (q (w 0x5c24dbc0a113de 0xda4f3c63f0b76 0xce420240ad815a 0xdc420d49ef867a) (w 0x68c0ce83589477 0x29e6199835a9483 0x1062532c00f14c9 0xfdc53e4a7f87ea)) (q (w 0x2a361798736950b 0x2472419c8330ded 0x179c0b8491d86c6 0x1b8c0b84a958dbe) (w 0xea40758848952f 0x1d42a14a998876 0xc1e18386f09537 0xd5a1aac0a106a9)))) (q (q (q (w 0x442774a9d8382 0x3c28d4a9f801a 0x9a41f54aa18016 0x19bc39b4aa38232) (w 0x1cda552c6bb0ba6 0x2a9e2f386df0d0e 0x9aa224c05f0891 0x76c39b426b8456)) (q (w 0x26c604e89b09553 0x2682555c39911cd 0x2744c94aad8142 0x1bcc0a786f6955f) (w 0x192c06286f69563 0x191c06286f29567 0x26364c68646956b 0x26f252dca5b14a9))) (q (q (w 0x2fc0c44ab7865e 0x162403986609573 0x3c00585d49577 0x2a863708aa0957b) (w 0x1a9255fc1c10dd9 0x2af2560c5790576 0xaec3254abd8d7a 0x2b160a4878e9587)) (q (w 0x150a2adc55b14c9 0x1972532c56700e2 0x2b0c2b84ac786ca 0x2b2608489d09587) (w 0xc7456082310e2d 0x1612560c3110636 0x169c52f4acb855a 0x159418386b6959b))))) (q (q (q (q (w 0x1a41468040860f 0x9f43f946b780c6 0x1cfc11d82050e32 0x23fc398853906ca) (w 0x2b3e11887328fe7 0x158a172c1b305c9 0x1d02568c6a30466 0x7444ca88371262)) (q (w 0x2440564ad3868e 0x2b5609b8a36815b 0x205256bc34106b1 0xf44285481588ae) (w 0x2b6e1b2881495b3 0x190c323850d0a95 0x2b3c550450d8c96 0xa744494add949a))) (q (q (w 0x2b86067811295bf 0x3b41d98743133d 0x8fc07689d48e87 0x2cc01b4ae386ca) (w 0x2b9607684d88167 0x2b9e2c482ad0d65 0x1ac23a2c7450a85 0xab431c4a099412)) (q (w 0x51c35b4ae98ae2 0x15c2575c04d029a 0x2bac0c5450d8a1a 0xd94090881495d7) (w 0x13bc29687870a36 0x2bbe02686b695db 0x2922535c0d314d5 0x48450d4a49808e)))) (q (q (q (w 0x176e36c85da9437 0x270a187c30f14ed 0x10fc54049c3861a 0x25560d3895494ef) (w 0x3e2247c43f091d 0x10dc4ed40f98612 0x202e0bc880a8613 0x1fe24edc43715c5)) (q (w 0xce41b647f99462 0x11b603c846c86db 0x45a517c071145d 0x5fc3d9407b80f6) (w 0xd561d88354822f 0x101a3d9c17f1531 0x10e439344078676 0x180e1da86028e4f))) (q (q (w 0x1362536c12114d9 0xc2c44844d9887a 0x21260bb88489123 0xc1a1cec0970739) (w 0xec44db4307876a 0x11861d58460936f 0x233252dc43314b5 0x6c44aa48cd874a)) (q (w 0x2a060908a4292ab 0x3e2247c179091d 0xe9418440f98872 0xa2618582888613) (w 0x2122185ca5114d9 0x28c410a48498876 0xe76083839c842b 0x1a924dbc17f136d))))))) (q (q (q (q (q (q (w 0x8cc1874307860e 0x2a6618486c294db 0x16aa3a2c7450e65 0x4844d24ae3818a) (w 0x12e44874add95ba 0xe4c1b483fc95e3 0x3b430084d9145e 0x18fc325854b0ae2)) (q (w 0x191c31986490b76 0x34c40181210c8a 0x13661cd83da86d3 0x2b84036c06d084d) (w 0x1cc41778745031a 0xda6069880306d2 0xda44b2802115b9 0xc444ff80d31006))) (q (q (w 0x152c038857086d3 0x1d165778a648c03 0x7403f8a3715d9 0x1d144b2809b009a) (w 0x51c0a689ff06d2 0x200c0c5813b0296 0xda618880d30666 0x20543a2c3630a15)) (q (w 0x4ec4d285e50242 0x5344ff81470296 0xebc18883690316 0x52c0a3871113ea) (w 0xda644483690316 0xda2517cae10319 0x3b42af436980a6 0x133a56ec0c5156a)))) (q (q (q (w 0x743c24aef809a 0xca43f282e295e7 0x2216442825f05c7 0x249257ac9f30c71) (w 0x2be61928af785a6 0x8a439f83ff0799 0x27dc576851b09de 0x44336869105c6)) (q (w 0x115c28381a7001a 0x2bb60e086be85c7 0x15f257dc299121e 0xca42c385850a12) (w 0xc3a284c2a30562 0x142419486f10452 0x1d52284cafb0546 0x48421a86cf0f32))) (q (q (w 0x1d56368863d0752 0x14fc57ec2ff1599 0xac4090872f07da 0x17942e88a4b134a) (w 0x102c578852495ff 0x484325864906ca 0x2bc456a864295e3 0x18e432389f30c76)) (q (w 0x52c0a6813b0242 0x210c29f49f38666 0x14242ce4ad5864a 0x2bc6013808a8a13) (w 0xbfc026850905c6 0x14e43d68435096a 0x1d5456a8aff13e6 0x52c0c6836901ce))))) (q (q (q (q (w 0x62c09d814d13f6 0xbfc09b8a370b3e 0x39c3aa8ad50666 0x27ec0a5818d06d2) (w 0x286c37a42e38316 0x10d43cc82e30c92 0x62c0c680e713e6 0x2b52171c0d31006)) (q (w 0xda4530818d15fa 0xb8c4fd817b0e22 0x8d418742e39112 0x159437886a506d3) (w 0x18e4155863c8a13 0x1bb41d886a08c73 0xac42c247058e0a 0x1fc44a047558d5e))) (q (q (w 0xec42d44941815e 0xec434b49f38b3a 0xe9456d4aff8d9a 0x2c0605d894495b7) (w 0x2c0e32283ab0c85 0x2c162d483ab0b55 0x2c1e35f83ab0d81 0x7261a980150391)) (q (w 0x6ac46d4b09919a 0x24405448db833a 0x2c2e22a8a1a8153 0x1a72586c9fb1599) (w 0x2a643634b0f875a 0x25cc5114a998d7e 0xb8a511c17b01fe 0x13a2171ca5500a6)))) (q (q (q (w 0x274197812106ca 0x27d44d28aa10bca 0x63c2ed803708de 0xb8c5068a0113f6) (w 0x48456d44e98d56 0x2a842f285b30562 0x1edc52585d1134a 0x4ec0a3814d0296)) (q (w 0x1b420a3c2e309d2 0x52e37d86b30556 0x2b6a0a6c6390c95 0x2c22274c12111ea) (w 0xd94394832f07de 0x8dc2d9846f13ea 0x14a448282310476 0x14e422b833d0e32))) (q (q (w 0x2a8409083650e7e 0x269423385b30bca 0x34c4fd87b71402 0xb8c0a386ab0526) (w 0xaec0258a4a8bb7 0x1edc50084670bca 0x51c06985db13f6 0x2bf4192414785c6)) (q (w 0x179427482a308cf 0x1edc50085b3134a 0x51e0a382e313f6 0x28044fd87b71541) (w 0x288a0a3c2e3028e 0x51c17180ff1462 0x13a617f8596828f 0x176e17f8ad50319)))))) (q (q (q (q (q (w 0xb8c1998a01108d 0x1c444d14147828e 0xd0417180ff13fa 0x51e0a3850b02f6) (w 0xb8e0d381a111b5 0x146c2b5814312cd 0x15aa394c4ef0f06 0x153246dc7830286)) (q (w 0x7439449fd803a 0x288e038854c9403 0x1c642478ac70815 0xc7c26e84d5093e) (w 0x26ac03a89ca958f 0x15c256ac04d1357 0x1cda57ec63100e6 0x1c1c384873f04fa))) (q (q (w 0x7428d4b0986ca 0x2c4e025803e9623 0x1432500c04d1401 0x4842b88143003e) (w 0x484318874d008e 0x50c2a0450d828e 0x259e1b2896715ca 0x161439a8143158d)) (q (w 0x15324b3c01d12ce 0x19741b28ae51402 0x27fc4b381290e1e 0x1c3c188814700a6) (w 0x259e023850d0252 0x1c1c384833b0e6d 0x1d6429489d7046e 0x3ac22b85390a0e)))) (q (q (q (w 0x276c4fe475986ca 0x1c3c32e84570a0e 0x742a049db8252 0x27f603a8073008e) (w 0x288c2b949db93b6 0x2b1e023801d1403 0x14340a389db12cd 0x51c026878292cf)) (q (w 0xfbc39f49db92ce 0x1d6419d82b30fe6 0x14a411d89d70e0e 0x115c29c80f30a0e) (w 0x1d66094836501d6 0x1c3c3ac804d09dd 0x1d6628689db12ce 0x29223f9c0470ad5))) (q (q (w 0x259c4ed875900e6 0x744a585608eb3 0x23fc398820505e2 0x1b0c36f86870bce) (w 0xaac3b387169297 0x1c3c4a583110256 0x1d6447187590a1a 0x15840268b108e2f)) (q (w 0x1d64330871700ea 0x1d660128717828e 0x27bc29c85291611 0x8dc11d84570a4a) (w 0x15aa4a5c8ff0e62 0xfc028804b8096 0x252e4a582ab0576 0x2b3c39a80230d39))))) (q (q (q (q (w 0x2c4c38a473591fe 0x51c4a587350556 0x1d6438b850d0622 0x127c38c83ba8a1b) (w 0x1c6a1ddc4dd09aa 0xeec18f83bd0772 0xeee355850c8773 0x224046805702d1)) (q (w 0x12e171804b099e 0x1fca171c3b90789 0x2b521dcc78300e6 0xeee1dd8717028e) (w 0xeec38b802511c5 0xef64768a828777 0x114c13d83671519 0x134c11f889513aa))) (q (q (w 0xf161d284570a0e 0xf1426ac01d0ac9 0x1b9c34785ef0d8e 0x199437d817901d6) (w 0xeec3788611028e 0xf1601483bb0c1a 0xf3417982f111b9 0xf143528231122e)) (q (w 0x134c373868f0bde 0x1bc41d284570a0e 0x1b1c32581210df6 0x3bc26a43c58776) (w 0x1bec0a38665078a 0xf161dd860d0776 0x1594026801d0a59 0xeec33283c500ea)))) (q (q (q (w 0x70435143bb828e 0x5e42ee880a878b 0x19741d5865e89ab 0x12e028804a89bb) (w 0x14ba286c2691525 0x1d322eec4ef0756 0x1f2238ac147004a 0x2432e86630952)) (q (w 0x1c5e01f82ab0982 0x243c14c83c50ddd 0x1bbe023858a878b 0x115c24b88ad121e) (w 0x1c5c47f82290982 0x294429c87190e92 0x29540a3803f0556 0x9402983bb0e2a))) (q (q (w 0x1c5e0748a1a8e2b 0x1bba2f6c5ed0371 0x1502377c663115a 0x1d8238bc5870e2e) (w 0x1343c3471b9552 0x218a3a6c1210e6b 0x89c0d681b5041e 0x243c37747598e1a)) (q (w 0x125c29284c10452 0xeec22b87490e66 0x1c5401f82ab0e9a 0x1342ee46ef828e) (w 0x17b2377c7150dde 0x1bba0d9c1b30486 0x1c5418881470096 0x1bbe0a1886c8097)))))))))) (q (q (q (w 0xd4411381c10d29 0x1afc1eb8363111a 0x11841c581f30722 0x13d411480c5065e) (w 0x14dc39986c10a52 0x48435f83b30a72 0x118615586c50c76 0x22b438ac0470af9)) (q (w 0x1ccc24b85250452 0x4840a3865508ae 0x1a523a6c2ab0c76 0x17543a683b10052) (w 0xfc2308a550d7e 0x15f2014c3bb028e 0x149411488ad008a 0x195422b8733092e))) (q (q (w 0xfc155863b0242 0xeec0148b07028e 0x152a014c0530096 0xec431b404b8466) (w 0x2c3c37544618c86 0xeac1d8869e8e9b 0x15023a6c74d0fe7 0x2b1a436c07500e6)) (q (w 0x51c02683b913fa 0x2a6c2cc40298052 0x14c01383068773 0x5e42968435096a) (w 0x18441d981470cca 0x14b400e80290de2 0xa429680250052 0x307809a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1842008533760098310),(5,1026919682631073931),(7,1026919682631073939),(9,80274013634576),(12,8707890122473807872139),(20,74961887142610023899471966),(25,7504776310693683339604203655258151),(27,101167352152230),(29,10537345171),(30,14362787926),(31,14362869846),(37,648571678091763770),(42,117659959230603),(50,120960843423901),(51,13872496542763753201720),(54,1117022464725385373),(61,30225580726326077036027943),(63,106663836270730),(64,106664104706186),(65,106664641577098),(66,15234908298),(67,26911473698),(68,106663970488458),(69,106664238923914),(70,106664775794826),(77,107214464712872),(82,1324087980348203014),(83,1324114368627269638),(84,101167352111273),(85,1121523315976298665),(86,127005942538409),(88,100067236446375),(89,8486331036855224877224),(90,126456052383911),(99,2435231451799701569542),(100,11544125578),(101,11678343306),(102,130303940485286),(121,21270102383928393957570216545164329007),(124,12987052816778052313120),(139,4722830405312002261039),(142,1860057022230937659),(143,1378133375436873746),(144,516155),(145,1103483076057931942),(148,95663820357678),(151,1085497268072161446),(163,1116998822741934174),(165,9150666047630171045977),(166,1117015867252219962),(167,16712081601),(176,1121523315305160857),(182,14362878038),(184,6711361570),(186,109411845440759198718222378),(189,132504104657065),(190,68917073748281861346967709),(200,12953395367),(210,14794739153262386675778),(217,614091105752709606192388309186),(228,3991983132060480036269529638309424365511966791),(230,69823878811473872481214658),(233,117661570236615),(234,8486475169637634523336),(235,69521130771167260737863874),(236,1121523315976626377),(239,891425031574052348567116070950),(250,2028466291749516073564784185065478),(251,109411845445267745342595114),(254,13691871370),(256,13355938164155175641165),(266,8892326058356624605360),(270,272373408220917990300324544582),(309,16617317566374386972368890594213511174),(310,75264192600716640590938286),(312,14363033811),(313,14228807826),(315,30226576990133040641015874),(324,4243192539750364536882),(325,1121520015294005401),(328,9003002018100078502036),(335,1085497268139204777),(350,2434136767347830231678982132613144),(353,8412692696941886718105),(358,778327),(362,9187505488733100589209),(366,1026942225639678146),(367,1117015867454570701),(369,21270102383924464616588045829473239072),(370,9150593986187239162008),(373,1121528813870399686),(378,30226576990133590396829762),(386,316947410253454002462005059616),(387,9150620989088137486430),(388,13577348635934797389872),(389,11142869348494382333999),(391,1504258906229702735),(393,132506990485703),(405,8892393620597372199057),(408,194620672491619),(409,227),(410,100059182391339),(426,108202698242195238399959087),(430,16376365165),(436,12322934004626561294353),(437,1621357445551800392),(438,540489686490611746),(439,75264044999739703767351453),(447,1080992019110232232),(448,1117020816129196200),(449,1117024664621220008),(450,1040455771153162409),(458,500915750973232424705161973518060919259202),(459,200118633341004),(462,9187564032778806075537),(464,131957301805228),(476,864776900026572833),(477,74962256289190917616443486),(478,111830066050899828258783266),(482,103371644007117907223576663),(483,316947410474810426097557692478),(496,132506990485680),(504,75264487744095128357609640),(505,204517216788564),(508,136355885252788),(510,299616854830487293131156373538),(513,7464243683368047276311046189948976),(515,61579966644258),(521,131957033476281),(526,1121521666642010306),(538,1909596618132013118),(545,1540284404713799705),(546,4685796227187843842207020829048887),(547,747749032988717620942231429162),(548,14942272563558670942214),(549,26039058466),(550,27448344610),(551,3449143),(552,21269940117222110271084279698156814368),(553,316945899096188491924010156064),(554,3547439),(555,1860057022230937662),(557,3186971),(558,3689592034413173293062),(559,8892357580805304238225),(560,126457662529594),(561,1945625415150977086),(562,27112800290),(563,1013428675495166120),(564,3186983),(566,54979474079787),(567,98967590600818),(568,3383599),(571,1364661063220183102),(573,13893132383),(574,3219763),(575,3383607),(577,69521499588894111922782255),(578,163354646046384696539016463816118745096239),(580,3547447),(582,3350841),(583,11806425149669892284448),(584,132506252443793),(586,9799024707),(589,60149838711522203334233303322200457250),(591,3547457),(592,38689684934736803283787826),(593,2028456387322359838346025126608914),(594,916111901088998416896095567906),(595,1878064824006098994),(596,103367400792108542938767439),(597,14942313105852063088706),(598,15052993570294320398402),(599,1026942225639629000),(602,3481935),(603,3514703),(604,3383639),(606,127004733939783),(608,3514711),(610,109411771653779054783848495),(611,9187564043225576104141),(612,3416411),(613,2974043),(614,3514715),(615,873799495061749898),(616,120956212363402),(618,316945898985377403299134963729),(619,96216931745808),(620,132505111232685),(621,11677458487),(622,126456723005504),(623,3252597),(625,13909340484717530333222),(627,2941263),(628,15101304890),(629,2170475350252355925755882562535503),(630,8892357580805304344770),(631,126453636218982),(634,3416427),(636,72846340898429289400500397),(642,9799024754),(644,827018908129880225243970019415),(645,16175136961),(646,111829881547431942942285874),(647,15101141149),(648,50183062931905227907076601304697929775),(649,3383667),(650,19276138688362129712189646713336971302),(651,287236849716500806075570118703),(653,131951194357872),(657,10470178954),(659,287236849347507371761057022026),(660,3449191),(662,136349240868984),(663,9799024746),(664,284758853980834193189330411567),(665,4169401060405654708286),(666,132506721296433),(667,1873567821113049150),(668,1891582219622531134),(669,15369126026),(670,15680227915793647288390),(671,134155519885489),(674,7464483870335431241857682461565031),(675,8265069165717538734161),(685,810742502202146832),(693,83572682735640),(712,114363102478407),(729,1035926881885814886),(730,1121528812326559913),(732,100065357152310),(734,12416393279),(736,118210386018368),(739,100949254004974105169363023),(740,12802535834795855437898),(742,113259496685646),(743,9187505493132220924098),(744,963869287847886934),(746,9799024730),(748,75264044999737504878420162),(749,1117016415599493277),(750,126453636218991),(752,316949224343168704206558650393),(754,1116991675178483832),(756,118761685942470),(758,614091105752709608941368705218),(760,1671371),(763,124806650757288),(767,200118633341003),(768,684626314707550241),(769,232756908816962648371146121258),(770,12618581870389326774360),(772,596757225045801650684908077250),(773,1040455773099507878),(774,136351723896952),(782,1843357),(796,1008923972396064826),(828,8412728729037776109713),(852,1008923977161121878),(853,16108011631),(854,13825359983),(859,98966583836818),(887,113643749955257344492838937),(895,200118431989836),(896,864786795631353905),(897,114363101438023),(898,131956832059503),(899,1612349146718330947),(900,1612349146718330915),(901,1117024664621359281),(902,114363102494918),(903,131956831797359),(904,16174817453),(905,2941231),(906,12281659416),(907,91279507839656994823069720),(908,3449209),(909,465525387628749518235464580135478538813474),(910,2596448045819606860651415803920416),(911,1116999922856960055),(912,96718234961208694821560337),(913,105565331505215),(914,13577312604388730871887),(915,299616551934922587820161171488),(916,39881505303171235725113933944234303520),(917,3088695),(918,1040449725382910156),(919,316949224343240765649289986104),(920,316945899096188491924547026976),(921,316945899096188489724986900512),(922,12282052666),(923,3689727158896883679266),(924,1085494518957547718),(925,3481959),(926,316947410622438425180156444710),(927,36574286196931022201487422),(928,74962256293719262832951494),(929,2596428235152164072848717919936529),(930,16174817385),(931,490950640211165218),(932,1927611016641495102),(933,106389641527148872540037137),(934,15436726383),(935,12214345791),(936,13651113095329869389874),(937,1835103),(938,8486466127797655748697),(939,11677474879),(940,9150670554527931424966),(941,132506722082992),(942,1044962122311065775),(943,559606930624056423382736355374),(944,12618090910408166268998),(945,132506252411087),(946,16711688345),(947,10268360758),(948,8412728728487013359761),(949,120959232549021),(950,12214722614),(951,118209714241582),(952,3514721),(953,9187577554574884929689),(954,132506252411081),(955,2744623),(956,123155772350529),(957,123158188490881),(958,15100780692),(959,123158188269626),(960,123158188269658),(961,105562915291200),(962,123155101335648),(963,9799024698),(964,1026944424595808450),(965,1040449725382910154),(966,113261912383542),(967,136903694680245),(968,1026944423991722137),(969,123709890822338),(970,1026944424931295426),(971,13651113095330943262770),(972,3481903),(973,123155100991566),(974,8412728724089973891266),(975,8301989711202151415872),(976,1121528814205796553),(977,15369683039),(978,7822338331541016559754),(979,1026944424058937538),(980,15101304922),(981,2810167),(982,3449175),(983,123708816728209),(984,1044962122311327951),(985,36574175430877293685628960),(986,2810191),(987,12953444525),(988,75264229273503114548084790),(989,9150593984536427307062),(990,2892119),(991,9150593972441799458873),(992,316945898985363888102206423078),(993,1621356895795740719),(994,113812339572800),(995,1121530463137759433),(996,105562914799680),(997,767575416430541658444316205106),(998,96217468616728),(999,83570467921944),(1000,9187564039927108223160),(1001,1117010363989803073),(1002,1085491220087185486),(1003,136352327802993),(1004,8301989706254349369408),(1005,886398317388842358911785164847),(1006,136355549806721),(1007,136354475802753),(1008,1117015865105063990),(1009,69521389052606440527167682),(1010,15101239504),(1011,1044962120432017583),(1012,1035891143059628115),(1013,126450683011155),(1014,927847083804196911),(1015,927847088032440384),(1016,15503745190),(1017,13825335399),(1018,1008869545362612320),(1019,1117019166458519654),(1020,9150670557827942449320),(1021,4722803379867558158368),(1022,1085494517279621265),(1023,132505715417264),(1024,3481969),(1025,16107552879),(1026,9187564037178329309393),(1027,123152752181295),(1028,123156980162656),(1029,96718788228417968880746513),(1030,3449203),(1031,7084382987553988771984),(1032,1035927975893524519),(1033,3039543),(1034,316949224121852815167011143736),(1035,11474370266987869519942),(1036,123151745146923),(1037,136353267253343),(1038,3800479675433942835218),(1039,113643749955256794804297784),(1040,13892010000),(1041,5234966544),(1042,13872496542762679066649),(1043,3416435),(1044,91277958146519967740583974),(1045,287236849790274271574143680582),(1046,1116998267818156087),(1047,3481963),(1048,1116976274834137143),(1049,136351119769643),(1050,128106058088617),(1051,74962256293719262833090758),(1052,108202919603130169624551471),(1053,1116992773347090489),(1054,792320315233275877971072516128),(1055,131948845293658),(1056,13651108582383788974135),(1057,136355885293748),(1058,131955220668523),(1059,74962256293718160435437736),(1060,36574064750412851428327456),(1061,287236849790292288171676418122),(1062,13687979557481947414570),(1063,1121531012490952889),(1064,819754099772031039),(1065,1085491220020134095),(1066,15839494261),(1067,1080959577744744497),(1068,1080943079768596527),(1069,1116998270905163831),(1070,12885680192),(1071,1085491219147604166),(1072,1099010815867715793),(1073,74962293209726508034818248),(1074,8412728726839155589314),(1075,9187505493132019597506),(1076,1116998273120706712),(1077,864749956622573611),(1078,684626314707607585),(1079,1035933475129811008),(1080,7084382990303170535576),(1081,136903694032953),(1082,117660026224735),(1083,15369617503),(1084,113259496685663),(1085,1116998822675251352),(1086,8892357587952331268290),(1087,113261912252470),(1088,113259898986520),(1089,15101264077),(1090,614090803336724210853124178064),(1091,14362984543),(1092,16711688375),(1093,15101296841),(1095,121506236194840),(1096,100953791935541435110654031),(1097,119311374598343),(1098,106389641527148872540094481),(1099,136905573990569),(1100,123709823754385),(1101,38689574245281106435366974),(1102,2028466290842674116885172300431366),(1103,127007620407462),(1104,7505387856700236751735356517859387),(1105,1121528813870252208),(1106,9187527987483609186358),(1107,8412728726838417309849),(1108,132502963167313),(1109,132505110650929),(1110,62480206769714182103696266515259326489),(1111,1544768760807088178),(1112,1286237),(1113,1080977169931051089),(1114,126457662529583),(1115,126455716888743),(1116,9187577559523492823249),(1117,1116992769656299574),(1118,316949224121807761576336703513),(1119,272376128562311580641281949721),(1120,69521204589670402503540930),(1121,1121523315976560841),(1122,1504264404458922058),(1123,810743601982406702),(1124,130307229155533),(1125,35365286531782856464203842),(1126,13208413754460270772294),(1127,1121523315976634537),(1128,1040438728521531560),(1129,1121523315976364201),(1130,70126220951341723301773506),(1131,1121530463808970968),(1132,9003074067446503940253),(1133,7084234351721438978105),(1135,123709823770769),(1136,132506789093545),(1138,1040450275608510671),(1139,1121528814205984976),(1140,96718234826095207838384153),(1141,450396249506594822),(1143,15385080012813586153546),(1144,1508769654561849426),(1145,1026944424058880194),(1146,1581113),(1147,8412728729037172129949),(1148,69521130771167260872081602),(1149,16617195862012337906097615151594356742),(1150,2028466291749552967052931537059858),(1151,299614738546193165876399161376),(1152,4132543606553617956898),(1153,284758853980834210783664201807),(1154,1020120927506570785450281861200),(1155,9187577559522351972561),(1156,126458401571015),(1157,1052321879881005027065485606982),(1158,14564319433),(1159,1540294300586934359),(1160,132504104665233),(1161,1026942224498704541),(1162,105563586306145),(1163,12987016787981905813536),(1164,112443752355270242096283730),(1165,127008761258150),(1166,132506989699153),(1167,16174817425),(1168,819754099772031030),(1169,124524082079557739037982752),(1170,8892357587952868163778),(1171,9187564045974690799824),(1172,9187564037178396377293),(1173,8892357587952868188354),(1174,972895731240804553),(1175,14430118089),(1176,127008090284233),(1177,1666466566462398514),(1178,16617195862012337906097615703833329682),(1179,1026919682631073959),(1180,1026944424595751106),(1181,8560329705972183711912),(1182,136905572950073),(1183,70126220951324129169359015),(1184,1040432681274704047),(1185,9187505488733838868674),(1186,96768768704678),(1187,70126220951343373106135234),(1188,136904768413877),(1190,316947713149072761414828572734),(1191,136905037152437),(1192,132506789224641),(1193,1121523865061089449),(1194,132506252288153),(1195,1121521666642018498),(1196,1121526614914212056),(1197,16174817455),(1198,1044962122311000233),(1199,299615645461891783585207672888),(1200,106114684625049),(1201,12953493657),(1202,12953428113),(1204,1040428282691289257),(1205,100065289551926),(1206,819717261098623030),(1207,869296444452053046),(1208,67707852753721205614714937),(1209,1117025214175502509),(1210,15975375797879564525610),(1211,14429536346),(1212,1040455772025569454),(1213,684600475714592801),(1214,13356465086961449254954),(1215,131955220668463),(1216,123159731503182),(1217,1121521665433944159),(1218,118207701663768),(1219,83572145438744),(1220,1040455773166624934),(1221,8523413693780991590574),(1222,1080943079298834479),(1223,111829918476942290041921591),(1224,1103505066894467201),(1225,11437499272096421175334),(1226,125908511481958),(1227,15369633904),(1228,873799495061913738),(1229,1121528813870399654),(1230,9150404794861318774800),(1231,111225898279992691517685777),(1232,108203104102101054196080678),(1233,8412526042313250930856),(1234,98967590600762),(1235,864790096045736000),(1236,576511335140450366),(1237,864787345521254433),(1238,927820695726858321),(1239,12416573609),(1240,127008760193063),(1241,12886392895),(1242,10268098606),(1243,255044061059643080644877484079),(1244,72846340947976033335263408),(1245,106115221545129),(1246,13355929156955920621615),(1247,1761343),(1248,8486335539904828006570),(1249,12322906976431257542726),(1250,827006212637454467507553959990),(1251,123708816728212),(1252,12416622749),(1253,11745247248),(1254,7084360467906450227263),(1255,8486321992267675230262),(1256,136902151110825),(1257,8412728724089973784721),(1258,111225898279992691584794671),(1260,120958695678109),(1262,1121514518809747640),(1263,1121528814205984944),(1264,4722848418062922276926),(1265,72846193360509896266252482),(1266,16711688373),(1267,58),(1268,7637825846010816356518),(1269,12953444497),(1270,127008760971369),(1272,279807396055134078693114658850),(1273,126457662898287),(1274,98967590600810),(1275,9150269687976908496983),(1276,1121502422503882858),(1277,12953510069),(1279,1117015867252736089),(1280,7084234350619175419937),(1281,7896134288640320413774),(1282,1080981022584717456),(1283,70428415467721786926940354),(1284,1008923974476578905),(1285,1008889887065841751),(1286,106115221545133),(1287,96768768655499),(1288,96217066455118),(1289,8855364996965891448886),(1290,7121262966551994310710),(1291,68917073743778261719703746),(1292,8412728725739174199490),(1293,1360145915297792047),(1294,10268786742),(1295,1008925627905581208),(1296,1121528814205788361),(1297,7084198295981418356761),(1298,927827294809759825),(1299,136902151102633),(1300,136905573728361),(1301,12618117945200271351833),(1302,16711983320),(1303,8855504614606821982352),(1304,16175112368),(1305,272377941729657552404864426058),(1306,614091105974070521880817033383),(1307,9150666051479267508390),(1308,136903225057464),(1309,1121528813870317752),(1310,7342512084220191304976949219582001),(1311,284758551638698843234070356047),(1312,15571148995),(1313,11437499273745889951799),(1314,10201063448),(1315,8412728729038178869442),(1317,810742502202212376),(1318,927840490828922958),(1319,1062946280761041034),(1320,15435948079),(1321,11677458478),(1322,11677712430),(1323,75264524642109965081100456),(1324,1008919573410086987),(1325,12215238719),(1326,616566986089552809718844162242),(1327,1026919682631073948),(1328,1008905284121591904),(1329,1597596),(1330,702645114417979425),(1331,1026944424931295388),(1332,125359426871496),(1333,1080969473349263407),(1334,12322888965331752706065),(1335,13825335343),(1336,136355549028417),(1337,13825065023),(1338,7158165463547868733606),(1339,13577312602188029632529),(1340,15571148966),(1341,15680227917992938979370),(1342,1121530463808970936),(1343,136903694917816),(1344,1396179110363332663),(1345,13726043988680449474610),(1346,1121528813870055605),(1347,9187564041576979857602),(1348,9187505493131415535773),(1349,8412728728487013326993),(1351,8892398121998244970690),(1352,75264672261099652355055810),(1354,16107044922),(1355,7650885666),(1356,111230326070596805665177648),(1358,108202919603130170765598758),(1359,15436636262),(1360,1080962878159519856),(1361,111829881506892948957519927),(1362,49483661017160),(1363,1080925488857841736),(1365,1121528813870252237),(1366,886399828804411835974293053487),(1367,11437733490063571353655),(1368,106110926061674),(1369,136347495292971),(1370,131948911910955),(1371,109412029912708484048576559),(1372,128106058154153),(1373,8855301930079440609313),(1374,98967590600794),(1375,8855473044873370263623),(1376,58491062446391488167112047417361137696),(1377,1116976276981882938),(1378,136903694672053),(1380,136902151053457),(1381,8486186877131357364311),(1382,98967590600860),(1383,2596428236965331441346726110674976),(1384,927820695726727249),(1385,9150666051479267893455),(1387,127008962789574),(1388,132507057529009),(1389,316949224232528776009641082936),(1390,8855085706165807865899),(1391,14564311239),(1392,8855504605810728960144),(1393,85765866774571),(1395,8855401009271242760281),(1396,963853889651286074),(1397,12953510045),(1398,1035877398157582407),(1399,106664977424522),(1400,113812474011794),(1401,123155101392992),(1402,1117010365533331514),(1403,72846193360509896333213849),(1404,8892357587952868016281),(1405,103371643597290340931526735),(1406,864774697848881185),(1407,1035951073422860384),(1408,1049435481946030249),(1409,15435948090),(1410,15436316783),(1411,15435948122),(1413,1950117466483327023),(1414,869295344940548252),(1416,131951194415216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a72308c33306c1 0x1a82446c6bf061a 0x155a46ec6c3061a 0x9c43a48e3861a) (w 0x50c2284875910e 0x10bc219842b06ca 0x21d6029887491db 0x1d4c4a5c7950645)) (q (w 0x6740cf822692cf 0x6840ce82a093af 0x133c023816893b7 0x10520b4c08d0112) (w 0xb142f649ef8842 0x27f612482c7057e 0x29261a0834307ad 0x92452489fd12cd))) (q (q (w 0xc9c3a949678ea6 0x18dc186863a93fb 0x20de56b8836951b 0x5a40d3819d0e81) (w 0x154a29dc0850a76 0xc943a948e391c6 0x2b61c280ac9527 0x6e21c2c13b1501)) (q (w 0xb1c16286e90d22 0x72e0e587949537 0x21e6006801110f1 0x2aa62a1806f0acd) (w 0x2b1e43b88790f29 0x15e24fec75313fa 0x23cc3a94ad58562 0x102a56bc9fd08f6)))) (q (q (q (w 0x181c0a080a109c6 0xa8c164802b111e 0xcbc1b28329064e 0x1cb44b386d90dc2) (w 0x1ba431286dd0dca 0x10bc2158ad7036a 0x27f423d88750ea6 0x1584037858889c7)) (q (w 0x21d4166803c8c0f 0x28da271c4e30e5b 0x1b12044c07f0112 0xca2186c6a3061a) (w 0xf43a984e3058a 0x23b2271c2cd10ea 0xdc44a3488f81de 0x1e8c336898291db))) (q (q (w 0xca416382cd110e 0x1d4a166c4e30ea6 0xb34443892f158e 0xb34114888e89c7) (w 0x221c49587528f47 0xd6a447c87910ee 0x22341b1847f155e 0x1c843d18451092e)) (q (w 0x10cc215806f01de 0x5041668229085e 0x20da215c87510fe 0x11fc5404433853a) (w 0x10cc4468365120a 0x238c546842b10ba 0xc9415182bf13a6 0x10bc0a08333061a))))) (q (q (q (q (w 0x21dc44382cd0452 0x206c43a887f10f2 0x1d4c271888f11ba 0x22041648324861b) (w 0x138c4438753061a 0xc341638324861b 0xc3627188870ea6 0xc8417b82250bd1)) (q (w 0x10ae18682cd0ea6 0x21941a28343084d 0x90423d842b1526 0x1cb41668753061a) (w 0xc364328788859b 0x10ae37086890371 0x1852217c92f0f29 0xe9c379443390b6))) (q (q (w 0x1d42a94451908a 0x195223dc6970ca2 0x157a271c55700ea 0x25ec32a472180ea) (w 0x197c03985868e5b 0x1c8639086ce8ea7 0x21b42bf806f0ab1 0x19441d6865e8f47)) (q (w 0x1b041d686949037 0x28423b80de90bb 0xdf44a94477859a 0x2114228869e90db) (w 0x211612b832888a3 0x26ea43ac01d0a5d 0xd9453b487782b6 0x194421d86a490f3)))) (q (q (q (w 0x166421d85b090ff 0x1b1c21d86549103 0x223617f8880910f 0x1f5e3eb8a710cc1) (w 0xcfc04983411275 0x1d4e3a986ce911f 0x237634b83ad0d9d 0x16623fec1010ff9)) (q (w 0x110433048e39552 0x280432b4905887a 0x10dc37949538f46 0x10e435249678dee) (w 0x10e42f2497b8d2e 0x10e4367498394c2 0xb3452a80c51066 0x1b1c21c86b89377))) (q (q (w 0x2806162879493fb 0x29c62ae80a10a91 0x15aa53bc01d0b81 0xeb42d54a8d803a) (w 0x7ec2e482ec9527 0xeb437b45c9859a 0xb3414a4aaf8d4a 0xc7e166831e852b)) (q (w 0x1d2a18dc2cd0635 0xb34176474b859a 0xc76166831c85db 0xa6218cc2cd0631) (w 0xb3414d4299859a 0xa5e16682968537 0x88210fc2cd043d 0xb341114221859a)))))) (q (q (q (q (q (w 0x1cc616687308447 0x128244ac2cd1129 0xb3445e44a1859a 0x115e1668456917b) (w 0x118a397c2cd0e5d 0xb3429c4463859a 0x14de16685368a73 0x10d23a4c2cd0e91)) (q (w 0xb342934435859a 0x178616685e08a4f 0x4a208ec2cd0239 0xb343994129859a) (w 0x1f2e16687ca8e67 0x253239ec2cd0e79 0xb34393494d859a 0x22fe16688be8e4f))) (q (q (w 0x1cfa229c2cd08a5 0xb344e2473f859a 0x180e1668602938b 0x212252ac2cd14a9) (w 0xb3447f4849859a 0x1f0616687c091ff 0x26da08bc2cd022d 0xb3456049b7859a)) (q (w 0x1ece16687b29583 0x1d0a563c2cd15b5 0xb3457d4743859a 0x2056166881495af) (w 0xa20a3c2cd028d 0xb3426a4029859a 0xf1616683c489ab 0x2b3a1ddc2cd0775)))) (q (q (q (w 0xb341714acf859a 0x3ce16680f285c7 0x16ba166c2cd060d 0x53c37c430785fe) (w 0xc1c1914adb887a 0x1a344a5430785ae 0x24a4433494b8dca 0x1b9418387951296)) (q (w 0x23dc40243078d1a 0x1b9443e82d104aa 0xc1e18385af0d1a 0xa5a4a5c4c10531) (w 0x23b2572c42d115e 0x21f2476c2eb033a 0xf7a57dc1a3067e 0x2244358487190e2))) (q (q (w 0xd5430f489183f6 0xf321aac6bf0d4e 0xae42564b0986da 0x49c0b142b9856a) (w 0x7ec062860282c7 0x2aae1278aaa8c07 0x1e7419282f90b5d 0x255c34686e50bb2)) (q (w 0x2c4e34686e5161f 0x48e0a481230831 0xf2a58ac2150651 0x134c283831d0412) (w 0xbcc18e4209846e 0x2f4054431d8456 0x2c661fa88d6962f 0x2c6e47380cf1145))))) (q (q (q (q (w 0x141237fc0c50dfd 0x2c7e0218b1d803a 0x1cc03a858b0ac6 0x1d243b883189643) (w 0x1bf2591c4390556 0x22c45918b258eca 0x11c0248a5b0d6a 0x1a8c568858b076a)) (q (w 0x9401380710c1e 0x2c84331801d0ac6 0x2c8602185049163 0x162c0388b1d0ac5) (w 0x18a458c8b11642 0x16bc4588b1d806a 0x56c0aa846e9163 0x2ca617f8326964f))) (q (q (w 0x1a2595c8b10da6 0x1b943468b2b05ba 0x2cb617f83249657 0x16bc45886d31656) (w 0x2a5e2f58a969163 0x105a595c23b0e6d 0x230c05c81b9050e 0x1bf2597c37906b6)) (q (w 0x18c256dc43915b6 0x243c32a4b318242 0x2cd622e83569667 0x2cde18787b50951) (w 0x2c6a59cc0af06c1 0x101c28b4b3b8492 0x2cf617f85988a2f 0x212a265c4cb0711)))) (q (q (q (w 0xcbc275484b8852 0x2d061998946967f 0xa6a5a1c0dd0251 0x20740634b4584d2) (w 0x228419d8031038a 0xfac1a8870706a6 0x209c29481750712 0x10a425884b309ea)) (q (w 0x2982018c1fb065e 0x1f12063c9a70882 0x11044c047c5809e 0x276c10b87d10f8a) (w 0x214c5248a468f8b 0x22864ed87df0492 0x26065168a4710a5 0xe6c20a8991018d))) (q (q (w 0x291e510837b1323 0x22843e2802b101d 0x14c48a8482968f 0x2d1c46c80f50252) (w 0x131c09d80e7085a 0x6e41cc83d7081e 0x13b44c080bd148e 0x22843e289db145a)) (q (w 0xf6c1bd8a8e898f 0x28b427684c707ba 0x1e0a263c9db1142 0x89c00d851b087e) (w 0x195a3e2c2a10072 0x241648286d1087e 0x1f5c516879d0f89 0xc8c0e5890513b6))))))) (q (q (q (q (q (q (w 0x1f5c51689050f3a 0x24120e5c9db098e 0x131e0db89db0f12 0x197c33184850c29) (w 0x1f1632c864d0cba 0x1b3c36984850c41 0x245636486730d9a 0x1f1648a84410f89)) (q (w 0x23405a8a0f0252 0xf44063877f0292 0x9bc13f84270736 0x26041fd83b7085a) (w 0x4ec44b841513b6 0x228458c83f50832 0x205c540426f898e 0x198c30a8817865e))) (q (q (w 0x2456214865d0cbe 0x1b3c36988170c41 0x10a448a84410d9a 0x4ec20a83630efe) (w 0x23643bd48178832 0x205c0a480c70736 0x106413782a10376 0x26041fa8b19112e)) (q (w 0x72c0d784c71142 0x25c06341cb93b6 0x89a137c0990126 0x1034213820d053a) (w 0x250c276839907ae 0xb1c13789050582 0x110432742278396 0xb1c11384c78cea)))) (q (q (q (w 0x38430842278396 0x25442184268c23 0xf5c1ba86110222 0x6e40e8839907b6) (w 0x29244eb85ed0f2a 0x1f5c12482bf058a 0x72e0e582270fbe 0x89e325843b0c61)) (q (w 0x1846331843b0df9 0x1f5c3ef888d10a5 0x1e7c21f842a8ef7 0x205e1fa84148f3f) (w 0x19723cfc79f1209 0x109a446c6cd0882 0x10fc33148a18736 0x10fc2d649158df2))) (q (q (w 0x275c0e6870c9303 0x260459e8904839b 0x2414191898185fe 0x2924124826e948f) (w 0x1b3c220865e951f 0x109c4898778967b 0x90c0dc83f51172 0x9245478247098e)) (q (w 0x22e421389130b32 0x91c12181b907ea 0x1dec12484c7151e 0xe641bd88f88ef3) (w 0x275c1ed88a307ba 0x103c3f1842691f3 0x275c1bd837107a2 0x26441eb47e391f2))))) (q (q (q (q (w 0x1de42da81cb0fc6 0x108c51045b58ef6 0x2a3c2da88530f2a 0x16d63bd877913ae) (w 0x18824c8c3d10835 0x11042eb86d30a2e 0xcbc4268aa28a2f 0x31428b86630c2a)) (q (w 0x31c07a81290166 0x10643bf83ed07ee 0x1aa43c08b3d111a 0x7f40ff820d0646) (w 0x75c1be81f30036 0x264451088e707ae 0x1de44eb88f90b6a 0x72c2168429076e))) (q (q (w 0x16d652385178ef6 0x1e223bcc1190c8d 0x9043cf81b70356 0x241410b85b5048a) (w 0x110433145178a2e 0xb5c48245b58da6 0x10ec32f477b8fae 0x10ec4d3484d8dee)) (q (w 0x243428b49918bca 0x14b421d8782948f 0x291c4eb88f2968f 0x23ce3ef8249151e) (w 0x275c0eb8aab0371 0x29e25a4c24905a2 0xa1c53e880f01c2 0x239c58d83990372)))) (q (q (q (w 0x131c0eb88f906e2 0x291c54788f31692 0xd6253cc1cb0a2e 0x1d7a5a5c3710666) (w 0x264c06986210882 0xedc0a4877f14ae 0x1d7e09d834707f6 0x12243af88a1018d)) (q (w 0xd6c3b0809d0986 0x6ec19985b5165e 0xa8c1b88a7d1696 0xb743c081cb0d52) (w 0x2a3c27682870486 0x2282261c517098e 0x105a3afc517050e 0x52405a486190c2))) (q (q (w 0x2cbe4d780cd018e 0x1f140a88149018d 0xf4c3bf8b2f0252 0x1d7c430813b084e) (w 0xb741fd83b7085a 0x130c26384ed050e 0x291c5478b4914f2 0xf4e47981cb0a2e)) (q (w 0x85c3afc2410f3d 0x193c0dc479f920a 0x1f16215843f0cb6 0x1f140da81a912ad) (w 0x1f5c48282d10f3e 0xf4e523851707a6 0x1e7e28c84c1121d 0x1e7c430c85507c9)))))) (q (q (q (q (q (w 0x83c48a8269065e 0x67c151890510ce 0x12bc32a81cb0ca6 0x291c28b83d30cb6) (w 0xe3c4ba84fc8397 0x145c1218928841f 0x90c03281b88487 0x67c523865b095e)) (q (w 0x72c2cc851707a6 0x6cc2f841cb8cba 0x291c0e587d709fb 0x72e32d83d3033e) (w 0x197a3cfc02b0251 0x1ba427e41cb8396 0xf4c0cf8a470fae 0x90a27ec1cb0876))) (q (q (w 0x145c4338a47095e 0x23ce1e9819f09fa 0x4a442b8ab5041d 0x2454197802b0de6) (w 0x10a447986ed0de6 0x10fc1e981f3085a 0x72c21f89970396 0x83e124875e8397)) (q (w 0x145c10b82d10396 0x7f20e5c4fd148e 0x9bc257801b0486 0x145c27e81cb120a) (w 0x17c20e5c3d3148e 0x241426188e70732 0x72e0e583d30fbe 0xb443eb82490fc9)))) (q (q (q (w 0x1b0a0fec1cb0a2e 0x72a121c655087e 0x85c10744c3864e 0x83e0fe81cb148e) (w 0x12bc17d8a490f89 0x72c0fe820f0986 0x72e28b8a4707a6 0x7f6329843f0d65)) (q (w 0x2422107c7d30ca5 0xf4e4eb870d1286 0x1a5a0e5c0210395 0x12be0e586510882) (w 0x12a41c8890b097d 0xcbc21481c11206 0x137c0b78a828987 0x209c0ba839709fe))) (q (q (w 0x10a41a884e509ea 0x24141db87df07f6 0x14020b7c32f095e 0x1e41cbc3970892) (w 0x137e27284f502ea 0x71426f8709072d 0xedc214816f032a 0xe5e19784af120a)) (q (w 0xb9c48c827d1095 0x10a41c484f7101a 0x1b24220865889bf 0x99c26f82ec89fb) (w 0x17c0038521095a 0xd4c1a88015037e 0x14a426687070e12 0xe5c1c484f709f6))))) (q (q (q (q (w 0x7fc1cc83d706c6 0xcbc26186a91286 0x9bc48282a30852 0x13f43ef83fb098e) (w 0x1e042da84af03f6 0x99e3bf888d167a 0x239c1cc89431681 0x1f7c0e5826706e2)) (q (w 0x99e263826f120a 0x10a405081190a29 0x180c3c04397885a 0x137e257842d167a) (w 0x99c07382290efe 0x16d459b878089fb 0x24143ef89df111a 0x1dfa27fc229095e))) (q (q (w 0x87c25884f5098a 0x12bc214878103f6 0x13fc1c88b3d0452 0x1f7c22f82c10d52) (w 0xa8c13784c709fa 0x1d6a258c267120a 0x84c262c427081a 0x72c27e84b104ba)) (q (w 0x131c16e89050fbe 0x12c613381ed04de 0x6ec0e082eb1119 0x10a42da8269043a) (w 0xb0435482290546 0x117c3c081fb0fbe 0x131c1378267167a 0xbae19984af120a)))) (q (q (q (w 0x2ac4a780f5018d 0x13f648287df13be 0x3d407d894f018d 0xd4a27fc9050fbe) (w 0x39404e821f09ce 0x13fc26244e78852 0x4a4175825d0426 0x99c16e81ed0962)) (q (w 0x1f7c482826f098e 0x87a12ec1cb085a 0xcbc0ba84fb096e 0x219c42642678852) (w 0x99a175c25d0d0a 0x219c43f426783f6 0x12c612e81cb0cd2 0xcbc13380c309cd))) (q (q (w 0xc1c308426783f6 0x1bc43408866898b 0x139e12e865d0876 0x99c3388867110d) (w 0x12c411482eb098a 0x99e12e824f1462 0x13ee0068011168d 0x18bc280c11915c9)) (q (w 0x140228ac43b1076 0x28d428a86150866 0x9a410e81bb06c2 0x13ec43288a7007e) (w 0xdc4443822703f6 0xccc17584c509ce 0xf641b184b104ce 0x8a415184291462)))))))) (q (q (q (q (q (q (q (w 0x139a133c25d049e 0x7ec4a3821d0382 0x221c262833304d2 0x26443282eb007e) (w 0x10a443f84fb1322 0x93c11482a30396 0x9a4519451584ba 0x27d455e85b303f6)) (q (w 0xfc57d8a4d11da 0xc1c16382d1129e 0xf5407a80fb0a2a 0xa8c0e5842904ce) (w 0x99e12e83210452 0x17544818a4109cd 0x219c336800d0022 0xe441518307058e))) (q (q (w 0xd0c17584b1079e 0x145612e824f04ce 0xf3c27d81cb1681 0xd0c28a84fb10ca) (w 0x145e12e824f04ce 0x139c2628903041d 0x13ec43288870a2e 0xe4425882eb0a2a)) (q (w 0x93c15182670686 0x1ddc06f426784ba 0x89c04e80c5043e 0x6ec0e084e706c2) (w 0x7ec1078269043a 0x12c41758333110e 0x10a40db82bf05a2 0x4a412782290546)))) (q (q (q (w 0x974262842d04ce 0x13ec3748924844f 0x145e1b88a408a2b 0x145c2738b370ce1) (w 0xa8c258887d0cda 0x14541278a9b0452 0xedc12a87d90876 0x28c228ac25d0642)) (q (w 0x17c604980970222 0x17c426282270a29 0x89e12e825b04ce 0x10ca133c25d0fca) (w 0x7c44a344339076 0xc9a28ac1b910ca 0x72c28a85f185f6 0x292427d826704ba))) (q (q (w 0x130c1074515844e 0x17b40d682c509ce 0x213419988870a2a 0x99c11382a31492) (w 0x72c43f825d098a 0xbbc176420f89f6 0x24c04b899084cf 0x130c54f44e78132)) (q (w 0xbac33685170ce2 0x89c15184b110ce 0x97410782c7098a 0xbac17d892885d7) (w 0x89c12e820f1492 0xc9c114821e841f 0xb443e282fb0852 0x974107877b0fae))))) (q (q (q (q (w 0xa8c14b84bf096a 0x7f40fd891504d2 0x83c12e87d7058e 0x1a820fec20f0486) (w 0x89e0e58651087e 0x89c0fe843f0de5 0x89c0fe865f041e 0x260448241fd841e)) (q (w 0x90e0f381d2841f 0x9a42e3832f11e1 0x24140fe832484bb 0x211449c420f841e) (w 0x1096212887085d7 0x105221fc9db0cd9 0x9b2258c8d7140e 0x278c460837109fa))) (q (q (w 0xfd420f84210626 0xa840e58a2d0962 0x1dd449c426d83fa 0x1f7c27d84e70987) (w 0x1092262c20f03fa 0x1f4443e89e3081e 0xfd41fb81fd145a 0x12c402480530efe)) (q (w 0x83c0fe81cb13b6 0x1aa4596859e884b 0x108425844e783fa 0x13ee0fe89db0396) (w 0x7f44ed833304d9 0x9a426284e700a6 0x16d2136c261041e 0x9b430884c5860e)))) (q (q (q (w 0x2cb42d0426d841e 0x9b43c0826d03fa 0x1f7c0fe89ee84db 0x1dfc3018b3c89cf) (w 0x8a407384ff0252 0x10b427383d707b2 0x9c2273c781041e 0xfd421344fd83aa)) (q (w 0xdec0fe81cb09fa 0x1f7c10784e706e2 0x145413f84fc8a2b 0x72c273837b06e2) (w 0x139e3ef820f03fa 0x1c2438381c50891 0xfcc294851f06a2 0xcbc1c4884b09ee))) (q (q (w 0x223413a877f0b6a 0xd8c1bd83710372 0x131c137820f0852 0x2cf40fd87df07f6) (w 0x212c1f68414838b 0x16d413ac1fb065e 0x9c21f9c7df03fa 0x2c641ac81b9039e)) (q (w 0x71419983f3111a 0x139c1c88399167a 0x1f7c136820f03fa 0x7163c084c704de) (w 0x90a0e7c41f11ad 0xccc3018359084a 0x8a43c081cb167a 0x31c07a812901ce)))))) (q (q (q (q (q (w 0xfdc1b8841b017a 0x239c21689df11ae 0x7f43ef81c5039e 0x23bc27240c7841e) (w 0x13ac102835102de 0xc435485c70382 0xf5c3bf8363140e 0x9b40fe81cb0852)) (q (w 0xcbc3c081fb098e 0x1314063888d167a 0x5be10787df038a 0x281c01885c70d51) (w 0x131c0fe81cb06c6 0x137c0944031911a 0xc41ec80e709fe 0x8a4107842d0efe))) (q (q (w 0x2cf43c0826d02de 0x1f7c0e284c5018e 0xd8c20a4031841e 0x149c35483ed167e) (w 0xcbc01882ef09f6 0x9b40fe8b3d03f6 0x1314063888d0f02 0xc610787df038a)) (q (w 0xd440e084b10d51 0xd8c1f684f70a52 0xcbc1f9884b0712 0xc41c88b3d03f6) (w 0x71426280c7111a 0x10a43ef84c70f02 0x9b410781fd0396 0xcbc26582ec8063)))) (q (q (q (w 0x1a143388a9f03f6 0xf3c19182ef0f2a 0x31e1c8834306f6 0x9d40e78b2d0b51) (w 0xc1c0e780c70722 0x7f4107826d0062 0x25644f1416f8852 0x73c214826d018e)) (q (w 0x83c1a18671060e 0x205c0b7803103fa 0xc418381cf018e 0x10a40fe820f04da) (w 0x5bc3428a5c82df 0xc1c0e780c70686 0x7f4107826d0062 0x97434240c78852))) (q (q (w 0x278c340843f0ce2 0x8a420a83ed068a 0x108440b83070646 0x105401881fd041e) (w 0xd1443e416f83fa 0x235c52081c591ce 0x83c0fe881702de 0x1a120b7c0c70062)) (q (w 0x10fc0e0882b065e 0xfb420787d10d02 0x109a0e7c37106c6 0xd045968a630f2a) (w 0x31c0b781cf06f6 0x83c1368031060e 0x2202063c42903fa 0x7f401880c7165a))))) (q (q (q (q (w 0x3400880128063 0x5be19988ce818f 0xe6c46c83f50739 0x235c58c81c4839f) (w 0x7f433484c2838b 0x89c0e584af0d36 0x144434f40318062 0x11c431b8a6f0666)) (q (w 0x17f40bc880b092e 0x154c23d80e701ea 0xe6c1ce81c513be 0x2c640188651149a) (w 0xfdc0b783711482 0x71651d813b11ae 0x2c1cc88c30f49 0x2c6c47385f7001e))) (q (q (w 0xd141fb81c509da 0x2c641b88a4102de 0x115c49141c591ae 0xf5c20f84148397) (w 0xd44381838883fb 0x14e429b852909ea 0x11bc19789a3139a 0x2c4fa85b30bba)) (q (w 0xe441cd83d1001e 0xdf41b18a490062 0x1e24530420f83fa 0x61c5258073044f) (w 0x1ee4267813b02a6 0x125c29483530142 0x231c4e684570a72 0x2c00783630062)))) (q (q (q (w 0xac237832f134e 0xdf4005800f0a5e 0x89a121c3b71492 0x1774121422780ea) (w 0x2924007800b0b66 0xf6c07381fd06fa 0x90e578800b841e 0x22dc01b80510fc5)) (q (w 0x45c309405187b6 0x1e6412ec30b0c86 0x1c8c0948a51086a 0x7f407a824300a2) (w 0x83c1ed80e70016 0xa44386400b8062 0xf44092842311f2 0x29241bd83990372))) (q (q (w 0x7f400583f70832 0xac010811080a3 0x2541be805107b6 0x45a005c1fd0016) (w 0x1e0c2dc801301d2 0x2a028c03109de 0x2012005c9d7038a 0x7f612384ed1226)) (q (w 0x2a42107c4530b45 0x244c52f4243868a 0x44028426d8136 0x1c8c0944051801a) (w 0x4c11384d484df 0x22c018800f134e 0x89e0138a4e801f 0x56453287a30cad))))))) (q (q (q (q (q (q (w 0xbbc107822704da 0x225c1ea890703fa 0x90c45c84150832 0xc40698a5100a2) (w 0x91c124824d0452 0x9ba028c9b3145a 0x3a028c0510056 0x29540138a51009a)) (q (w 0x21b4516824d0056 0x14420c81490276 0x1e8c1568732801f 0x17ec2bb85dd02f2) (w 0x193c33a802b087e 0x54c007800d0022 0x93411480310832 0x1352007c0510492))) (q (q (w 0x4c05980750276 0x19d401585fb0bba 0x90c00680110c9e 0x144436800f07ee) (w 0xc4005824d0492 0x14c349400b838a 0x23642ce400f84d2 0xe6c334841506f6)) (q (w 0x1464368ac5149a 0x2ce1f3880d0a71 0x484197800f1299 0x18dc34f874d0d2a) (w 0xc402883ed0d46 0x3e0e2800b0d3a 0xfb413084b10d25 0x20341f383eb1546)))) (q (q (q (w 0x1a8c08c832f0a72 0x18dc34f874d0d2a 0x19440bb869d0cd2 0x714005800f0c36) (w 0x115c283400b8062 0x79c1ac400f93aa 0x3bc1e5405191aa 0x72c4008402838b)) (q (w 0x130414d41fd886a 0x89e0c58030841f 0x14da123c891043d 0x9341ed426d894e) (w 0x255447b8af884e3 0xfe0b6803e84eb 0xf720b6c497091d 0x58c20d429186ea))) (q (q (w 0x55c0c44163882a 0xc2e4178434860f 0x211205ac0b501c9 0xb66545879505b2) (w 0x26e2191c231063d 0xdce3ca82f706e6 0x1d22096c12d03bd 0xd8c38e41df896e)) (q (w 0xdd61ed83d701ce 0x16521bec3b3088d 0x484309439d85fe 0x37c56e898c879f) (w 0xaa425643f381ba 0x77c2e34403854a 0x125c29288ac883f 0xc7c3de890e884b))))) (q (q (q (q (w 0x6340184447855a 0x85610a832688f7 0x704253c94b0e91 0xe9c56744af8762) (w 0xc2e185838e8963 0x1316325813f0c61 0x1fe2263c45508c5 0x362265c08f0736)) (q (w 0x1eac54040d981d6 0x11ba26fc299099f 0x6340c580bd024e 0x5c631f817089cb) (w 0x139e27783ab0d09 0x2ca275c80d07cd 0x143434940b3865e 0x1a54351869f0d3a))) (q (q (w 0x13ee3fa86cc89ef 0x173a27ec2ad0a81 0x2d1227fc8f70f5e 0x2ccc32945118382) (w 0x149e3cb86c08a2b 0x5e459845b58d8a 0x157425785548b9f 0xc42e787488aab)) (q (w 0x17b657386d08bbb 0x16d61f482690b69 0x1b42168c2d114fd 0x18f22fdc8b30a8e) (w 0x17f641989bb0872 0x19a2308c14f12f5 0x8d4110466d93ae 0x1aa628b86888d27)))) (q (q (q (w 0xa1c3ff887d05c1 0x28c453e8a3b1146 0xb861568298850f 0x5fc2fa802b14e5) (w 0x9c3c345f58242 0x10b444481468e07 0x17d452983cf0b9e 0x1c1e433841a8beb)) (q (w 0x17d6539802b0be9 0x1c2655084370bc9 0x260a38ec9fb0bb5 0x53c0bd871113f6) (w 0x92452487a68e47 0x16c421b85ac8eb7 0x1dde1d984d48ebf 0x194c331850d0ca9))) (q (q (w 0x198a329c65f0cba 0xc432f865d0166 0x1dee155831a8167 0xc23bfc0eb1569) (w 0xafc54d478195b6 0x2e0a7800a8f2f 0xdf2308c6110061 0xe9c349437d82fe)) (q (w 0x1c8e39180308d27 0xa2191c43d0645 0xeb42e440298872 0x82621e82088b93) (w 0x218a06cc17901b1 0x276c46047a79492 0x6c4eb81d68f5f 0x75e4ed8a068037)))))) (q (q (q (q (q (w 0x11da3dcc95f0be9 0x48430144778766 0x14652080508c07 0x24023dec3ab1559) (w 0x10dc07947c58672 0x107e1d6841e81e7 0xb8a059cb310165 0x10ec1ba42e38882)) (q (w 0x10ee00684e686eb 0x5d2014c3fb0051 0xea406c4175875a 0x139e21b8ac681b3) (w 0xfc223bc17f08ed 0x10f425843f18292 0x3ce1d480f28963 0x2ca0d9c1a90365))) (q (q (w 0x1c8c3ee40b389ba 0x2bb43534723828e 0x2c32123c2470442 0x5ee575871102f6) (w 0x155c36183690d7d 0x1c7439143698d4e 0x191c21b864a8e3b 0x51c38e875e8e47)) (q (w 0x15620a3c88902f6 0x16d43f5417b81d2 0x18f22dac26d104e 0x2a4c2ce471d95fa) (w 0x15c40a1864a8fa3 0x1f5e0a0872e8fa7 0x1d22262c4c50c25 0x151a3eccac10ee2)))) (q (q (q (w 0xa522a3c21f118a 0x2afc35047df8382 0x3f607e83068fc7 0xc1e14282dd0c11) (w 0x19421dcc3b90b45 0x191a304c6610462 0x95c27f47e58462 0x30c0ba44ff9512)) (q (w 0x1fd621183d68fd7 0x2c122f0c2690bc1 0x3b44db47f985fe 0x1ffe427842681db) (w 0x7be0f783d506fd 0x109a1eac8c90741 0x220c0dc4805881e 0x20143c782d10136))) (q (q (w 0xddc05f834114d2 0x18a441e86f6900b 0x27c437b48178cbe 0xd941b385ef0d1e) (w 0xf2e1e683cb0672 0x25c0dc82ff0b35 0xddc19282f705f6 0xdfc51f800a9057)) (q (w 0x1a34342843f0d02 0x20ee1b181a70ce2 0xbec17f870d0b39 0x28fc2d4483d864a) (w 0x7bc1b182ff107a 0x20ac41d879503d6 0x25c192808f05de 0x1ea419282ff0b56))))) (q (q (q (q (w 0xc9417f85af064a 0x7bc2f4803e83df 0x20ac41d879503d6 0xbdc1778097011e) (w 0x7be19289ef064a 0x1ea601881cb0ca9 0xca404b89db085d 0x7ec10f442f864a)) (q (w 0x20ee19788cc9057 0x169c533483d8382 0x7bc43d484585fe 0x212e0a38095031a) (w 0x1092426c0c50d3d 0x2741af484f8562 0x21b60a3887a90c7 0x21c62be813d0ca9))) (q (q (w 0x195436386ef0af9 0xe22377c0310d4e 0x197c0fd8435105e 0x71243dc0310caa) (w 0x143437641c5846a 0x1acc37c86c30de6 0x1a9c41e86be90ff 0xd42353c6c70d82)) (q (w 0x51c2cc41c98392 0x22060a081430b2a 0x1b5636a80750ac9 0x159a443ca250e65) (w 0x1cc2cc48819102 0x190a444c5670b46 0x18a2446c645065e 0xaac3994891939e)))) (q (q (q (w 0x229e062837c912f 0x295a459c4b70445 0x2de4cd89df016e 0x92e125824914d5) (w 0x1cca45cc7650add 0x3a460c23300e2 0x1764192400f8752 0x16d429b436f86de)) (q (w 0x1574286855e8b6b 0x215c38781ca8bb3 0x1d1e103874690af 0xa5a462c2e7052d) (w 0x13b43ac48c78982 0x153444a86609193 0x10e455848cf8cae 0xea40e548d58062))) (q (q (w 0x7f447f48e781d6 0x7f607581810b9e 0x173e1ad80c1146d 0x24b2477c04d0a45) (w 0xca4192879505ee 0x1d7a478c59b0b4e 0x23c41638a011256 0x1402478c59b0b4e)) (q (w 0x165c2d7850184d2 0x169c49282d31102 0x167c0a385950b36 0xc40a785b10546) (w 0x16ac0fd82ec91e7 0x12ec2ce82ef0992 0x9a4487875b11e6 0xa8c2cd82930b5e))))))))) (q (q (q (q (q (q (q (q (w 0x23c42cf48f38b42 0x21541f448f191e6 0x9a448784bb104e 0x165c2d781190b42) (w 0x165415189570426 0xbec163859f028e 0x169c478875f10ce 0x197a109c0310b36)) (q (w 0x266a1f4c55f01de 0xca22cfc9370bee 0x2b2c36645f7858e 0x23c6057860a90ab) (w 0x23ce2fa821700a6 0x24062fa82170c15 0x1e1a479c33311e5 0x36a482c04d004a))) (q (q (w 0x131e35183b5098e 0x14123b4c2ff0ed1 0x242e00e8907809e 0x141248ac121152d) (w 0x22644334505804a 0x2c3c3694919864a 0x1b9421b87810dfa 0xebc23146e58d1a)) (q (w 0x14fa491c9150dea 0x63438882ff09ca 0x13963c086d30b5e 0x1a8c4d680e70c05) (w 0x11bc372818d12ca 0x1bd40c5815d02ae 0x139437c84370dfa 0x11be36286490c1e)))) (q (q (q (w 0x37404f844908c9 0x4ca272c46308aa 0x4ec250807b80f6 0x122427280e7031e) (w 0x1b8c34585eb08c6 0x1b140a3862d122a 0x1396307864908de 0xed437c875b0d45)) (q (w 0x183c34684e50752 0x183c1d786f489cb 0xaac462877a8c07 0x1304458814f0dfa) (w 0x18b648a87490ee2 0x282c372c2ab1649 0x158a462c6d3112a 0x1be446289298042))) (q (q (w 0x180c3a487710c5a 0x1b4c23786c5122a 0x18b635188b109ca 0x18b435a8027120d) (w 0x20ac37a462d8d46 0x12dc10b890b15a2 0x1ad448a83b50e92 0x12dc135821e918b)) (q (w 0x70c0fa83b50e92 0x162c17084430ff6 0x1d2426086e30bd6 0x1b4c46283b5122a) (w 0x2594593891083eb 0x85c1188ad10df2 0x9ac372873284d7 0xed446288b103ea))))) (q (q (q (q (w 0x11bc27286d30c5a 0x7d630789150d8a 0x12ac15c822f0e65 0x1cc1da8465089a) (w 0x9ac01086a284d7 0x1a2c2f582f105e6 0x198c48a860f0dc6 0x9aa237c1f50062)) (q (w 0x1cc422982b50456 0x17ac01086a3076a 0x183c48a86e30d16 0x7d433180730062) (w 0x9ae2c586c508de 0xad617882f31655 0x1ccc178822f0959 0x1dc418e82b90e62))) (q (q (w 0x82c15c446f8e92 0x1b12105c4530e66 0xae4255873105e2 0x11941058239047a) (w 0x1b8c34585eb089a 0x158c0398031122a 0x162c30181f50cc6 0x8543b1420b84d6)) (q (w 0x8e658a8326842b 0x9ae10586d30d1a 0x19240628183098d 0x183c37a89150062) (w 0x9aa15cc1f50cc6 0x158c37c80e704b6 0xae440588e70396 0x127c33188b1042e)))) (q (q (q (w 0x183c37a83af1246 0x1b4c48a81f50062 0x202c494426b8416 0x248c24f86631162) (w 0xae630781f50062 0xae40a18b130df9 0x82c369826b0d46 0x82e0fa86630b16)) (q (w 0x9ae0e082ab0531 0x1922105cb1f0415 0x82c2b180e91436 0xc449184550cc6) (w 0x7d637a860f03ea 0x2c82035c42100d5 0x4ca105c1f5004a 0xac414c42b98282))) (q (q (w 0x13960478b00898f 0x158e58d837100a1 0x1414505804f0d69 0x1ccc18881f50416) (w 0x82e4588781122a 0x82c0fa801f15a1 0x7d2105c1f50056 0x7d610586ad0056)) (q (w 0x24c41ea88050705 0xb1c385420b885e 0x18742d7420b8416 0x1e9a0fac1f50da6) (w 0x21a21c1c1ad0732 0x51c064808b008a 0xf565358a1a8193 0x26843e083c3080d)))))) (q (q (q (q (q (w 0xc2c10184350e76 0x2332101c3af065e 0x10dc21a873b0b22 0x15dc2bc879d0bea) (w 0xb1c2c682bf0b06 0x6ce2c181b2880f 0x39c06a80e50251 0x30c04e81db0796)) (q (w 0x7241858353119a 0xfbc0f985070e76 0x1cfc2038457086a 0x6cc2c4843706ca) (w 0x16141d581f5065e 0xb1415182930b02 0x21940ff82c70b1a 0x160c2bb85790bea))) (q (q (w 0x24ac56940d58b0e 0x1e2c10682c70666 0x15e415f879d01aa 0x3562c1857710ca) (w 0x10d40dd84b51385 0xedc21b82350e82 0x24ac2c441b3875a 0x22642a083330366)) (q (w 0x161c163858d10ca 0x1e542be8a4501aa 0x6ce16285830aee 0xfbc46681bf0e6d) (w 0x48429c873f0a52 0x10dc0fa832f0ae2 0x16042ba85690b12 0x15dc43281ff0546)))) (q (q (q (w 0x3542c383ad0b06 0xb1c2c681b30b0a 0xafc43e838281ab 0x15dc43281b301aa) (w 0x270a06ac2c70b06 0x159a0d9c3ad03be 0x97a06ac0d5165a 0x15e20efc211125e)) (q (w 0x15b41da820d8042 0x70c1104211803e 0xa9418a82ed113a 0x2612152c2a9062e) (w 0xc563d182c5803a 0x8ae179822b0631 0xc542bd826903e9 0xd4e0268a8c862b))) (q (q (w 0x130426682a5052d 0x15ac3a4802f096e 0x16042b482c50af6 0x1282152c441148a) (w 0x9cc4ee811910b6 0x244c180812503ea 0x15403486b700c6 0x15dc2c182a50012)) (q (w 0x29142b784410302 0xc54108871d06a6 0x1e8c2bf81810ace 0x84607588a6824b) (w 0x4963d181250419 0x53c2c4420d8afa 0xa9621c843d0b1a 0xc56315843d0c41))))) (q (q (q (q (w 0xc7a152c2a50afd 0xac436343538872 0xa6414d82690afa 0x2ad421e88188707) (w 0xf2e52a85fd029e 0x2a22203c43d11a9 0x2ac2217c2f910fa 0x1106018843787f6)) (q (w 0x14162618a011255 0xa8c28285010079 0x1b3c36e86850986 0x51c3148141080e) (w 0x15a60fa86c10062 0x2554261879515ed 0x20cc2b485870adb 0x1a1406986450882))) (q (q (w 0x1bcc20386cf0dba 0x2b8419087fe8883 0x27e44b2884b031a 0xc4069822702ba) (w 0xedc4b386dd12ae 0x101c36784410d0a 0x11041db89670eca 0xf2c01844418062)) (q (w 0x9a401e43cb81a6 0x1eb451581f48ad3 0xb4c2b8882b0966 0x10a419389250452) (w 0xf43ad86370986 0x18ec01881470a0a 0xb2259c6350c82 0x12ca02ac14700aa)))) (q (q (q (w 0x34c419872309d2 0x1722259c441018a 0x17a40fa803d04d2 0x1e54190863b03ce) (w 0x190431a82ef05ee 0x1ed448741e78452 0xf40fa863b1056 0x79c19282a3058e)) (q (w 0x10744ab86370452 0x10a431a86410966 0x11040628031028e 0xc860f887f483cf) (w 0xc20f3c1e70795 0x101c36742a5854a 0xdf438987bc8797 0x192a220ca29080f))) (q (q (w 0x852259c63d0872 0x6ec4bc42158492 0xf2274c1fb0446 0xccc49d430f861e) (w 0x67c42f86688aef 0x108c189419f833a 0x167417d87950e1a 0x29243ea82ff033e)) (q (w 0xd04285457b8faa 0xb4c02a45818062 0x124428284c3124a 0x34c0cf85810062) (w 0x1560cf875b0af6 0xb4e33a84390d21 0xc428588e10061 0xc4093818a8af7))))))) (q (q (q (q (q (q (w 0x109c1e8818c8b03 0x13622c0c0310b02 0x53c2c08983020a 0x142c4a880310a16) (w 0x4162bd80550062 0xe040d781eb1191 0x1c440aa89828703 0x1366018814f0316)) (q (w 0x120c29883810a69 0xf2c21c81410d96 0x184416981470fc2 0x1543fb84d9054a) (w 0x89a152c031029e 0x1a3c37384850276 0x34c4c587f7054a 0x1f8430883cb076e))) (q (q (w 0xc40a3814f00aa 0x23d428042278666 0x51c3f0803d13fe 0x53c11389fd0062) (w 0x12cc02a84d90062 0xc40a7805503ea 0x416211810480ab 0x42c0828835053d)) (q (w 0xbb202ac03100aa 0x13a44fe410584d2 0xccc1e581470852 0x101a113c031029e) (w 0x34c11387f70e8a 0x12dc0a387e10796 0x10b407380db08f2 0x1540fa842903ce)))) (q (q (q (w 0x15623d8031029e 0x89e0188ad908f5 0xa7e01889510a15 0x7c43d388d10f29) (w 0x142c0a781470652 0x15401880d31492 0xa7c1938227053e 0x304285405580aa)) (q (w 0xc402a810b0312 0x191c21e863c80ab 0x113c47a81308183 0x51c02a831508ea) (w 0x79c21680db0062 0x10f453042278852 0xfb4220429f9542 0xefc24283970276))) (q (q (w 0x13d41c7838b032e 0xcbc20384730672 0xa961fd842906fa 0x89a169c93f06b5) (w 0x7d4060811901ce 0xbfc10940c180aa 0x2b8408987ff03de 0x7be0c58113817a)) (q (w 0xc406080d300aa 0x1074105860a8427 0x16cc44782d3126e 0x55c04d89a5054a) (w 0x84c08181090316 0x39c0fa83330182 0x79c0698031028e 0x26e018818d00aa))))) (q (q (q (q (w 0x26c1e582ff0b55 0x62c48c81128183 0xf2c060803108f6 0x34c04d86850dba) (w 0x19e448c409b80aa 0x7bc0c640c192ae 0x15418a80c101a6 0xc40a386250c32)) (q (w 0x1543af809b8136 0xbfc3b585da8207 0x26c08187dd0062 0xb1c3d7405580aa) (w 0x1d7a04dc1a1034e 0x42c4b0410385fe 0x4a44ad87dc8213 0x42e018842d00aa))) (q (q (w 0x62c09381030a7d 0x42c07880f70e12 0x154094847b01fe 0xf2081c031085a) (w 0x42e15182c7121e 0x119c089c1570f1d 0x1540948103144e 0xa7a0d0c031085a)) (q (w 0x289c4f2818d01e2 0xc421680550252 0x79e0188103029e 0x10b402a87b70251) (w 0x211429f40558062 0x62c0d082d70822 0x40c0f3805508f6 0x8d407640318062)))) (q (q (q (w 0x3b617d81cc80ab 0x15aa081c20d0ae5 0x23f410f41a180e2 0x61e0188186839b) (w 0xc6a0f3c031063d 0xc420441ef8062 0x836018840a8417 0xf22109c0310809)) (q (w 0xc418c42278062 0xa9601883cc853f 0x1cc216bc031103d 0xc425043158062) (w 0xc6e01888bc8633 0x1cba18fc03108ad 0xc4231437d8062 0xe3e01885388703))) (q (q (w 0x1d221cbc0310a6d 0xc421a43bf8062 0xf2e018889a8793 0x4721e3c031078d) (w 0xc4182411d8062 0xf360188732860b 0x2782202c0310889 0xc439e44078062)) (q (w 0x102e018894c8813 0x114a211c031133d 0xc43e044298062 0x10d601889a8885b) (w 0x45a21cc0311015 0xc43a141178062 0x11060188814887b 0xeea222c03109a9)))))) (q (q (q (q (q (w 0xc416643bb8062 0x114e0188476859b 0x2c2218ec0310639 0xc40e544578062) (w 0x976018825c8397 0x12ba223c031088d 0xc418544638062 0x107e018841e8617)) (q (w 0x129a233c0310ef5 0xc42aa44738062 0x9b6018826c88eb 0x1f6223bc031110d) (w 0xc40e244798062 0x11ee01887d6838b 0x205a241c0310bc1 0xc447344a18062))) (q (q (w 0x12be0188776894f 0x7f2259c03110ad 0xc42da41fd8062 0x11be018846e89ab) (w 0x2302007c031001d 0xc444b44d98062 0x80e018820289d3 0x8aa0d9c0310365)) (q (w 0x1c045a140318062 0x14064ce854c8457 0x1b0c36080c501b1 0x1cc51145318c76) (w 0x14de02687848a6b 0x5d20bbc1771661 0xeb43224539865e 0x942b5453f8c6e)))) (q (q (q (w 0x1556024804f027a 0x173418c83ad0a5d 0x943c3802b0232 0x14c3a7804f0aaa) (w 0xf241978a7a8aab 0x3341e8835a8af7 0x10c41d7812887a3 0x191420486428b03)) (q (w 0x160e41f86c08813 0xefa2c5c04d0a5d 0xe8c315420f841e 0x2ae41ad458d8c52) (w 0x2741998811146e 0x3dc4b18abc8b23 0x16440948a0d128a 0x4fc04e857d0caa))) (q (q (w 0xc6409a813b0282 0xe04244861f0232 0x4840fa85830d8e 0xfbc55245918c76) (w 0x4e408a85270b5f 0xca435c45b583ea 0x8343d482a3062e 0x27411485b50276)) (q (w 0x23344d082a503b6 0x2a6419783650726 0x39c58b88470d7e 0x200436186c10666) (w 0xe5c41383c90e76 0x7d4363838f0e32 0x51c2c1863b0242 0x283c06480e4862f))))) (q (q (q (q (w 0x27453a40c9826e 0x250435f83651342 0x1b0433883170192 0x1b1c1e4873b0d86) (w 0x18ec090858303ea 0xcbc01940c98b22 0x24408a8a370d7e 0x19bc19980370272)) (q (w 0x2741cb88270d76 0x16440a386550a62 0x115436080c914aa 0x18ec09081f50702) (w 0x76c2d740338b06 0x3cc0338393119a 0x173c35f8a99065e 0x3ac04e80330276))) (q (q (w 0x19540648a550a62 0x1b041998591028e 0x20041c084550d86 0xe3c38c83c90e76) (w 0x18ec09081f50d8e 0xd944d040338b06 0x19542988a5480cf 0x32604e8147015e)) (q (w 0x3961c084891485 0x4842c180f383ea 0x62432a41158c76 0x115450d80e701d6) (w 0x4de09083810276 0x11a4053800100c1 0x4d409b844b08b6 0x1aec2e98347022a)))) (q (q (q (w 0x122408c86c30d82 0x4842c181f50702 0x2fc27240018c76 0x1ef41bf812900c3) (w 0x105c20c836303e2 0xf2439d80330d82 0x435f852707da 0x160c1cb88270232)) (q (w 0x60fa863b0242 0x1224000813b0261 0x160c0fa81190702 0x155a000c63b0242) (w 0x1bc35c85a109fe 0x174c1de40a78e5a 0x7d419783fb0d76 0x1af405340bf8d82))) (q (q (w 0x29e2be86550ce2 0xf244178a3d030d 0x11c05341158242 0x9942554137828e) (w 0x1c1c16381ff007e 0xf3410282768313 0x5140c486b9117e 0x102c04384650916)) (q (w 0x106c20b82a307da 0x2fc09b81150276 0x19bc35e836306ce 0x1b0c33886bb0ba6) (w 0x51c32a803307f6 0x1b0419780010c3e 0xe5c413811d092e 0x18ec090858303ea)))))))) (q (q (q (q (q (q (q (w 0x45604883f0817f 0x54c05384a708b9 0x5408a80370276 0x2fc4d08351013a) (w 0xd1c19783c90e76 0x1b0435d85d303ea 0x18ec09085830d86 0x187c0a386550066)) (q (w 0x23642d040158002 0x129c0738129019a 0x18ec09086710396 0x1b0c1ad891b081e) (w 0x2af409d86550b06 0x5435f80ad0292 0x51c0a980a70666 0x2fe01980010c3e))) (q (q (w 0x2bc238816d14a9 0x54c05380bf0192 0x195401986c30276 0x1afc000861f028e) (w 0x1e641e440bf802a 0x18ec09085830192 0x5435f80010c3e 0xa74239803e826f)) (q (w 0xdc0dd81230546 0x1afc05f813706c2 0xcc000861f002a 0xccc31d85830242) (w 0x2b7c4f488028003 0x13043f88901077e 0xccc1b081bb0ec2 0x401f81f50546)))) (q (q (q (w 0x200c0158450802b 0x269407e854a8067 0x7ec10e8a0d046a 0x26cc52d86450c8e) (w 0xcc1df81210bea 0x6ec3b084c1002a 0xccc1ad836106f2 0x401f82690546)) (q (w 0x1841bf401583ea 0x1304254406183e2 0x102c1f285f50a32 0x2fe1348643111a) (w 0x102c26a81191121 0xfdc05f80370242 0x2fe0fa826907da 0x1aac07ec8c7077d))) (q (q (w 0xa8c0fa800104d2 0x1ef43094123807e 0x48a09bc6450c86 0xdfc048803714b6) (w 0x2fc20b81f100c2 0xa8c00080150d56 0xa8c07e4015807e 0x1aac000803f04d2)) (q (w 0xccc00a841306b6 0xf0429e40bf83ea 0x1f7c0e0821d097e 0x190c446890303f6) (w 0x4842fa86450c8e 0x104c1ad86ab017e 0xccc01f8269002a 0x56151800103ea))))) (q (q (q (q (w 0x1cc45f82b50799 0x55c4b285b2817f 0x157405f865d02ba 0x161437686cd0e96) (w 0x42ef86d70cfe 0x1dc416382cf0546 0x544df86ab077e 0x26fc09d80f281fb)) (q (w 0x24844b2854881e7 0x1edc3e5412381e6 0x1d2c2b78a4b0232 0x4ec15181f50246) (w 0xe3c22783bf0ee2 0x25942a54123937e 0x48c2b889a50e96 0xb3c151815d02ae))) (q (q (w 0x48e4df83bf0ee2 0x48c30a8a810c61 0xe3c227813b03ea 0xc52091c053137e) (w 0x1584213807105de 0x55c5508965073e 0x10ac330858902ba 0xb3c16582a30246)) (q (w 0x26fc20886ab0582 0x1882091c0fd002a 0x18f432b81471502 0x4ec16381f50246) (w 0x26fc355838f089e 0xe7c46c4123802a 0x2954108862082bb 0x1b3c31e89af02a2)))) (q (q (q (w 0x188408c83bc82db 0x5b453083f10313 0x13ec0dc85a302ba 0x18f436885d70d92) (w 0xfec0fa86750d96 0xe0422a838f101a 0x1cc092415d8d56 0x191c55b86f2824b)) (q (w 0xe440668a55094e 0xc5407382ef084e 0x48c0ae81250396 0x7d41e4882f01fa) (w 0xb3c16582a30002 0x4ec35582c1058e 0x3f600a89bf0822 0x48e4d3812514c1))) (q (q (w 0xdfc20b842100d1 0x185408c80b282bb 0x1e8c0928af28167 0x1ef430a416d809e) (w 0x29540b6865d0423 0x1ac20b836300c2 0x13c0ae80910082 0x4841c788890a52)) (q (w 0x62c38e875300a6 0xb3c165800103ea 0x18635582c1058e 0x1944035c021119d) (w 0x195c08e84b109a6 0x1aac59886310cc2 0x161405f86ec8123 0x2fe2ef86d70cfe)))))) (q (q (q (q (q (w 0x113c09e89cb0f95 0xb142a0415d871e 0x2a0a0aec04f02ba 0x1a1c19781a50a3a) (w 0x225411e86df0de6 0x1dc40fa811902ba 0x8141c7880d077e 0xa8c18a82f1079a)) (q (w 0x25b4315415d8002 0x41e680bf02ba 0x2fe3a786ab0546 0x175c36484fb0311) (w 0xe3c40681f5017e 0x208a05fc6ab0e9e 0x191c31e84b1112a 0x1d3c1df8771017e))) (q (q (w 0x18404886ab00a6 0xb3c16383fb01fa 0x197a030c2a3002a 0x182048c65d0422) (w 0x18da030c0fd0316 0x2fe323863d0962 0x1841b0898915bd 0x287200ac333002a)) (q (w 0x1edc0b24061803a 0xbec16f40fd9242 0x5b60d682e482bb 0x243c0c4c7ad071d) (w 0xbfc0348594834b 0x5b41d041ad8b2a 0x142c0c680cf12de 0x11041f68363084e)))) (q (q (q (w 0xa8c0c5813b06fa 0x5b61ce8620819f 0x18bc15d853312d5 0x247c50a862b13ca) (w 0x1c430a8549031a 0x5b417783cf00e6 0x2c8c3b3416d8ade 0x17cc31583a9047e)) (q (w 0x25bc07e862f0e22 0x62c4b1815f02b6 0xbbc1e780750c2a 0x165417f862102da) (w 0x3f4030854881fb 0x1862ca806902da 0x286207eca170649 0x3f447b82fd048a))) (q (q (w 0x5b61b78a8881fb 0x39c07a811704dd 0x96419542118256 0x85c206800a848b) (w 0xdf212cc74d07b2 0xc6408c864b0c72 0x263c4098a8084ef 0x9c413b885d0a7e)) (q (w 0xf402e8017020e 0x4ac04a816502ee 0x243c3774017811e 0x121c23f84c10a4a) (w 0x5c38e89ff1502 0xee202ec12b007a 0xe6c1f0810700c6 0x1c441cd805d0e22))))) (q (q (q (q (w 0x9da02ec0970986 0x9bc058812f14a2 0x23c09583e101ea 0x18e38881770736) (w 0xee4129810707b5 0x2541fc81b911b2 0x596388839b012e 0x594146828f084d)) (q (w 0x130c1cd805d00c6 0x2c8c2d1405d812e 0x7c137406394de 0x8a445082ef00c6) (w 0x16c4083827107b6 0xf41cd88d90772 0x130c38881770256 0x18e02e83ed012e))) (q (q (w 0x1fa446483cb0d39 0x45c09786eb0d7e 0x9bc21382ef0162 0xf8418980e701ea) (w 0x1741f68063035e 0xf41cd8097011e 0x17638881770256 0x7c40f687f5084d)) (q (w 0x254421839b11b2 0x57419081b880c7 0x109c04b82dd050a 0xe6c04a805d1086) (w 0x19d403a80c680bb 0x19a40cf866d049a 0x9a421382ef0796 0x19c4342864f07f2)))) (q (q (q (w 0xf404a805d0356 0xe6c38881770256 0x57636a866480bb 0x7d20b2c2551089) (w 0x2114213405d80ba 0x5dc1be83ed035f 0x276c1518711034e 0x1a14348819f075a)) (q (w 0x1741cd80970a0a 0x244c18985e883db 0xee4031806d0602 0xe6c04b8095020e) (w 0x13c00c808a80db 0x1b404b808f012a 0x12409240198736 0x6433886750c9e))) (q (q (w 0x1740f687110033 0x25c282801880bb 0xecc0d281f48033 0xaac489812f0cba) (w 0x574271807500d2 0x2c400e85010772 0x10c045802504de 0x5dc1cd8097011e)) (q (w 0x1c7c00c803d10b6 0x4ac388805d0f7e 0x1c4442d871f0ada 0x29a00cc05d012e) (w 0x1760a786710ada 0x166c543816512ad 0x74021808a80db 0x640a783b91112))))))) (q (w 0x1fac06840a78b36 0x20bc08382710cd2 0x1d419783c9018e 0x19d432786810876) (w 0x4433886a90d0a 0xe6c0fa814f076e 0x18f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966170),(3,1842008533760098310),(5,136905372663886),(7,4169432579004231450671),(9,80274013634576),(10,136905305563302),(11,1520415935708642410396942638843609449818438841161077948471),(12,1117025210349314081),(13,8486466158589753491595),(20,126456119107681),(24,12986944727089064566861),(25,1966191),(27,101167352152230),(29,10537345171),(30,14362787926),(31,1753174),(37,648571678091763770),(40,8560329705974331482318),(42,34155954825249060334985233),(46,9187564041576978792481),(48,12214255649),(49,9150670547380166041757),(50,120960843423901),(51,886401642377635723551718563878),(53,871582331471158286983233011744),(54,1121528813669064860),(61,6287794585089438593128317122404399),(63,106663836270730),(64,106664104706186),(65,106664641577098),(66,15234908298),(67,26911473698),(68,74962256293718161173397642),(69,106664238923914),(70,106664775794826),(72,886434588447329560670866243631),(77,9187514500331140137155),(82,1324087980348203014),(83,8892339544962760106017),(84,101167352111273),(85,1121523315976298665),(86,127008761110697),(88,100067236446375),(89,69520318997284393587310651),(90,8486322025807343861928),(91,75264524664630714949877934),(95,72543814246012678272663584),(96,1121521666641903761),(99,75264524610567724654379041),(100,11142914411437013393498),(101,11678343306),(102,130303940485286),(103,5030592245342140950495923599294518),(106,123709487775768),(108,11142342363015744405542),(114,4243246567001027969079),(118,8523422706478744207567),(121,968375632092684343),(124,12987052816778052313120),(126,8412728725739107008669),(129,1008911879848075288),(130,12765664863547799822410),(132,132504104542361),(133,103372345069028727178813531),(137,136903694753973),(138,1121528264047124661),(139,56628540211247),(142,27716862011),(143,1378133375436873746),(144,516155),(145,554655172680794443395717881889),(146,8264825945497660825633),(148,11677450286),(150,59822521210098784988871187278873419827),(155,108207347177501578609770543),(163,1581239),(165,9150666047630171045977),(166,1117015867252219962),(167,16712081601),(176,1121523315305160857),(177,75264192533143952200892568),(180,9150458864453045862538),(182,9187505493131348426909),(183,136904701575337),(184,475170),(186,13355924648408021327914),(187,12885418039),(189,8264789916149141086255),(190,68917073748281861346967709),(195,11806208975238511067168),(196,23019241534),(200,12953395367),(207,132506252238926),(208,5608467799826111930385),(210,4243246582945892982846),(214,15100985398),(215,134156258123976),(217,3948013103325702045758),(226,111225344864161880372420625),(228,487302628425351566927432817176443403993160),(229,4058576464280499388448),(230,454635521119782121529873874434651372929042),(231,75264524502480783842451601),(233,117661570236615),(234,8486475169637634523336),(235,8597218685024632193230),(236,1121523315976626377),(239,8855432569109761081488),(243,1585320401054597152),(247,1585320401323098144),(250,114),(251,109411845445267745342595114),(254,299615645720186729164557377568),(256,13355938164155175641165),(257,2332747007691072294873394737102882),(260,124523528879916753845878816),(261,1693419988130136120),(262,1693419987324829752),(263,495443793270063166),(264,8892195431974848749623),(265,1693419988130267224),(266,1085491219147538608),(270,272373408220917990300324544582),(271,1504262754050629706),(272,1504262754050629702),(273,1504262753983479878),(275,13577312605488510992432),(277,747773818587826706366511693862),(284,1085491219214647472),(289,9187582063121241071810),(290,8892393620596902437009),(291,12323460986807402496079),(293,8301976199303757439023),(300,75264672261104051810599023),(302,1360213543517290543),(307,1558366973212639306),(309,12618117938603604238415),(310,4280162599536406544434),(311,105565331505198),(313,14228807826),(314,8892357587951122882713),(323,616566985868110797346587410584),(324,4243192539750364536882),(325,1121520015294005401),(328,1085494517749383337),(330,1540279456911474758),(331,188022394642514),(332,188022394642502),(333,188022327492678),(335,1585320401323098192),(338,13577312605488242360368),(348,11437526295343385591833),(350,2434136767347830231678982132613144),(353,8412692696941886718105),(354,118207701721112),(358,136354878382177),(360,136904298897592),(361,8560329705972183736494),(362,9187505488733100589209),(363,13872496542212319518776),(364,1026944423118971025),(366,1026942225639678146),(368,1540284404713701401),(369,299615645240530842604924239904),(373,1026944424595701905),(374,1558296054712647754),(378,30226576990133590396829762),(386,34760196396652087829258272),(387,72846340947973834647601346),(388,13577348635934797389872),(389,4058765635257266323498),(390,8412728725739107090626),(391,12323388911620708761679),(393,132506990485703),(394,4058720595963397259296),(396,495430047629762610),(397,4464607495885274103833),(398,12986944727088460570656),(399,27716862014),(401,12987016787981637378080),(408,194620672491619),(409,227),(410,100059182391339),(425,12987052816778656350240),(426,886434589258986293865833160751),(430,16376365165),(436,100954161410922488376541263),(437,1621357445551800392),(438,540489686490611746),(441,72846304054487886520139952),(442,4888645085047202526140889806864416),(446,4464634543873532084280),(448,28991930430),(449,12618689922695523131462),(450,1396217597028425783),(455,28186624062),(458,500915750973232424705161973518060919259202),(459,27918188606),(476,1008911880117420065),(477,1117024664419754081),(478,111830066050899828258783266),(479,28723494974),(482,12618608887587433807959),(483,34760417753075723381891134),(484,28455059518),(485,3948017612972844769342),(486,4058720593763837132832),(487,12214329398),(488,8892398123648451731622),(489,75264118800224598531629260),(490,91282754682830183748558895),(500,864770300876505137),(505,91282754466638706917105702),(508,136355885252788),(510,299616854830487293131156373538),(513,123314123386405015691821122),(514,571996609764109550678333390903),(515,481935193277063230),(516,8486020226350609547302),(517,4280162599537480450110),(526,1121521666642010306),(527,32342566113845914806902846),(529,13577312602188029493265),(530,8356949506672030896337829201444889),(532,4058720595962860388384),(533,1080980472493310064),(534,4058562945784431853606),(535,75264524628598619060584605),(537,1116998272919207993),(538,50582837026878),(539,136902150586474),(540,11806208971939372072977),(541,126456924618863),(542,34155991790794802261778449),(543,14497112150),(544,4464607518977232977976),(545,1540284404713799705),(546,4058576460981360394257),(547,34760196392146288641310745),(548,14942272563558670942214),(550,27448344610),(551,3449143),(552,16107815023),(553,56628540203050),(554,3547439),(555,7464223873909456354499201839005730),(559,8892357580805304238225),(560,126457662529594),(561,463919145969901630),(562,27112800290),(563,12987052816778924843040),(566,54979474079787),(567,67792859097704438867705746082995896345),(570,69521130482871455388778512),(571,510078449605699386315834376224),(572,5030631855189759263471971598843936),(573,36574286183411974834413593),(574,3219763),(575,3383607),(577,36574286205931623916429337),(578,163354646046384696539016463816118745096239),(580,3547447),(582,3350841),(583,11806425149669892284448),(584,132506252443793),(586,9799024707),(589,60149838711522203334233303322200457250),(591,3547457),(592,792356585627828920659197952032),(593,2028456387322359838346025126608914),(594,916111901088998416896095567906),(595,4169256928722756689952),(596,103367400792108542938767439),(597,14942313105852063088706),(598,15052993570294320398402),(599,3800322043949426671633),(600,4169401058206027333664),(601,594280738511725864864679657504),(602,3481935),(603,3514703),(604,3383639),(606,127004733939783),(608,3514711),(609,1085492869623120066),(610,1116998272918437945),(611,1540297598853234713),(612,3416411),(613,1117025214175510701),(614,3514715),(615,1544797898066559031),(616,120956212363402),(618,69517514790440714287693874),(619,96216931745808),(620,33249039104112804036288529),(621,11677458487),(622,126456723005504),(623,34759864332729216101974071),(625,864770299802632225),(627,4464621029226359275576),(628,36574064763935746616180768),(629,1896079222515712050),(630,8892357580805304344770),(631,126453636218982),(634,3416427),(635,13651626560120932646962),(636,72846340898429289400500397),(637,1035951067315855456),(638,5608458770086332391440),(639,9187505493130475708561),(642,1085492869623111874),(644,827018908129880225243970019415),(645,16175136961),(646,111829881547431942942285874),(647,15101141149),(648,12618090917005437362255),(649,3383667),(650,12618536822298425098304),(651,136905372786883),(653,131951194357872),(657,10470178954),(660,3449191),(662,136349240868984),(663,9799024746),(666,864770299802165273),(667,123157584363616),(668,109412029908202684592807978),(669,74962256293699468737527946),(674,7464483870335431241857682461565031),(675,827011653689239581710864736330),(682,968370134870138935),(685,810742502202146832),(689,75264524642109967228846253),(692,963870383533678675),(693,83572682735640),(699,1044962119358202024),(701,34760676084064395414978602),(704,11677851755),(709,12282052714),(710,131953610055734),(719,75264524642111064458494120),(729,1035926881885814886),(732,100065357152310),(734,12416393279),(736,118210386018368),(739,100949254004974105169363023),(742,113259496685646),(743,9150666051479267647654),(744,963869287847886934),(746,9799024730),(748,916145147618989501822013947920),(750,235308374147119),(754,1116991675178483832),(756,118761685942470),(758,8855446079355061403737),(760,15101198541),(763,136904298914000),(765,1080987069696835665),(767,200118633341003),(768,684626314707550241),(770,12618581870389326774360),(771,8855121781696299016225),(772,8855365002463449587776),(773,1040455773099507878),(774,136351723896952),(782,1843357),(809,13651626560119993008178),(822,13960241230),(841,1504264403250888721),(851,886440030015614491292758392911),(852,136904701403248),(853,16108011631),(859,98966583836818),(895,13429720619805338624043),(897,13892730938),(898,131956832059503),(903,131956831797359),(904,16174817453),(906,12281659416),(907,91279507839656994823069720),(908,3449209),(909,465525387628749518235464580135478538813474),(910,1008911879848280097),(911,1116999922856960055),(912,1008885488482263073),(914,13577312604388730871887),(915,36574286124865180886564896),(916,39881505303171235725113933944234303520),(917,3088695),(918,864774697849143329),(922,12282052666),(924,1085494518957547718),(925,3481959),(928,74962256293719262832951494),(931,490950640211206178),(933,12987016787981636935697),(934,15436726383),(936,13651113095329869389874),(937,1008911879848673313),(938,8486466127797655748697),(939,11677474879),(940,9150670554527931424966),(941,132506252337346),(942,1044962122311065775),(944,12618090910408166268998),(945,132506252411087),(946,16711688345),(948,1026944423119003793),(950,12214722614),(951,118209714241582),(952,3514721),(953,9187577554574884929689),(954,132506252411081),(956,1080927140004159539),(958,15100780692),(959,1080899647985541163),(961,105562915291200),(962,123155101335648),(963,9799024698),(964,1026944424595808450),(965,1040449725382910154),(966,113261912383542),(968,1026944423991722137),(969,123709890822338),(971,1013429227600052344),(972,3481903),(973,123155100991566),(975,13892042798),(976,1121528814205796553),(977,1008889889078911009),(978,7822338331541016559754),(981,2810167),(982,3449175),(984,1044962122311327951),(985,4464621008333423632416),(987,12953444525),(988,36574175471422336863297592),(989,9150593984536427307062),(991,9150593972441799458873),(993,1621356895795740719),(994,504460889471647778),(995,1121530463137759433),(996,105562914799680),(998,96217468616728),(999,83570467921944),(1000,13825704047),(1001,1116976274834145337),(1002,1085491220087185486),(1005,886398317388842358911785164847),(1009,8855473096552094556231),(1010,1080917242319331386),(1011,1044962120432017583),(1012,1035891143059628115),(1014,927847083804196911),(1015,927847088032440384),(1017,13825335399),(1018,132506722214096),(1020,126458938499183),(1022,1085494517279613073),(1024,3481969),(1025,16107552879),(1027,123152752181295),(1028,123156980162656),(1030,3449203),(1031,7084382987553988771984),(1037,113262583472192),(1038,3800479675433942835218),(1040,13892010000),(1041,5234966544),(1042,13872496542762679066649),(1043,3416435),(1044,91277958146519967740583974),(1045,12322920496026970882127),(1046,1116998267818156087),(1047,3481963),(1048,1116976274834137143),(1051,9150666051479267909830),(1052,108202919603130169624551471),(1053,108203325485551235583762502),(1054,886401642377635721902182555727),(1056,13651108582383788974135),(1057,136355885293748),(1058,15101305032),(1059,74962256293718160435437736),(1060,4464607497534541529120),(1062,927784408151613483),(1063,8356949506672030891834229574074393),(1064,819754099772031039),(1065,1085491220020134095),(1066,8486511163792654278743),(1068,1080943079768596527),(1069,1116998270905163831),(1070,13825335386),(1072,13651653585011125010514),(1073,127558852591655),(1074,8412728726839155589314),(1075,9187505493132019597506),(1076,1116998273120706712),(1077,864749956622573611),(1078,136352395329688),(1079,1035933475129811008),(1080,864774697379110967),(1081,136903694032953),(1082,9799082090),(1083,106114617516185),(1084,111225640025575109828288529),(1085,58032498111641057615151166),(1086,8892357587952331268290),(1087,13651671604913836523570),(1088,85772108505145),(1089,15101264077),(1090,614090803336724210853124178064),(1092,1008911880117485601),(1093,15101296841),(1094,126451555524666),(1096,1035927977571672118),(1097,119311374598343),(1100,123709823754385),(1103,127007620407462),(1105,1121528813870252208),(1106,9187527987483609186358),(1107,91277847448039477437923375),(1108,132502963167313),(1109,132505110650929),(1110,62480206769714182103696266515259326489),(1111,1544768760807088178),(1113,1932104718583676998),(1114,126457662529583),(1115,126455716888743),(1116,1121502422301589528),(1117,1116992769656299574),(1121,1121523315976560841),(1123,235851150450770),(1125,35365286531782856464203842),(1126,13208413754460270772294),(1127,871582331471090706600543387680),(1129,1121523315976364201),(1131,1121530463808970968),(1133,7084234351721438978105),(1134,123159127646304),(1135,123709823770769),(1137,864776900563828769),(1138,1040450275608510671),(1140,96718234826095207838384153),(1141,450396249506594822),(1142,75264524642109967430238414),(1143,12282200202),(1144,8523413693231168676015),(1145,127005875363903),(1146,1581113),(1147,8412728729037172129949),(1148,9187564033879257505968),(1149,16617195862012337906097615151594356742),(1151,36574064763936296371994656),(1154,12282355770),(1156,126458401571015),(1158,14564319433),(1159,1540294300586934359),(1161,1026942224498704541),(1163,12987016787981905813536),(1165,127008761258150),(1166,132506989699153),(1167,16174817425),(1168,819754099772031030),(1170,8892357587952868163778),(1171,9187564045974690799824),(1173,8892357587952868188354),(1175,14430118089),(1176,127008090284233),(1177,1666466566462398514),(1178,16617195862012337906097615703833329682),(1179,1026919682631073959),(1182,136905572950073),(1185,9187505488733838868674),(1186,96768768704678),(1188,136904768413877),(1191,136905037152437),(1193,1008911879848984609),(1195,1121521666642018498),(1197,16174817455),(1198,1044962122311000233),(1200,106114684625049),(1201,12953493657),(1202,12953428113),(1204,1040428282691289257),(1207,869296444452053046),(1208,67707852753721205614714937),(1209,1117025214175502509),(1211,14429536346),(1212,1040455772025569454),(1214,13356465086961449254954),(1215,131955220668463),(1219,83572145438744),(1220,1040455773166624934),(1221,8523413693780991590574),(1223,111829918476942290041921591),(1225,11437499272096421175334),(1226,125908511481958),(1228,873799495061913738),(1229,1121528813870399654),(1233,8412526042313250930856),(1234,98967590600762),(1235,864790096045736000),(1237,864787345521254433),(1240,127008760193063),(1242,10268098606),(1246,13355929156955920621615),(1247,1761343),(1248,8486335539904828006570),(1250,100952906816095515851751478),(1251,123708816728212),(1252,12416622749),(1253,11745247248),(1256,136902151110825),(1257,8412728724089973784721),(1259,13960339651),(1260,120958695678109),(1261,14497276099),(1263,1121528814205984944),(1265,72846193360509896266252482),(1266,16711688373),(1267,58),(1269,12953444497),(1270,127008760971369),(1271,136904768725208),(1273,126457662898287),(1274,98967590600810),(1275,9150269687976908496983),(1279,1117015867252736089),(1280,8412728729038313152706),(1281,7896134288640320413774),(1282,1080981022584717456),(1284,1008923974476578905),(1286,106115221545133),(1288,96217066455118),(1289,8855364996965891448886),(1292,8412728725739174199490),(1293,1360145915297792047),(1295,1008925627905581208),(1296,1121528814205788361),(1299,136902151102633),(1301,12618117945200271351833),(1302,16711983320),(1303,8855504614606821982352),(1304,16175112368),(1307,9150666051479267508390),(1308,136903225057464),(1309,1121528813870317752),(1314,10201063448),(1318,927840490828922958),(1320,15435948079),(1322,1425454),(1323,75264524642109965081100456),(1324,1008919573410086987),(1325,12215238719),(1328,1008905284121591904),(1330,702645114417979425),(1333,1080969473349263407),(1334,12322888965331752706065),(1335,13825335343),(1336,8486322008206566809616),(1339,118210386075712),(1342,1121530463808970936),(1344,1396179110363332663),(1345,13726043988680449474610),(1346,1121528813870055605),(1347,9187564041576979857602),(1348,9187505493131415535773),(1354,16107044922),(1358,108202919603130170765598758),(1361,111829881506892948957519927),(1363,1080925488857841736),(1364,702645114417717281),(1365,1121528813870391501),(1366,886399828804411835974293053487),(1367,136353267253359),(1368,106110926061674),(1369,136347495292971),(1373,8855301930079440609313),(1377,1116976276981882938),(1380,136902151053457),(1382,98967590600860),(1385,9150666051479267893455),(1386,7600743172038122463310),(1387,12618608837559453409359),(1393,85765866774571),(1396,963853889651286074),(1399,106664977424522),(1401,123155101392992),(1402,1117010365533331514),(1407,1035951073422860384),(1409,15435948090),(1411,15435948122),(1413,1950117466483327023),(1416,131951194415216),(1420,1121528813870317781),(1421,1121528813870252205),(1422,1286291),(1425,36574064763938495865159742),(1428,15101198493),(1430,15101264029),(1432,12885426239),(1434,59485184131477261850347822614663413766),(1436,1040455772025577647),(1437,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c0e7837b0489 0x1354497803c81a3 0x7d44ef825907be 0xf2083c3ed06f6) (w 0xed413682690092 0xfb408380f504de 0xb541bd800b082a 0x46403483031226)) (q (w 0x1d403981030a96 0xe6c0fa80970256 0x5dc06380d109c6 0x4be00c814f014e) (w 0x57613689310ad1 0x3d410887ef0cba 0x288420a83ed020e 0xc0c48982d506f6))) (q (q (w 0x40c27180970256 0x4bc31881190a6a 0x5dc05380c701a2 0x641cd81f5029e) (w 0x572097c0a700d2 0x84413786cd076a 0x10541f6810701ea 0x244c16a837b0016)) (q (w 0x1e8c08c80690606 0x4bc32b86b90c7a 0x4ac05380c701a2 0x7d40a78177012e) (w 0xf2053c0190736 0x1aa40cf8681078e 0xc9454382a3058e 0x29c02e806d05fe)))) (q (q (q (w 0x640a7817703ea 0x6604b812b076e 0xcbc1c7811909d5 0x1a14340843b0c6a) (w 0x5dc1db80110d52 0x249c4f1405d829e 0xfb41fa805d10fa 0x7d404b82ff084e)) (q (w 0x229c366406d8736 0xf3422a863d0d9e 0x9bc2bb8a6f0702 0x8a427680e701ea) (w 0xa8c206892709f2 0x6404b808f0256 0x1741fa814f02ee 0xe6c0fa842707da))) (q (q (w 0x29e49781d480bb 0x191431d841f0c85 0x29c01e84d50232 0x8a410b812b0e9a) (w 0x277c07a8a56814f 0x263c09b40c7811e 0xd8c01e826f06aa 0x14a440681d501ea)) (q (w 0xe3c3d083db07ae 0x85c063874d014e 0xfd4199805d0016 0x5dc095842707da) (w 0x1b41cd81f5029e 0x18d4242826e80bb 0x4ec33d86850d02 0xf6c20c891301ea))))) (q (q (q (q (w 0x4ac1db84210f42 0x2c6c21a83fb012e 0xbbc005839b03ea 0x29e0a7817700ba) (w 0x171c0dd85e90079 0x1ae436786cd0366 0x1d341e48429096a 0x2c10b830105de)) (q (w 0x34421088d681a3 0x6409580a70452 0x174036814f02ee 0x19d421d8428814f) (w 0x8a416e80110d52 0x10ec18a40d185de 0x1812083c0110cea 0x1d341c783150f5a))) (q (q (w 0x41c48989431442 0x29c15180d11636 0x1b402e82ef0606 0xedc0a781f502ee) (w 0x17600c839b012e 0xbbc17f8405020d 0x674348871f084e 0x25415180631086)) (q (w 0x5dc19980190736 0x2842031c05d0e22 0x10fc4bc82690796 0x3400886710d0a) (w 0x1ce2036c12b033a 0x1b448940a78626 0x1c440bb809705de 0xe6c19980a700c6)))) (q (q (q (w 0xc64024885a80db 0x9ba097c177020f 0x4bc40d8a6f0aaa 0x4be472812b0232) (w 0x18dc1ba82290365 0x4bc31884c50c8a 0x4be47281770256 0x195408c813f0631)) (q (w 0x2394097863b10ba 0x534393412f82ee 0xdd413a82290c7a 0x57631884c50ae2) (w 0xaac1a9891d0425 0x144c29285190ee2 0x1efc00b857e82cb 0x263c0b28b2d0256))) (q (q (w 0x25c095848302ba 0x18c38881770032 0x6ac1f68333014e 0x17404a83f9051e) (w 0xa4c1cd806d084e 0x1ae41558726802f 0x4fc1ba8229165a 0x5dc00c80170caa)) (q (w 0x109c1f680630e22 0x4ba00bc39b00da 0x5c01e82a10376 0x18c38880190256) (w 0x2541fc828107da 0xe6c036842700ba 0x23945578106802f 0xac2c040a782ee)))))) (q (q (q (q (q (w 0x9a41368aaf020f 0x1bdc08c80a7007a 0xa0400b86c70c96 0x1b421383ed07f2) (w 0x5dc1cd80950256 0x5e031805d0e22 0x18e32588a70de1 0x212431888a70cb9)) (q (w 0x127c22a84a100c6 0x9bc0738a510702 0x5dc00b89730996 0x17400c812b0e22) (w 0x834557401783ea 0x165a02ec52b0702 0x101c2d04063802e 0x1c4400b81770b3a))) (q (q (w 0x29e585838080db 0x3d4137812f8b02 0x5760bb812b01ce 0x1b4015822512f1) (w 0x57426583db0452 0x1c441cd812b00c6 0x18e00b85ab0666 0x1682036c0170b55)) (q (w 0x20bc2d4832f02ea 0x5760bb83ad0792 0x103421387d501a1 0x2d4061815d0016) (w 0x6404b808f076e 0x31c3888177002e 0x4ac0fa833300c6 0xe6c1ec83db00da)))) (q (q (q (w 0x16a42948aac8033 0x641378581071e 0x5dc00b83d906c6 0xccc03180c70e22) (w 0x1b4095839b03ea 0x16a4050842c8033 0x3d41378581018a 0x5dc00b801901ce)) (q (w 0xccc03180c70e22 0x66036812b0736 0x1474279812d1505 0x165a031c087089a) (w 0x190a00bc0170032 0x41c3a640198242 0x7d205ac6eb00db 0x23d44c940c79502))) (q (q (w 0x2c2083c0a101a3 0xc62096c1470322 0x5762b88119148a 0xea41d387cd0251) (w 0x4ec522858902ba 0x4a4097858682bb 0x2914073815d01fe 0x62c0c6857100c2)) (q (w 0x18ea097c103028e 0x57618c81a50232 0x160440480710abd 0x4ec07f84db02ba) (w 0x62c0c689ff123e 0x4bc0a38061029e 0x22ba0b2c2ff007e 0x62c08c890f0276))))) (q (q (q (q (w 0x5d632386c30bda 0x1814487874b0aad 0x18f20c8c4c10ee2 0x55c53041ab8c02) (w 0x121c0c882ad13fe 0x2f409d81ab1502 0x1edc4f5818d0316 0x10c40ba83a90252)) (q (w 0x2f601f814700c2 0x48452d89eb0355 0xab431e4157828e 0x122447a815d1502) (w 0x59405e81570702 0xfc097814700c2 0xddc1ad415785fe 0x6e4196834f0cba))) (q (q (w 0x193c32d8289034a 0x21c42198059013a 0x4845408135027a 0x18120aec1190256) (w 0x1a5a0b2c51500e6 0xd3410d86cd1186 0x2a8c14d82ed065a 0x1b2c35c81b904d2)) (q (w 0x59415689ff0cea 0x130426688270702 0x57424384810912 0x1a5a0aec121007e) (w 0xbb402f8021126a 0x175c26084cd0536 0xddc3f341758d92 0x845378aff0252)))) (q (q (q (w 0x6440f589ee8323 0x9a43d18175077e 0x1b2c35c86570372 0xabc4ff82a70cea) (w 0x18409082a3055a 0xc0c01f812f02ba 0xbfc0ab82ef0602 0x1b443fe812882bb)) (q (w 0x1a5c57f83a7076a 0x195c0dc87a30042 0x13041df86750d96 0x864010865082eb) (w 0x1cb414f826905da 0xefc0ba80730a6a 0x12e426084c909a6 0x4840ae81650976))) (q (q (w 0xc04181803f025e 0x1c7417f815705de 0x14d2097c2ff02ae 0xbfc081865714ee) (w 0x272435b4157825e 0x576097804f0316 0x9413783b50631 0x13c3c241658256)) (q (w 0x4f408c816502eb 0x1820b2c12100e6 0x1c7434b816500a6 0x55c3d180730042) (w 0xbfc097815d0206 0x6920abc599025f 0x7c137802114de 0xca415181770256))))))) (q (q (q (q (q (q (w 0x57601f8aa91112 0x574030801d11dd 0x22242cd85a713a6 0x168417588651552) (w 0xbec0ab8aa90b4e 0x4bc2cd888905ee 0xbec4978a1882af 0x2114097859b0b4e)) (q (w 0xc6402c81a482bb 0xa8c1f687c680b3 0x28ac48787510b62 0x121c24084c1104e) (w 0x1643fc88f51502 0xfc2cb81210232 0x51c030884502ba 0x159c09785a102ae))) (q (q (w 0xea418c4059825e 0x62c2d685930276 0x51c030891f13d6 0x1842cb81210232) (w 0x5760ab812f028e 0x1640ae8a650b45 0x124c0b94059825e 0x18411483cc825f)) (q (w 0x6b4310876d0546 0x12a413282f482cb 0x185c3118627052e 0x8bc315833311da) (w 0x188415182170462 0x250c01e8205035a 0x2a120b9c6250c32 0x25740c389210276)))) (q (q (q (w 0x185419980e705a6 0x53c4518b1b06e2 0x18418f849702ca 0x842a441918eda) (w 0x186c0c8862b047e 0xf341c787ad02e6 0xa8c0d68621062a 0xf4a0c8c76d00c2)) (q (w 0x9f420541cf8c4a 0x6440e741d584ca 0xc540b281730c36 0x18841518061079a) (w 0x1db41c787ad035a 0xb0c38d803c82cb 0x185c2db86230866 0xbc41e686250c32))) (q (q (w 0x5941c787ad05e6 0x6b431083cf062a 0x187c3b680610546 0xdf40f083fc82e7) (w 0x16dc31181730882 0x18bc17983cd0c2e 0x18841e7831502ca 0x1db403082a3035a)) (q (w 0xc5417780cf0c3e 0x18841e781650c5e 0x1843b682a3035a 0x16541818068819f) (w 0x26ac3c240cf819e 0x25945664165804a 0x20341c7417393ca 0x1e1403a87828323))))) (q (q (q (q (w 0x61454041cf8026 0x7b6042860a83d7 0x7c646e82ab155d 0x1562108ca030d2d) (w 0x50c222421389fa 0x235c093859e8433 0x3d607d80f51476 0x190207dc16f02c5)) (q (w 0x6c40d7421b8242 0x1e920d7c343068a 0x55c2ad801d0086 0x1fd4114842900ea) (w 0xd140d8842705de 0xd0c1a081b7036a 0x26404989a70cfa 0x6bc365821b012e))) (q (q (w 0x160436e41b183ea 0x1b64070835a836b 0xcfc0da86dd0756 0x6c60d88a310682) (w 0x6d609f82ab05c5 0x26404980490245 0x20ea091c1af012e 0x17a44ca86e90376)) (q (w 0x245c151869b145a 0x1b2c0db8123062a 0xe8c1c78529035e 0x48e10d81b10dc2) (w 0x9a41e5802b0d35 0x134c17781230ba2 0x264049821b023a 0x6c437083a3012e)))) (q (q (q (w 0x19041a18345084e 0x6c436e800103ea 0x4a407580a68247 0x269c36e83a30246) (w 0x86c04b80990126 0x48e32081b10dc2 0x142c37083a30db9 0x3420d7c1230682)) (q (w 0x143436c835b013a 0x1b7408c8489101a 0x40fa8381071e 0xcfc2e881af0a16) (w 0x214432086250682 0x2640918147012e 0x3cc0c540938126 0x51c0d786410c4a))) (q (q (w 0x18c2049c1230126 0x199204bc647094e 0x4e204cc65709d2 0x294422240f38276) (w 0x9fc01384d08247 0xe601c82730506 0x4e604987b71345 0x1e420d7c0930371)) (q (w 0x24c3c441b18126 0x6e60498864836f 0x21f210dc0930e81 0x24c43342258126) (w 0x9160498942845f 0x2492129c0931255 0x24c4ab42558126 0x9be04982d484b3)))))) (q (q (q (q (q (w 0x274a138c0931225 0x24c4d142738126 0x9f60498a8884ef 0x5f213fc0931401) (w 0x24c186417d8126 0xa0e04988f68503 0xf4a142c09308bd 0x24c17542898126)) (q (w 0xa3e04984c2851b 0x286213ac09304e9 0x24c1b9429b8126 0xa8604982d8853b) (w 0x1072157c093126d 0x24c18342b58126 0xb2e04984fe8587 0x1da216ac0930b3d))) (q (q (w 0x24c54342d98126 0xb7e049850485bb 0x10ba060c0930181 0x24c07642e58126) (w 0x3f604980fc81db 0x3d20b6c09302d9 0x202405340938126 0x1b3c07380ff0252)) (q (w 0x3d60c6863d0242 0x12dc00f8a590a8d 0x48436783a3077e 0x3d436886970c7a) (w 0x73411042eb8056 0x1604062830a839b 0x4840cd819714aa 0xe447242218c66)))) (q (q (q (w 0xbde45983be8073 0xbda17dc95b0441 0x5dc1d68197032a 0x88217dc66705f6) (w 0x4e217dc2fb0056 0x4e607f887712c6 0xc060cc819b1081 0xc0217dc2fb0d05)) (q (w 0xea40bf81918322 0x18cc17d86870bf2 0x4840c8417f83ea 0x5fe015817e8323) (w 0x199c1d381910c65 0x7d417d868702fe 0x5fc029861682ff 0xac2c086828323))) (q (q (w 0x199c1d6868285f7 0x9c24a42fb85f6 0xc060bf8617009a 0x62414a43038cce) (w 0x6443358199032a 0xab402385748313 0x5fc30b8189060f 0x185a0c4c1910cd6)) (q (w 0x153a183c17f060e 0xc1c10e8233003e 0x199c0c481790bf2 0x64433582fb0602) (w 0x19340cc8197032a 0x5fc30b8673028e 0x19fc1d586828313 0x87611086828323))))) (q (q (q (q (w 0x6541c785291669 0xc2e186770336 0x88610e80d302fe 0xbee0bf80470c2d) (w 0x294235847d023d 0x1cec413835707d6 0xac414a84bf0976 0x14c33582fb0aea)) (q (w 0x19fc0c882210242 0x14001819b032a 0x34c0bf86170332 0xe0fa868f043a) (w 0x5fc30b88f30439 0xeb40158666800b 0x8743418827072e 0x1e4c42383d110c2))) (q (q (w 0x14199891b015a 0x66c0c98003015e 0x8740c481f50332 0xc92001c17f0c2e) (w 0x246c4cd8793002a 0x2bc0c481930666 0xc10e817f0c2e 0x6541d882f68007)) (q (w 0x18cc1818121032e 0x24f2001c0030cfe 0x9b418c81a507da 0x13400e8782800b) (w 0xbcc17888ca802b 0x113423740a58006 0x5fe44c81b8823f 0x47a0c4c06f0871)))) (q (q (q (w 0x179c36f800302f2 0xed40c08abb0b12 0x51c4ad8a5a823f 0x3c407b885082f3) (w 0x2142078c14714b6 0x51c52d89d10f6e 0x16f40b340f781e2 0x59e0a3808f141a)) (q (w 0x5043dc89690031 0x21444b0857115ea 0x3c407b864b02ce 0x5e43238a5b007a) (w 0x51c09089bf0c26 0xccc07085ce81e3 0x5043dc8019031a 0xf432586130ae2))) (q (q (w 0x191c0a38a5b15ea 0x62c0bc8121137e 0x3862de818a8033 0x3c407089e50031) (w 0x386574863c8033 0x184c59889050ead 0x6600c81770242 0x177a078c3650419)) (q (w 0x1f603b807d153a 0xd4a07bc8550d5d 0x641c041218556 0x5de15681e682cf) (w 0x29a0bcc0030945 0x6409486f31006 0x1b442f684d8814f 0xec2d641818b12)))))))) (q (q (q (q (q (q (q (w 0x1bcc228882a8077 0x12dc0e641918d42 0x2aea0c9c019077e 0x2f61888589017a) (w 0x4a400f85fb088d 0x1acc188858912fe 0xac40141958032 0xec0fa80bd032a)) (q (w 0x4f40c440bd8d86 0x1b4401a877c8313 0xd602785ad017a 0x842b081890f3d) (w 0x4c205ec0190b12 0x122431586df00f6 0x23d400180190702 0x2f4330802b0252))) (q (q (w 0x18ac01a831f092e 0x1ee00c803b009a 0xb84018826302f1 0x179c36885ed0886) (w 0x134c35085890dbe 0x1acc1df84c1063e 0xd8c43140318032 0x83415c81bb0fc6)) (q (w 0x1bec1588141098e 0xbc00880310596 0xc7c292807b0b12 0xefc26083810912) (w 0x13c35986c3006a 0x602018c0190076 0x8b40bc40bd8032 0xa6414b82630326)))) (q (q (q (w 0x130435086df0bce 0x4a600c86c3077e 0x1bec0c9822904f9 0x2f409482b1054e) (w 0x13c35980310ac2 0x1b7c2f3802f0022 0x1b0c01a803b0b12 0x18aa018c07b0d42)) (q (w 0x2a542d68031009a 0x6405082b88063 0xee2f8829a806b 0x36a03dc01901b9) (w 0x6406f40bd8032 0x37600c818681b7 0x4ca06fc0190261 0x6409a41298032))) (q (q (w 0x4ce00188ea8263 0xc6209ac0190629 0x6445641798032 0x61e00c831a8303) (w 0xdf20c4c019063d 0x641c741938032 0x65e00c8396832b 0xf220ccc019077d)) (q (w 0x641e5419b8032 0x1e0018006839b 0xbd20f3c0030729 0xc255421d8006) (w 0x8b600184ac8443 0xf32131c019078d 0xc40e42958032 0xa6e00c88fe8533))))) (q (q (q (q (w 0x1122158c0190859 0x6427342b98006 0xbde00c843c85eb 0x12c217dc0190881) (w 0x6417143018032 0xc0e00c8b2285c7 0xfca0e5c0190395 0x6421243078032)) (q (w 0xc4e00c8462861b 0x100a15ec0030579 0x6418543158006 0xc5e00c841e8617) (w 0x9b218cc01908e9 0x6423b426d8032 0xc7e00c84788637 0x11ea190c01910f5))) (q (q (w 0x64250432b8032 0xcfe00c84a6865b 0x11ba1a0c0190965 0x3a001c0030032) (w 0x6426c400f8032 0x80e00c82028687 0x8aa0d9c0190365 0x64274422b8032)) (q (w 0xd3600c884e868b 0x6d204cc0190131 0x6410741b58032 0x39600c80e4841f) (w 0x2fa0d2c0190349 0x642bd40bf8032 0xd5600c8828869f 0x7521abc0190811)))) (q (q (q (w 0x6402e41d58032 0x25e00c809680bb 0x492002c0190009 0xeb441540198622) (w 0x7161d381c4824b 0x521a7c3ab069d 0xb9416e4015828e 0x19e1d1806685cb)) (q (w 0x14ea0b4c14702d1 0x2435b4367828e 0xdbe44085b08013 0x6fc1b9c44d0459) (w 0xde607480bc86eb 0xdee0c4850708ad 0x5e40cc83e3118d 0x37a195c1410656))) (q (q (w 0xdf609f820b07c6 0x197a14cc29900f5 0x684009437f90d6 0x1a940a085788343) (w 0xe3e4ad8a548703 0x256c2b04395876a 0xc444a984d7074e 0x15e00f807100ae)) (q (w 0xed448f80210d41 0xe5e02b8a550752 0x1cc1cb80210fdd 0x15c2c0855f00ae) (w 0x10c297405780e2 0x9c02b8587072f 0x146a1cec02b0b02 0x10c1cfc5cd074e)))))) (q (q (q (q (q (w 0x293209cc139004a 0x25fc38889630212 0x4e609c8a55076a 0x1f3c2bc83950b11) (w 0x4e602b839d0272 0x94009c0430025 0x154c0138012872b 0x40c1ca8a55076a)) (q (w 0x4e188813900ae 0x1e0c01380250fdd 0x40c00980750086 0x4e02b83110272) (w 0xed409cc01f14a9 0xac52a43958b9a 0x65422781ea873b 0x674071836083d7))) (q (q (w 0x38e06580850102 0x36a1d0c19f0d11 0x2ce452a8361013a 0xe8c1d683a0877f) (w 0xd3e101834e8743 0x204065802b0cd1 0x70445981988197 0x14e434243ad8762)) (q (w 0x17540fa819b105e 0x38c27780cb0762 0x18aa040c0c30102 0x78c1b640cb8ef2) (w 0xa42071c4d30646 0x38c152410d821a 0x78e45280fa81c7 0x1640c589d910d9)))) (q (q (q (w 0x165a1d8c1f506db 0x5040b384891502 0x15c0fa83b10b62 0x1ada02bc14700c2) (w 0xf0602b804f13ca 0xf0402b8ac902e5 0x68600481a082e7 0x5cc53289e5009e)) (q (w 0x27940d0405780ae 0x159c162804f06da 0x15fa02bc1f500ae 0x13c57940d581aa) (w 0x5d44e4800882e7 0x15c2d180570316 0xa3413f817e82eb 0x46447a817882ff))) (q (q (w 0x1e1c13fc1f50343 0x842e683b5009e 0x740a38061009e 0xdb607281f4858b) (w 0x51c03081a10b2d 0xf1e0be80688783 0xca41e4c92f0505 0x7d41e083c7064a)) (q (w 0x9c5378175001a 0x90612082808783 0xea140c14105e9 0x34c01681750482) (w 0xb62cd83c1058a 0x5d44ed82c70761 0xbe411281de8483 0x3f41e383250652))))) (q (q (q (q (w 0xb140ba802d0482 0xa4c3cb843e805b 0x9042cd40fd8352 0xb1c046886c844b) (w 0x9065968025009e 0x5d4192805903e9 0x5d4112803a80b3 0x504228836c858b)) (q (w 0xac162824f05f3 0x16416381b90b62 0x51c03082410b2e 0x29540ba805701aa) (w 0x2952016c225005a 0x2c2c0b3405793d6 0xb202cc6cf0c7a 0x39c12e402d8092))) (q (q (w 0x25dc00c85c082eb 0x740b9802d0092 0xb402489528033 0xf2419240198032) (w 0x1bc4c341738372 0x3432785510092 0x238a112c02d0526 0x89401681730092)) (q (w 0x152c037863082e7 0x12401688e2844b 0x5ca127cb290483 0x904127806905fa) (w 0x2ca429141738032 0x276c1464241809e 0xbd441b84ee849f 0x68c0ce801111b6)))) (q (q (q (w 0xafc0dc87970856 0x95c12782a3058e 0x124120825b04a2 0x740b98019005a) (w 0x8c52a401982e6 0xb60808a548047 0x13bc22980c50a5d 0x14ba0b9c04f0f0e)) (q (w 0x88c02785d503f6 0x66425b89790376 0x2142dc8a5502e6 0x7401083950b9a) (w 0x5ce00f8053009e 0x1c840dcc01d072d 0x88e18887530cbe 0x88a120cb1d10e9))) (q (q (w 0x28bc213424f8316 0x8fc14f82ef0f6e 0x82c38883ed0de6 0x55437b89f50556) (w 0x93c09d815f02b6 0x6242c387710a4a 0x157c00980710332 0x64111803f0482)) (q (w 0xac34f40718b56 0x1bcc038830102ab 0x82e00b89f482b7 0x4240a3862912c6) (w 0xa5411f86f30447 0x6e60dc855f00e2 0x88c0dc815b1005 0xaac3b286f682b7))))))) (q (q (q (q (q (q (w 0x56e0ad80490d62 0x6e614a88a905f5 0x1c4180895b0de5 0x1edc4fa415582aa) (w 0xaec37b8113144e 0x554151815b0b0e 0x51c199898a8227 0x46409841558226)) (q (w 0x1bac050864503ea 0x29440b384890c52 0x51c0aa811314aa 0x157c11f8ab082ab) (w 0xfec03882950042 0xc440ad81551412 0x5541d48ab082ab 0x5561fd811314aa))) (q (q (w 0xc445048301086d 0x55434f815b00e2 0x8fe08c84a482ab 0x260ad80090b55) (w 0x2794004804f0a5d 0x11fc063400982aa 0x161c00486f70282 0x31e0a3862902b6)) (q (w 0x46427887c302f1 0x81417880a50442 0x7bc412820d03ca 0x134c292805b06a6) (w 0x1b6c36080c708b2 0x5040898a5500e2 0x1bdc15d81470c52 0x19140ad85870012)))) (q (q (q (w 0xcb4455820c8013 0x2403884970a4a 0xd241b5405b87f6 0x88427886451326) (w 0xb5c1a981e1040a 0x11fc38c8771041a 0x1b6c24b8499093a 0x2432f807105c6)) (q (w 0x35c0668a54814b 0xd4a063c0e7013a 0x11fc3b8805b0452 0x295202dc071090e) (w 0x27406b80cd928a 0x1bcc02d80e71326 0x2432f807105c6 0xcb432280950256))) (q (q (w 0x1c41fd812b014a 0x82c37940958012 0x2432f807105c6 0x29440664095812a) (w 0x39c1ee82910176 0x1c41fd812b065a 0x1912047c08f0012 0xfb421380c71326)) (q (w 0x25404782290e4e 0xb8c37982ef00b6 0x2941fd812b065a 0x16e004865f00e2) (w 0x8141f781e106e5 0x16c14d819305f6 0x16e03886db0bc6 0xd1c3fc88530fe5))))) (q (q (q (q (w 0x256267890e811f 0xa5a052ca6f071d 0x1c6422787ad06fa 0x31e21981788177) (w 0x72a06bc7ad0329 0x1cac4c9411381ce 0x18a20aac363041a 0xc04376415b8756)) (q (w 0x32c43f41938d3a 0x32e3558197104e 0x189a0f2c23b0529 0xc5a0f7c62b074a) (w 0x1bec37886f70462 0x1a92105c6a50d8e 0x1ea106c91708ce 0xd5206dc0db0efe))) (q (q (w 0x552120c361013a 0x26243d882a3013a 0x25fc0fe41558072 0xa8c01c814c83fb) (w 0xaac01c803e849f 0xa842b842518546 0x89a12bc6350a96 0x2f212ec3390676)) (q (w 0x113418a428d818a 0xa4e59c8a548523 0x836233820d0df5 0xa7e19c833b0e49) (w 0xe4067813f02a9 0xafe3e282fa82ab 0xb1603b80d90bcd 0x79a0adc15b0c4d)))) (q (q (q (w 0xc0448b80f90566 0x1baa0f3c29f0462 0x4fc06f428d851a 0x113c313829f8232) (w 0x4fc0bc42b3832a 0x17fc18542d78232 0x1484541816b0716 0x654406844d0a06)) (q (w 0x13d417ac32f05c7 0x16a413a858485fb 0x31424d430b8d02 0x16a42c785a5065e) (w 0x1d1c15243398b56 0x16941b281830612 0x8b2152c5ad0b1e 0x1444363430983ba))) (q (q (w 0x24c407433b8de2 0x158c47688a31476 0x295a1a4c37100a2 0x43416a81011292) (w 0x4061b88b1b1146 0xa1402882c11631 0x14628b83710202 0x1d72080c3f5035d)) (q (w 0x1f9431b410d8666 0xccc0288348835f 0x2a60a880a880a3 0x24820a8c1d70829) (w 0x58c0ac89df0736 0x33c0b78a3b0126 0x141c071409386e2 0xbac52a40e38312)))))) (q (q (q (q (q (w 0x1a5c1d386d082c7 0xb0656a86a4850b 0x68c0d3819d0435 0xbae19585708437) (w 0x108c349809d0979 0x222c12f432b80f6 0x1c4404425f864e 0x1c436743278b02)) (q (w 0x2600486ce80e3 0x258c3db88770b65 0xdae43b8a4c86a7 0x4ca0f2c2b703c9) (w 0xd5c08d834f038e 0x16ec31f80a10262 0x113c32286130c86 0x3c2099cb03032a))) (q (q (w 0x1a7435283810582 0x144431b40f18d42 0x35c0e3c6430c76 0x1542a540d788c2) (w 0x192a02ac6430c6e 0x190c32385710502 0xade15c84648503 0xd721a7c3850315)) (q (w 0xba4136838d07da 0x65c27a82ef05ce 0xb9e0248ac284db 0x192c033850b0c8d) (w 0x51c09b83630c86 0x53c183406794aa 0x190c41c834b00ce 0x11540a3888d026e)))) (q (q (q (w 0x29541a781950a52 0x2622033c1670912 0x18ec0d2803f025a 0xe43b28ae8825b) (w 0x19c09682a3049e 0x241a7863d0666 0x840b384890056 0x11541aa406783ea)) (q (w 0x256c2c0412d82ce 0xac2c08008849f 0x188c15b406780ce 0x28e31380a30b6e) (w 0xac52a82b7825a 0x187c30981ef0012 0xab445c41ef828e 0xe401f81a50f76))) (q (q (w 0xba60a38621019e 0x187c0f7858d03ea 0x56c15b41ef828e 0x240158a55028e) (w 0x19c0a386130c3e 0x242c082e882b7 0x51c0ad895b0c3e 0x19e0fa806703de)) (q (w 0x56e3828049063d 0x41e27781070f0d 0x120f7c2ab0601 0x6bc092400584d2) (w 0x72215bc63b0c6e 0xd9417982f103ca 0x1a5435086a5065e 0x654294869d0d32))))) (q (q (q (q (w 0x12dc1a782b68393 0x11440b384890332 0x26f20f2c0670012 0xd3c31e42038406) (w 0x11440b3848903ca 0x27040c741e580ce 0xa5207fc14701fe 0xf7a0c7c0f505ce)) (q (w 0xd8c0c7822902ea 0xe4407f8a55026e 0x7ec29c83890186 0x115400481470c76) (w 0x13d40ca852902ce 0x190c31b874d032e 0x9ac01f40c3911a 0x18dc321864b0186))) (q (q (w 0x1d3407a81990982 0x1d340b38489069e 0x43c02540c3829e 0x25e40dd818d0366) (w 0x18dc4ad81470c76 0x30c07a83330012 0x93c0b38489069e 0x260f2800900ce)) (q (w 0x7d2025c96306d5 0x28409640098012 0x187a07aca550187 0x1e340cc84b7138a) (w 0x51c310810f9426 0x152415d8342825b 0x62c4b7891f0ade 0x4b40a787110c5e)))) (q (q (q (w 0x243c6861b0c42 0x2a02004c14700ce 0x19e363857d0282 0x152096c26102a1) (w 0x15631a86470542 0x6c40068011020d 0xa0415181b6820f 0x122408381a10c6a)) (q (w 0xac52a86ab02ce 0x20f42f2402b83ea 0x1edc43b804b13ea 0x68402a404b86a6) (w 0xfc065804b14aa 0x65429489630092 0x12e01586ab028e 0x15601d892f0f25))) (q (q (w 0xbe435281250ded 0xc9415182810002 0xac3558199096e 0x8a4188804b01aa) (w 0x4da01dc0550076 0x191c321864b06ca 0x65429481470342 0x211412f40558d56)) (q (w 0x7e0d381a9003e 0x2cb417781cd0b55 0x9a414b82a3064a 0xfc06580f10d4e) (w 0x15452a801f0076 0x14940cc84c10096 0x51c0ca85290312 0x240fa802b0d56))))))))) (q (q (q (q (q (q (q (q (w 0xae0ef8324803f 0x26c2fb82c702fe 0x46412384f68077 0xec114803f038e) (w 0x130425b82b504b2 0x1aac0ca880d0332 0x143401f403b83ea 0x19c407e86850232)) (q (w 0x7d401d86350d02 0xfec3558195101a 0x17da00fc009003e 0x18da015c2c70056) (w 0xd42c3403b8626 0xec06182230dee 0x29543a681670912 0x9fc321403b92b6))) (q (q (w 0xa8c01f874d0076 0x2414782df0eb6 0x3d4342403b803e 0x1a0421d808101fe) (w 0xec00680110c6a 0x1dd4141403b803e 0xea025c25302fa 0x192a00fc01f029e)) (q (w 0x15657a803b85d6 0x2140444081807e 0x26e06980b08113 0x2952058c0d30221) (w 0x34c38740af815e 0x960128a548187 0x203a06ac0d31005 0x34c2a240f181a6)))) (q (q (q (w 0x3f6069897881eb 0x295207fc27714a9 0x34c52b41079396 0x4de06988b68223) (w 0x2952055c0ab14a9 0x34c4c5414192ba 0x2de06980b682eb 0x29520bec0d30681)) (q (w 0x34c169418d91e2 0x69e069822a831f 0x29520d4c55514a9 0x34c053416582ca) (w 0x4360868a54814f 0x2952069c0d3064d 0x24c52a40a98152 0x71e00c803e8127))) (q (q (w 0x1e1a0efc0c508a5 0x6ae0d58043004a 0x6ac02b801304fd 0x4e004816300ae) (w 0x15e1bb81010831 0x4060e381a50c75 0x59c244834f029a 0x2400980d30032)) (q (w 0x57c070416383ea 0x7d40c5834f0202 0x58c0b384890032 0x4e004801301a6) (w 0x51c00980610011 0x3444d887608013 0xa8c01e808100ce 0xad43ad81b715a6))))) (q (q (q (q (w 0x130419981470362 0x7d40b384890332 0x18d2009c009003e 0x59c2448013069e) (w 0xd3c01d401383ea 0x6c40db82a303ea 0x240b38489056a 0x1a02009c013038e)) (q (w 0x1a141ce81df01fa 0x4c0d1819d0c6a 0x743c34013828e 0x7e004802b009e) (w 0x46c19288fb04cd 0x1408581c3054e 0xf4134820f052e 0x18ec31b8571003e))) (q (q (w 0x4c0a385bb0c7e 0x66426684c10012 0xae11a8124803f 0x152c150817f0101) (w 0x240cc84b70056 0x18ec00986370c8a 0x7d40d0864703ea 0x258c08489a48027)) (q (w 0xb7c0fa80170102 0x7d41a780130012 0x7d2009c1670912 0x12240098635069e) (w 0xb6c441401382ce 0x7d43b2801e8077 0x59c244834f0026 0x4e009814f03ea)))) (q (q (q (w 0x243ad801f8066 0x7e00f8013014a 0x7c019c3a10d09 0x240d680090026) (w 0x10c0b24009828e 0x7e0b9814c8027 0x152a027c0430f05 0x24cc0eb40678272)) (q (w 0xf9a040c41b0832 0x202052c33d066e 0x177c11f40d1859e 0x38607581170c86) (w 0x3f60e580ef00cd 0x4c2040c2c70101 0x40605081670912 0x18f4318807500cd))) (q (q (w 0xa2c2b840678012 0xa084c13b027a 0x65440680a5089a 0x10c27740038232) (w 0x190c3ed86368217 0x940274117916a 0xc0415d804f8ae6 0x199432b86610ca2)) (q (w 0x19840f786508237 0x13a092c6650cae 0x13e3328119030e 0x51e01280430a59) (w 0x15ca0a7c1390771 0x5cc46782bb0092 0x16620afc0090cae 0x57c01e41638012)))))) (q (q (q (q (q (w 0x5fe13a859882bf 0xafa0c3c09f0261 0x4fc19f85e70296 0xd140f082fa8317) (w 0xcfc0c586d10296 0x52e09f812b007a 0x106a094c7ab0251 0x89a02bc26f00ae)) (q (w 0xc540d2418b81d6 0x3ac07141a1889a 0x18c43238637035e 0x56416a41ab8b76) (w 0x145c1378a3b02c2 0x18c431a8108835f 0x5b42cb41098012 0xa0c03441b78c6a))) (q (q (w 0x25fc00481aa8387 0x1a7c0f386ea8357 0x134c36786f30dee 0x75e35581890a0e) (w 0x56e0ad820d0079 0x4b20efc2b30de1 0xc8c1f583ed0546 0x194443780b30ca6)) (q (w 0x134c32b811b0cc2 0x1aac0ca880d0312 0xaf40df81b28237 0x394200813d0d8e) (w 0x134c0e483230462 0xfac13c80a50312 0x4640ca880d07ce 0xcbc0cb84f50402)))) (q (q (q (w 0x82a096c12b03be 0x4b6355812d036a 0x1bec35080f9154d 0x134c0ad8201025a) (w 0x9e40cb84f50312 0x77c19783e707d6 0x1aac0ca880d0256 0x1efc07240f98232)) (q (w 0x1aac09581d701f2 0x161c012839681f3 0x178c34f86c10006 0x17ea001c6ab0d9e) (w 0x544151829502e6 0x1aac0ca880d09ee 0xaa4110851e825b 0x8040a8803d1506))) (q (q (w 0x4b419189170546 0xf9c130827907da 0x134c095832f07d6 0x2940cb84f50312) (w 0x1aac0ca880d0232 0xbc4184412d87f6 0x245c226831d0366 0x64c34e86bf0462)) (q (w 0x624269812d0bbe 0x6544068119014a 0x1bb2096c0030d56 0x65c27a85e705ea) (w 0x6544068119014a 0x25c40a8415b8d56 0xf413083ed01ca 0x13ec28683eb07ce))))) (q (q (q (q (w 0x56c09686cd0d72 0x46c07c83fb0006 0x20340958009073a 0x279c08c86ab032a) (w 0x4e400989528007 0xe00480030027 0xe7431b846d0a71 0x190c31f819709ea)) (q (w 0x3e6355863b0c8a 0x233208dc2c702a1 0x9e408d866506ea 0xfac1f6839304c2) (w 0x21bc05983210ca6 0x197433086510cbe 0x294294812b0b7e 0x1aac0ca880d0232))) (q (q (w 0x16ac16c83e88167 0x125c0958009065a 0x16aa096c6850312 0xf20a8c2c7165a) (w 0x1b0409681510a22 0x1304095869f0dd6 0x2a0a096c6ab0332 0x294043851d05ae)) (q (w 0x4640ca880d065e 0x174c29c85ca810f 0x4ac0ef808700f2 0x21e355819709ea) (w 0x4ec43883630ee5 0x14340e080e506a2 0xfb408d803d09ee 0xcbc1f583e704c2)))) (q (q (q (w 0x65440685290256 0xbbc0e6411b8232 0xf416d83250fd2 0x4ec09e80810b0a) (w 0x46c072869d0d7e 0x2034095812d010e 0x2cc08c86ab032a 0x2400180f9073a)) (q (w 0x1bcc14f815a8103 0x122400480b30102 0x3e400186ab02ce 0x4643294003873a) (w 0x152040c0090c62 0x6431a81b70362 0x8d42ec4055838e 0x13dc09c824706d2))) (q (q (w 0x32c1ce80d70232 0x20340cc84b70256 0x71c00c86ab032a 0x28406d40038006) (w 0x115400486430c62 0x21e00186ab02ce 0x24445383c31379 0x1974330865f10de)) (q (w 0x38437940918256 0x2444068119014a 0x65c27a8003010e 0x59c22a81950a52) (w 0x1bcc3d980090d56 0x13d400180870122 0x11540ca8529032e 0x2ce00486ab02ce))))))) (q (q (q (q (q (q (w 0x28445381831325 0x27c15c80008197 0x1bb406bc0d908ca 0x2cc06282c50196) (w 0x21c08c80a50122 0x59c24484550012 0x13d40ca880d0a52 0x21e00186ab032e)) (q (w 0x115400480910c61 0x13d40ca852902ce 0x24600186ab032e 0x7ac001812b0265) (w 0x2443558087038e 0x13e02786308007 0x24330865f0746 0xa8c01188ce810f))) (q (q (w 0x1432a40238072 0x4ac011803d0123 0x8e0c484d30232 0x2ce0ee81b30001) (w 0x32e10f81fb0001 0x32a06cc0050001 0x195c01186510c12 0x19841d18199096e)) (q (w 0xb1c3c983248047 0x8e011864f03b2 0x21c01180d90079 0x46400183330256) (w 0x198432f83a30c62 0x2402740238012 0xe8c08c8090809f 0x13c0e386610cbe)))) (q (q (q (w 0x198432f83a30046 0x3f2011c0090c62 0x8c0958009098a 0x6a401140878c8e) (w 0xe7414880be8123 0x4f42b8805703fe 0x24401e80fd0276 0x8c001812b0c7a)) (q (w 0x191c31a863f0b76 0x42407e4091810e 0x8c32380870122 0x4fc0a38830810f) (w 0x1401e409181ca 0x4ac00081a9000b 0x8c04380910232 0x2fe1ce8450810f))) (q (q (w 0x4f404a4087810e 0xc9415182968197 0x7ec13482ed05de 0x19c02a86370c76) (w 0x133426081c70c8a 0x4fc29640558332 0x31c08c804302f2 0x9406c81190256)) (q (w 0x8c00480550232 0x8e05f8087038e 0x18ea021c0790589 0x6ac0ba803d0342) (w 0x7fc31f85bb068e 0x131431a813b00ae 0x62424b8647091e 0x18f202ac0090c62))))) (q (q (q (q (w 0x18d402b80550076 0x191c24784c50276 0x243188189092e 0x191c3d988e90ae2) (w 0xccc09580090c62 0x3540c484970006 0x944035403b8046 0x195c332818909a6)) (q (w 0x4940af40558012 0xc095866500aa 0x2406a818909a6 0xe400240558046) (w 0x195413681350546 0x7da002c65f0256 0x9ec136821d0726 0x182419189170166))) (q (q (w 0x195c02a80050ca2 0x13d40c484d30006 0x65440680a5032e 0x197c062866101aa) (w 0x8c01d81190012 0x15630e8598800b 0x1ae327816d0b31 0x1600480550009)) (q (w 0x15637980eb0659 0x59c22a80eb1435 0x52c0b9885880f3 0x15403c86fb1092) (w 0x62424b83470256 0x294252408781aa 0x10c0ca880d0232 0x2ce06a816708aa)))) (q (q (q (w 0x65440680a501ad 0x3140b384550086 0x9c403440bf8232 0x1a634483331186) (w 0x1b0c0fd826d0209 0xde42b08173007a 0x2fc2d680690d42 0x21c1fd80b3018a)) (q (w 0x59c22a83470256 0x46406a8199099a 0xb64535884880d3 0x2fc34485ad0df6) (w 0x62424b812b00aa 0x8a40c8405581aa 0x16b4594816d0d86 0xfec05980bf0d12))) (q (q (w 0x24002806900aa 0x66425b8003068e 0xe01d802301aa 0x16fc32a82b9025d) (w 0x243188119030e 0x8c06a81670912 0x140218170800b 0x8c06a816708aa)) (q (w 0x8c06a800503d6 0x87a001c1f50006 0xde40e28235070e 0x2aa42878884800b) (w 0x25401e40238032 0x10e327817e8077 0x24027839d1035 0x9b432a404f83ea)))))) (q (q (q (q (q (w 0x4ac024803d08ce 0xebc2ee8771018a 0x13c31881190cca 0x8b202ac0090cbe) (w 0xc0c00381db03f2 0x17c3b082ed07de 0x1954134898f04da 0x1540e382ab030e)) (q (w 0x31433286590b7e 0x12242ee84cd0982 0xebc0ca880d02ce 0x197c02786310232) (w 0x27b432e40078012 0xaec04e80a105f6 0x1c21985731326 0x1994318812b0666))) (q (q (w 0x13c1d781670912 0x195c0fa80090cbe 0xebc07240078012 0x1c021843303ea) (w 0x4ac318865f009e 0x332003c0030012 0x1a021c09d01ce 0x482027c9e70122)) (q (w 0x12243b8805d1152 0x33404e8993090e 0x4fc4f38003002e 0x11fc06f4055800e) (w 0x15407380dd092e 0x237409f811903e2 0x13c00389e7073a 0x1540d4803c80ab)))) (q (q (q (w 0x2aba02ac0070256 0x4c0278055073a 0xec42e40138012 0x4ac59682df0546) (w 0x4fc1ce87d10066 0x279c009804f0006 0x1d6c557403b800e 0xc02780330076)) (q (w 0x1242009c1f50026 0x7c0dc403b85fe 0x1114540863d0a96 0x212407381670912) (w 0x1c09f80030026 0xae4363401f83ea 0x192c08c818708ca 0x122400985ef0dce))) (q (q (w 0x7e0fa801f02ce 0x55401e83050d81 0x7d4095833300b6 0x1bdc12886f7105a) (w 0xebc53788070c8a 0x1c004801f14a2 0x208408b401f8026 0x39431e888d00ea)) (q (w 0x7d2027c0d3038e 0x64003814d0176 0x4c0698195038e 0x1c09f836d003e) (w 0x156009801f01a6 0x192c02dc1eb03e9 0x1c00f80d300aa 0xd412b401f8026))))) (q (q (q (q (w 0xd600f80130c86 0x264c17f849114e1 0x12241db812b0672 0x7d40cb84f502ce) (w 0x122409f8445006a 0x4c001801f02ce 0xa742484035800e 0x155a02ac6350a96)) (q (w 0x119415c85a10076 0x264c0528077013e 0x20340b384890232 0xd402a81f5032a) (w 0x4c424844501ce 0x1c09f8003003e 0x29bc019875a806b 0x7c00980350077))) (q (q (w 0x19412a40358006 0x17617f8055965a 0x1a44001801f0b62 0x8942b84035806a) (w 0x2417f82750922 0x16a02fc5970c6a 0x7c01a805f0076 0x1e00180070026)) (q (w 0x2e402b8245050d 0x4440c7839902de 0x4e1b8835b016e 0x16fc05283fb0779) (w 0x203408c800910de 0x7e4f38007032a 0x5c4c980430395 0xd600181670912)))) (q (q (q (w 0x1a7c0688233061d 0x161c09c855f073a 0x12dc09586cf0dd6 0x65440681190332) (w 0xee09e813b000e 0x46405282fd032d 0x42a021c195101a 0xedc0218585004a)) (q (w 0x4f4001800707f6 0x1dc0984043806a 0xd401d80578086 0x59c2448119003e) (w 0x29f200fc1f513ce 0x2741fb89930276 0xccc055835b05aa 0x7c0fa8371002e))) (q (q (w 0xc4f381670912 0x284101401f800e 0x197c32e886f018a 0xd60cb84f50b7e) (w 0x27c23282b90d7d 0x12244c980770142 0x203408c80a502ce 0xee4f3801f032a)) (q (w 0x286a02dc1190201 0xec02d86eb0306 0x59c22a8009006a 0xd60fa801f13ce) (w 0xd435483330025 0xc1db812b003e 0x29441ce401f800e 0xb8200fc01f0e9a)))))))) (q (q (q (q (q (q (w 0x137c31e85710252 0x253c1cc8245007a 0x7a409d81590586 0xfdc46b8a7d0546) (w 0x50404e81bb05aa 0xccc1ad801306b2 0xedc35480170256 0x4e001800706e2)) (q (w 0x279a00fc01f03ea 0x21bc1de403581ca 0x65440680a50b7e 0x161c13a85aa8077) (w 0x7c0018057027a 0xd401d81670912 0x1c1fd89e70232 0x10c34240578012))) (q (q (w 0x46401d80570b8a 0x2400383fb13ce 0x10c02d830a8087 0x46401a803b027a) (w 0xfec001800913ce 0x161a01ac01f000e 0xb6c583803d0196 0xeac04782a3058e)) (q (w 0xd426e80b51606 0x1c001812b0012 0x3ea01ac1f5003e 0xdc4555822f035e) (w 0x2400f80350d52 0xc00b83b70256 0x18c0274017800e 0x18c4033888d0c86)))) (q (q (q (w 0xedc00485bb0c7e 0x203429483fb0006 0x7e00b8007032a 0x61401d403581ca) (w 0x2400f8119006a 0x1b400b800707f6 0x17a00fc01700e2 0x5c001801f01ca)) (q (w 0x6544068081030a 0xb7201ac0170032 0x7c01a80330ff2 0x7e0fa80070006) (w 0xd643ad8893051d 0x5c00c83330026 0x7c1b883b70d52 0xe0fa8003000e))) (q (q (w 0x1e12d802d0471 0x4e042807f1335 0x2a00bc0030359 0x1e43144019819e) (w 0xc30a86130c56 0xe74061801f8012 0xce4fb8728805b 0xf5201ac00906fd)) (q (w 0x59c22a803b8042 0x30c00486310cbe 0x9c2c5403d873a 0x13e57989528087) (w 0x10c013803b0e69 0xb4061816708aa 0xa62016c009073a 0x15242dc80e9005e))))) (q (q (q (q (w 0x59c22a8021004e 0xecc31180090c2a 0xbe1ce80030c4e 0x85c004804d0f91) (w 0xd342b54057805e 0x9d4025804d007e 0x12bc0d887d28097 0x192c014863d1046)) (q (w 0x15c10b86350c86 0x16202dc02f073a 0x48c2a1405982f6 0xde42b2405f8286) (w 0xb2448440639566 0x17c38b87630eb2 0x9240cf80630096 0xb34010802700b2))) (q (q (w 0x6240b3845500b6 0x15c017802d042e 0x1832017c39d14a2 0x67c3ad40298052) (w 0x9c01485370097 0xc016802f00c2 0x81c37f4029842e 0xf9c1ff818b001e)) (q (w 0x5ac27085030662 0x115440680bd089a 0x6240b381950a0e 0xb607583a9067e) (w 0x3ac0b384550179 0x9040f9897c805f 0x3141d781d10f16 0x9c026816880af)))) (q (q (q (w 0x17e026879a80b7 0xe401f81a50c3d 0x18bc0148251019e 0x7d41ce83af0006) (w 0xe600186210c52 0x59c010845500c5 0x19633286f7075e 0xfc22a81a50191)) (q (w 0x3545698a3702ce 0xe419980ad073a 0x15a033c02904a2 0xfc22a84f50452) (w 0x6940b38197052a 0x18c432f8655075e 0x15e128839d0012 0x16e342805b0071))) (q (q (w 0x60401f81a50e29 0x127c02b806700a6 0x149414a822902ce 0xe7402d83af0312) (w 0x19401482510072 0x85c02f839d0012 0x1e436840398072 0x35400486cf0cae)) (q (w 0xe601c81f480af 0x3b446f405b802e 0xd41588a6b0496 0x2741ce80d50012) (w 0xa419980ad146e 0x59c04e845501b6 0xe41ce80d5146e 0x16c0148333015a)))))) (q (q (q (q (w 0x16e10b804a806b 0x22201ac039006a 0x19b201cc04d004e 0x73c1b38169049a) (w 0x17e10b804d004e 0xd4030821b0071 0x3c201cc0290006 0x5a4577804510d2)) (q (w 0x67c10a80270042 0x17c1ce82170072 0xa401a800300c2 0x85c00c40298012) (w 0xd6001802903ea 0xe6c58d8243084d 0x27406d4039855e 0x115408a8037806e))) (q (q (w 0xe74061802902ce 0x184c31880970276 0x1161ce80030012 0x3ac15880a30c3d) (w 0x2430a862b066a 0x17e1ce80c30006 0x45419f813b006d 0x30c0b3845500be)) (q (w 0x7a01bc029073a 0x1f2200fc39d01aa 0x51202fc2170012 0xab4032c315091a) (w 0x974029803f034a 0xc075833f0412 0x62428383fb073a 0xec37940678052)))) (q (q (q (w 0x7d400480670c8e 0x115402f801f0002 0x61ce80d502ce 0x402bc0570c79) (w 0x13400f4001873a 0x7e01a80018002 0x4dc50f81531331 0x275c47c82890036)) (q (w 0x294402982950452 0x2c48682a3073a 0x4014801f042e 0x252416180388037) (w 0xdc428b899b11a6 0x2c48683330036 0xa400f8001042e 0x2e28b80128003))) (q (w 0x2432b802100b1 0x61ce8001100e 0x16b2009c00900d5 0xf401b868902da) (w 0x6e01480450002 0x165200fc0170001 0x16c00d40358006 0x1b8002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15034081312),(1,55),(2,61151262878663689753036147279383617553),(3,1085491218274721838),(4,193),(5,1121528813869744266),(7,508963937866612783),(9,136904298848320),(10,12282110016),(11,1843382),(12,9187564016280829280310),(13,15436734496),(15,13893025824),(17,614090803336688152365532454945),(18,1138734),(20,2031823),(21,12322934006825852985361),(22,164715775534348383814211602501985745780768),(23,508967235394854954),(24,16107331696),(25,337599989490874126991392724506258232959008),(26,1491100),(29,91282754750410566438182959),(31,1753174),(33,13893034090),(37,132506252337230),(39,8265006119723016650785),(40,9187564043225508987072),(42,1085491220019953821),(43,131956428505135),(44,8264789923847802986543),(46,132506252230813),(48,12214255649),(49,91283049614549387049443375),(50,2434136769765792564883480614715416),(60,4169459615445604065327),(61,1360147563827028006),(62,13208904645169312817187),(63,106663836270730),(65,106664641577098),(69,106664238923914),(70,106664775794826),(73,616566985868011711553083981870),(76,614085966415492203681352777760),(77,100066833784879),(83,1080925487179890735),(84,136901479964718),(87,127005875298350),(88,7084346956007787855919),(94,1360147563827028010),(96,136904298741905),(103,119309226369078),(106,16107036719),(113,19940712121436590562527527169136279584),(121,100617260679225),(122,7464483870335431241828544866476079),(123,8486511197880870289497),(127,810744701494034478),(129,1008911879848075288),(131,9798270992),(134,127558852468782),(135,1080977172481187894),(137,797197611546640416),(142,27716862011),(143,594257162170635459568094158895),(154,495449291499438112),(156,1187886),(167,1008911880116617249),(171,995401080966635553),(174,995379090264317985),(176,1121523315305160857),(177,1278016),(178,1008911879445528609),(179,3539054),(180,1116999372497895562),(182,1121520016166502557),(185,1761425),(187,12986944724889504055321),(190,72544035327705741103849504),(196,3383406),(198,8523413693231168675886),(204,3506286),(205,3473518),(210,517974436394762327),(211,91280983579209283288817702),(217,481935193277063238),(219,136904298848314),(225,123708481487005),(227,704545),(231,8265006116424347893793),(233,117661570236615),(234,4243246586794519224405),(241,5050891984896494409902851449733174),(246,8523359645634909061258),(250,114),(254,4868288372746761922816938323861536),(260,124523528879916753845878816),(264,8265105228602035347534),(265,8264825971336050040848),(268,36574064619798565086240785),(270,3689767698990916796488),(300,136904298856642),(302,1657386792662114352),(303,8855450586256848289936),(305,4243215057748501389391),(313,1013426478418247825),(314,1085491218274820249),(318,1121520016233611421),(322,1080987069696565344),(325,1121520015294005401),(326,91282385378630447147647023),(327,132506252411074),(329,1040455772025577518),(330,495449291230937120),(331,188022394642514),(333,4464607515128942428192),(336,123708078497937),(338,7464520992515243271035155617685561),(352,9150512885652033036366),(357,1121520015293784209),(360,136904298897592),(362,9187564043223227007144),(369,60150000983179944466700452349918797858),(370,1121528813467484317),(378,60150000983179944466700453999320457250),(379,4169432591649756012561),(384,508960090113040416),(390,1020135437826175646525613670425),(393,56630755123279),(395,3948067152569081397327),(396,8486466123397394456592),(397,62265435742883225868632096),(405,61151262878699353175408754080036020241),(409,227),(413,103372308198005247086092367),(415,508942495779250208),(418,4464607515128875319328),(420,616566985868164851538708660368),(426,11142328875307411824678),(439,136349912072249),(441,450406147326279714),(444,11142328852216862294033),(445,297139765641638486613365751842),(449,12618689922695523131462),(462,1695790),(463,1080977170065604719),(470,56630687948874),(477,1117024664419754081),(479,91282422794588936221868074),(482,12618608887587433807959),(540,11806208971939372072977),(552,16107815023),(554,3547439),(584,132506252443793),(602,3481935),(603,3514703),(608,3514711),(631,126453636218982),(644,827018908129880225243970019415),(648,12618090917005437362255),(653,131951194357872),(662,136349240868984),(693,83572682735640),(742,113259496685646),(746,9799024730),(750,235308374147119),(771,8855121781696299016225),(782,1843357),(841,1504264403250888721),(897,13892730938),(898,131956832059503),(925,3481959),(934,15436726383),(938,8486466127797655748697),(951,118209714241582),(952,3514721),(961,105562915291200),(966,113261912383542),(972,3481903),(989,9150593984536427307062),(1001,1116976274834145337),(1014,927847083804196911),(1018,132506722214096),(1024,3481969),(1047,3481963),(1062,927784408151613483),(1081,136903694032953),(1084,111225640025575109828288529),(1092,1008911880117485601),(1096,1035927977571672118),(1103,127007620407462),(1105,1121528813870252208),(1114,126457662529583),(1117,1116992769656299574),(1129,1121523315976364201),(1131,1121530463808970968),(1137,864776900563828769),(1193,1008911879848984609),(1215,131955220668463),(1242,10268098606),(1250,100952906816095515851751478),(1251,123708816728212),(1273,126457662898287),(1279,1117015867252736089),(1281,7896134288640320413774),(1282,1080981022584717456),(1284,1008923974476578905),(1289,8855364996965891448886),(1301,12618117945200271351833),(1308,136903225057464),(1309,1121528813870317752),(1333,1080969473349263407),(1334,12322888965331752706065),(1335,13825335343),(1364,702645114417717281),(1387,12618608837559453409359),(1393,85765866774571),(1416,131951194415216),(1421,1121528813870252205),(1428,15101198493),(1430,15101264029),(1437,9187564043226247192749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4e01480130001 0xde00f804d0e05 0x16b401ccae3005d 0x35401b801302da) (w 0x4e0148001073a 0x67434280c5077d 0x59c22a80370026 0xe7400f80d50666)) (q (w 0x1fd424840138036 0xccc00c88d30162 0xdc41ce80030012 0x92445182171676) (w 0x4c014801b0002 0x840e7400183ea 0xa2a009c04d004e 0xec021401982a6))) (q (q (w 0x6dc06a816708aa 0x400180610026 0x12c1ce80090052 0x85c00080610026) (w 0x146a000c0030012 0x43a009c031004a 0x14c00dc0030002 0xa540238a02803f)) (q (w 0x7541b940218002 0x8dc0238211026a 0x1a7419780210476 0x63434f85cb0d32) (w 0x7c01f83330036 0x15f2010c00108a2 0x11c50480f7062e 0x401f8333031a)))) (q (q (q (w 0x8c418081770462 0xfc0c484d30042 0x6c0008451003e 0x14c310401b8026) (w 0x144435c401f8006 0x4010c6970d9a 0x632013c1990982 0x7c01f80270666)) (q (w 0xc00d8621050a 0x21cc007401b8002 0x18bc06780eb067e 0x400d8a1303fa) (w 0xc31580090c2a 0x18da00fc053001f 0x1672013c001109a 0x11c2b940298002))) (q (q (w 0x243288301055a 0x7c01f800f0002 0xee1dd800e806f 0x1a6401780c50059) (w 0x431b86a50b96 0x7f42f780e2805b 0xb411880eb12fe 0x6c4bf803b068e)) (q (w 0x192016c0370002 0x824118830102ee 0x624283825d067e 0x9c05e403b81d6) (w 0x59c3b884550076 0x3ac01683fb0bba 0x2400f803f006e 0x400d897f0006))))) (q (q (q (q (w 0x1b0c023811e803f 0x3c00f86610d42 0x15c000801b0012 0x1532007c1f50036) (w 0x9c017401b802a 0x9e00b800e803f 0x21e42a5402d80a6 0x432586370c86)) (q (w 0x1a5416083c4805f 0xcec3aa8ad6806f 0x11c1c180370382 0x664260802d007e) (w 0xb601380010e0a 0x942ea85110b99 0x5c029803f009a 0x438281990982))) (q (q (w 0x14c3134037801e 0x6f40d9403b8006 0x3bc11a837b0dd6 0xec01f81390aba) (w 0x177c004865d07f6 0xdc35f80010d3a 0x4c01680010e0a 0x13401281688027)) (q (w 0x4e00981f4805b 0xde0d3834b0d25 0x14b401f82a10065 0x24026801d00a6) (w 0xce0078013004e 0xde2a6803705ed 0x19941b282f70035 0x2433086510cba)))) (q (q (q (w 0xdbc19f401b8002 0x97c07a828c8077 0x29ac40082ff1652 0x1c140cd87990012) (w 0xf600780130002 0xa94014802b0b41 0x142401e85430b52 0x12d40178053007e)) (q (w 0x1c140cd833f1002 0xae01380130002 0xac017c0a70c8d 0x2400d803314d6) (w 0x9ca015c0270026 0xcfc09d825905a2 0xb2c0b185ad0067 0xf60158013001e))) (q (q (w 0x1972021c34b05ed 0x243308651006e 0x70a01bc0010e0a 0x16a2022c27d1472) (w 0xa4349807b0086 0x29ac00780450a86 0xdc0be813b0012 0xf40cd8799096a)) (q (w 0x438280130056 0x2401e8a6b005e 0x98c0fa40138026 0x19c42cd8b2d0546) (w 0x19a43408053007e 0x3c00080270026 0x9402981ec8027 0x9c0578001009a)))))) (q (q (q (q (q (w 0xcac2a6402b8026 0x9c00a8a6b005f 0x177425b86510026 0x66c3cc88010012) (w 0xde000802b12fe 0x3c023861d0075 0x9e0158037004e 0x191c0048a6b014d)) (q (w 0x9c0188b110077 0x1432240278056 0x11400f80390a96 0xdc19f813b0066) (w 0x242ee84b7001e 0x9c0cd87991002 0x16000802b12fe 0x1401d82cb0b59))) (q (q (w 0x16007802b004e 0xe7c007c0790d09 0x193c31a86890526 0x67400680110c32) (w 0x2400980050346 0x5a2002c0010006 0x184009c04d003a 0x254a00fc003000a)) (q (w 0x1840048027808e 0xae00f8003000a 0x14001801b00c1 0xce02380608037) (w 0x2aa201bc003000a 0xb40304039808e 0x8a01dc0050006 0x40018061008e)))) (q (q (q (w 0x7c01d801b000a 0x11c444401b8056 0xbc328403b8012 0x12d401180010012) (w 0x25fc0cd88010f32 0xac0168a6b0002 0x1400180610036 0x6e01b8009003e)) (q (w 0x181a00fc0311621 0x24330801f008e 0x6c001800500c2 0x7e039804e8037) (w 0x11c081804d002a 0xc0308009004e 0x1400d80c10047 0x271c0ab825e8057))) (q (q (w 0x1140a480410012 0xc0308019009a 0xac011827d140a 0x7d4000801b000a) (w 0x8c015801911c6 0x1403080090036 0x14440e340198006 0x1a040cc84c103ea)) (q (w 0xa4a00dc6710cd2 0x6740d1801b001e 0x44000800d073e 0xc03086350d12) (w 0x6400280090c9e 0x240868092800b 0x3600283710006 0x150a007c8bb0535))))) (q (q (q (q (w 0x18c332401186f2 0x8642a940198012 0x1e34007401b8af2 0x186c31785490466) (w 0xb400080030c42 0x1eec0d2400f8272 0x2712015c003007e 0xac0b985490466)) (q (w 0x187c1da819b096a 0x400186210c36 0xbe009802b801e 0x8cc04c8053007d) (w 0x400486510a9a 0x1502018c02f0056 0xd141148233061a 0x14c00d803f13fe))) (q (q (w 0x1400080470032 0xc4017802b001e 0x29bc0b384550312 0x16200cc00f0002) (w 0x6432b8697076a 0x4004800f005e 0xca400980ce801f 0x3c001800504b6)) (q (w 0x3c01680168027 0x152c3e984388033 0x195451585728037 0x3c02e80048057) (w 0x6e023801a805b 0x2b8c0b384550021 0x125c01681630036 0x5c00c80130312)))) (q (q (q (w 0x29bc00c400f801e 0x15aa007c001001e 0x1e0c083827500de 0x24026802502ca) (w 0x460018061000a 0x53a009c00f02c6 0xe200bc0110012 0x440098017000e)) (q (w 0xc0078061000a 0x18400a8026800f 0xaa008c0090006 0x1774260801104ea) (w 0x1400486650fda 0x3c0038001038e 0x11c00f8102800f 0x3c030804d0012))) (q (q (w 0x152003c0070006 0x1413a800902ae 0x182003c00f000e 0x1c00780030076) (w 0xc019800e8023 0x140ae84908027 0x3c004801311c6 0xfa003c011000e)) (q (w 0x26d42b781770ede 0x186c09c85490466 0x184c08e84d30002 0x3e00186210006) (w 0x23407f80f30225 0x1e0c045807f0106 0x2a4004804d004a 0x141728023001e))))))) (q (q (q (q (w 0x29b42c2400f800e 0x3a008c5790a82 0x1c000800d0e9a 0x22441718628801f) (w 0xfec1db819b105e 0x1c31185b70c26 0x430d83b5000a 0x74a009c00f0006)) (q (w 0x2c6c1af889f0092 0x40b082d50136 0x28ec46b812706e2 0x78c0028003019e) (w 0xedc0048013068e 0x33c0028007001e 0xab418940138006 0x562e6856b09de))) (q (q (w 0x8f410282650439 0x4d414a83c5052e 0x130434c82110aa6 0xfc00088b50332) (w 0x661098318802f 0x6411981770021 0x134c00a801d002e 0x22d40cd84b50312)) (q (w 0x1304010803f0002 0x402688b50332 0xd22008c053007e 0x44005801d0666) (w 0x8c004804700a6 0x134003800505ca 0x2e00780010026 0x3e00580470069)))) (q (q (q (w 0x159c15681390635 0x14c3a6803f0002 0xd400083110046 0x168a007c00f0016) (w 0xd2007c00f0016 0xa2008c00b00a6 0xbd42d540138016 0x2b5c151828e802b)) (q (w 0x140cc84c10026 0x27cc0078011007e 0x1c006800b0002 0x3e0058034801b) (w 0x20bc2d280150b51 0x141db85970336 0x1cec014807d07f6 0x2c029803f0336))) (q (q (w 0x1c000800d116a 0x24028400d801e 0xd402980050002 0x7d4003800b001a) (w 0x1a140fd83ac800b 0x1864029803f0ce2 0x1433486810006 0xd5434240078002)) (q (w 0xed404e816708aa 0x19a4003829306c2 0x68c0ce86190c6a 0x18001000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h79 h80 h95 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z1910 34),Z3087,(R Z4024 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3574,Z4092⟩,⟨Z1218,(R u126 Z2374 126),Z3816,Z1218⟩,⟨Z1606,Z2697,Z3932,Z1606⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R Z1983 u7 7),(R u126 (R u125 Z3209 125) 126),Z4041⟩,⟨Z935,(R (R Z2217 u111 111) u123 123),Z3620,Z4110⟩,⟨(R (R Z1286 u93 93) u121 121),Z2472,Z3849,(R (R Z1286 u93 93) u121 121)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z2802 u117 117),(R (R Z3951 u14 14) u109 109),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2039,(R u63 Z3274 63),(R Z4058 u93 93)⟩,⟨(R u82 Z1011 82),Z2252,Z3722,(R (R Z4128 u109 109) u117 117)⟩,⟨Z1404,(R u98 (R u82 Z2583 82) 98),Z3895,Z1404⟩,⟨Z1763,Z2871,Z3988,Z1763⟩⟩,⟨⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u15 15),Z2064,Z3491,Z4075⟩,⟨(R u71 Z1161 71),Z2271,Z3774,Z4146⟩,⟨Z1440,(R (R Z2646 u119 119) u123 123),Z3914,Z1440⟩,⟨(R u34 Z1811 34),Z2920,Z4006,(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1922 34),(R Z3094 u59 59),Z4028⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3579,Z4096⟩,⟨Z1225,(R u63 Z2390 63),Z3828,Z1225⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2721 u61 61),Z3936,(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u71 Z342 71),Z2011,(R u63 Z3234 63),(R Z4045 u117 117)⟩,⟨Z948,Z2228,Z3637,Z4115⟩,⟨(R u82 Z1334 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3861,(R u82 Z1334 82)⟩,⟨(R u98 Z1731 98),(R u63 Z2815 63),(R Z3955 u14 14),(R u98 Z1731 98)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z2045,Z3325,(R (R Z4062 u93 93) u121 121)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2256,Z3735,Z4133⟩,⟨Z1424,Z2601,Z3901,Z1424⟩,⟨Z1768,Z2881,Z3992,Z1768⟩⟩,⟨⟨(R (R (R (R Z721 u70 70) u77 77) u80 80) u94 94),Z2076,Z3498,Z4080⟩,⟨Z1190,(R u13 Z2285 13),Z3789,Z4150⟩,⟨Z1446,Z2664,Z3920,Z1446⟩,⟨(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4010,(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1942 98),Z3113,Z4032⟩,⟨(R u82 Z907 82),Z2166,Z3602,Z4100⟩,⟨Z1229,Z2435,Z3832,Z1229⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z2753,(R Z3942 u14 14),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z2019,(R u63 Z3245 63),(R Z4050 u93 93)⟩,⟨(R Z964 u67 67),Z2233,Z3682,(R Z4119 u117 117)⟩,⟨(R (R Z1364 u11 11) u59 59),Z2511,Z3875,(R (R Z1364 u11 11) u59 59)⟩,⟨(R u98 Z1737 98),(R u63 Z2823 63),(R Z3959 u14 14),(R u98 Z1737 98)⟩⟩,⟨⟨(R u75 Z554 75),Z2052,Z3335,Z4067⟩,⟨(R (R Z1126 u70 70) u94 94),Z2261,Z3756,Z4137⟩,⟨Z1429,(R Z2615 u59 59),Z3905,Z1429⟩,⟨Z1789,Z2898,Z3996,Z1789⟩⟩,⟨⟨Z795,(R (R Z2111 u109 109) u121 121),Z3536,(R Z4084 u109 109)⟩,⟨Z1210,Z2330,Z3799,Z4156⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2678,(R Z3924 u93 93),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩,⟨(R u98 Z1839 98),(R (R Z2990 u26 26) u62 62),Z4014,(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z1961,(R (R Z3120 u123 123) u128 128),Z4037⟩,⟨(R u82 Z914 82),(R (R Z2195 u11 11) u59 59),Z3616,Z4106⟩,⟨Z1248,Z2456,Z3840,Z1248⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u126 Z2793 126),(R Z3946 u14 14),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z2026,(R u63 Z3270 63),(R Z4054 u93 93)⟩,⟨(R u82 Z998 82),Z2241,Z3716,(R Z4124 u109 109)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3883,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z2865,Z3984,(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z584,Z2056,Z3432,Z4071⟩,⟨Z1151,Z2267,Z3762,Z4142⟩,⟨Z1436,(R (R Z2641 u119 119) u123 123),Z3909,Z1436⟩,⟨Z1799,(R (R Z2907 u119 119) u128 128),Z4000,Z1799⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2125 34),Z3542,Z4088⟩,⟨Z1214,Z2368,Z3806,(R Z4162 u121 121)⟩,⟨(R u63 Z1562 63),Z2682,Z3928,(R u63 Z1562 63)⟩,⟨Z1860,(R Z3015 u121 121),Z4020,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u34 Z1911 34),Z3091,Z4025⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2152 98),Z3575,(R Z4093 u117 117)⟩,⟨Z1222,(R u126 Z2375 126),Z3817,Z1222⟩,⟨(R u30 Z1617 30),Z2699,Z3933,(R u30 Z1617 30)⟩⟩,⟨⟨(R u71 Z336 71),(R Z1984 u7 7),(R u126 (R u125 Z3211 125) 126),Z4042⟩,⟨Z936,Z2223,Z3632,(R Z4111 u121 121)⟩,⟨(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z3854,(R u82 Z1323 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z2808 63),(R Z3952 u14 14),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z2040,Z3317,(R Z4059 u93 93)⟩,⟨Z1023,Z2253,Z3724,(R Z4129 u109 109)⟩,⟨Z1413,(R u98 (R u82 Z2586 82) 98),(R Z3896 u14 14),Z1413⟩,⟨Z1764,Z2872,Z3989,Z1764⟩⟩,⟨⟨(R (R (R (R Z718 u70 70) u77 77) u80 80) u94 94),Z2065,Z3493,(R Z4076 u121 121)⟩,⟨(R u71 Z1167 71),Z2273,Z3784,(R Z4147 u121 121)⟩,⟨Z1441,Z2647,(R Z3915 u121 121),Z1441⟩,⟨(R u34 Z1813 34),Z2922,(R Z4007 u117 117),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u6 Z1923 6) 34),(R Z3096 u59 59),(R Z4029 u117 117)⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3585,(R Z4097 u121 121)⟩,⟨Z1226,(R u63 Z2394 63),Z3829,Z1226⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R Z2722 u61 61),(R Z3937 u121 121),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z2013,(R u63 Z3235 63),Z4046⟩,⟨Z950,Z2229,Z3639,Z4116⟩,⟨Z1341,(R (R Z2487 u80 80) u128 128),Z3864,Z1341⟩,⟨(R u98 Z1732 98),(R u63 Z2817 63),(R (R Z3956 u14 14) u117 117),(R u98 Z1732 98)⟩⟩,⟨⟨(R u75 Z548 75),Z2046,Z3327,(R Z4063 u93 93)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2257,Z3738,Z4134⟩,⟨Z1425,Z2604,(R Z3902 u93 93),Z1425⟩,⟨Z1777,Z2883,Z3993,Z1777⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z2077,Z3500,Z4081⟩,⟨Z1191,(R u13 Z2294 13),Z3791,(R Z4153 u117 117)⟩,⟨(R u30 Z1452 30),(R Z2670 u20 20),Z3921,(R u30 Z1452 30)⟩,⟨(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),(R Z4011 u121 121),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u98 Z1943 98),Z3117,(R Z4034 u93 93)⟩,⟨(R u82 Z909 82),Z2170,Z3603,Z4103⟩,⟨Z1231,Z2446,Z3833,Z1231⟩,⟨Z1659,Z2756,(R Z3943 u14 14),Z1659⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z2020,(R u63 Z3246 63),(R Z4051 u93 93)⟩,⟨(R Z966 u67 67),Z2235,Z3683,Z4120⟩,⟨(R (R Z1366 u11 11) u59 59),(R (R Z2539 u117 117) u121 121),Z3880,(R (R Z1366 u11 11) u59 59)⟩,⟨(R u98 Z1739 98),(R u63 Z2824 63),Z3981,(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z2053,Z3337,Z4068⟩,⟨Z1129,Z2262,Z3758,(R Z4138 u121 121)⟩,⟨Z1430,(R Z2616 u59 59),Z3906,Z1430⟩,⟨(R Z1794 u67 67),Z2901,(R Z3997 u109 109),(R Z1794 u67 67)⟩⟩,⟨⟨Z796,(R (R Z2115 u109 109) u121 121),Z3538,Z4085⟩,⟨Z1211,Z2331,Z3800,(R Z4158 u117 117)⟩,⟨(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2679,Z3925,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62)⟩,⟨Z1852,(R (R Z2991 u26 26) u62 62),Z4017,Z1852⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z1970,(R (R Z3122 u123 123) u128 128),Z4038⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2196 u11 11) u59 59),Z3617,Z4107⟩,⟨Z1251,Z2458,Z3845,Z1251⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u126 Z2794 126),(R Z3948 u14 14),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z486,Z2028,(R u63 Z3271 63),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z1000 82),Z2242,Z3718,(R Z4125 u109 109)⟩,⟨Z1394,(R u34 (R u18 Z2560 18) 34),Z3884,Z1394⟩,⟨Z1746,Z2866,(R Z3985 u93 93),Z1746⟩⟩,⟨⟨(R Z590 u11 11),Z2057,Z3441,Z4072⟩,⟨(R Z1153 u7 7),Z2268,Z3763,(R Z4143 u117 117)⟩,⟨Z1437,(R (R Z2642 u119 119) u123 123),Z3911,Z1437⟩,⟨(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z4003,(R u34 Z1800 34)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2128 34),Z3543,Z4089⟩,⟨Z1215,(R u126 Z2369 126),Z3808,Z4163⟩,⟨(R u63 Z1566 63),Z2690,Z3929,(R u63 Z1566 63)⟩,⟨Z1866,Z3071,Z4021,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u34 Z1916 34),(R Z3092 u59 59),Z4026⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3577,(R Z4094 u117 117)⟩,⟨Z1223,(R u63 Z2385 63),Z3823,Z1223⟩,⟨(R u30 Z1618 30),Z2706,Z3934,(R u30 Z1618 30)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u71 Z1991 71),(R u126 Z3220 126),Z4043⟩,⟨(R Z938 u20 20),Z2224,Z3633,Z4112⟩,⟨(R u82 Z1328 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3858,(R u82 Z1328 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),(R Z3953 u14 14),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u75 Z541 75),Z2042,Z3318,(R (R Z4060 u93 93) u117 117)⟩,⟨Z1038,Z2254,Z3726,(R (R Z4130 u109 109) u121 121)⟩,⟨(R (R Z1418 u20 20) u26 26),(R u98 (R u82 Z2587 82) 98),Z3899,(R (R Z1418 u20 20) u26 26)⟩,⟨Z1765,Z2878,Z3990,Z1765⟩⟩,⟨⟨(R (R (R Z719 u70 70) u77 77) u80 80),Z2067,Z3495,Z4077⟩,⟨(R (R Z1177 u95 95) u119 119),Z2275,Z3786,(R Z4148 u121 121)⟩,⟨Z1442,Z2652,Z3916,Z1442⟩,⟨(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),(R Z4008 u117 117),(R u34 Z1815 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1936 98),Z3111,Z4030⟩,⟨(R u82 Z903 82),(R u98 Z2161 98),Z3587,(R Z4098 u121 121)⟩,⟨Z1227,(R u63 Z2396 63),Z3830,Z1227⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R Z2724 u61 61),Z3938,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z2015,(R u63 Z3236 63),(R Z4047 u121 121)⟩,⟨Z952,Z2230,Z3641,Z4117⟩,⟨Z1343,Z2488,Z3866,Z1343⟩,⟨(R u98 Z1735 98),(R u63 Z2820 63),(R Z3957 u14 14),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z2047,Z3328,Z4065⟩,⟨(R u82 Z1109 82),Z2258,Z3739,Z4135⟩,⟨Z1426,Z2606,Z3903,Z1426⟩,⟨Z1778,Z2884,Z3994,Z1778⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z2083,Z3517,Z4082⟩,⟨Z1192,(R Z2297 u61 61),Z3794,Z4154⟩,⟨(R u30 (R u13 Z1455 13) 30),(R Z2671 u20 20),Z3922,(R u30 (R u13 Z1455 13) 30)⟩,⟨(R u98 Z1836 98),Z2965,(R Z4012 u121 121),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4035⟩,⟨(R u82 Z910 82),(R Z2191 u59 59),Z3613,(R Z4104 u109 109)⟩,⟨Z1235,Z2448,Z3835,Z1235⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z2778 u22 22) u62 62),(R Z3944 u14 14),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z2021,(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4052 u93 93)⟩,⟨(R Z967 u67 67),Z2236,Z3684,(R Z4121 u121 121)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2541,Z3881,(R (R Z1367 u11 11) u59 59)⟩,⟨(R u98 Z1740 98),(R u63 Z2826 63),Z3982,(R u98 Z1740 98)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z2054,Z3339,(R Z4069 u109 109)⟩,⟨Z1130,Z2265,Z3760,Z4139⟩,⟨Z1432,(R Z2619 u59 59),Z3907,Z1432⟩,⟨(R Z1795 u67 67),Z2904,(R Z3998 u109 109),(R Z1795 u67 67)⟩⟩,⟨⟨Z797,Z2117,Z3539,Z4086⟩,⟨Z1212,(R (R Z2354 u14 14) u62 62),Z3803,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u63 Z1557 63),Z2680,Z3926,(R u63 Z1557 63)⟩,⟨Z1854,(R u126 Z3003 126),(R Z4018 u93 93),Z1854⟩⟩⟩,⟨⟨⟨(R u79 (R u71 Z328 71) 79),Z1979,(R Z3123 u128 128),Z4039⟩,⟨Z917,(R u75 Z2205 75),Z3618,Z4108⟩,⟨Z1254,Z2459,Z3847,Z1254⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2795,(R Z3949 u14 14),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z491,Z2029,(R u63 Z3272 63),(R Z4056 u93 93)⟩,⟨(R u82 Z1007 82),Z2247,Z3719,(R Z4126 u109 109)⟩,⟨Z1400,(R u34 (R u18 Z2561 18) 34),Z3885,Z1400⟩,⟨Z1751,Z2869,(R Z3986 u93 93),Z1751⟩⟩,⟨⟨(R Z617 u80 80),Z2059,Z3488,Z4073⟩,⟨(R Z1154 u7 7),Z2269,Z3764,(R Z4144 u117 117)⟩,⟨Z1438,(R Z2644 u123 123),Z3912,Z1438⟩,⟨(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z4004,(R u34 Z1801 34)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2134 34),Z3555,Z4090⟩,⟨Z1216,Z2370,Z3809,(R Z4165 u121 121)⟩,⟨(R u63 Z1568 63),Z2691,(R Z3930 u109 109),(R u63 Z1568 63)⟩,⟨(R (R Z1903 u109 109) u117 117),Z3085,Z4022,(R (R Z1903 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u34 Z1917 34),(R Z3093 u59 59),Z4027⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u98 Z2157 98),Z3578,Z4095⟩,⟨Z1224,(R u63 Z2388 63),Z3826,Z1224⟩,⟨Z1631,Z2710,(R Z3935 u117 117),Z1631⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R (R Z2005 u111 111) u119 119),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4044⟩,⟨(R Z940 u20 20),Z2227,Z3635,(R Z4114 u109 109)⟩,⟨(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3860,(R u82 Z1329 82)⟩,⟨(R u98 Z1730 98),(R u63 Z2814 63),(R Z3954 u14 14),(R u98 Z1730 98)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z2043,Z3322,(R Z4061 u93 93)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2255,Z3733,(R Z4131 u109 109)⟩,⟨Z1421,Z2594,Z3900,Z1421⟩,⟨Z1766,Z2880,Z3991,Z1766⟩⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z2070,Z3496,Z4079⟩,⟨Z1182,(R u13 Z2283 13),Z3787,Z4149⟩,⟨Z1444,Z2653,(R Z3918 u14 14),Z1444⟩,⟨(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4009,(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1937 98),Z3112,(R Z4031 u121 121)⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z3601,Z4099⟩,⟨Z1228,(R u63 Z2399 63),Z3831,Z1228⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2726 u61 61),(R Z3941 u14 14),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z406,Z2016,(R u63 Z3244 63),Z4048⟩,⟨Z961,Z2232,Z3644,Z4118⟩,⟨(R Z1363 u59 59),Z2499,Z3868,(R Z1363 u59 59)⟩,⟨(R u98 Z1736 98),(R u63 Z2821 63),(R (R Z3958 u14 14) u121 121),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z2051,Z3333,Z4066⟩,⟨(R u82 Z1115 82),Z2259,Z3745,(R Z4136 u117 117)⟩,⟨Z1427,Z2607,Z3904,Z1427⟩,⟨Z1780,Z2897,Z3995,Z1780⟩⟩,⟨⟨Z794,Z2094,Z3524,(R Z4083 u109 109)⟩,⟨Z1202,Z2329,Z3795,(R Z4155 u121 121)⟩,⟨(R u13 Z1464 13),(R Z2673 u20 20),Z3923,(R u13 Z1464 13)⟩,⟨(R u98 Z1837 98),Z2968,Z4013,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1958,(R (R Z3119 u123 123) u128 128),Z4036⟩,⟨(R u82 Z912 82),(R (R Z2193 u11 11) u59 59),Z3614,Z4105⟩,⟨Z1247,Z2453,Z3837,Z1247⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2779 u22 22) u62 62),(R (R Z3945 u14 14) u93 93),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z2025,(R u63 Z3269 63),(R Z4053 u93 93)⟩,⟨(R u82 Z997 82),Z2240,Z3686,Z4122⟩,⟨(R u75 Z1375 75),(R u34 (R u18 Z2551 18) 34),Z3882,(R u75 Z1375 75)⟩,⟨(R u98 Z1742 98),Z2859,Z3983,(R u98 Z1742 98)⟩⟩,⟨⟨Z565,Z2055,Z3341,Z4070⟩,⟨Z1136,Z2266,Z3761,Z4141⟩,⟨Z1433,(R Z2620 u59 59),(R Z3908 u109 109),Z1433⟩,⟨(R Z1796 u67 67),(R (R Z2906 u119 119) u128 128),Z3999,(R Z1796 u67 67)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2122 34),Z3540,Z4087⟩,⟨Z1213,(R u126 Z2367 126),Z3805,(R Z4160 u117 117)⟩,⟨(R u63 Z1560 63),Z2681,Z3927,(R u63 Z1560 63)⟩,⟨Z1855,(R u126 Z3004 126),Z4019,Z1855⟩⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),(R Z1982 u7 7),(R u126 (R u125 Z3208 125) 126),(R Z4040 u109 109)⟩,⟨Z934,(R u75 Z2211 75),Z3619,(R Z4109 u117 117)⟩,⟨(R Z1256 u26 26),Z2460,Z3848,(R Z1256 u26 26)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u126 Z2799 126),(R Z3950 u14 14),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z497,Z2031,(R u63 Z3273 63),(R Z4057 u93 93)⟩,⟨(R u82 Z1009 82),Z2250,Z3721,(R Z4127 u109 109)⟩,⟨Z1401,(R u98 (R u82 Z2577 82) 98),Z3886,Z1401⟩,⟨Z1752,Z2870,Z3987,Z1752⟩⟩,⟨⟨(R u13 Z637 13),Z2060,Z3489,(R Z4074 u117 117)⟩,⟨(R Z1155 u7 7),Z2270,Z3765,Z4145⟩,⟨Z1439,(R (R Z2645 u119 119) u123 123),(R Z3913 u117 117),Z1439⟩,⟨(R u34 Z1802 34),(R Z2911 u128 128),Z4005,(R u34 Z1802 34)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3572,Z4091⟩,⟨Z1217,(R u126 Z2371 126),Z3813,Z1217⟩,⟨(R u63 Z1571 63),Z2696,Z3931,(R u63 Z1571 63)⟩,⟨Z1905,Z3086,Z4023,Z1905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
