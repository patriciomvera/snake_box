import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2456980 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15435956326) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768768688270) (lf 1540278906820018198) (lf 3359055)) (node (lf 5570207763) (lf 66524816023605) (lf 1585320401054597152) (lf 3219847)) (node (lf 119859250954395) (lf 127008023109831) (lf 1657386792259289136) (lf 10604027934)) (node (lf 811043) (lf 114363102478534) (lf 3490065) (lf 14362001472))) (node (node (lf 13490069641) (lf 63225610002451) (lf 66526426882073) (lf 3359067)) (node (lf 47832447000599) (lf 102816351084699) (lf 2007269) (lf 9664462864)) (node (lf 121506572230805) (lf 13490512009) (lf 66528306159701) (lf 15704342563)) (node (lf 127005338443943) (lf 62128917192721) (lf 3522847) (lf 917571))) (node (node (lf 112161730035853) (lf 7852236853) (lf 6107586587) (lf 3342691)) (node (lf 1253401) (lf 12685107357) (lf 62129454243913) (lf 10201333784)) (node (lf 87971601793174) (lf 129206509478091) (lf 942139) (lf 1425520)) (node (lf 12416524455) (lf 1089990970954121427) (lf 3424567) (lf 15369683030))) (node (node (lf 82209907429036952849072140) (lf 101717107957927) (lf 53332555767837) (lf 3482023)) (node (lf 17044376608779) (lf 1876169) (lf 129758144512170) (lf 15369207836)) (node (lf 35736342732817) (lf 15906480331) (lf 3219847) (lf 12214796342)) (node (lf 4094042157) (lf 14832804051) (lf 3522881) (lf 15435874400)))) (node (node (node (node (lf 1630345) (lf 133056611369066) (lf 1630345) (lf 1630345)) (lf 35737416605713) (lf 118761685926086) (lf 3539279)) (node (lf 5570453523) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 33537051025421) (lf 1646665) (lf 7852679219) (lf 10604118046)) (node (lf 1417385) (lf 113813011087502) (lf 3326229) (lf 1876032))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3318163)) (node (lf 47832447049751) (lf 102816283967642) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 16443662517) (lf 12215238710)) (node (lf 12282355879) (lf 114912791199944) (lf 3260709) (lf 119860592590926))) (node (node (lf 43432789794827) (lf 16443154611) (lf 121510733439131) (lf 3506535)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 108807751456828358694338600) (lf 133051108442136)) (node (lf 1318945) (lf 128656686547147) (lf 1702423338423107642) (lf 12214337590)) (node (lf 15637815465) (lf 133055538446547) (lf 3359035) (lf 133055269191766))) (node (node (lf 97316510998665) (lf 828762948696850582) (lf 121510733455517) (lf 3277173)) (node (lf 32437673615379) (lf 47834058006599) (lf 62129722712141) (lf 133051376877596)) (node (lf 53328528744465) (lf 14027432077) (lf 3293443) (lf 117660227125306)) (node (lf 7315365933) (lf 16443449557) (lf 3227973) (lf 983136)))) (node (node (node (node (lf 1368215) (lf 16241328242) (lf 1368215) (lf 1368215)) (lf 62126769446929) (lf 118211594469526) (lf 3293523)) (node (lf 117108525703317) (lf 4094124083) (lf 133056612303075) (lf 11678122000)) (node (lf 85837127537679366701088780) (lf 5973352521) (lf 134706483716275) (lf 12214255651)) (node (lf 1876141) (lf 53331750412361) (lf 3522841) (lf 16241279040))) (node (node (lf 5033517067) (lf 133053390684339) (lf 119311374647448) (lf 3473761)) (node (lf 12282175639) (lf 35738222026781) (lf 127008828350631) (lf 11678187544)) (node (lf 1302559) (lf 1663051) (lf 66527500640313) (lf 13825851470)) (node (lf 1384489) (lf 47834460741651) (lf 3211559) (lf 126457662455886))) (node (node (lf 96217938927759) (lf 16443220149) (lf 120960977617050) (lf 3178861)) (node (lf 6789122479188201341064) (lf 581699) (lf 1925227) (lf 100066027552796)) (node (lf 18144022437905) (lf 7315497035) (lf 1941725) (lf 119858981978166)) (node (lf 102816082665643) (lf 7852433491) (lf 3244349) (lf 15369715802))) (node (node (lf 6493974569610265067656) (lf 100617260679318) (lf 14832803997) (lf 3375481)) (node (lf 50031738740763) (lf 12027736546106405347394) (lf 15906726061) (lf 100066161770526)) (node (lf 88521357631633) (lf 1695823) (lf 3416479) (lf 15369453626)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3162439) (lf 15705350250)))) (node (node (node (lf 1188989886728896521) (lf 97318323159184) (lf 53332287348809) (lf 3473751)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 958565) (lf 9664225296)) (node (lf 103914654638235) (lf 7047028745) (lf 134156727894194) (lf 14362001443)) (node (lf 1324087979945549858) (lf 62127843434513) (lf 3408159) (lf 14630469699))) (node (node (lf 42333143965709) (lf 4094107701) (lf 6241869907) (lf 3162467)) (node (lf 14429708439) (lf 103916399665309) (lf 127558852591782) (lf 10201096216)) (node (lf 1288047087694594062) (lf 50033081278475) (lf 1693419987324829752) (lf 1425509)) (node (lf 7046832169) (lf 120410953392339) (lf 3277107) (lf 13825409102))) (node (node (lf 13892837519) (lf 1396146674501828646) (lf 53332555817045) (lf 3285391)) (node (lf 7969822190145161576584) (lf 696397) (lf 130307900334283) (lf 113260167282716)) (node (lf 53328528793617) (lf 7315628109) (lf 16443482301) (lf 126456051843126)) (node (lf 102266259734699) (lf 7852499029) (lf 3408193) (lf 133055537627226))) (node (node (lf 7674638256168252850312) (lf 35737953558553) (lf 53332287299617) (lf 3506553)) (node (lf 120409073885339) (lf 13893181639) (lf 62129454063665) (lf 113260301500446)) (node (lf 88521290514576) (lf 1504245711217672206) (lf 3547567) (lf 133053390143546)) (node (lf 97318524477583) (lf 47834326425623) (lf 3162443) (lf 16242221170))))) (node (node (node (node (node (lf 1171593) (lf 133056342933606) (lf 1171593) (lf 1171593)) (lf 96768768655502) (lf 119311441748167) (lf 3440975)) (node (lf 5570224147) (lf 66524816023593) (lf 1859683) (lf 3244411)) (node (lf 119859250970779) (lf 14430101703) (lf 1990771) (lf 15369224222)) (node (lf 368681) (lf 936862535504150670) (lf 3522833) (lf 14630469696))) (node (node (lf 11342651529) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3391835)) (node (lf 30238650327059) (lf 103366643826858) (lf 1892455) (lf 126453501706256)) (node (lf 103914386186381) (lf 14564335817) (lf 66528306159669) (lf 917539)) (node (lf 12282306727) (lf 101553901283135817486237712) (lf 3178789) (lf 16241279043))) (node (node (lf 1171471) (lf 12416622771) (lf 6107521051) (lf 3359079)) (node (lf 31338296188951) (lf 12685058205) (lf 62129454243881) (lf 126454038577176)) (node (lf 87971601793166) (lf 129207314784459) (lf 876635) (lf 16241770610)) (node (lf 15637749927) (lf 119861130461395) (lf 3473719) (lf 126458199326806))) (node (node (lf 82209907429036952849055752) (lf 101717107957911) (lf 53332555702301) (lf 3506545)) (node (lf 32437673631771) (lf 1745101) (lf 129758144315562) (lf 126454307012636)) (node (lf 53328528777233) (lf 13758980237) (lf 3227907) (lf 12482773050)) (node (lf 3288702989) (lf 16443416787) (lf 3547567) (lf 15704342624)))) (node (node (node (node (lf 1237135) (lf 15704457322) (lf 1237135) (lf 1237135)) (lf 62126769446957) (lf 972895731106496662) (lf 3211601)) (node (lf 10182981059645284720658) (lf 101717040857256) (lf 133606435250403) (lf 83572547584016)) (node (lf 51131384569883) (lf 5436416071) (lf 64329148555347) (lf 133051511095326)) (node (lf 1482921) (lf 1712209) (lf 3375385) (lf 15435874368))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 119311441764505) (lf 3375457)) (node (lf 10671562903) (lf 1548349) (lf 1612345848116068390) (lf 9664659472)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 134706483601589) (lf 12483674170)) (node (lf 127005875364007) (lf 114912656949392) (lf 3309861) (lf 13825212494))) (node (node (lf 10671497359) (lf 12685090997) (lf 121510733373595) (lf 3539303)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 128108608430249) (lf 10201530392)) (node (lf 18144022470681) (lf 128657491853515) (lf 2007277) (lf 12214362166)) (node (lf 15637881001) (lf 1744981) (lf 3440955) (lf 14362280022))) (node (node (lf 97317584773261) (lf 101167352135846) (lf 14832853197) (lf 3309941)) (node (lf 50029859659795) (lf 56630151028807) (lf 62129722712109) (lf 10469965852)) (node (lf 53330676293657) (lf 15906611405) (lf 3318163) (lf 119859250413626)) (node (lf 7315234829) (lf 14564368533) (lf 3260741) (lf 15435874405)))) (node (node (node (lf 1630359) (lf 97318524526737) (lf 1777753) (lf 3342675)) (node (lf 117110136348821) (lf 4094124075) (lf 827491) (lf 100065222246416)) (node (lf 85837127663781805736280084) (lf 7047094345) (lf 134706483585203) (lf 12482723875)) (node (lf 1876149) (lf 62127843434569) (lf 3244315) (lf 983104))) (node (node (lf 1155085) (lf 1482805) (lf 119311374549144) (lf 3490145)) (node (lf 14429659287) (lf 35738221977629) (lf 127558852821190) (lf 100065759117336)) (node (lf 18144022421519) (lf 50033081294923) (lf 1693419988130267224) (lf 14362722390)) (node (lf 3288670247) (lf 63228026216531) (lf 3309863) (lf 128656685744206))) (node (node (lf 113810124972175) (lf 16443154581) (lf 120960977551514) (lf 3244397)) (node (lf 7969714099905612644488) (lf 614467) (lf 7315742819) (lf 102265050841116)) (node (lf 35736342749209) (lf 6241787981) (lf 1941693) (lf 12214599734)) (node (lf 129204361732267) (lf 6241853525) (lf 3277117) (lf 126458467762266))) (node (node (lf 7674566190327676371080) (lf 1515577) (lf 14832738461) (lf 3424633)) (node (lf 85232590957988797898440714) (lf 12027736550504451858498) (lf 15906480301) (lf 102265185058846)) (node (lf 88521357598865) (lf 1504246261309063238) (lf 3449251) (lf 126456320278586)) (node (lf 12685025453) (lf 1761367) (lf 3211591) (lf 917605)))) (node (node (node (lf 1188989886728962057) (lf 1466419) (lf 66526963769431) (lf 3490135)) (node (lf 47830433718291) (lf 103916399648939) (lf 1876195) (lf 113259361976336)) (node (lf 121506840682651) (lf 14027399367) (lf 134156727763122) (lf 14630469667)) (node (lf 1324114368224616482) (lf 62128917192781) (lf 3440927) (lf 786499))) (node (node (lf 95118293082253) (lf 3825639445) (lf 6241869899) (lf 3228003)) (node (lf 118209782210711) (lf 12685107381) (lf 127008761233574) (lf 113259898847256)) (node (lf 1288047087694561294) (lf 58829174300683) (lf 13872496542763149099064) (lf 1876142)) (node (lf 7046897705) (lf 133605092925651) (lf 3309875) (lf 119861129461846))) (node (node (lf 13892968591) (lf 1396146674501828630) (lf 53332555817037) (lf 3375473)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 130307900137643) (lf 117658213859356)) (node (lf 53330676293663) (lf 100344827939109294114947084) (lf 134156258083004) (lf 128655075131446)) (node (lf 128654538801323) (lf 6241820693) (lf 3440961) (lf 14630715482))) (node (node (lf 7674638256168252833928) (lf 66524816023607) (lf 1585320401323098192) (lf 3539321)) (node (lf 120409073901723) (lf 127008023060679) (lf 1657386792527921232) (lf 117658348077086)) (node (lf 88521156264080) (lf 114912858300615) (lf 3383707) (lf 12483231802)) (node (lf 792729753094504590) (lf 1540279456911474758) (lf 3293515) (lf 983141))))) (node (node (node (node (node (lf 1237129) (lf 15436021862) (lf 1237129) (lf 1237129)) (lf 96218677297294) (lf 119311441748119) (lf 3457359)) (node (lf 3422773267) (lf 66524816023577) (lf 63229100089443) (lf 3342715)) (node (lf 1286173) (lf 15503843527) (lf 7852679267) (lf 126454441230366)) (node (lf 434217) (lf 114363102478478) (lf 3277077) (lf 786496))) (node (node (lf 13490135177) (lf 102816619602099) (lf 66526963769417) (lf 3539291)) (node (lf 47830836371475) (lf 103366643826842) (lf 57731273252903) (lf 128652524994576)) (node (lf 121506572230797) (lf 15638077641) (lf 13724904574675183108148) (lf 16241279011)) (node (lf 127005875314855) (lf 114912858316945) (lf 3195173) (lf 983107))) (node (node (lf 17043571204107) (lf 12685058227) (lf 12765561280206010400794) (lf 3424615)) (node (lf 31337759301641) (lf 12684992669) (lf 66528037642313) (lf 128653061865496)) (node (lf 87971601760398) (lf 129207314800843) (lf 876603) (lf 1425528)) (node (lf 12416589993) (lf 133055269994707) (lf 3506487) (lf 128657222615126))) (node (node (lf 88520417992845) (lf 101717107859607) (lf 12839352759550854397980) (lf 3539313)) (node (lf 50029859676187) (lf 125358554317000) (lf 129207784521898) (lf 128653330300956)) (node (lf 53330676293661) (lf 14832771277) (lf 3252619) (lf 12482797626)) (node (lf 7315267629) (lf 14295916693) (lf 3178821) (lf 917600)))) (node (node (node (node (lf 1368207) (lf 16241279088) (lf 1368207) (lf 1368207)) (lf 35737416572945) (lf 118761685926038) (lf 3162451)) (node (lf 10182981059645553156114) (lf 101716906541208) (lf 128658297356515) (lf 85771570872336)) (node (lf 51131384569877) (lf 5973286983) (lf 7718199347) (lf 10604183582)) (node (lf 1876137) (lf 53331750412365) (lf 3424537) (lf 15704342592))) (node (node (lf 1812062219) (lf 102266796671155) (lf 119311441666201) (lf 3408225)) (node (lf 100615985504407) (lf 35738222026805) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 16443416757) (lf 1425472)) (node (lf 15503581351) (lf 1728595) (lf 3326245) (lf 13825253454))) (node (node (lf 11745239183) (lf 12416622741) (lf 120410684874907) (lf 3211625)) (node (lf 119309428007061) (lf 1441187618913386528) (lf 128108541542600) (lf 86871887822876)) (node (lf 35736342749213) (lf 1679437) (lf 2007261) (lf 113261912113206)) (node (lf 15637749897) (lf 5973385299) (lf 3473723) (lf 14630518874))) (node (node (lf 114910844559501) (lf 101167352135830) (lf 121510733389981) (lf 3342709)) (node (lf 32437673615371) (lf 56630687948871) (lf 13429720636300764741676) (lf 10603487262)) (node (lf 53330676293649) (lf 14832738445) (lf 3326211) (lf 12483035194)) (node (lf 11879686315) (lf 16443482325) (lf 3293509) (lf 15436914790)))) (node (node (node (lf 1630375) (lf 97318524493969) (lf 53332287348821) (lf 3359063)) (node (lf 116560313417877) (lf 4094124059) (lf 860261) (lf 102264245534736)) (node (lf 85837127663781805736280076) (lf 5436416009) (lf 133605898215603) (lf 524323)) (node (lf 125356406571176) (lf 62128917192783) (lf 3391773) (lf 13825065027))) (node (node (lf 24740957888523) (lf 4094074931) (lf 119311240331416) (lf 3514795)) (node (lf 118209782161559) (lf 35738221912093) (lf 127558852821158) (lf 102264782405656)) (node (lf 17044242358287) (lf 58829174317131) (lf 1693419988130267192) (lf 14631157850)) (node (lf 3825606697) (lf 50033618214931) (lf 3326247) (lf 13825343566))) (node (node (lf 113811198713999) (lf 1499191) (lf 120410617757850) (lf 3309933)) (node (lf 7969822190145161576596) (lf 680003) (lf 7315742795) (lf 10469507100)) (node (lf 53328528793625) (lf 7315529805) (lf 1810621) (lf 12214640694)) (node (lf 129205167038635) (lf 7852466261) (lf 3350935) (lf 128657491050586))) (node (node (lf 7674638247921714299016) (lf 35737953558581) (lf 995415378645057692) (lf 3449251)) (node (lf 102815008792731) (lf 118211393167559) (lf 1067481769849749676) (lf 10603724830)) (node (lf 88521223381137) (lf 1504246261309063182) (lf 3482023) (lf 128655343566906)) (node (lf 15906250925) (lf 48934106587159) (lf 3293511) (lf 1876080)))) (node (node (node (lf 10268844169) (lf 32439284441139) (lf 53332287348761) (lf 3539287)) (node (lf 30238650343447) (lf 103916399648923) (lf 1908965) (lf 117657408552976)) (node (lf 86322065875085) (lf 14564270279) (lf 133605831098546) (lf 786467)) (node (lf 100617059377319) (lf 62128917192777) (lf 3473695) (lf 15435874371))) (node (node (lf 112710479126669) (lf 7852204085) (lf 51133398212635) (lf 3260771)) (node (lf 14429905047) (lf 103916399599773) (lf 1908841) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 99740291233316286277107722) (lf 942187) (lf 15436464230)) (node (lf 7046766601) (lf 133605361361107) (lf 3326259) (lf 14362083414))) (node (node (lf 113811198828687) (lf 1396146674501730326) (lf 53332555816989) (lf 3441009)) (node (lf 1269787) (lf 1679561) (lf 129207851638955) (lf 119857237147676)) (node (lf 35736342732825) (lf 14027432139) (lf 3162371) (lf 12214730806)) (node (lf 128655344107691) (lf 7852433429) (lf 3473729) (lf 827488))) (node (node (lf 1812111379) (lf 66524279136297) (lf 1585320401323098144) (lf 3162491)) (node (lf 102265185861787) (lf 14430052551) (lf 1657386792527921200) (lf 119857371365406)) (node (lf 319523) (lf 114912858300559) (lf 3211529) (lf 548928)) (node (lf 96768768688294) (lf 1540279456911474710) (lf 3342667) (lf 1876088))))) (node (node (node (node (node (lf 1368201) (lf 15704391786) (lf 1368201) (lf 1368201)) (lf 1450033) (lf 118211661586583) (lf 3490127)) (node (lf 5570256915) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 33537051025429) (lf 15503909063) (lf 7852679251) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 114363102445710) (lf 3293461) (lf 827456))) (node (node (lf 13490266249) (lf 133602945179827) (lf 66526963769369) (lf 3244381)) (node (lf 47832446984211) (lf 103366643761306) (lf 1612345848116297798) (lf 9664593936)) (node (lf 121506572181645) (lf 14027399305) (lf 16443662549) (lf 983075)) (node (lf 15503532199) (lf 114912858284177) (lf 3227941) (lf 117661569302606))) (node (node (lf 43432789811215) (lf 12148170901) (lf 121510733439179) (lf 3457383)) (node (lf 31337759285257) (lf 851282596235411612) (lf 66528037642281) (lf 10201464856)) (node (lf 87421510402190) (lf 119860593524939) (lf 745531) (lf 102266795671606)) (node (lf 11879653513) (lf 133055538430163) (lf 3522871) (lf 14362214486))) (node (node (lf 114910844559503) (lf 100617327796375) (lf 14832853205) (lf 3178869)) (node (lf 50031738724379) (lf 1630279) (lf 1941613) (lf 10469900316)) (node (lf 35736342700049) (lf 15906513101) (lf 3285391) (lf 113262180548666)) (node (lf 4094009357) (lf 14832836821) (lf 3195205) (lf 16241279072)))) (node (node (node (node (lf 1630351) (lf 983152) (lf 1630351) (lf 1630351)) (lf 62126769446953) (lf 118761685827734) (lf 3277139)) (node (lf 99516339658901) (lf 1531963) (lf 133056343867619) (lf 86871082516496)) (node (lf 85835946946058649289785356) (lf 7047028807) (lf 134706483716307) (lf 1425443)) (node (lf 1482925) (lf 62127843434573) (lf 3490073) (lf 917568))) (node (node (lf 5033287691) (lf 133053122248883) (lf 119311374647496) (lf 3440993)) (node (lf 118208171548823) (lf 35738222026797) (lf 128108608643271) (lf 86871619387416)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 1103514964915290292) (lf 1425475)) (node (lf 15503646887) (lf 50033618231379) (lf 3162407) (lf 15369617486))) (node (node (lf 13892722831) (lf 16443187381) (lf 120960977617098) (lf 3342697)) (node (lf 119307817394313) (lf 1441187618644951072) (lf 128108407095464) (lf 11678220316)) (node (lf 53328528793629) (lf 6241755211) (lf 2007229) (lf 117659958689846)) (node (lf 1400875) (lf 6241820755) (lf 3522875) (lf 14630559834))) (node (node (lf 114910844690577) (lf 101167352037526) (lf 14832853149) (lf 3252619)) (node (lf 50029859659787) (lf 12027664488512367419458) (lf 15906726093) (lf 11678236702)) (node (lf 88521357631641) (lf 8707854109071898132620) (lf 3350935) (lf 12483076154)) (node (lf 12684992683) (lf 14832803989) (lf 3342661) (lf 15704342629)))) (node (node (node (lf 891803995751956616) (lf 97318457409704) (lf 66526426882133) (lf 3424599)) (node (lf 1237015) (lf 3959840795) (lf 893029) (lf 9664200720)) (node (lf 88521223397525) (lf 7047159881) (lf 134156727894226) (lf 13825064995)) (node (lf 1368103) (lf 53331750412305) (lf 3359007) (lf 14362001475))) (node (node (lf 42333143932939) (lf 7852171315) (lf 1794139) (lf 3539297)) (node (lf 12282224791) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 10201071640)) (node (lf 1288047087694594070) (lf 43435877294091) (lf 1693419988130136120) (lf 1425504)) (node (lf 3288670217) (lf 102158438020455122562727954) (lf 3162419) (lf 133054732320846))) (node (node (lf 11745353871) (lf 31339772698647) (lf 1810525) (lf 3342701)) (node (lf 7969822186296669536392) (lf 811075) (lf 7181459531) (lf 10469531676)) (node (lf 35736342749201) (lf 5436448781) (lf 16443613405) (lf 15369420854)) (node (lf 129205167055019) (lf 5973385237) (lf 3375425) (lf 14630649946))) (node (node (lf 7674638256168252850316) (lf 35737953558569) (lf 53332555800657) (lf 3473785)) (node (lf 120407194837147) (lf 127007486189767) (lf 62129722695729) (lf 10603749406)) (node (lf 88521290514584) (lf 1504246261309030414) (lf 3514795) (lf 12483166266)) (node (lf 97318524510375) (lf 48934106488855) (lf 3342663) (lf 16241279077)))) (node (node (node (lf 11342585993) (lf 63225878470707) (lf 66526426882121) (lf 3211609)) (node (lf 47830836387863) (lf 103916399583387) (lf 1941733) (lf 119856431841296)) (node (lf 103914386186389) (lf 15638012103) (lf 2007157) (lf 15435874339)) (node (lf 11745435815) (lf 53331750363153) (lf 3490079) (lf 15704342595))) (node (node (lf 112161729937549) (lf 4094074901) (lf 6241869851) (lf 3309923)) (node (lf 963870386419859607) (lf 12685107373) (lf 66528037642343) (lf 119856968712216)) (node (lf 88521357615255) (lf 120410416455883) (lf 942171) (lf 15704899690)) (node (lf 11879653543) (lf 133605361377491) (lf 3359031) (lf 14362124374))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 51133398229021) (lf 3457393)) (node (lf 17044376608787) (lf 1745097) (lf 129758144512202) (lf 10469769244)) (node (lf 53328528777241) (lf 14832738507) (lf 3187075) (lf 133053121708086)) (node (lf 1417261) (lf 14564368595) (lf 3506497) (lf 1876064))) (node (node (lf 3422724115) (lf 66524279136281) (lf 1585320401323032608) (lf 3187075)) (node (lf 119857371906203) (lf 15503794375) (lf 1657386792527724592) (lf 10603986974)) (node (lf 417827) (lf 113813078204559) (lf 3457297) (lf 13825065024)) (node (lf 792729753094504590) (lf 1540279456911376406) (lf 3391821) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b2409c3bf0811 0x8443964815892e 0x13b240cc691102f 0x206e27d850103ca) (w 0x206a40ec39506e5 0xb9240dc4fb092e 0xe1c1a0881f8646 0xe2c1c248218712)) (q (w 0x208e1a683411036 0x20961c4831b0709 0xe9c28082110d55 0xb9c25348278716) (w 0xb9441383871053 0x208e32f86471046 0xbd4413c0b3081d 0x1402415c34105ca))) (q (q (w 0x1a24321482d9032 0x20c63448596905f 0x20d609b88338bae 0x20de3f084bf0fd1) (w 0x1b1a41cc4270d85 0x20ee40787e5084e 0x1dec0ad80f1026d 0xe1241ec7db0e1a)) (q (w 0x210602a883f874a 0x191c29a85750ced 0x1fa43a984a704f6 0x15e42f048438fc2) (w 0x166a422c2cf0bc3 0x1f82423c6450cea 0x177a41cc8051072 0x21262cf82cf0aee)))) (q (q (q (w 0x20f4425c0dd0549 0x175c2bd8597026e 0x56c13c8211059e 0x1d8438686cb0d56) (w 0x213633a8672907b 0x214629a884f8bb6 0x56c13d8211059e 0x109c35786b30d16)) (q (w 0x1972429c83d097e 0x140442ac6730cea 0x9ec108853510af 0x1fa43a986a1106e) (w 0x20e41c583a710a6 0x2c05c84bb070e 0xb9441d8011017a 0x25c26f83411056))) (q (q (w 0x102420785130a1e 0x128420983031026 0x149c2a7854b0a3e 0x1a8410882ce9073) (w 0xe1c37f83a702a6 0x1db2429c00b0172 0xc8c21a485981e2 0xe04287840910b7)) (q (w 0x2176293854b09be 0xd04172828510a5 0x122c25948538942 0x1f9425e883710bf) (w 0x218e005840e90c3 0xc941948865870e 0x21a602d873690cf 0x1f94429840f1042))))) (q (q (q (q (w 0x14ec33985730bb6 0x1b04142851f10c2 0x128429387e91072 0x2cc208485390ba) (w 0x21b621682e490d7 0x143c26f83411056 0x149c2a584a110d6 0x14ec25f873c9057)) (q (w 0xb3c2ed85730ce6 0x21be358816b050a 0x1c34365809d1079 0x21be40c886f0ec2) (w 0x4ec438c8310ce1 0x9ec04e815b0a6e 0x203c3ae87090d8e 0x164006827110de))) (q (q (w 0x1014021805b009e 0x21be28f84a11042 0x21ce33986750c5d 0x21de29b88758902) (w 0x1d74384827b02b6 0x56c2404879901e 0x12fc108850090f7 0x197443d87050d1e)) (q (w 0xa1429d487d8c5e 0x14ee38286af097e 0x1dca43fc4bf0a65 0xa9443f87d301e2) (w 0x15ec2cb813701ba 0x14ec0ad887b0c56 0x20f443e85730ce6 0xcbc1c583a710f2)))) (q (q (q (w 0x25c00280bd0172 0x147c289886f081e 0xd1442988390a9e 0xd0417288670966) (w 0x20ac42e84a10a4e 0x10440058820800b 0x1284002853b8812 0x20c431540058a4e)) (q (w 0x20f643d813b1043 0x21f443d80550ddd 0x21fc33985730c5e 0x1f6c2a3877a90a7) (w 0x1bf42a386f290bb 0x21e6344867090df 0x1284002850f0a75 0x213443f40058a4e))) (q (q (w 0x18aa43ec87d0a77 0x20bc33848818d12 0x12fc43f84a71107 0x172634485c8910b) (w 0x221e3eb85470eed 0x1dca444c88510b9 0x22363e9888b8a8e 0x1a8a444c8871112)) (q (w 0x2222447c8010742 0x16aa444c30105ce 0x22460c385ed0c52 0x147c444489385b6) (w 0x113c2a584df0906 0xbd417283410a9a 0x15d432348898942 0x1d144428740912b)))))) (q (q (q (q (q (w 0x147c44481d70e7a 0x120c271830105ce 0xbd4172834109be 0x137c287854b0942) (w 0x1417a82e50682 0x149c2a584a11072 0x20e62a38768800b 0x222611681d70e65)) (q (w 0xc9444bc00d070d 0x226617b84bb0966 0x137c1a285270785 0x16fa44dc54b000a) (w 0x8ac41c489d90f2 0x1eec44d851d1112 0x14a426f84e1068a 0xe2241cc54b000a))) (q (q (w 0x226e26e88898016 0xa8a44fc345089d 0x151c399876903ae 0x143c288889f0f76) (w 0x153c2a680051072 0xe2c213887a800b 0x2ec1c086c50e0e 0xe2241cc407016a)) (q (w 0x65c25582e7001a 0x4ea450c4bf04e2 0x1b14383804302d6 0x101c05a80bb0712) (w 0x165c32188a1012e 0x14d4139826c8b2f 0x15ec31586711072 0x133a2cbc4bf0b2e)))) (q (q (q (w 0x12cc1c081a5064a 0x165c3ff83010976 0x202c403851f0942 0x70c26745978fc6) (w 0x12cc1c083251073 0x20b2450c3010976 0xe04027805b0716 0x15cc32e83030712)) (q (w 0x1d6c13d85350ce6 0x12fc28f851d0b2e 0x1f1445087ff1016 0x165e00288070942) (w 0x10d4057838b10a5 0xe241c084130646 0x1d6a429c4090822 0x9ec20686c5016a))) (q (q (w 0x21fc29a8413084e 0x56c23e48a3897e 0x14c21184590e0e 0xe741c286a505b6) (w 0x194440d838b0742 0x122431c855f0bca 0x190c317865d094e 0x19c4339857b0ae6)) (q (w 0xbd4172834d1146 0x165c289885305ce 0x1c8429385030a3e 0x12fc3f187ef0f3e) (w 0x1f1445087ff1016 0x165e00288070942 0x1f5440dc3bf089d 0x143e2854d0b2e))))) (q (q (q (q (w 0x214e1ae881e8b2f 0x104400588a1870e 0x128418188a38812 0x165c00287c50a4e) (w 0xe8443e87fe914b 0x103c35284bb0826 0x2c0278059001a 0x196a43ec35d070e)) (q (w 0x21f41a548a78d12 0x165c45283bf0606 0x1f8c40588070a3e 0x20f22cbc0050f8a) (w 0x2bc352870702da 0xc8c1728435074a 0xe241c080430716 0x104420980971146))) (q (q (w 0x123428783010812 0x143f187c50b2e 0x1cfa002c5270942 0x165e3ad84b90356) (w 0x14cc3ff827b097a 0x15cc339887f0a6e 0x20f60b684810c5e 0xe9443ec3a705c9)) (q (w 0xe2c41e86a51147 0x229628f84a10702 0x16ac0ca81df030d 0x17b4137856b034a) (w 0xa0426282db0eb6 0x1ffc0dd827304f6 0x14dc29983af012e 0x19cc1fd83ff10fe)))) (q (q (q (w 0x18bc2bd85730c2a 0x1a940b684810c56 0xc6c172834d074a 0x1c8428f84a10716) (w 0xb9c20d87ef0f3e 0xbdc1b782e48ad7 0x21fc03087ff0066 0x15cc2ba86730afe)) (q (w 0x844240862f0c62 0xce28f84a102da 0x22a635280550e7d 0xce021841b0066) (w 0xe1401983a11151 0x113c3ea88a50ad6 0x14a4293854d0a96 0x1f8c405841b100e))) (q (q (w 0xc143ff4033800a 0x19c4454c87f0ad7 0x22142b548ab8a3e 0x17942af86390912) (w 0x147c1ce839b05b6 0x1fbc3cf87210a06 0x19cc454456b85ce 0x15ac240862f0ae6)) (q (w 0x15ec30a83fb075e 0x106c403851f1156 0xb9c00287e31016 0xcfc17c82e48ad7) (w 0x1c1c00981449153 0x1f542b5814902b6 0x149c250837f1152 0x20f21bfc0330fc6))))))) (q (q (q (q (q (q (w 0x15ae02786a50742 0x14dc3ff827b0b2d 0x18bc2b9867310fe 0xc94352816d0902) (w 0xe2c1ae82e5074e 0x147c250856b070e 0x149c019837f0ad7 0x1f8c405841b100e)) (q (w 0x15ac4524033800a 0x21fc2bb867886ff 0xc141fd87ff0c36 0x106c28f837f05ce) (w 0x202c3f18033075a 0xce0028527100e 0xdfe0b6827b10ed 0x1a9a2b5c6a30eb2))) (q (q (w 0x15ac442875d06fe 0x20dc421437f8836 0x75c42e45978fca 0x9c42cb837f0e8a) (w 0x14441c583a5113e 0x137c1c284830a1e 0x3c172834109c6 0xc1417c80150026)) (q (w 0x153428f84a105ce 0x1d121bfc54b0a4e 0x1a8e1c4859780b6 0xc9e1be8327002d) (w 0xe1a1bec5790b41 0xd0417283270b2e 0xc9e29384a10d46 0x21f2351c3450785)))) (q (q (q (w 0x13c1c483870682 0x210e3378652907b 0x21f60c384ed0b4e 0xb6c27688430bd1) (w 0x105422d81e91087 0xb34240847f09fe 0x22962eb862b0cb6 0x18c33186350b01)) (q (w 0x7a40f3801b09fe 0xb3411c82b70306 0x18a0c1c211059e 0x130c276801b03d6) (w 0x15fc32f882309fe 0x194c0c185dd0aea 0x15842b2857d0ba2 0x117416d85e70bd2))) (q (q (w 0x11fc20e841508b6 0xe842a387a50902 0x60e3fd816d0422 0x31c1fe84410221) (w 0x18c00d841d018a 0xadc276845d0072 0x15942be85d10ca6 0x61c2d285a70ac2)) (q (w 0xb34261823903d2 0x177c28084ff059e 0x15dc2ca857f0cbe 0x18c431985710aea) (w 0x15ec30a81830c5a 0xe842a387a5114a 0x1c9c3fd816d0422 0xe60eb82048037))))) (q (q (q (q (w 0x75c3a240638352 0x1dec00d848309c2 0xb9418485970a8e 0x6e1a283410fb6) (w 0xe2444d800d064d 0x1aac00d84e309be 0x20f440788050fd2 0xcc2a5800506fe)) (q (w 0x21fa00dc4a10a4e 0x8441d080c590ae 0x8ac13640c7897e 0x1b1c3ae80b10223) (w 0x9cc142827b0eee 0x15cc33985370a8e 0x16c3a041838c5e 0x60c24041e7870e))) (q (q (w 0x147c06381e70716 0x222a0c1c16d0836 0x1b0c058826d0456 0x19cc29b8273050a) (w 0x15ac240862f0ae6 0x106c28f8183111e 0x143c26f418382da 0x152c1a281e7889e)) (q (w 0x31c3e943278a9a 0x16c03140c78fae 0x106c0c180c680c7 0xdfc41e83270a3e) (w 0xe1a063c4a10a4e 0x1974280838b10d2 0x60e10886730ae6 0x2c413781a90e6d)))) (q (q (q (w 0x9cc13d86c10ea6 0x60c43f85350842 0x31c3f288610fc2 0xa9a063c37f0a3e) (w 0x1444151418381ba 0x1a5434881d709c2 0x1a7c2a7854b0a8e 0x8ac1514327864e)) (q (w 0x6c06383268ac3 0xcc002837f107a 0x133a00dc4a10a4e 0x12cc25d81c31132) (w 0x12841bf801b0916 0xe22002c0050066 0xb9c1c3401b85ce 0xe1c17383fa8067))) (q (q (w 0x75c37940c78872 0x151c3e643278dde 0x1596055814486ff 0x205c37a86b700b6) (w 0x14040a4815902d2 0x20f434b83a10902 0x15cc317865d05f2 0x1e2c25f887f0ce6)) (q (w 0xd04172878f0a3e 0x149c3c6854b09be 0x1e143c9841b0942 0x74c396456b800a) (w 0x12cc25d81c3032a 0x1384294856b05ee 0x152c26f834105ca 0x128429380050f1a)))))) (q (q (q (q (q (w 0xe840b484808ad7 0x15c441e86968ae3 0x21fc33985730c5e 0x12cc35b878b084e) (w 0x1e0417a88671056 0x137c1a082e50ad6 0x149c2a5851f0942 0x1e143c687930f1e)) (q (w 0x154396456b800a 0xd0417283a7070e 0x15c445183808ae3 0x1bd402e82028ae3) (w 0x14040ac8207102e 0x15c434b83a10902 0x18bc32e84a9032e 0xb9c2bd85730c86))) (q (q (w 0x21fc44286710ce6 0x12fc241851f0942 0x1e0418184088ae3 0x1e2c2b884130836) (w 0x1e4c2b5848b0a1e 0x143c2878d0f1e 0x15143b540058a4e 0x3c409c456b8a86)) (q (w 0x15ee45083888ae3 0x69425c81cb04d5 0x160625f882c8aff 0x165e0ad81570d41) (w 0x1af422e816f0db5 0x11fc20d84270f76 0x14022d3c1490902 0x196c16784810a62)))) (q (q (q (w 0x12e2298c5d70c56 0x19fc2db45d1835a 0x205e05d81468b6f 0x103a411c27b04b1) (w 0x190a415c31b0646 0x13f2416c4fb114e 0x4ea41ec53910aa 0x8b242bc155013a)) (q (w 0x17242eb48618486 0x1b641a286e490cf 0xf7c42948698dba 0x223e0d584b49117) (w 0xb3444cc8330275 0x228616087629137 0x342452c05d0285 0x18d431948a98512))) (q (q (w 0x11fc456c5df1157 0x18163308604915f 0x1702303c6350c0d 0x208423f45738ae6) (w 0x18ac34486208b83 0x22be45782cc8c43 0x114a458c3010701 0x21b2459c46b067e)) (q (w 0x1a242df486d8856 0x22de4278536916b 0x97445cc8b50bad 0x22f62bb85c49177) (w 0x185a45fc59f04ba 0x23062cd86178cea 0x1a2430a48c387fe 0x166a463c671118b))))) (q (q (q (q (w 0x22f412f48c98ae6 0x185c30148bd8b3e 0x1d3c13d87ca9197 0x6ac13848cd8f02) (w 0x234623582e4919f 0x1d4c3a7841b0ec1 0x2356462862a91a7 0x1fa22bbc5770b3d)) (q (w 0x1d4c3c2859f84f6 0x88c2b385b891af 0x1f040ca45678b52 0x236e2f282da91b3) (w 0x15be0c3856f0b59 0x8ee16d823b1121 0x126c2d6c4a10a31 0x237645682cc9123))) (q (q (w 0x7f246fc0fb028d 0x75c27148e183ae 0x239602e814691c7 0x1802473c48b09c1) (w 0x23ae31588e98d12 0x1a1c31148ed86ee 0x23be17a83868c47 0xddc478c6050b39)) (q (w 0x23d644a861891e7 0x15ac3ba85470fa9 0x23e633a860291ef 0x12e247dc8cb06ed) (w 0x6ac10248fd8356 0x1ba4158877891ff 0x240e25f84aa9203 0x252482c8490275)))) (q (q (q (w 0xffa483c3ef0242 0x23ee3c0877f11f6 0x145a484c2470129 0x1b8a485c49b0942) (w 0x24363b9870501c6 0xe24191835d0755 0x15d432f490f870e 0x1d12489c5011223)) (q (w 0xeaa48ac7330836 0x14e248bc2df05c6 0xe1a48cc4fb10aa 0xd741a5491b860a) (w 0x247e0b78140923b 0x63c1454921815e 0xd7c1a449238312 0xcba492c45108aa))) (q (q (w 0x19c429c432f8396 0x24a61c58386924f 0x24ae121824b0549 0x1572496c0fb0285) (w 0x42d1892f8cfe 0x148429b4931830e 0x24d621385369267 0x25249bc2ab0549)) (q (w 0x1574000493987d6 0x4c1c3455d8abe 0x24ee0f681dc8abf 0x175c49ec2ab0595) (w 0x9ec365493f854a 0x219c165494184f2 0x1ca413d872c90cf 0x251607d84509287)))))))) (q (q (q (q (q (q (q (w 0x251e07c805b03b1 0x14da2bcc5790b9d 0x9fc49a45cf84fe 0x123e24d848e926b) (w 0x13824a4c0590289 0x75c39b494b89ce 0xd141c4494d89c2 0x254625f8538929f)) (q (w 0x1404453c8a70c01 0x15d62ba85dc92a7 0x8024aac0150405 0x15d432f495783ae) (w 0x14024acc2cf0aeb 0x9ec37a495b8742 0x234623388d092bb 0xfa4297495f889e))) (q (q (w 0xb2c45c825a92c3 0x7bc0f9820092c7 0x259e0df820092cb 0x5ea4b4c3e30789) (w 0x854101496b874e 0x183633f860c92db 0x17e24b7c51f0a6d 0x12f429c45f98cfe)) (q (w 0x24f649e82a492e3 0x196a4b9c8190e81 0x9fc3c94975918a 0x25e6008814692ef) (w 0xbd4207497b80b2 0x25fe226814692fb 0x19124c0c3bf08a9 0xc041c449838cea)))) (q (q (q (w 0x4400a8410930b 0x26261f382e4930f 0xe224c5c05d0709 0xc74206498d802a) (w 0x21e643c8600931f 0x8624c8c35f08a1 0x222c2074993831e 0x265618184109117)) (q (w 0x1cb24cbc1890519 0xf84172499980ae 0x267621085369337 0xe224cfc51f0a69) (w 0x197428049a180ba 0x449785e49347 0x120c28c492f85b6 0x269e1158270934b))) (q (q (w 0x12324d4c22b0551 0x237423e448d8936 0x26ae1d0848091bb 0x10324d6c6350cc5) (w 0xd0c22949af877e 0x21b441349b188d6 0x11441f685169367 0xd141c049b5877a)) (q (w 0x263e4c78410936f 0x61a4dcc8b9059d 0x8dc28485678ace 0x20341df87d69377) (w 0x1d24dec5410a8e 0xff21b6c36506da 0x11f24dfc1371182 0x264422a49c19042))))) (q (q (q (q (w 0x270e04f81369323 0x12e24e2c22b0a39 0x113a4e3c3250636 0x232409d49c98692) (w 0x144c29749cb84b6 0x22dc16549cd8492 0x273e07d82a4916f 0x145c25e851f0a65)) (q (w 0x23ac23d49d18966 0x12024e9c39506ea 0x275e1ff89d591aa 0x27661da83af125d) (w 0xa8a4edc34908a9 0x1202128c24904a2 0x277609c88219042 0x14e24efc047072e))) (q (q (w 0x21d625f842710ea 0x270c04f841d1185 0xb941dc834693c3 0x2796180841093c7) (w 0x8124f3c0050a35 0x8ac395496792ce 0x27a62a1854713ce 0xd044f5c4ef09bd)) (q (w 0x27be0b9814493db 0x26b431949f180a6 0x5b44d58581135b 0x27ce39686910742) (w 0x20fa4fac0ab13e1 0x8ac28c49f7867e 0x27ee07a814293f3 0x27ea4fec05302e2)))) (q (q (q (w 0x5240ad86ef00a6 0x27fe07b814293f7 0xdca500c21b0a35 0x28162408a0391d6) (w 0x14dc12d851f1401 0x281e15582a69403 0xff2504c8c904b5 0x168430a81370882)) (q (w 0x18dc31585e30d12 0x208409b45a18152 0x282e1ca84fa9043 0x230e05488c3026d) (w 0x283625384bf0e81 0x1b3a507c3910901 0x12242534a11829e 0x5543584a138c7e))) (q (q (w 0x285e2a3872a942b 0x286622e82c10d9d 0x68c50dc28904dd 0x16862d0847c943b) (w 0xb6a50fc9ad09f5 0x35435845ef8bde 0x4da510c0c30292 0x284606e80f91422)) (q (w 0x122c511c5270a2d 0x289e05a86b0944b 0x12fc25388830a71 0x28ae39e87411453) (w 0x129a2dfc8810b7d 0xe5448c482d905a 0xe544164881897e 0x18d430d4919897e)))))) (q (q (q (q (q (w 0x120c48c87408c37 0x139c17685270a2e 0x28be26c8a22945b 0x12fc43f885509f5) (w 0x171a42ac73d0e82 0x4c20645c78bc6 0xe2c1c04a318812 0xe1400783809467)) (q (w 0x26541818888946b 0x1ca405e84109113 0x220448c827f05ce 0x1cc439b86b10e8a) (w 0x28c444484130856 0xe24173882c9103 0x28d41c583ab009e 0x28b4398482d897e))) (q (q (w 0xb8c39b8745105a 0x145c24188810e66 0x139c39e87410a4e 0xe5442a482d945e) (w 0x26b423d48558e82 0xaac0c1488189f6 0x207445384fa945b 0x171c12f4a2f872a)) (q (w 0x20b6512882c946f 0x28e634880530ddd 0x20b451dc4ef05c9 0xe54440482d8e76) (w 0x28fe0ad86ee947b 0xbb427d897507f5 0x25c5104975872a 0x14e41fe848104e6)))) (q (q (q (w 0x198433b86190c62 0xe2c510c4fb0cbe 0x24544ba8731146a 0xeec1f283df0e66) (w 0x1d1425f84ef05ca 0xeb4273873b0e82 0x290639b873d105a 0x2214515823d0a49)) (q (w 0x18fc33582e70912 0x17b40278629070e 0xe841cd82db0d22 0x1c3c397838b073a) (w 0x28843a0873d0e72 0x245425f89750e62 0x134428187410e8a 0xf941e583ad09ce))) (q (q (w 0xb941dd873307be 0x1cf4416873b06c2 0x4da510c7371482 0x3ec3774a418152) (w 0x18e433f85e49487 0x18a433545e585b6 0x291616d85250bda 0x9ba523c4bf094d)) (q (w 0x185c1fe4a49838a 0x69425a4a4b8c5e 0x17a62f482da949b 0x12d2527c73b1475) (w 0x294e2598a51802a 0x133c52ac3050965 0x29562458a5494af 0x70c52cc3050975))))) (q (q (q (q (w 0x294a52aca5714aa 0x122c52a4a57897a 0x198430c83fa94ab 0x13ec25d865f05ce) (w 0x294c25e84cf0386 0x245452a8731072a 0x1cec52783bb0e66 0x122c41683ad09ce)) (q (w 0x12ea32fc7411442 0x1cda416c4b31072 0x2854377465f8cbe 0x13043148a129073) (w 0xed400089d90ad2 0x185440e83fb0672 0x18d434486490c02 0xbb423d86330c56))) (q (q (w 0x235423d4339872a 0x17b416d44c187fe 0x147c24185168bdb 0xb941a088888c2b) (w 0x10ec40e46338e76 0x19d4315860308f6 0xe5432186450d12 0x268e0f289a29113)) (q (w 0x194433984ed0cea 0x147c33f853310aa 0x120c24485170c72 0x140c39c870f0e5e) (w 0xe5439e84bf09a2 0x222425344ed8e82 0x19463a0873d097e 0x13b432882e710d5)))) (q (q (q (w 0x1cc45188413086a 0xb941a687370c66 0x257a319c7450e76 0xe944f946738686) (w 0xe9639e8341146a 0x1cc417684ed0ca1 0xd3439e8915074a 0x1ccc39a87450e82)) (q (w 0x18cc39b873b0ce6 0x1cec17286730e6a 0x13b60f28842874b 0xb2a319c8730a65) (w 0x5b451c46739286 0x12c0a2485582b6 0x1a44509c0b913b3 0x5240ad816d0dde))) (q (q (w 0xdd4475847e942b 0x120251cc0471443 0x27ec36748ed91da 0x293e054825a93f7) (w 0x21e640e887910fd 0xfc2339c6730e59 0x27c43584a558122 0xe8406180970d22)) (q (w 0x186423d847d07fe 0x191c34486610c56 0x12fc51584a70c86 0x1682061c73d0e82) (w 0xbb432845a182b6 0x27a439446438e7a 0x168639687370b42 0xe2c142816b10e9))))))) (q (q (q (q (q (q (w 0x27d417383870d62 0x168437780c300a6 0x1cdc4f9872d0e66 0x285a061c73d0e82) (w 0x30c22b855b1432 0x1cdc48a86430e62 0x1d1432f85170906 0xd1c26f40c38e66)) (q (w 0xe9429380c28b43 0x190e506873c8187 0x1cb44a18285144d 0x194651880c28c8f) (w 0x198629c884f0595 0x1ac4155828502d6 0x104c1f3886d0ab6 0x1cdc39684bf0ca2))) (q (q (w 0x1cec06185270e82 0x1d141d282e30cbe 0x59450240c38e7a 0x47c17683950d9e) (w 0x156c39683310e62 0xfc42278451113e 0x1cf432f874108ce 0x1cd43998737122a)) (q (w 0xe9429383a50186 0x191647c86448ca3 0x23e63a08643103a 0x1cdc198873105da) (w 0x145c227889f0906 0x1ccc32883e907ce 0x1cd43a283a50e7a 0x55441046518186)))) (q (q (q (w 0x104404b80b90dde 0xcc406e88f905ce 0x21b422784510d62 0x28c41ca841307ce) (w 0x1d14171873b0e62 0x30c39a86510e6e 0x1d0428b8483074a 0x27a4233889e93d3)) (q (w 0x30e0618735074a 0x194406183e91461 0xbb440e40c3874a 0x245425e8532874b) (w 0x1022328c74514a6 0x289406149e98602 0x19c4183865093e3 0xb9c40e86010d12))) (q (q (w 0x1cc43a0873b105a 0xb941a085170a3e 0xcc439d873713e2 0x197c061848b09be) (w 0x180646383fa8187 0xdda328c0470271 0x23cc09c468985ce 0x128429748f3808e)) (q (w 0x13d624f84f48a5f 0x133a266c49d0999 0x12844b044cf893a 0x273625089cc92c3) (w 0xbca292c4990a49 0xb4c19e42f385a2 0x132624a84c8867b 0x662111c17f0445))))) (q (q (q (q (w 0xb541db419982fa 0x66e0be819a876f 0xbba178c2d105e1 0x60424342ef85a2) (w 0x12260c08488890f 0x26ea4f8c0b11439 0x15a400049bb8932 0x15b62b680008ad3)) (q (w 0x61a000c5630001 0x16940c345638b46 0x16962d481868b47 0xb6a0c3c5ab030d) (w 0x17ac16d45a98bce 0xd6e2ff835a85b7 0x15222d5c6830a91 0x19f42a445e78d0a))) (q (q (w 0x165634385948a93 0x16321adc68706b5 0x18d42c7458d8cea 0x160e2f185828b1f) (w 0x18e22c8c5e30b21 0x19fc2f845e38cfe 0x16be33f85ae8bd7 0x168a2a4c67f0a91)) (q (w 0x1a042d445a38d02 0x17c6337863a8b53 0x17a2000c66f0001 0x196431e45e98cde) (w 0x169632c85a48bff 0x161a16dc65905b5 0x18a42fa45878c52 0x17ee31485fa8beb)))) (q (q (q (w 0x15a2308c6290c21 0x18a42f645698c52 0x16262ea85888bdb 0x16f22dac5d50b69) (w 0x17542b645bd8baa 0x121e16b84868adb 0x121a244c2d70911 0x124c24444878926)) (q (w 0x124624d84908913 0x13d2249c3e31399 0x5fc4dd45d586ce 0x18d60ac89de8c53) (w 0x17b231cc15513c1 0x21fa31dc41f082e 0x150c39a46018c02 0x196600682708c7b))) (q (q (w 0xa92337c2b10595 0x7bc0ed467581fe 0x13fa33ec2a9054a 0x1a06166867f8aea) (w 0xff22ddc5690b75 0x28d2341c537118e 0x232c1bc4685867e 0x231e0728a408d0f)) (q (w 0x26ee28c83e30a39 0xde4478c8f10271 0x277e09c86ee939b 0x15b24f0c0f50549) (w 0xb9c41649f3814a 0x283648884fe93eb 0x9ba50ec5430e7d 0x72c2674a25835e)))))) (q (q (q (q (q (w 0xb32515c26f144f 0x65c25c4a5b840e 0xb9c52fc4bd14bb 0x23c6478837494c3) (w 0x2692531c0470732 0xeb41fe49a58436 0xdd426a84fe94cb 0x175c47480470732)) (q (w 0x26fa533c5dd1222 0xc1c2084a69813e 0x1cd2536c0b914d7 0x2843414a6f8a7e) (w 0x29c605d86ee8d07 0x29ce27d88a706e5 0x1cf253ac1370ddd 0x25c2074a77905a))) (q (q (w 0x29ee05083fc94f3 0x114a341c27f0d05 0x29fe3778a7d81f6 0x29da019c0430065) (w 0x29de39d82e705da 0x28d2540c3b91461 0x18ec31f4a83889a 0x2a1e04b8144950b)) (q (w 0x113a544c0dd08a1 0x2902545c3ad0662 0x15d42804a8d81ba 0xb9c2084a8f859e) (w 0x2a4e00784109523 0x20b254ac73b0329 0x2a5e39d848b060e 0xb9254cc2f31039)))) (q (q (q (w 0x182254dc47108e6 0xeec52a4a9d8bc2 0x5ac1654a558a4e 0x2a861e38408953f) (w 0x12ea551c0af081d 0xbcc1b94aa5835e 0x2aa610382ce954f 0x1cb2413c307104d)) (q (w 0x122c26f4aab942a 0x2abe17d840e955b 0xcc416e89f51039 0xdc424584df0b42) (w 0x14e411e852493eb 0x149c1dd85169563 0x2ac655885329567 0x89c55ac5290a31))) (q (q (w 0xd4c1a78372956f 0xdcc017856c9573 0x20c1db4abb86ee 0x184a55ec3fb07fe) (w 0xffc04183b71576 0xd841a4408387f6 0xb941de80c2957f 0x12c0a14ac18e76)) (q (w 0x2b160b2872c9587 0x2b1e2f4862708c9 0x113c1a1886d1461 0xc1c4354ac98e76) (w 0xdcc017833c90d7 0xd8c0394acb86ee 0x2e40598838959b 0x2b3e05e8a6a9073))))) (q (q (q (q (w 0x29d604b80af14e9 0x13ec280835909d9 0x13443a084ed897e 0x2b463a2872f0e72) (w 0x193a569c3bf1461 0xbfc32f464f8ade 0x11f232fc447155a 0x102256ac2cb115a)) (q (w 0x30c17d885f0652 0x2b66059840a95af 0x102456482fb11a1 0x1242b64ac98e76) (w 0xba41be85ef0272 0x20845028637014a 0x1184231814f0902 0x3e407d86cf0dde))) (q (q (w 0x113c228833101ba 0x1c3c397873908ae 0x740d7801695b7 0x290434880970e52) (w 0x1bbc02180471422 0xcc406e80fb13a6 0x12e256ec44f08a2 0x2b7e29984bd035e)) (q (w 0x112c15384dd1549 0x2b8e0d7827095c3 0x2b8422a84e30542 0x1b3a570c5510aaa) (w 0x114456e80f902ca 0x141c04b83fc95bb 0x15043958adf15c2 0x208a570c53d0e7e)))) (q (q (q (w 0x14e428484bd14ba 0x297639489430a6e 0xdf43968add15c2 0x18ac46286370b8e) (w 0x2b6c23d862f109a 0x1d041ca85410e56 0x113c17f88d095bb 0x2b74173881d0662)) (q (w 0x2b6c23d862b11d2 0xe542a0872b0e76 0x3ec0a04add8e82 0x21ec04b81490dde) (w 0x2b8645583fd0902 0x2b963388679118a 0x6bc4f884cf0971 0x2b82573c3c505be))) (q (q (w 0x29743964ae18c36 0x1d0c3a28ae714bb 0xcc422b8a7e95cf 0x18bc40e847b10f6) (w 0xfec30c86170c0a 0x2b842e28ae705ce 0xe5456e83ad15ca 0x1d1439989150e82)) (q (w 0x1d0c2a0872b0e5a 0xcdc01b835a94ff 0x26c15b855d08c6 0x61c1fe85d30bda) (w 0x141c26285630b4a 0x9040f0820f09ee 0xb3c29b85391266 0x1784462884d0596))))))))) (q (q (q (q (q (q (q (q (w 0x18dc315862d0c5e 0x1ac40b582850902 0x1d041ca872d14fe 0x1d14387872f0e72) (w 0x1d0c2a089150e66 0xfec283887e806f 0x18ac31788c5109a 0x141444a86428137)) (q (w 0xeb41fd86010c32 0xe5404d847b15b6 0xdc39e82ed0e82 0x1cac48a87330e8a) (w 0x17f201bc7430a82 0x924297409b9576 0x10c198837486b7 0x1bbc07d814708a6))) (q (q (w 0x1bba27bc0970152 0xeb422880fb1422 0x23a446284f707fa 0x13de31b862b06fa) (w 0x217a316c2ff0975 0x6bc3164a7f897a 0xb9c53f4adb8916 0x231448883fb09f6)) (q (w 0x28da53fc62b0c62 0x274425d867b032e 0x86c39482ff0152 0x122c061851d138a) (w 0x92456d822c93a3 0x122c061851d0a2e 0x9bc17f8a26946f 0x6bc05b84bb096a)))) (q (q (q (w 0xfec1738aa4944f 0x1bbc43d862b118a 0x122c48a8733144e 0x344bc4a27875a) (w 0x113456082ff0976 0x7624bcc48b0686 0x25e455684e509e2 0x292a4bcca370916)) (q (w 0x25e4377887b0152 0x28dc1d68a270e52 0x25e639689150e66 0x274622889d11485) (w 0x2b944a18a570a71 0x25e44e883ad144e 0x1d143a083950e5a 0xdc24589150e66))) (q (q (w 0x122c2a6851692f3 0x12f451e874093a3 0x197c556885f09ce 0x25e422b89d1088e) (w 0x269a32fc037122a 0x13dc04b8729035e 0x1d041ca84811042 0x3ec36786ef029e)) (q (w 0x1cac22880dd01f2 0x2454399873f0a8a 0x12e24bcc65f006e 0x289e139897192e2) (w 0x6bc4d3826b0026 0xd341a44a378456 0xf6407d8ac708a6 0x11ec26286ef02ca))))) (q (q (q (q (w 0x14e429b887b0902 0x28dc394894309ee 0x1d04396839515ca 0x1d141b8872f0e72) (w 0x1cac21b89150e66 0xeb432f873f0a8a 0x290227bc03712f2 0x3ec377814f1382)) (q (w 0x8ac39489db01ba 0x1ccc1b8854d0a36 0x15143958037122a 0x11bc367846b08ae) (w 0x25e632f873f09ee 0x276e11585550549 0xb3a51eca4b08f9 0x1cb44a1897392e6))) (q (q (w 0x1bbc0a0814902e6 0x25c05080a90d62 0x18ac2f088c507fa 0x1d041ca847b0c6e) (w 0xeb422489db0e52 0x1cac27b845712f2 0x1d1432f873f0a8a 0x13de01b89150e66)) (q (w 0x1d0447c861510f1 0xbb439e844f0662 0x245401b84f70e7a 0x21fa30ac7450e66) (w 0x213404183fb07a2 0x18ac31788e9118a 0x197e176839508f6 0x1d0243cc0f90549)))) (q (q (q (w 0x185447cc4570cbe 0xdc28184f70e7a 0x1d143998915086e 0x1d0230ac72f0e1e) (w 0x25e62298331074a 0x2ae431f85fb1595 0x190c1ca865f0912 0x10dc387872f0e82)) (q (w 0x186444a86050a06 0x1cf417683ad07f6 0x186430289788bf7 0xe44024892e8cbf) (w 0x120409c8ab908c2 0x28440a780a508fa 0x3e407d86cf0dde 0x1514395865f01ba))) (q (q (w 0x1c3c39787390bf6 0x1864302861d06fa 0xeb41fd86170c5e 0xdc3a2873d05da) (w 0x1ccc27b89150c2a 0x140c27b873d11f2 0x1c3c3978437006e 0xde48a87330e8a)) (q (w 0x122c28b854b0b41 0x2ac227bc0c305ba 0x10e41d7847b10e6 0x286423d44398a7e) (w 0x147c273862f0ab6 0xfec30089750c2e 0x12242f186670872 0xbb425f8889094e)))))) (q (q (q (q (q (w 0x1d041ca84f70e7a 0x1d0c2a3872b06e2 0x1cd42a1873f0a7e 0xdcc21d847a8873) (w 0x186430b86050c5e 0xb7c1e144f787f6 0x14fc3a1848b14ee 0xe5427b85430e7e)) (q (w 0x1d1421c83ad0e82 0x1ccc48a80370e6a 0x17ec176873c8bf7 0xeb43a0839509ee) (w 0x245439987450872 0x145a21cc0370e6a 0x155e24589f50aae 0x1cf419c83330749))) (q (q (w 0x11ec31588e90aae 0x1ce439d8741072a 0x2454399870f0e5e 0x150c39f853f0e86) (w 0x10e422b80370e6a 0x2ab41af85a08673 0x139c53f45578916 0x13dc176873d0aae)) (q (w 0xeb43a0839508f6 0x245439983710672 0x150c39f853f0e86 0x10e422b80370e6a) (w 0xb9c04b8410806f 0x1bbc0a78a051042 0x3e407d83310d9e 0xce6228844f01ba)))) (q (q (q (w 0x2f40d78a2704dd 0x18bc2e3884d14ba 0x1cb450a84810c6e 0x16bc0cc4439860e) (w 0x9ec2b184a909ef 0x83c0f285050a46 0x140427d887f0a72 0x18bc4178911109a)) (q (w 0x1cb4240862b0c62 0x10e439e84bf1556 0xe543a2870f0e72 0x17ee01b87430e82) (w 0x18c432d8ad108fd 0xb9c1b9860511d2 0x1bbc0a780b30816 0x3ec198873d0d9e))) (q (q (w 0x11442278ac901f2 0x103a205c741072a 0x9141174615860e 0x222615482a70cbf) (w 0xb9447cc2fd081d 0x1cfc209873b09de 0xb924bac7430a7a 0x137c1a189b305fa)) (q (w 0x2cc30a848f12ea 0x109c358840b0772 0x17ec20984250846 0x150429e872b0e7e) (w 0xdc3a2873b0e86 0x2e441086ee8817 0x25c41c8741072a 0x1cfc061831d0822))))) (q (q (q (q (w 0x17ee06e84130a8a 0x104c19c83950e81 0x17ec39583bf15a6 0x102c1df8ad308a2) (w 0xb645584339806e 0x15bc32b866d102a 0x14e40f281b5047a 0x2444426850110fe)) (q (w 0x11ec44086310c5e 0x170409b41e5897e 0x1bbc071814f0817 0x10343588097015e) (w 0xe540f28413084e 0x11bc39e86cf0e82 0x1d0c39f83bf13a2 0x1c3c39c85410a8a))) (q (q (w 0x29c452e45fb88ae 0x21d4083873d1042 0x191c35882cb0192 0x1044396842d012e) (w 0x1d041ca8aab0812 0x1cf4282887e8caf 0x195c17382fb0c86 0x16442e3882f109a)) (q (w 0x18dc315862f0bc2 0x195e3a0839508f6 0x109c35882fd15b1 0x123a32bc6570826) (w 0x1cfc2a884df0872 0x1d041ca87430a7a 0xbf439d89b28873 0x10e44bac4270d62)))) (q (q (q (w 0x11bc3678657088e 0x1cec3a188d108d6 0x1d1401b833908ae 0x1ca413f825a8873) (w 0x146a32bc21b0456 0x171c32b89798a9a 0x25c23d86b10c6e 0x10242088413085a)) (q (w 0x234417e839508ae 0x1cac21c83bf0e82 0x1d1439d83390bf6 0x21345584339806e) (w 0x13b42f6865d0cd6 0x12fc0f2845b08b2 0x122419985e48873 0xe5425f891914e6))) (q (q (w 0x195e2098a308bf7 0x1cf43a083950872 0x1ce40618ad70612 0x1cfc39a870f0e5e) (w 0x2aac50249d18e86 0x79421c843b05d6 0x14fc387872f0e72 0x268a4edc3950a86)) (q (w 0x17ec32188151306 0x1224059840f05ce 0x17b4358863f0caa 0x104c2128423084e) (w 0x1cf41a684bf13b6 0x1ce439d8a9705ca 0x1d041ca83bb0e5e 0x1cfc3a2803713a2))))))) (q (q (q (q (q (q (w 0x1cd429f87430a86 0x8a428c45fb8672 0x13c454a86558a52 0xbec42f85a10996) (w 0x10e24d1c2dd0916 0xc244d1873d12ea 0x1d041ca85fb05ba 0xdc4387872f0e72)) (q (w 0x151c39580370e8a 0x150c39f853f0e86 0x12ca01bc3390e6a 0x15ba19cc4bd05ce) (w 0xeb41fd44398366 0xc6c55045fb918a 0xd24229497585be 0x27461e289c89347))) (q (q (w 0x36a4edc22b04d5 0xdc39b4a11812a 0x285607b86ce806f 0xb9250cc2730595) (w 0x1852234c46d08d2 0x20e40a0446d8172 0x289e0a487330dde 0x17e656585f911b5)) (q (w 0x3dc521c1711585 0x9bc12182309497 0x29760d78a5784e2 0x104c2404a71816e) (w 0x29fe13982ce94ef 0x51c20780430d11 0x2a5e05e8614952b 0xeb4544ca891481)))) (q (q (q (w 0xf9c1b2881e9543 0x2a961e2844e903f 0x66a4f5c34313d5 0x8bc1514ab98b62) (w 0x55404f89d69587 0x2b5e01480d89593 0x2b6611581d50545 0x4da56dc9ad08fd)) (q (w 0x2c45124add813a 0x2b861b282e4944b 0x1222572c22b0549 0xec03845e58bca) (w 0x1bbc07c814295cf 0x5240b2815b0d9e 0x2bae1e1851695d3 0x2bb624485e30ac5))) (q (q (w 0x2bbe02981710285 0x57c3778a15144d 0xc042594a1582aa 0x14c41c8144944f) (w 0x5540b486ef0d22 0xf7c44f40538292 0x10c02c89de95e3 0x2bce19f8aa493bf)) (q (w 0x219257ac1f103b1 0xf8c44f48658606 0x107453d4af787da 0x2bce1718af294f7) (w 0x215457cc3050711 0x215642a8ae895f7 0x13fa574c0dd13bd 0x11a42294afd935a))))) (q (q (q (q (w 0x2c0617883fa95ff 0x2bc241cc839081d 0x124c2ad4af187ce 0x29be53787429607) (w 0x2c161a28ae908a5 0x2344583c00b1055 0x11fc31b837d160a 0xe2c4c2873b1556)) (q (w 0xdc39883451162 0x28d2584ca6f0e6e 0x2aac56d4b0b868a 0x1cf43a084bf09f6) (w 0x137c585838b09ce 0x29bc1a28b09091e 0xdc39887450e6e 0x227c54184529613))) (q (q (w 0xbdc4688b0d868a 0x14fc39a83450702 0xdc39887430e76 0xfec4ef801a961f) (w 0x227c22983ad01ba 0x6bc4a1401b868a 0xe9c4e38819059e 0x2bec00d88d11623)) (q (w 0xdf42f0873b0e5a 0x14fc39a83450c6e 0xe2c23d862b118a 0x2c3c3a080370e62) (w 0x2c3257dc7330e86 0x2c3e1a284df0aa2 0xe2c3a084bf1101 0xd1426f84e7161e)))) (q (q (q (w 0x1cf4247853f0e6a 0x1cc4584891515f6 0x1d143a18737006e 0x225e18088969103) (w 0x20e2439c87308f9 0x1cec1c0833f10da 0x20e61f98a150d62 0x1cfa2f9c5a90be5)) (q (w 0x1d0c4408a158a7a 0x2bee16f84749103 0x2c26105820f0add 0x4ea587c0dd0271) (w 0xbd40614b138152 0x28fe51f872c8187 0x11ea58ac35f1311 0x219241cc8390716))) (q (q (w 0x217c41683250652 0x2c5e180873b0916 0x2802555caab08f9 0x18bc2e3884d1286) (w 0x11f2500c7290c6e 0x25c05e8a011072 0x150c39a83bf13ca 0x1cdc1808b170e7e)) (q (w 0xdc39888810e8a 0xb7c182882c9073 0x2baa500c48b0e76 0x13442458a01000a) (w 0x10dc01b87311403 0xc941c04b19943a 0x27ac56082f710be 0x256a560c48b068a)))))) (q (q (q (q (q (w 0x1a4440c84b9097a 0x24441c3804f001a 0x256e01b87310c62 0x14e258dc4bd0971) (w 0x1ca44a1882314be 0x297e396821b0456 0x147c29b8adf1285 0x4243674adf8a36)) (q (w 0x2064237806111ba 0x13c4ef84530d22 0x21541c4804315d2 0x250c16740618e5a) (w 0x2c4417241099032 0x2b7c1de806106ba 0x1cec4ad838b14be 0x171c2c1837d0bc2))) (q (q (w 0x2154317884d0c6e 0x1cfc2a2872b0e5a 0xc1401b87311582 0x246a030c0370e62) (w 0xe843488583809e 0x1cd4030847b0716 0xdc39888391632 0x22043a287410e6e)) (q (w 0x250c323811080c3 0x151c29c872b04e6 0x2aac088c62f109a 0x191e3a0873d097e) (w 0xd141738a3303c9 0x120c246864309a2 0x213443f851f0a2e 0x1ce4315862f105e)))) (q (q (q (w 0x1cf43a085030e1e 0x2b4c19f886c8c87 0x1ac4348804f070a 0x11ec029838b0742) (w 0x1d0439d864308fa 0x1cc43238735077e 0x25c5324053806e 0x250c115826d13ce)) (q (w 0x151c29c872b04e6 0x18bc462884d0a86 0x191e01b87310c56 0x20e6396816513f5) (w 0xe843488855942e 0x1cc4323847d08f6 0x1d0439e84bf006e 0x13da4efc0530e66))) (q (q (w 0x6d4254856304ae 0x13ec28084d309d6 0x12fc387873903ca 0x95e027869083cb) (w 0x7941c583a1070e 0xff41fd823d05ce 0x21341d6887f0a72 0x190c462882f1222)) (q (w 0x1cc431586310c5e 0x1cf425f8503006e 0x151439f41e58e82 0x20e41c2872b068a) (w 0xe2c1d08691009e 0x1cc40f2847d08f6 0x14c3998741006e 0x1d1403089df0e6a))))) (q (q (q (q (w 0x2192029c8810e6e 0x30c20440618716 0x79617c83868187 0x13ae0278409874e) (w 0x1cd427bcb171439 0x104c48a83011026 0x20fa321c0370e62 0x13c172870f8682)) (q (w 0x2b6a41cc73b09d6 0x20e4348858102da 0x30c1dd80610e5a 0x18f2030c0370e62) (w 0x1cf4030873f15a6 0x104c3a289150c86 0x220439b874100a6 0x186422863680a7))) (q (q (w 0x30e16e82e3085d 0x146a2c0c2450459 0xaac339463d8a3e 0x19ce2f6866a8c87) (w 0x13ec41cc9ad0901 0x219620d8480907f 0x18ac1be88c50035 0xe2c39b84810c6e)) (q (w 0x1cc40298457161a 0x24a4410401b806e 0x24a618284b89103 0xf7c1e349df835e) (w 0x11dc21284ec93cf 0x12cc194882c93f7 0x18ce3198480942f 0x2c3158a770c29)))) (q (q (q (w 0xe2c1c48b051062 0x115c39b8b0d068a 0xdc398830100a6 0x22cc57483889467) (w 0x261c1dc82e5067e 0x103a532c3010e76 0x12042098a778022 0xc9453288310c56)) (q (w 0x289c25d88970716 0x1cdc1808a330922 0x225e01b873114de 0x29bc39b89150035) (w 0x1d0c50a88970e66 0x12042738a1e912f 0x2c341a2838b09be 0x1d143a084bf142a))) (q (q (w 0x115c39b80370e62 0x1cf42478a6f00a6 0xb9250fc743112e 0xdf453a4a3386ce) (w 0xb9433280dd1056 0xd144f58ad108a6 0x1cc422b873b161a 0x2a043588a15006e)) (q (w 0x1d1448a8425084e 0x123c39e8a6f0e86 0x1cdc23b8413112e 0xf4e0298a1f07a6) (w 0x196c41782ef094d 0x109420d89fb0912 0x13dc3984477897e 0x13de39a83d3006e)))))))) (q (q (q (q (q (q (q (w 0x1cc427b8a011439 0x13de39a83d3006e 0x150c1c384891051 0x2ac4338882f009e) (w 0x236c2f685e30cd6 0x26ac1c5839d0d22 0x1cbc39c81110902 0xf4c28180370e62)) (q (w 0x14c39a845908b6 0x13dc39e84bf0e6e 0x11da088c7450e82 0x236c2f185eb0a86) (w 0x11de22c845b084a 0x19c4462804f018d 0x1a442f6866b1562 0x12044d5838b073a))) (q (q (w 0x11dc08887330c8e 0x1d0427b873d097e 0x1cd422d84590e8a 0xdc398872f0e72) (w 0xf4c28180530e6e 0x4461c58820818f 0x2e400588810ddd 0x37418089e5012e)) (q (w 0x4dc438893488ef 0x25c05e86ef0e52 0x147c17a84110172 0x12345598517086a) (w 0x37443686b108ee 0x114444f8745067e 0x2b4c1df8413089e 0x14c22b87370e76)))) (q (q (q (w 0xdc39880c707a6 0x22cc541844e88ef 0x26ac12b44f7867e 0xbdc12bc38712b6) (w 0x1cdc39d84f705ca 0x1cc4063805308ae 0xc1412b44f7806e 0xdc39887410e6e)) (q (w 0x156c51b864284af 0x1cfc2a2872b06ce 0xdec52f46439582 0x422323c44f0a36) (w 0xef41728a37074e 0x151439586430c8e 0x18bc2f085c7109a 0x95c1c584810c6e))) (q (q (w 0x14c22b87370e76 0x1d0439687450e7e 0x1cc406383d31582 0x28dc4a14109806e) (w 0x21342a285370e56 0x13dc1c584810c5e 0x1d04084851f0a4e 0x2b0439f87370e8a)) (q (w 0xdc39880c707a6 0x42623b8737122a 0x26ac12bc9ad0a01 0x1a4440c84f78742) (w 0x27dc20482e48c87 0x102639d83bd009e 0xcfc29384eb05c9 0x190c204844f0a2e))))) (q (q (q (q (w 0x12343a28741097e 0x115c39b873b0036 0x1cc406383d300a6 0x1ccc084873d006e) (w 0x1cdc23b891508ee 0x14e4368aa28037 0x31e348816d0e59 0x6a084c4bf0a01)) (q (w 0xdc398873710aa 0x1cdc39a801b018e 0x1b3c5258a3e806f 0x1cdc00d8037158a) (w 0x6e00d8737018e 0x272a01bc2f51025 0x2bf44d540c7813a 0x2b40a242f58742))) (q (q (w 0x31625f80c487a7 0x102619481c9099d 0x25223bc363007d 0x122c41644eb87ca) (w 0x80c0d6848c8c87 0x2e40a3464783ae 0x1acc2b286f08d23 0x15960a4815d029a)) (q (w 0x1854395c1090eb1 0x104c3b088d30eba 0x24443a683970902 0x1d4c2ef88ab0bba) (w 0x185446989aa8e63 0x12fc3ac8305121e 0x1ce634987530ec2 0x140239dc303081d)))) (q (q (q (w 0x177448883a10e72 0x1cc43a985df1156 0xb340b9875d0d26 0x142c28b875e8e63) (w 0x129c28f83ad0906 0x234c25f887f07f6 0xc0c3ac874f0ec2 0x23141c382e7060a)) (q (w 0x176c42685d7105e 0x1744394450b8eba 0x12f425f8759060a 0x134c24447398a02) (w 0x8f42b786410a0a 0x21fc27d84a90a72 0x65c0d68759097e 0x82c10787290406))) (q (q (w 0x24444268739040e 0x18ac318862f105e 0x15943aa87110902 0x81c1018728847b) (w 0x12fc25c87588acb 0x18c44888501097a 0x1d4c3b088d30902 0x1d1c2a387508e73)) (q (w 0x1cfe1ca875c8e7b 0x12023a2c5430eb5 0x8ea40cc28500c2 0x6d40f1835707ae) (w 0x1ca2089c1150226 0xa143b0411580ae 0x104c17388ec836b 0xaa20f1c40d0822)))))) (q (q (q (q (q (w 0x151c3a3423b83ae 0x18c425f891286af 0x104c18384810eb2 0x1caa1ebca310822) (w 0x5c31881ad1222 0x104c20180cf0902 0x13ac06b40cf8292 0x7b410c818b038a)) (q (w 0x5400482050406 0x1d741eb80cf081e 0x1ca408a81450292 0x1d4c3a4817b0422) (w 0x4540a287610eba 0x8443ae40cf80be 0x1d84213881887af 0x1d4c3a486b307ae))) (q (q (w 0x5140a480cf02de 0x3dc3a840cf822a 0xb3415885470da2 0x27d43ad44eb8e8e) (w 0x1d5c29f85430ebe 0x3ec3a888e90eba 0x140425f875909d6 0x18c427385e11222)) (q (w 0x120417a86370c56 0x1d843ae87530e92 0x4540a2814911a6 0x4410144eb819e) (w 0x20a610387290e57 0xd4c2d4857d0031 0x11f418983d1037a 0x14e429b80cb0902)))) (q (q (q (w 0x21342c688ab07fa 0x175c2ed85df118a 0x1d2c3b08285059e 0x1d3c20e816b0eaa) (w 0x2e404b8753037b 0x21563a480ab0d66 0x20a2440c45d0ea5 0x4542b24897822a)) (q (w 0x215644b88548acb 0x5242f081b50595 0x1d1c15881730d66 0x5143a481710da2) (w 0x225e349811510aa 0x1204489c4270ec1 0x1cfc285874c922b 0x1d8414282cb0a17))) (q (q (w 0x5cc35989150716 0x1d1c15881490ea6 0x5143a481710da2 0x18dc349811510aa) (w 0x15ea44bc0fb112e 0x2654181840f07be 0x8040eb87449287 0x5c410381010e52)) (q (w 0x21540a288970ea2 0x1aca394c693022a 0x5143a981731226 0x1d16349811510aa) (w 0x18dc2f081b5059d 0x1acc440874508fa 0x1ca40b886d102e6 0x52434987530e92))))) (q (q (q (q (w 0x1d1608a8855028a 0x142a440c73f0e99 0x177c45589150716 0x3ec3a382b1059a) (w 0x5cc35987450ea2 0x1d2439481710da2 0x5140a486930ea6 0x1d72285c11510aa)) (q (w 0x33c28547298742 0x4fc285872911a6 0xd5e07a8356819f 0xe8411e84eb0e99) (w 0x4543b0875d0422 0x4fc1ab86d10a16 0x1844d540cf819e 0xac41eb8730847b))) (q (q (w 0x3dc3a386d102f6 0x4fc067875101f6 0x33e285805f022a 0x1d843ae82850479) (w 0x1d3c20e850b1052 0x51405586b30172 0x33e3a48115019e 0x1d4a09fc9510eb1)) (q (w 0x59c3a440cf819e 0x8f405586b2847b 0x142c0678149028a 0xe8439c40cf822a) (w 0x1d240a181490422 0x51c05c80130022 0x8f63ae8115019e 0x25c11e85650379)))) (q (q (q (w 0x1acc05c80110e92 0x45406781470156 0x150c3a840cf8ea6 0xa1456a41158eb6) (w 0x3b42b641bd884e 0x1374102423d81d2 0xf5e0d684bb06af 0x13ae23f86210889)) (q (w 0xaa2285c3411081 0xa9a2b2c2a7048a 0xf7c28b462181f2 0x134101472987d2) (w 0x1ce60d084b88e63 0xa9a3a2c13513ad 0x122c394482983ae 0x215646a887a9083))) (q (q (w 0x81244bc0150409 0x12d2489c2031276 0x1741c349158342 0x249e46289269277) (w 0x13942708361068d 0x23ae475837492b7 0x10c621882df0865 0x652219c6731561)) (q (w 0x15410146738eae 0x14e444184aa93eb 0x3c2074883897e 0x6840fe49f7828a) (w 0x2806072813893f7 0x285611b866b0a49 0xe3c1b9835109f5 0x20bc32d86490c0e))))))) (q (q (q (q (w 0xc0c027838286a3 0x287602783868707 0x23442284a1f8606 0x28fe124822e946f) (w 0x264417283e708a1 0x297e208840d063a 0x2b8245dc8bb059d 0x299622a845307c2)) (q (w 0x9241164a6f8636 0xe1a53ac51d0a2e 0x2a064d0891d923a 0x2684445c88b070d) (w 0x1472551c303132a 0x92428e4aab877e 0x1472124c3bf0a2e 0x2ac61df8249045a))) (q (q (w 0x2a8a560c1ab04dd 0x22ea551c05d0172 0x5ac35f48bb84f2 0xac40b082cc958b) (w 0x26541ef840e95a3 0x2bd426f4adb8606 0x227412d4adf89ca 0x2b8618084ba913b)) (q (w 0x29be1c48a6f0709 0xbba17dc2fb05c9 0xeaa2f9c2d10be6 0x87c12c4ae986ca) (w 0x127451387ec843f 0x222c4f24af58936 0x12e2445c301130a 0xc7c20749858602)))) (q (q (q (w 0x3c25d4afd8652 0x11bc2294b05801a 0x147c43f4b0d81ee 0x2c5e05b826e9623) (w 0x28da58cc3e10789 0x9c258ec2e5077a 0x139258fc2050542 0x23ca590c4e106c2)) (q (w 0x1d9c34a86f30732 0x2c961cc85009647 0x120241fc395107d 0xff2475c39511d6) (w 0x56434b4b278152 0x1b62594c7850dea 0x2cae3b386f901c6 0xdd24e5c0a91395))) (q (w 0x1fe40ca4b2d872a 0x2cc63b88194965f 0x2cce05580570289 0x2cd6100800d03f9) (w 0x1c0c0ca4b3783a2 0x2cee0e881949673 0xb3d8f12 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(2,134706483552362),(13,174),(25,114363101405199),(27,8966104026902922125513),(28,1058448728514674830),(41,8412683683694915084441),(48,1589806406348177440),(49,1058459724436398255),(65,3813882065134267505692918882532686877061300258),(77,827043987806042008848248881170),(97,14564376781),(98,36574286196931021798768688),(99,16926990841650492131713038),(103,12215115830),(132,13577348635934461657136),(136,63169953139549035506647062),(137,212523165492200682788326650029407069528578917757329434),(138,128657491673142),(159,931000429492393648415188647990),(193,103366643761179),(195,14905419600110310195234),(204,161631833489447),(205,161635054714919),(218,819690870134980633),(222,36573585126059736060657689),(241,532377691032703401500782886926),(242,114363102470286),(243,74055672631994579234283722),(271,11437499272096421175334),(273,11289920815357093109778),(285,1058448728716075162),(286,15089733922307694649371),(292,1094498968963571893),(296,134702725243050),(299,1589832797848731696),(365,14794739153262386675778),(375,1468220762757857351),(376,1468229558850879559),(377,1468229559387750471),(378,34156139337730741036646417),(381,8523422700980582056135),(403,1058439931279917086),(407,65289669010057027776749704),(412,127008760471623),(414,12175328519691929477130),(424,13245271208861257801798),(427,8670992143371077992590),(429,134706416484531),(438,8154384215269987958920),(446,3547423),(447,14630518843),(449,968388282987135121),(466,100949475365906288218857546),(475,12470512453668838203410),(489,824246703410585742),(491,8671010157771131052174),(516,15638143153),(517,29319845686869884500394006),(536,14564376728),(537,62476170255734852596722090179832643650),(540,123616354638624696635285538),(564,1026942225773822109),(566,127008090284191),(571,111611974123661),(579,194620672491619),(580,194621209395299),(582,15705358563),(583,16242229475),(584,16242262243),(585,16443400371),(608,29319845722928921377816598),(612,13282196222757367775272),(614,15638249672),(615,15638003880),(629,240188176272891670371462545434),(630,500915750973232424705161973518060919259202),(634,130307833036972),(635,34155991763778151360233489),(645,1058459725644292241),(658,1675403390463148084),(663,134706416484532),(664,1020099166546597742856454406176),(669,15532703509397612847192),(676,1751962934324183098),(683,73450951463264434129682638),(686,1751936541212688394),(687,114363102060686),(688,1094478076094898346),(689,14315123789751604543522),(690,102816485294234),(691,2312442300355490579888528234397714),(692,1823994135250616330),(693,14631256171),(694,1842008533760098314),(695,15089887040847405711394),(696,10551947470165694996494),(697,3449143),(698,3023169),(699,3514655),(700,3547451),(701,8412692695292820635790),(703,1040440377856114857),(704,103916332564659),(705,127007553347729),(707,3318037),(708,3350805),(710,3449113),(711,3514649),(712,3547417),(714,3416349),(715,79169199546399),(719,52780920676407),(720,8707921672962785788108),(721,14499591230488700059682),(722,14794739135668052885538),(723,871575682010008341325995057232),(724,14499591248083033849922),(725,1783488131715776570),(726,133606032556210),(727,3186983),(730,3350823),(731,3186995),(733,1382641371768307722),(734,3350835),(735,2892087),(736,1292586425543950368),(739,3547447),(740,3383611),(743,13872496542762075086873),(744,127558852591791),(746,130307833077932),(752,3547457),(753,3187043),(754,282282369181081207639739269186),(755,1837531327244222522),(756,14647165200672710262850),(757,3187015),(758,14942313105852063088706),(759,15052993570294320398402),(760,3252579),(761,30226318708691662164000839),(762,3318087),(764,454634856505781752285016908601761049657410),(765,1860102650487038022),(767,3285347),(768,299616552525258930575983132742),(770,3481935),(771,3514703),(774,3187027),(776,3318099),(778,127008090284182),(779,3449175),(781,3514711),(784,986391685037899933),(785,3416411),(788,4316799350066922192914),(790,127008761258150),(793,36574286156395326617550880),(794,3579064710499651502097),(796,3579060201952221806617),(797,122408203798455938494070850),(798,133604757094517),(801,8966176092744169619654),(802,2941263),(803,8375664079363223412878),(807,13318999609771288756258),(808,10551893412126692425745),(810,133605830910133),(811,14430126169),(812,100617260548239),(815,133053592027315),(816,36573843362462369485094944),(823,11806208973589243494429),(825,819754099772031030),(826,8043627195683594027164),(830,1053945129088696474),(831,1445717610041311280),(832,34156139261156903793066016),(833,36574286084332234618626073),(834,120410483581133),(835,1544778107864006670),(836,1504311682318065678),(840,118208171557006),(849,8670933601526140756171),(903,1058459725644046478),(916,133605831155925),(917,96768768532622),(920,96768768655505),(924,1044962120431952041),(925,118761685901462),(926,119859251167286),(927,819708463931842614),(930,1967611635298214628990811881299983),(1033,1094495120471548102),(1034,1639370194860736556),(1035,968374535870169230),(1036,299610809205174961963494801433),(1037,1094495670428688586),(1038,12322934001327489499206),(1039,125359158403281),(1040,29319698112917294823981078),(1041,11437526296992653131814),(1042,113813011112078),(1043,127008090284185),(1044,1058449279075868826),(1045,118211527385238),(1046,1040456873416392902),(1047,3383655),(1048,3383583),(1049,2629919),(1050,1445673074652561430),(1051,126451421356128),(1052,1661881594719895584),(1053,10201464921),(1054,36574175493949131160223792),(1055,34156139369260888915304480),(1056,1094503917571219669),(1057,269902968788159846498022473772),(1058,1950094376537817120),(1059,2941215),(1060,1292568830941724704),(1061,103366643826715),(1062,3449209),(1063,3088705),(1064,1445722008624889912),(1065,1026940026280878283),(1066,12654903332112488210463),(1067,10551974489564368805902),(1068,837722313356206107),(1069,119311240405144),(1070,14631256184),(1071,1094503917638443206),(1072,102266998014131),(1073,118761685827727),(1074,12987052816778589241376),(1075,1418669620776599584),(1076,7490080713748104462364),(1077,127008023134361),(1078,1026940026482163865),(1079,119859250970654),(1080,3088671),(1081,1697910392007360544),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,986391685037965469),(1085,12986944725439260139551),(1086,269902968788123804504984715298),(1087,13872496542763753201752),(1088,927841585306673206),(1089,36574175471422335722389542),(1090,36574286196931022469922886),(1091,14631256176),(1092,1089973926376063130),(1093,8523422700980246069390),(1094,126458468450406),(1095,1044962122311065775),(1096,16309330098),(1097,2028448957264014187371642338213922),(1098,3481959),(1099,109413152407694),(1100,1445673074652528654),(1101,19647258394216945615552526),(1102,1697887849535651862),(1103,1058466873409683663),(1104,103914385440826),(1105,1026937277300465809),(1106,932341340871843994),(1107,3023183),(1108,55314591967526261657600136),(1109,3514721),(1110,2892097),(1111,29319845686888028388589600),(1112,1040449725382910154),(1113,120410416455834),(1114,3383607),(1115,36574286084320138514333728),(1116,2629943),(1117,19647073926779507122053142),(1118,1292563332980850710),(1119,1292563883072208918),(1120,2810143),(1121,26599578080272879938953242),(1122,3383639),(1123,86441553801710807428620317),(1124,2547999),(1125,2810191),(1126,117659958689849),(1127,1040432131183337622),(1128,125359158419656),(1129,117659958714422),(1130,2892119),(1131,12214599737),(1132,963869287847886934),(1133,14315123807345938333762),(1134,29319845722916825407553568),(1135,986391133402873998),(1136,1058448728581857446),(1137,1062978718233223343),(1138,932341340804694166),(1139,1094504467595583658),(1140,3383631),(1141,34155733468823776722681870),(1142,29319698112943135964528654),(1143,968388282987126926),(1144,24181431311140196295327758),(1145,24181431293125797785845777),(1146,2941271),(1147,15705260218),(1148,118761685852310),(1149,529900599740840194489595379726),(1150,1044962120432017583),(1151,1040432130981970062),(1152,8929061886975671803965),(1153,13208413754460270542886),(1154,19647110820264355939139598),(1155,121508115734677),(1156,116560246309013),(1157,16309330130),(1158,8486340030308973068315),(1159,977394931881607310),(1160,3481969),(1161,1053944579131490446),(1162,1044962122311000233),(1163,14295900304),(1164,299615645646426784365235789894),(1165,127007553347726),(1166,8634058125027915120782),(1167,716158662750707862),(1168,968361341596418201),(1169,12416630957),(1170,1053962723422486682),(1171,1544801199621603384),(1172,127558852665510),(1173,102816753819802),(1174,986391133470056590),(1175,247613398103517356855681761290),(1176,247607957051759260403119570954),(1177,13872496542212319518776),(1178,13872496542762679066649),(1179,102816283836477),(1180,119309092487317),(1181,936862535235526815),(1182,96720965453179301778620448),(1183,124526259304315772796862496),(1184,83567246254135),(1185,1026938926433222798),(1186,990912328639144095),(1187,66196326350660617758793871),(1188,113810192195734),(1189,129207784259693),(1190,1062978719843836000),(1191,1058466322848465038),(1192,13872496541113814548536),(1193,1508768004556062768),(1194,109413219557518),(1195,1058448728581857422),(1196,1661864000386105376),(1197,1058470171877425322),(1198,711635265403674654),(1199,1026941125658230984),(1200,134706416525492),(1201,19647258430258388293386262),(1202,103915594293390),(1203,96218677321870),(1204,134706416500947),(1205,7711671378445182664856),(1206,788222854663643278),(1207,1693488158186602552),(1208,113647550331341190040584248),(1209,11806699912678475235360),(1210,8929206035155875668169),(1211,35188197744665),(1212,133605495554226),(1213,113810661957786),(1214,972895730905194646),(1215,8080624275417260540046),(1216,1094495120404332698),(1217,3449191),(1218,1044962121573064870),(1219,14430126247),(1220,1026942225639637192),(1221,936862535503962271),(1222,113813010833550),(1223,118211594494102),(1224,120410617782426),(1225,99517681959056),(1226,118211594543254),(1227,101716906582168),(1228,10671480896),(1229,1026942225236984008),(1230,13872496542762007986201),(1231,1693488158186733624),(1232,932356186829086879),(1233,8634067138824441004186),(1234,134156726853683),(1235,1094477526070509718),(1236,1094477526070542490),(1237,12987016787981636993041),(1238,3023201),(1239,1094495120471548054),(1240,129207314784410),(1241,1026938926232289433),(1242,1094498968963555482),(1243,1058466322915647686),(1244,1400655221998616608),(1245,133605831123122),(1246,118211660873787),(1247,26599578134303431016529942),(1248,1292586425544015904),(1249,10551929440923711389721),(1250,1094498968359362743),(1251,127007620407462),(1252,8634067138824709456076),(1253,26296202859679909463449614),(1254,23879015370781403396653070),(1255,986391685037965471),(1256,599233709292125307270466224332),(1257,34155733486843123370377230),(1258,1544788004408262688),(1259,29319698144468883111936022),(1260,87971601760401),(1261,1094477526137757862),(1262,29319698112917294823981070),(1263,127558852665527),(1264,846779546229530781),(1265,68916704768358342830153928),(1266,1040449725517127830),(1267,133055538471123),(1268,1040450275608510671),(1269,129207784661197),(1270,129207784562893),(1271,716156463458951310),(1272,12282306713),(1273,123615875086320927760375818),(1274,932341891634348177),(1275,972895727750733974),(1276,1099011914909311159),(1277,1040428282691272873),(1278,932347937874485393),(1279,986376289995956366),(1280,10551947455322220896270),(1281,1589814654229102662),(1282,29319698112943136233275424),(1283,102815746965565),(1284,1292563883072307222),(1285,13577312604388730871887),(1286,1914091971287842864),(1287,12986944725439193096224),(1288,534854176828936409132123234440),(1289,118208238706833),(1290,1819518578539003955),(1291,1040456873416532166),(1292,1441253589946695712),(1293,824251651682672790),(1294,114363102445713),(1295,118211460325521),(1296,29319845686895725909377038),(1297,133605831123154),(1298,127005942538393),(1299,1044962122311327951),(1300,36574175471427834488602680),(1301,1049448676622385302),(1302,102815746203675),(1303,34156139369260888311283782),(1304,14497276114),(1305,1067478470241165512),(1306,13960339658),(1307,1026941125658214554),(1308,240188175867049786649616834577),(1309,1067482319605629128),(1310,29319845722928921511723030),(1311,134706416238771),(1312,10551929453568162258970),(1313,87421711761553),(1314,289712427268365160154757873716),(1315,13208413754460270772294),(1316,824256049930616982),(1317,120407194837137),(1318,1044962122311065769),(1319,11437373169657520209951),(1320,127558852821191),(1321,15571149026),(1322,73450361081876885873598617),(1323,1089973376687325334),(1324,127008761307302),(1325,1441249191900184608),(1326,1089998115900416150),(1327,8412701704141543784598),(1328,127000640020519),(1329,34155069322960886986653713),(1330,8412701700842472407194),(1331,97020466470163243688255505),(1332,26599578134303431016529945),(1333,127008023134358),(1334,127008023134367),(1335,8412701699742960402574),(1336,1089998115900416159),(1337,34156139369251542462447686),(1338,1094498968359354550),(1339,118761685827751),(1340,118761685827607),(1341,12618009843415447429145),(1342,990912328102273183),(1343,1441253589946597408),(1344,70730204160225930347012238),(1345,986404330831208603),(1346,107296631053273073810243650),(1347,87971601694743),(1348,708168201471936029885886365727),(1349,120960976576587),(1350,10552235715936553009183),(1351,34155991687204313848217632),(1352,118211594076231),(1353,118211594076303),(1354,827009236169709322316370542671),(1355,127008090284215),(1356,6775131978681189966338375249641544),(1357,125359158263965),(1358,2744641),(1359,11806353092076122865689),(1360,708168201471382084932696539167),(1361,1026938926433427615),(1362,8929215044004330766538),(1363,827042477460455760500823244872),(1364,1441249191900151840),(1365,1094498968963571890),(1366,1094504467595583690),(1367,1040450275608436886),(1368,8966135553749580988598),(1369,133605831139541),(1370,133605830860978),(1371,133605830877365),(1372,215511124475943),(1373,1012735900393213761054998544402),(1374,846853145309220565352855535686),(1375,130307833053387),(1376,1040432681274695830),(1377,8929070911221921120426),(1378,8043465016613079097377),(1379,247616118703174372530829410332),(1380,29319698144468883111927833),(1381,827043686533867342118183862342),(1382,62871706699349633019265160),(1383,127008023134391),(1384,11806208973588706598929),(1385,133605361385687),(1386,29319845722916825407619104),(1387,65288783422205408773849233),(1388,8966176069101918019757),(1389,118211795869846),(1390,10551785325735635533849),(1391,1058470170803519662),(1392,1040455773166624934),(1393,127005875388566),(1394,1094478076094898330),(1395,53199119357155448965939336),(1396,121510062260368),(1397,9003105606939157643476),(1398,282282369181081190045405478946),(1399,932332544577454225),(1400,1058466323519676623),(1401,8929215044004330725581),(1402,125908511481958),(1403,1103511116020621519),(1404,127007486197902),(1405,995415378108162204),(1406,128107534688406),(1407,8412701696994047139994),(1408,846849518089030855946956030024),(1409,1062970472500002995),(1410,15503999119),(1411,118211527385231),(1412,123616834470152191827386402),(1413,129207314809039),(1414,120410080534685),(1415,1288114707726852110),(1416,13873054991866326212696),(1417,10551929453568162258958),(1418,1026942225639629000),(1419,101167352037535),(1420,133055739773139),(1421,127006881923177),(1422,8966144560948097646746),(1423,56524034363536096271450254),(1424,129207784546474),(1425,4178636939804741314811721683304474),(1426,13577312602188029493265),(1427,12617969311018801094687),(1428,86871082795041),(1429,7600896314770914394139),(1430,12322934001327489499150),(1431,1089970077414260850),(1432,837768498281513018),(1433,96218006151321),(1434,11812593834),(1435,102816149790893),(1436,810742502202261534),(1437,8412557569709665771688),(1438,6899893027719043416128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456980,get4 s2456980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c259fc7890329 0x25925a0c1a90162 0x21cc29b4b4380ae 0x90c130828a968b) (w 0x122c25d42618382 0x1e2c1768780968f 0x2d2e24584b49693 0x7f25a6c24b0545)) (q (w 0x27625a7c1c50382 0xb9c25d4b5182e6 0x2d5641784a896a7 0xf0a5abc2bf1585) (w 0x74c4894b5987c2 0x13c42704b5b840a 0x51a5afc1d316bb 0x25941534b6180ae))) (q (q (w 0x90c5a64b6383a2 0xe5c1d087b4969b 0x2d9e0d4820496cb 0x2da637584270d59) (w 0x2dae3ed84270d7d 0x21d25b6c8950955 0xbf421a4b6f8742 0x2dbe0b48b6e96e3)) (q (w 0x2dce3b6845d0da5 0x3ec5b0c0b916c1 0x2dde0d4827096eb 0x1d325bcc0fb054d) (w 0x24e40684b7b85da 0x24e6055802301b2 0x256a5bec2bb0545 0x75c272495b83ae)))) (q (q (q (w 0x2e0602b820496ff 0x2e0e24d849d14a5 0x2d625c2c4e711c5 0x6b41014b878892) (w 0x1cc25c5cb051713 0x1340fd4b8d833e 0x1caa5c7c215033e 0xe5423f472b8016)) (q (w 0x2e4e25f84fc9723 0xdca5cac511091d 0x1882465c3fb1196 0x14fc37e46218582) (w 0x81c4224b978e16 0x2e6e07c84509733 0x217a5cec1d30ddd 0x9ba5cfc329063a))) (q (q (w 0x28ac1164ba18396 0xd1c1718aeb0a52 0xc1c5298013002a 0x28ae245830505fe) (w 0x8b45d08b9d1671 0xb941de85170a56 0x4c5298a2b0686 0x122c38182ff002a)) (q (w 0x14ac14783268a57 0xb941a183c28a57 0x14744dd830705fe 0x14ae24587030a56) (w 0xbfc17283bd1445 0x122c381852b1642 0x122c2958b21068e 0x122c559452b860a))))) (q (q (q (q (w 0x14ac55687031476 0xe4c1c784329447 0x2314488867109f6 0x1abc21083fb0c32) (w 0x72c1d683e501ae 0x149c38484cf0a2e 0x4c51d83cb1082 0x1bec52984bd0012)) (q (w 0x1c0437b87031446 0x1be4173848b0a06 0x2ab4273870d060a 0x1084341452b8a56) (w 0x14ae17f852a8d07 0x1bba511c2dd099d 0x122c29584bb035a 0x1bbe1a283848a57))) (q (q (w 0x28ae3bd84210d69 0x1b0251dc325099d 0x1fa2529c41b0842 0x2bae52986cb083a) (w 0x2c863de84270d79 0x9aa5cecaeb0f96 0x106c3c94ba18462 0x8c05980d89747)) (q (w 0x14ae295870a974b 0x2e9e0e481c30405 0x50256ec14b15b9 0x1bfa5d4c1430016) (w 0x165e2cb868f02da 0x10d25d5c08f01b5 0x22ba5d6c3eb011e 0x1752457c2b102ca)))) (q (q (q (w 0x165c59445d583ea 0x294e5298b208b2f 0x2d4250ac5091429 0x2f45bb4b218156) (w 0x29562158a549653 0x2b224bac32312e9 0x62c49c4ac9883a 0x29562388a549273)) (q (w 0x2a020dec16b0379 0x7c427a4a8180ba 0x2a4e0058a9296ef 0x15725d7c1a914ad) (w 0x122c528433b8676 0xd145374a5190be 0x1a341cb86d894df 0x2ece24086fe9763))) (q (q (w 0x1b525dac00b04dd 0x18b4267415f82be 0x2b40a04bb7896a 0x2eee2d881989773) (w 0x2c5a327c64f0991 0xe643d54bbd8352 0x16c2af4bbf8d42 0x200c25f88109783)) (q (w 0x1ffc25f880a9787 0x2f1e3fe8194978b 0x14e25e4c1d71669 0xf8c2064bcb90e6) (w 0x2f3e05a826c979b 0x6525e8c49b0329 0x16942e94bd3844a 0x2f5625f85348ba7)))))) (q (q (q (q (q (w 0x145a57cc05b15f1 0x37c2b64bd7877e 0x3e42294bd981c2 0x2f7647f848e97b7) (w 0x2f4a5efc04d0409 0x441364be1842a 0x9b25f1c22b13b6 0x2f9600881a317a6)) (q (w 0x26225f3cb090bdd 0x2fa62068411063a 0x2fae24683070971 0x13f25dac00d1769) (w 0x168c5dd4bed89ce 0x2fbe0d5826a9777 0x9b413781a517a5 0x2fce17686f897e3))) (q (q (w 0x2f42041c2ed0105 0x2fc25facb4d169e 0x12d425d81cb0026 0xaec15241a5834a) (w 0x2fde3f8819497e3 0x15c45fcc0e30db9 0x11f43f345718272 0x3c45fc4bfb8a7a)) (q (w 0x266e4cd8a3097f3 0x2ff62a0853d0ee9 0x2ffe054809d0d79 0x300607380f10d99) (w 0x1ad4379809f0ed1 0x1acc04f874e9807 0x1f7c0ca4bff97fe 0x1fb63f68194980b)))) (q (q (q (w 0x204a52fc3bf14bd 0x204a18fc31f0652 0x2b4a603c31b0646 0x11444c0831f162a) (w 0x2a412e4c09877e 0x1ca45b884109817 0x2ac456980bd10da 0x2dc655587df0542)) (q (w 0x165c13988490ca1 0x1345da87ab0d42 0x1bfc0d4820500b6 0x1ef42cf89ca981b) (w 0x167e0a680431526 0x1ef452080a91179 0x167c1028197130e 0x29d407c86df029a))) (q (q (w 0x1bfc06e8c0d0ea6 0x147459a82070436 0x145c2a6844e8b3f 0xe3c5428488917b) (w 0x21341b98a4710fe 0x172c1768605112a 0x2dc414c87bd0b9a 0x13843d58331039e)) (q (w 0x1f8c00288bd13d6 0x1e6c2a385450f9a 0x147410d85030fba 0x145c2a580dd0a3e) (w 0x9ba45ec7e50fd2 0x235c0cb8a858162 0x14d42558a5304e6 0x1fa4426898310fe))))) (q (q (q (q (w 0x303625187e5106e 0x77c607c9f11809 0x235c1408283030e 0x291c41786710a6a) (w 0x294c31d863f0912 0x1fa438e87dd0f36 0x14a425188370f0a 0x30343018373071e)) (q (w 0x1eac3de82ed0a3e 0x151400287e50662 0x13f2608c5410fce 0xab41578b09102a) (w 0x19042f888bd0ca6 0xeb4241848908a2 0xe3c6088601110a 0x3034301865d06e6))) (q (q (w 0x1fa438e87dd0662 0x20dc3c285470f9a 0x153428f84a30fca 0x143d587bd05da) (w 0x18062a087e70a8a 0x2a4c329c2050035 0x19c441784a9032e 0x1f9441b87e90a66)) (q (w 0x18041df851f0946 0x15340f384dd0906 0x1f342a287e30a96 0x20562a087e70a8e) (w 0x104c40a8b7109c1 0x18041df84511462 0x152c2a681e70686 0x151c3e685410fce)))) (q (q (q (w 0x28a22a5c5450fc6 0x8b414280bd1522 0x156c43682450d82 0x1f7c22584d90686) (w 0x112e24187e50f0a 0x11bc5f480b901f9 0x28c4225844f08d6 0x227429c444b8fbe)) (q (w 0x25c05e875311ae 0xa3c3ef844b14be 0x20dc2a287e30fd2 0x86c5eb84a30fca) (w 0x151c3e683bf0a36 0x195c2a585410fce 0x1f342a087e7077e 0x97c3a9444b8a8e))) (q (q (w 0x81405281970352 0x1bfc02487370ada 0xde45df80431642 0x171c30385ef06e6) (w 0x291c325864906a2 0xd1426e87ab05da 0x1c743ee879b0662 0x15143f185470f9a)) (q (w 0x120c25187e5106e 0x1f9c28d821b0a2e 0x105c529854b0a82 0x1fa422587bd083e) (w 0x52413988668c03 0x2ac06980d70532 0x3f448481cf0562 0x37401284e30dbe))))))) (q (q (q (q (q (q (w 0x257c2a8846708de 0x1f7c300844f08aa 0x1f8c2a387cd051e 0x146c10d87850a8a) (w 0x104c2a585410fce 0x180622587e914a6 0x65c1398b1711ad 0x225442684a90a72)) (q (w 0xac414c85cd0b96 0x138c36f80fd039e 0x11542a8846f01ba 0x1e143f4828f089e) (w 0x145c24187e5106e 0x15043f3851b0436 0x15143f186010a96 0x172e25185470f9a))) (q (q (w 0xfec1c983d10865 0x181c30d867106e6 0x2214324882f06a2 0xd143d582ed148e) (w 0x120c30085cb0662 0x1fa43ee879b0a2e 0x151c3e685410fce 0x1f9441b85450fc6)) (q (w 0x112c3de854b0946 0x9bc05886c08b97 0x9cc46b85cd850a 0x19c42558539032e) (w 0xfec30c88c5112a 0x1f9441b87850fd2 0xeb422587bd0946 0x303c11646018b96)))) (q (q (q (w 0x156c270824503de 0x18ec1c78a7309ce 0x120c24485190c7e 0x1f8c3f387dd0f36) (w 0x1244f946578fca 0x10045df8b210dfe 0x186c2f7837306f2 0x291c32483510c0e)) (q (w 0x180452984170cae 0xb943d5830905da 0xcc41a18447068a 0x1c743ee879b0fbe) (w 0x15143f187e9051e 0x152c25187e5106e 0xef41d6844b0f7a 0x1f342a087e70b96))) (q (q (w 0xab414c46578a8e 0x14d450a88158a4a 0x52401880d904e6 0x15b4024813906f2) (w 0x7437f823d014a 0x17e43358bbf1642 0xdc41a8863b0bde 0x150438e87dd0f36)) (q (w 0x1f943c285450a8e 0x1fa420f84170826 0x181c325857906fa 0x25c41786710c92) (w 0x84445186a08063 0x1f7c51a838b0a02 0xbb4018840086a3 0x186c32d83510f56))))) (q (q (q (q (w 0x20dc3c28649105e 0xeb43de84a30fca 0x151c3e685cb077a 0x294c32b85410fce) (w 0x3032018c44b0fd2 0x199432e8579102a 0x114c1c780dd09f6 0x15440e7863b0cd2)) (q (w 0x18fc2ff821b09ce 0x122428c84df09ca 0x1e6c17684a70906 0x1e142a287e30fba) (w 0x152c25187e5106e 0x112c3de84170cae 0x15043f380310fd2 0x20921a8c5470f9a))) (q (q (w 0x27ac56f82e500b6 0x152e02d801a882f 0x291c173861b8712 0xd443d584170906) (w 0x1fa414787df0062 0xef43f285450fc6 0x15043f385cb0cae 0x1eaa018c5470f9a)) (q (w 0x180417382ed0c36 0x112c3de86570062 0x2d8c0df8c048063 0xa9c1228201040a) (w 0x15d459242458552 0x58410887ab0596 0x2e3c12286a100b6 0x1e1414e829b0e6e)))) (q (q (q (w 0x235c3f487e5097e 0xaec15f8c050556 0xc43b682c10dbe 0x6fc5c080fe848b) (w 0x8ec4718b35089a 0x146c246873703ae 0x153c25182450a32 0xafc60285530582)) (q (w 0x916018876d0576 0x123c29e894d0fc5 0x128c2a982450fce 0x12a2122c0310eda) (w 0x21344c185350a0a 0x105e28f89a486a3 0x260c29a88230952 0x1f9a225c84d0ae6))) (q (q (w 0x14d441184a9082e 0x21342b9898306a2 0x1fa43f284bf0f0a 0x29021a8c8d70ea6) (w 0x1b7c37f87bd029a 0x1f9c07c80fb1556 0x1f8c2a1853d0f9a 0xa9415180dd03ae)) (q (w 0x1341c387aa882f 0xe2c3de86a105da 0x13f427d88130422 0x1e142a184d30f9a) (w 0xb9c3f487e5097e 0x13841038bec8b97 0x1f9a300c1d7166a 0x12ac25485050b96)))))) (q (q (q (q (q (w 0x104c30088950fc6 0x22d433885390a6a 0x105c10d82590b86 0x12fc3c280310eda) (w 0x235c3a987e90fca 0x19742cd8737048a 0x86c411435186a2 0x75c32582a30b8e)) (q (w 0xd44241848d0952 0x1e14018876d0946 0x1d4c3f487e5097e 0x2c921a8c737048a) (w 0x1eac350859712b2 0x81c02d804d00ae 0x1e140eb8039166a 0x272c1df87bc8957))) (q (q (w 0x1b7c37f859f029a 0x18845bc821b0086 0x1e1415182a7040a 0x1f34251848d0ea6) (w 0x1f8c29e87e70a86 0x1cdc1a881970956 0x1fa425f88d7048a 0x167e018876d0fca)) (q (w 0x1bfc1088a67059d 0x15c3d586a10b2e 0x170e3c2805b009a 0x2b4c52383f70f79) (w 0x86c20984d304b6 0x244420b853909fa 0x20c445a882f109a 0x1e142eb85db0bba)))) (q (q (q (w 0x1f34251848d0ea6 0x81c29e87e70a86 0x12ac3f185c30406 0x1db43f484bf048a) (w 0x1cdc3f288d70062 0x165a122c351032e 0xb3c0a48215125a 0x170c1018207048a)) (q (w 0x30142a187cd0f0a 0x1f8c29e87e70caa 0xd440cb84ab091a 0x1f943f484bf11ae) (w 0x1cdc2cf81d10946 0x1f92122c0310eda 0x30121a8c1a90956 0x19545f181d1038a))) (q (q (w 0x170c3f382050406 0xd443f1848d0a7a 0x17321a8c1a90fca 0x1fa40d4835104e6) (w 0x7545ae43518f0a 0x9141a8873683ab 0x128c3f487e5097e 0xe2018c0310eda)) (q (w 0x9161df8a93130e 0xd4613c81530595 0x19b220bcbe504dd 0x71410b44ab8b7a) (w 0x167e115851a842f 0x265a2dec2ed06ed 0x6c444945c3831e 0x173654c87a68b97))))) (q (q (q (q (w 0x1ef43e58b9d1031 0x67c10146018d7a 0x192e1428a9e8c37 0x195e29c884f0591) (w 0x1404282839b0bc9 0x177442689110a6a 0x109421182c90bb6 0x12242a087688593)) (q (w 0x17b4270863f03ae 0x140427e839b09ce 0x1efc3cb85dd1222 0x1bea2f2c7c50906) (w 0x1cde0a4815b1666 0x2e742f28815859a 0x12fc3de8423084a 0x1a8a40cc7c70f96))) (q (q (w 0x1e9c26f85170796 0xe5427387c90866 0x147c282839d0736 0x244443f850109fa) (w 0x1e5c2ed85dd109a 0x12fc3e284830f7e 0x1a8e3de87cb0f8e 0x195c14286bd102a)) (q (w 0x1f2c3e384bf1032 0x75c31048158f7a 0x15041578aec9033 0x13c44f88bd2909f) (w 0x1da40eb84e10546 0xa0c4668281109e 0x2e742f28737059e 0x1f043df8423084a)))) (q (q (q (w 0x1ef43e284830e32 0x1f2c25f88150556 0x1cdc35e45e58f8e 0x13c45f0473782d6) (w 0x75c2708b350546 0x2334140884f0ed2 0x13dc167869d0506 0xaac2f286a30e6e)) (q (w 0x1f043df87bd102a 0x12fc3e284830e32 0x2ea22f2c7cb0f8e 0x179439946a381ea) (w 0xb2616486568bcb 0x195e1cd84ed08fd 0x205621184250bde 0x122431f86570bd9))) (q (q (w 0x14d421184250a0a 0x213448888ab0a72 0xb2c2ed85dd0bbe 0x15bc14082ad097e) (w 0x1da42a084890c82 0x1ccc3de87371792 0x1794103820b041e 0x1f2c38c87bf0f2e)) (q (w 0x17963c087c70f8a 0x18fe0278955070d 0x11e616784790a71 0x195e2928b090cd9) (w 0x14e429a84230482 0x1a8c36d484f8596 0x5240ad81650df6 0x2332442c2cf10cf)))))))) (q (q (q (q (q (q (q (w 0x221244ec27317c6 0x1e9a2bac4fd0aea 0x13ec505838b0c7e 0x1784426884e917b) (w 0x22f645e86650cba 0x844399869d0e6e 0x1da444e8575040e 0x1ef43c0854509a6)) (q (w 0x1f2c38c87bf097e 0x17962f284850f92 0x1f1a484c7370e65 0x85446c45e58bca) (w 0x1094507492d8426 0x25660d68a58929b 0x6ac5db81890349 0x265e3958ac0834b))) (q (q (w 0x6ac5db81c90396 0x1f0c24189a5911e 0x77c46c49f38bca 0x86c10e8ab50ade) (w 0x12d40cb81a11046 0xb243e484bd098e 0x1c643df87970a82 0x1f2c3e387c30906)) (q (w 0x179424386410e9e 0x233416785d7116a 0x77e3de873713e6 0x65c211821f0a49) (w 0x131c5db85390a6a 0xabc156856f0362 0x176c45a884d03be 0x1c643df82cf0bae)))) (q (q (q (w 0x1f2c3e387c30906 0x23343a787bd0e6e 0x17fc334864113e6 0x208a0efc5e5090e) (w 0xb2c2eb88b50336 0x83c58482ad043a 0x121c32085b503be 0x1f1c2f287190f7e)) (q (w 0x1d3c3de87370f96 0x1da42a289f3119a 0x2c1401c41df8e66 0x22d410d8823032e) (w 0xb3c2a985d70546 0x75c3a788cd09c2 0x1f0c24187c1034a 0x1ef443387cb0bca))) (q (q (w 0x87e3e281df0e66 0x87c1038bc90e65 0x12d210fc1df0f8a 0x121e25e82c9835a) (w 0x69446684d30aea 0x17943e184830f82 0x1f1c10f87bd03be 0x120c24345758e66)) (q (w 0x134c45e85e50f86 0x1f2c38c87bf0a7a 0x81c10f87bd10ce 0x69446682110d3a) (w 0x77c3e385750e66 0x1f0424185e50f86 0x12d45d38bb6834b 0x6960d2878083bf))))) (q (q (q (q (w 0xac41ac8423158d 0xbac1668b910902 0x198c40e85e11156 0x14c428088e90cca) (w 0x1eec1a287a7072a 0x75c19887690a8e 0x1e5c27384e109be 0x1ef439b84bf0f7e)) (q (w 0x9bc05886bc843f 0x12a41398285032e 0x196c2f0882f059e 0x69410f84fd0cca) (w 0x1ef439b87cb097e 0x2142243c9a50f86 0x22744fc88850a3e 0x151429e87690f92))) (q (q (w 0x12fc3de84870f8a 0x1e043e589a50f86 0x207419c8500890f 0x1eec1a287a7072a) (w 0x1da410f85470f86 0x138426f81d70662 0x24442eb88e909ce 0x1ef439b82cf0bba)) (q (w 0x26ec3e4421f8f8a 0xb943dd821b0a7e 0x65c17b86ef04b2 0x12d425989ed00aa) (w 0xe843e187a70d3a 0x12f425f838b072a 0x1f1410f84fd09fe 0x24442eb88b50f82)))) (q (q (q (w 0x1ef439b82cf0bba 0x1a74496863e843f 0xe2c1ca83a10f4e 0x12fc16487c28673) (w 0x195419c8501097a 0x151429e87690f92 0xb3c2ee8911043e 0x1f2c46687bd0e6e)) (q (w 0x87e3c084870e9e 0x1cca164c5470f75 0x16c01c421f843e 0xe544db87a68673) (w 0xabc5dd44878716 0xb3c16682810506 0x121c28086650bc2 0x12fc52384a905ce))) (q (q (w 0x1eec3e4848b0f86 0x1c643df85470a82 0x121e3998737034a 0x13c40e48bd30545) (w 0xb9c47188fd0aa6 0xe5459683770662 0xce40fe80430f4e 0x1ef43e081ab11fe)) (q (w 0x2fd44ed433983ae 0x158425482bf032e 0xce43e1848f097e 0x1f2c243876903ae) (w 0x23a40d282550f7a 0xce639987c5105e 0xe841c380550d39 0x15437744878716)))))) (q (q (q (q (q (w 0xe541d087a70d3a 0x12fc3e144b58716 0x1f2425a848b0a02 0x134e2a385410f76) (w 0x17ac19883450b99 0x131427388db11c6 0x13fc23f846308c2 0x206425a86db0a02)) (q (w 0x123c29f84a30f76 0x1da43df87970f92 0x134e3de87cb09a6 0xe6c2bac3950be5) (w 0x14e428083d5084a 0x1f0c25f8a470a6a 0x244445584d30916 0x176c2ee85df109a))) (q (q (w 0x1f2c4668737059e 0x1efc39983390f7a 0x23a410f8781034a 0x2f8a19cc7c5105e) (w 0x1e9a269c2cf04e6 0x18041c583951782 0x12440d589a70162 0x1e04433821f091a)) (q (w 0x1da426887330f7a 0x12322e6c3390a8a 0x1e9c0d685e59252 0x108c46d85eb154e) (w 0x13a426a84bd098a 0x1e5c27f85010902 0x134424684a30f7e 0x12c425785e489d3)))) (q (q (q (w 0x13a41ca87a7090e 0x1f2c3de84d1091a 0x177c48888ab0e66 0x173446682cf0bba) (w 0x1ef42a2876910ce 0x87c19c88e90f02 0x6ac02a89128673 0xe8434e83950f4e)) (q (w 0x134c46644878e66 0x21f2257c781059e 0xa0c48482cd055e 0x13f41cd84790502) (w 0x122c3e184bf0a02 0x1c643df85410f92 0x196c2eb821f0f02 0x1f2c3de83390ce2))) (q (q (w 0x289435e44798f8a 0x9cc4668285091e 0x1da44338885095e 0x1e043de87cb08f2) (w 0x11e619c85d7043e 0x14c416784871199 0x123419c85d71212 0x11e43e5821f09a2)) (q (w 0x2212243c7bd0f02 0x1e043de8487113a 0x134424883390bae 0x50a10fc21f08f2) (w 0x664254433980a2 0x27d43d34479897e 0x291c25482eb032e 0x66a175c4bf034a))))) (q (q (q (q (w 0x210a243c5630b5e 0x2e2c39944af86b2 0x12ba269c21f040e 0x16d440a44e98846) (w 0x244445584790a72 0x17742ef882f109a 0x173625f85d70bb6 0x158c41785af08f1)) (q (w 0xb2c42782ad0ce2 0x12fc107820b0b9a 0x179640a84808b9b 0x192441788ab0cb6) (w 0x2c242b185af08f2 0x83c10585cd0502 0x13ec274847e88f3 0x244445582eb0a72))) (q (q (w 0x17742ef882f109a 0x1efc3cb85d70bb6 0x22ac2f244e9897e 0x19dc33c8b091222) (w 0x13a4165884f055a 0x1eec25a847904f6 0x1f0c25f85410a8e 0x1c643df879709a6)) (q (w 0x1a741058207034a 0x1cdc3e587c50422 0x1e0410f87330f7a 0x17362a087c889a7) (w 0x12d416445e58916 0x82c10384e90593 0x1cdc3e582110d3a 0x1f0c3c0821f0e66)))) (q (q (q (w 0x1f143de84d30bca 0x12041ca82ee896b 0x17dc40a8a4705d6 0x2c2441789111156) (w 0xab433886770cf2 0x1e5c25a82cb109e 0x81c0d287190f7e 0x1ccc39b82110d3a)) (q (w 0x1f2c25f8781043e 0x134c2f287c30a82 0x11e2175c7c50f7a 0x1504175827b0592) (w 0x1e5c26985e50f86 0x1f140d287190f7e 0x1ccc3de87370f96 0x1da20d2c781043e))) (q (q (w 0x1ccc10381a51792 0x15140d2c7c5043e 0x19545c688d88593 0x2cd40e8853d0f92) (w 0x1ccc10382c90ed2 0x1e0410f82110d3a 0x6b439842c9834a 0x81c164848d05d7)) (q (w 0x87c108869d0e66 0x6960d284d10f02 0x244a10fc3311659 0x6943e342c980b6) (w 0x16c0d48202834b 0x11e62e3825885df 0x138a25ac0ed0ab9 0x84459243418682))))))) (q (q (q (q (q (q (w 0x14744dd83c289a7 0x17960cb825e89d3 0x2e422f9c0430405 0x208a2ffc8310c56) (w 0xe6c5f34601832e 0x20c414b81368c7f 0x16be2d785628d3b 0xe1235ec5450f89)) (q (w 0x21d238cc82515d2 0x3a425a4733872a 0x1cde051855c896b 0x1bea3a7c4890959) (w 0x187c21447bf97fe 0x7d427144298b52 0x72c526461f83da 0x14e41ea85248f83))) (q (q (w 0x6745d048158a6a 0x210e13d86d09033 0x3ca2ddc5bb0445 0x80a079c0010b26) (w 0xb54200459380b6 0x80c00d484f85a2 0x81c021819710a3 0x5fc04285ba90cf)) (q (w 0x21f602d8b888b77 0x9dc442c20d059d 0x2a45048a40913b 0xade2e982b6917b) (w 0x2f7a014c02901ad 0xe444eb45d383ae 0x812466c2e90832 0x178c3a7490980b6)))) (q (q (q (w 0x1a6c1ca86a68bc7 0x2844b1469b96ca 0x84c100474f84f2 0x1aca496c1d11253) (w 0x1ada0dac941036a 0x1aba359c94112ee 0x25de1f98bff0142 0x26ee10a819d0405)) (q (w 0x27021a0c4ef0681 0x20224e0c8c708ba 0x30124f9c53f0a86 0x18aa4fac2bf0576) (w 0x8dc2dd4a0996aa 0x28a61738b1a941f 0x1f8a485c90b0ff1 0x14f43db4a4d8a86))) (q (q (w 0x150c3d94a538f66 0x9ec3494a598f52 0x28342ce4a678d56 0x29ce26d8abe941b) (w 0x1fc2548c53d1019 0x26b45054a998a7a 0x95c5c849ad9722 0x1f3c5634257872a)) (q (w 0x2a9e2738a0c953f 0x2afe23184610bdd 0x2ba63cc85430f3d 0xb2c2f782b30add) (w 0x2c5e2b68abe95db 0x14ca58dc0890c51 0x1d42592c499092a 0x158a3ddc7bb0152))))) (q (q (q (q (w 0x14f43ec4b55856a 0x4aa4f9c9f30faa 0x3c43a34b5d8076 0x2d761628b5c96e3) (w 0x4a25c4c08f01a1 0x2b5a5d0c08f0586 0x104c1f84ad78512 0x2f7e11a85ba9777)) (q (w 0x1a325f0c53d0e15 0x12325f2c16502da 0x23140414be7835e 0x106c29c4bed91d2) (w 0x150c3eb4c0d84f6 0xbb42564c0f900e 0xaf415c8b389823 0x210e42186ea9827))) (q (q (w 0x30563a6827b0f71 0x305e339827b178d 0x306616282c31661 0x1f3c38d87991125) (w 0x306e14580d89127 0xa8c60ec21b04bd 0x30860a786d4983f 0x1d8a611c45d0da9)) (q (w 0x7b40ca4c258a82 0x2cc42a28bf6984f 0x1de42a288089853 0x14f43e24c2b97fa) (w 0x15143d94c2d8f92 0x2f5440547b38ece 0x1dea617c7ff100e 0x30c63b9877717aa)))) (q (q (q (w 0x280622e85c11401 0x30ce3bd85451015 0x30d638385450de5 0x30de40585430fb5) (w 0x1ffc61cc5430fa5 0x1d1c2a2875a9877 0x30fe2a0870a987b 0x1e3a4e0c14f1381)) (q (w 0x1de2620c6c702d6 0x1ada621c53f0a8e 0x1f62622c15b02aa 0x311e621876b0a82) (w 0x31260ad816b0d5d 0x312e35f85470d69 0x313635f853f0d91 0x2002627c7f50329))) (q (q (w 0x2f843834c5185da 0x314e3e8819497c3 0x1e2a62ac4270ef5 0x315435a4c57897e) (w 0x31661a28ade98ab 0x316e40385450eed 0x1ffa62ec00b134d 0x104262fc7730a8a)) (q (w 0x285c20744b18962 0x318e027894298c3 0x1aa2632c2e30869 0x3182633c7b7072e) (w 0xe1a57ac30115ea 0x445db4a3b9476 0x2bd62518af498c3 0x103a634c49d0965)))))) (q (q (q (q (q (w 0x1af43b443018602 0x1d9c2a387a88d7b 0x31b64de877698d7 0x14ba5b9cb730ed5) (w 0x1daa4b0c961179a 0x17343b44bcd81ca 0x1a341d086e698df 0xe2c1c3869a98e3)) (q (w 0x276605b89d898e7 0x25da604c49d1811 0xb0460c497784aa 0x193e24a864e9833) (w 0x2a7a257c497095d 0x2c942194a9f8f32 0x145e24585168867 0xdd20a7c14f1401))) (q (q (w 0xb8c4d14a01872e 0x268e49283c507c2 0x31d634f845d0d19 0x1c1263bc1f10329) (w 0xb9c4a74bf397e6 0x31ee2a0869498f3 0x227c3db4c7d8d52 0x32062a086b498ff)) (q (w 0x151435a4c838d92 0x151c34f4c858d8a 0x18142de4c878d2a 0x322e05b89489913) (w 0x1afa646ca2b0ed1 0x323e37e869f02a2 0x1e5a648c3990b79 0x1084362484f909e)))) (q (q (q (w 0x67447047c58f8a 0x9a6058826891c3 0x1da63b4841b0ed9 0x1db229dc41b0a75) (w 0x2eca5e5c77b1796 0x19e41be88ab0276 0xb9c53c4bb38cf6 0x20660c5881894f3)) (q (w 0x2b8457a81c318c1 0x106c60241c3944e 0x1bca513c8d9178e 0x15045974ae1987e) (w 0x15043b94af59662 0x1f9a61fc803180b 0x1dda630c76d0a82 0x32564068c938a82))) (q (q (w 0x203c3e3841b0fc9 0x32662a0877a992f 0x17343b44c9b9022 0x17366308c9b0836) (w 0x1f1264ec7690ef5 0x32366468c330a8a 0x1db464fc5450fc5 0x328e0ac89aa9943)) (q (w 0x1bd2652c2e7148d 0x1a5a653cc451892 0x5ac35a416982d2 0x1444f74ca98ec6) (w 0xaa45f88b3c93df 0xa614480289957 0x32b63db853f0f51 0x201a54cca990ff1))))) (q (q (q (q (w 0x115c51e4caf8a7a 0x28f622a8453075a 0x6920b4c1690d6d 0x1036209841b081a) (w 0x146a610cc210de9 0x14f43c84cb18776 0x14f43644cb38f1a 0x151c3c14cb58d8a)) (q (w 0x1d9a65cc763196f 0x308c3c14cbb8a82 0x5940ad86cc9847 0x56c37c4c219842) (w 0x11bc2284cbd8efe 0x1e2c0ad8704997f 0x330e123812c9983 0x2212662c46f0dd5))) (q (q (w 0x10c03948858506 0x332608282c6998f 0xc8618e832101ad 0x1ffa5a4cb490efd) (w 0x1a2a665c8030a7a 0x1a5a666c16d02d6 0x58e5f286d502c6 0x2f96381815b0f11)) (q (w 0x29961a28a65136d 0xb22667c1e505c9 0x71459d4cd18352 0x205a669c203040a) (w 0x6a402b8a5701f6 0x149c6584cd5817a 0xb8c1b08aa49963 0x285e6348a1699af)))) (q (q (q (w 0x1efa634c20703f9 0x3ec5d447bf92ee 0x336600684b892ef 0x1aea66dc0af13dd) (w 0x24442694cdd8842 0xbee17d881299bf 0x1dda670c4d30d49 0x134e34a876709a6)) (q (w 0x1a52671c207151d 0x1640a34ce58422 0x126c24f84de99cf 0x364126809499d3) (w 0x80400d4ceb81a6 0x33be359874899db 0x1c1a431c00f10c5 0x205a678c6fd0a86))) (q (q (w 0x32f43d54cf390c6 0x1f8c0ad878c997b 0x33de0ad878299eb 0x33e634f816d0f05) (w 0x1bf267dc16d0d49 0x33d43834cf799ee 0x1bf40a686dc99fb 0x1adc0a586f499ff)) (q (w 0x54c3564d018daa 0x2b1656287829a07 0x34163c6816b0d89 0x5b4683cb210d29) (w 0x20d2684c7631952 0x1f8a1a8c351013a 0x59c3504cfb99f6 0x512666cccd0d82))))))))) (q (q (q (q (q (q (q (q (w 0x33dc3e64d0b8172 0xe5c2e086509a1b 0x33cc08d89f68b83 0x53468149f78176) (w 0x342e0288d0a9a07 0x343e3d483950fad 0x33ca688c2fd1365 0x34143f14cf38202)) (q (w 0x1b740b287cc9a0b 0x53437f4d138f06 0x308661087850dbe 0x4da68ac28f11ed) (w 0x15442ab48bf917e 0xdac55984749a2f 0x2bea68cc5570916 0x2e443eb4afb85ba))) (q (q (w 0x9ec16585df1156 0x1e0c36e87510562 0x33cc2a387a90fb6 0x33ce1bf828f08ae) (w 0x15c4021801d06d9 0x95c31b820706fa 0x1afc3eb8b91097e 0x2fe42e081bd190e)) (q (w 0x1b743e986fd0562 0x151c3d487db0f06 0x28c41f0847519e6 0x345414784571a32) (w 0x8b428c436d86fe 0x2a6c0c9849b0942 0x85c03d457193ee 0x1ee06c81271246)))) (q (q (q (w 0x49e3bf83950f1d 0x1afc643816f1a15 0x95c43a82110036 0x9ec3eb8395097e) (w 0x151c635873d0fb6 0x345c4fb888d1972 0xdfc68a828f08ae 0xe54384421786da)) (q (w 0xa042b14cf38df2 0xa5425a82cb1a37 0xb9c20780970816 0x139c2d08483148e) (w 0x2444107820b09f6 0x18c412b85e1105e 0x2e4425f86370c56 0x1f4c37e87d7072a))) (q (q (w 0x1c6c3d487db0f06 0x115c2a387990f9e 0xdb410b8d1708e6 0x23e210bcd1506fe) (w 0x59436e436d817a 0x85c2a384b58f06 0x15c45f245a186fe 0x1ec06945719536)) (q (w 0xac68589f71056 0x2b1467c8cf7015e 0xdfc2d085710a8e 0x1ee10b8149051e) (w 0x5a666681690f09 0x85e11688611755 0x9ba2b8c5430fe1 0x1fc605a85a18352))))) (q (q (q (q (w 0xb2c139827b0ea2 0x11f431b801b0bc2 0x1f3436e81650562 0x10d42a387db0f06) (w 0xf9c209845715f6 0x2e7c47b486180f6 0x1afc14288750fa6 0x2a6c4368395158a)) (q (w 0x1f6c3c187cd0fae 0x11cc2a387d10f52 0x1ee03d828f10c2 0x1b32430c1b5059d) (w 0x340468186af02ba 0x27de1148b3a91f3 0x185251cc3971471 0x27dc1524ac58e56))) (q (q (w 0x2f44d349f7854e 0x34243794b3b835e 0x2eae3b1876d02b6 0x174267cc0f51241) (w 0x6b425d4d01860e 0x56451c4d03860e 0x34262418ade9473 0x238a685c2071669)) (q (w 0x28c268ac36b06be 0x112a68ec3e107ce 0xfb42cf444b84f6 0x55c32843e187c2) (w 0x345668a801a87db 0x108c21285e115d9 0x2f2c31b820b041e 0x1ddc25f8b9104ae)))) (q (q (q (w 0x1d9c3898457069a 0x5943bd87650ede 0x34643b9876d0da6 0x347423a4aed80f6) (w 0x1d8c13d88f715da 0x2bb603d877b0e8e 0x347e6188241056d 0x83c2f0884d0596)) (q (w 0x95c31b862f0416 0x2eac3bb84bf1722 0x1c4c22b8d170ee6 0x1db447b876f0ece) (w 0x1dec3a3876304f6 0x2bb6576810500f6 0x1e322b8c5710fa1 0x8444824d218a86))) (q (q (w 0xbac3524d23808e 0x178416782070422 0x201c3f18b910c6e 0x9ec22b801b0a86) (w 0x349e0b287e29a4b 0x34942a18d298dca 0x844175869e9a4b 0x1cd42f082cf040e)) (q (w 0xe540b2847f0c6e 0x349436e87d70f9a 0x1cd622b8c3704f6 0x1cd4692cd210f05) (w 0xacc2b1473594b2 0xb3c165820b041e 0x18dc02485e10e6e 0xe545c8840b029e)))))) (q (q (q (q (q (w 0x1b94383880701ca 0x29342a187210fde 0x30846908c3704f6 0x1cd408a4ae995d2) (w 0x1b940b2878c8e6b 0x1b1466d86a49a43 0x95c00d88750422 0x201c25f827b072a)) (q (w 0x150c405878d0ffe 0x224a574cae9149a 0x14e415984250846 0x83c2f0884d0596) (w 0x95c31b862f0416 0x1f3425f827b1722 0x1f6c3c187d30fae 0x2932449cae90dba))) (q (q (w 0x224c68985431a42 0x12345598475069a 0x45422b873514b2 0x1cd668582ce869b) (w 0x224e37381650fc9 0x3474574cd1508e9 0x1f321a6c34d15da 0x21d43624a4d949a)) (q (w 0x21d435f4d0b8ffe 0xe5468585430fa6 0x1acc61b8a4d181e 0x1c32689ca591a22) (w 0x1bc268ec7e902b6 0x862695c75302b6 0x7b408d812500e6 0x218c56289f7040a)))) (q (q (q (w 0x271c19484cb065a 0x2a6c00d81ad1a02 0x15442ab82c10ae2 0x2a6a092c34d15da) (w 0x11cc09285711a26 0x6a092c115069a 0x155e1a384cb91c6 0xd345768473024a)) (q (w 0x56c67841258aa2 0x5243518557149a 0x2bb42398551024a 0xd1c4714557869a) (w 0x2822689c4730aa2 0x34446534a098906 0x2a6c09281490d46 0x11cc2ab87890f0a))) (q (q (w 0x342a092c34d15da 0x150c35f434d872a 0xdac26f45578d8a 0xdae559847506be) (w 0x15344fc8b3b0919 0x1cc223ac12511ee 0x12a4269801b032e 0x95c4178911040e)) (q (w 0x2e4425f862b0c62 0x1ddc24181650ee6 0x1b4c1b5876d1a32 0x1d8c3b3847508ae) (w 0x2f2a1b5c07b0ef6 0x32a43bb8285097e 0xdb468884130d6a 0x2a6c3b68d170ee6))))) (q (q (q (q (w 0x49422b836b08e6 0x1dec3b1877108ea 0x12f441f407b80f6 0x11ce15f8ad886d7) (w 0x1ec23a83e115d1 0x344c00d4125824a 0x1ee23a807b024a 0x496133800b0409)) (q (w 0x1bc2133c00b16cd 0x10021f0cbff0f7e 0x7fc00d44759182 0x134e023813a83ff) (w 0x140427f81e90c9d 0x11c108889a83d3 0x226e45684808f7f 0x230610389970035))) (q (q (w 0x2b6616682cb04e6 0x7143e088e10921 0x2b0413885c317a6 0xd6427f47c18356) (w 0xe6c315865b08fe 0x2ba605e873a86b3 0x24ba576ca9b025d 0x193a1edc3db00fa)) (q (w 0x1f409b41bb8376 0x1aa203ec0990192 0x5ac364816d1642 0x2663c8815b0e16) (w 0x1f9a036c06d025d 0x10443e440998132 0x193e04b80991386 0x5c1d281ad1005)))) (q (q (q (w 0x1b24436801d0f92 0xb9c1be88e90c9e 0x281431b862b012e 0x10c00d84811042) (w 0x1aa43f388eb072a 0xd1440687b714c6 0x37407b8c2b0e16 0x257c65f8b9b0662)) (q (w 0xb7c20980990ff2 0x2cba327c3df05c6 0x1d7c4f88417050e 0x1fe409b8a41012e) (w 0x10cc2c18bc2925f 0xe541ce839b0f6e 0x26ac24086a90716 0x166c418884d0c56))) (q (q (w 0x10ce40880990f46 0x24be1f9892f0861 0xc1c59dcbc3107d 0x1f244a184110f6e) (w 0x4dc0218097125e 0x1fe406e84330272 0x24be3f384130132 0x2f2e15381d70e85)) (q (w 0x139c40683cb125e 0xb044f9855b09e2 0xf7c1f4864f188e 0x2ffe0b8803e925f) (w 0x1c2c07a86a3025a 0xb042ad84f1125e 0xfa43278c4713e6 0x156a1f5c2e307d6))))))) (q (q (q (q (q (q (w 0x3d45e5435b86b6 0x24be0eb89668c9f 0xb043274d138036 0x76c5ba83c48c9f) (w 0x193c4f98cbf0c42 0xd6a327c0f507d6 0xaf415282a703e2 0x7c61f580f50c9e)) (q (w 0x13c4327c52f0ab5 0x2ac3644d17831e 0x21dc0218285028e 0x23ac1ca87911022) (w 0x2642ad87e70a3e 0x4b45ff81289a33 0x1f9c2598b3a97ff 0x26468c84e709b2))) (q (q (w 0xca418e83310826 0x12ce3fc880d05ca 0x204432583951135 0x1fe443686c90fce) (w 0x1e441e28b3b8826 0x1edc40684b30556 0x3dc1a28343197e 0x7c46238c2b161a)) (q (w 0x2c9a0f8c3eb0132 0x200c47e875f1542 0x18ac176837d118a 0x6c2408a050c6e) (w 0xc74194880d072a 0xd141a187b705ca 0x2643fc8c471856 0xd6a259c3310826)))) (q (q (q (w 0x2a8615282a709b6 0x188c1d784590889 0x37409c85990866 0xe1c40680431542) (w 0x2643ec89f3068e 0xb0442983310826 0xc740f8870b0966 0xebe3fc83eb05ca)) (q (w 0xeba219c3c51735 0xfac25984330186 0x1f9c3e481f10e16 0xd1459d87b683e3) (w 0xb046238c2b0686 0x136450b43af8556 0x21d428f88030ab6 0xd143db839510ee))) (q (q (w 0x20442098c471856 0x2ddc1ad44b3901a 0x3e43108aa1054a 0xf1c00589948c47) (w 0x12cc3118347070e 0x21b418e86c9050a 0xfac3fc885305ca 0x20341d788110fce)) (q (w 0x12ce04c81f10f22 0x1aa413d83a110ed 0x4bc5e781750ebe 0x147c2978bad049e) (w 0xd8c21a855b06b6 0xebc25982dd06c2 0x1f9c3c88811101a 0x7c41f584130132))))) (q (q (q (q (w 0x256c2e8848e83e3 0xc741948a350036 0x27cc3fc82e50646 0x12ce4358434875f) (w 0x13bc26f848f0186 0x27cc1e383af05ba 0x30e1f581f117b6 0x200a1d7c2c51a2d)) (q (w 0x1edc1ca88751a02 0x1f9c40889b7050a 0xc8c194880d0d92 0xf1e3fc82e510da) (w 0x156c297818b099d 0x216a311c4ef05ba 0xdbc0e581cd01a2 0x46408f8123165e))) (q (q (w 0x6b425c86230586 0xf1c27789eb091e 0x100c3c883af0e86 0x113c5528453080a) (w 0x7c40618c471856 0x1b22061c09907d6 0x106c21387c919b6 0xee44f582e483e3)) (q (w 0xdbe3fc88d1089e 0x23b21e3c3950fcd 0x12ac11143eb872a 0x152446d44058a4a) (w 0xc8c18e89b68957 0x9ac092826e8c47 0x2df2476c1d7033a 0x26de3fc8b2f17a6)))) (q (q (q (w 0x2f8c2cf824f19a5 0xeb446283fc9543 0xeb42cf4b3b8ce2 0x247648e8388975b) (w 0x2eb2453c8a706e9 0x2f3e1fe8bad8a3e 0x6a09ec4750279 0x75c00d4d1783fa)) (q (w 0x34b649d801a9a33 0xd1a697c05d0035 0x6ac00d435f86be 0x34ce59a801a9a63) (w 0x23ea0dac1b519dd 0xe400d48fb9692 0x114c1be8b0e99df 0x1db433786de961f))) (q (q (w 0x115c23f4d358f0a 0x2740a988ba9a6f 0xd460a983509177 0x1dfa69cc1d70e69) (w 0x27c1fe4d3b982a 0x17dc5804d3d8842 0x24a60e989289a7f 0x11526a0cd390035)) (q (w 0x2c44544d43868a 0x212409c48a98046 0xb3c27c84809093 0x21342eb862b0a72) (w 0x2526a2c59b1062 0x20e427f43ef87de 0x10c44c4839872a 0x22660e8892d0e6a)))))) (q (q (q (q (q (w 0x12e26a3c8310ca1 0x72402186898d12 0x35260d089fb040a 0x11fa6a5c86704b9) (w 0xe542404d4d8742 0x13bc1a188e29a9f 0x354e0d689089aa3 0x4ea6aac5d30431)) (q (w 0x7400b4d4b9a96 0x27dc5c3851a9aaf 0x4e26acc18b0452 0x76c1514d5b97b2) (w 0x357e02181389abb 0x1e0a6b0ca470f15 0x35963c88d638a7e 0x359e20a84190bdd))) (q (q (w 0x149209fc13f0ec1 0x19b41fd83d10a0e 0xe4c1c785ee9ad3 0xe4e0088038871f) (w 0x2b2a6b5c53d0eb5 0xfec16c83b10136 0x151447488c517da 0xbb4240862b0a8e)) (q (w 0xac0348aec8137 0x78411f89308057 0xb3c03e80c9036e 0x83468d40698196) (w 0x6de16682cb0412 0x313a104c0fd08a1 0x92c0fe8b4f03e6 0x20c40c18650847f)))) (q (q (q (w 0x8fc10382cf0bae 0x16c3da827303fa 0x1a9c02b870902ae 0x8940d48cd3009a) (w 0x60e3c787f50b42 0x20340c181d7195d 0x313a0c1c1a9134e 0x9c21d8c2870512)) (q (w 0xb2a0c1c1a90306 0x714395406980d2 0x2bb662781831597 0x29a2657c00b0305) (w 0x203406e8aa1075a 0x10840a9853d1256 0x2ca405b87c70e12 0x1e3c6578039100e))) (q (q (w 0x9943fa880f15da 0xec4363818304c6 0x20d641a82ca8763 0xec40e8823f0545) (w 0x8fe0c1826504c6 0x60c09281a904d6 0x2a4400889da84c7 0x75c4038183047e)) (q (w 0x33fc3c1418384c6 0x1dec13d8762847f 0xec6054874884c7 0x2a463c9814d0dd5) (w 0x2a863eb80f10eed 0x6a576cc450f09 0xc8c1d54c458476 0x311c3778c2a995f))))) (q (q (q (q (w 0x346e44587c899ff 0xeb41738475026d 0x114c227838901ba 0x35be15681869adb) (w 0x1fe404b80a91a35 0x229e45384fe9a37 0x30aa566c35d1599 0x11a417289b10866)) (q (w 0x27541fe44338ff2 0xf0621983c09ae3 0x10c219c3d71005 0x23ac6b9c2e705da) (w 0x204420d87431196 0xd1440687b7072a 0x35d619883ad0132 0xb042ad8b770c41))) (q (q (w 0xb8c57f8d751856 0x1fe454d87e707c6 0xf063e483c10792 0x311c4f982c11795) (w 0x2bfe3fc8a9b08a2 0x2bfa5e5cd730e85 0x25c4df43c18782 0x6bc3e485cd14ae)) (q (w 0x26fa57fc099152e 0x35ce3e485cd0152 0xc1c53b82050e85 0x2bfc3af8d7310c6) (w 0x37404c84e5091e 0x311c22783ad08a6 0x35cc3af4d759856 0x1c2c0618d749aef)))) (q (q (q (w 0x35d6623846f161a 0x30c04c8aff1aed 0x2bfe06e8c4708de 0x26fc3af8097175d) (w 0x123c56f85cd1ae6 0x26461587c915fe 0x114c06e8b0d0e16 0x311c237844f075a)) (q (w 0x81c213883c95ff 0x2f0c10186c9036a 0xdb46888a771022 0x200c3fc803110c6) (w 0x251c1c44d7385fa 0x139c6b9880c928f 0x123c4f5836f09be 0xee41d781d90186))) (q (q (w 0x311c237844f15fe 0x2a3a6b9cc2b1aea 0x81c40687b7078e 0x2cc3c881b5097a) (w 0x2a5c6808ac5128e 0x7646b983070c2a 0x35d457f83b9075e 0x2646158453089e)) (q (w 0x2a5e623846f0186 0x11bc061844d1461 0x21d42198742958b 0xf1c0da87e71022) (w 0xdb44d9880d0d92 0x32fc4f182fd10c6 0x30c04c87f9158a 0xd143db834308de)))))))) (q (q (q (q (q (q (w 0x30e6238c2b152e 0x30c1e082df0789 0x28121e0cc47197e 0x1f9c2e688f11796) (w 0xcc404c880d078e 0x311c61583450f6e 0x37407b870b0f92 0x311c54b80c30782)) (q (w 0xf0610a80708187 0x320c62a828510ed 0x2a5e26d8d328867 0x21ec29680931775) (w 0x6c10a876315ea 0x198c02388ab18fa 0x1d9c1ca84ff114e 0x11bc4af889f0662))) (q (q (w 0x139c1038771188e 0x24e615877709e2 0x300c0ba801d01a5 0xbd44df8c7d012e) (w 0x31bc2e6876302b6 0xeb41ef83b907ca 0x37407b8ae10126 0x1ddc2738207188e)) (q (w 0x4a4035803e8127 0x24c65f83e5025a 0x311c2378c2b09e2 0x1ae17180c30a82) (w 0x6c17385d10ee5 0x18cc50284bd097e 0x28c457085cd02b6 0x1d9c07b8331072a)))) (q (q (q (w 0xfa43b1845112be 0x24e28f83e315ee 0x1ac2ad8c9b0eee 0x1dc4623846f1856) (w 0x1ae63080c30a82 0x62c24784cf1a01 0x138c29781d913d6 0x13bc1a1855b154a)) (q (w 0x1dc423783af05ca 0x1ddc0498c6085eb 0x11bc615855b1936 0x2b7a049c771188e) (w 0x295c0d481af091e 0x26fc04b80a90e8e 0xeb41dc8c6f0b9a 0x2b840ad8a97089e))) (q (q (w 0x311c61580dd01ee 0x194676466398c2 0x136c0968129007e 0x198c65f845307ca) (w 0x1ac04984f10ec6 0x11bc61582f505c6 0x1960618541188e 0x320c04b802301a5)) (q (w 0x31840ad8a69137e 0xf7c1dc8c6f0b9a 0x23aa035cc47075a 0x7c3bb83a9198e) (w 0x1d9c171863518fa 0x56c6158c47113e 0x104c51885cc803f 0x1dc44af8331003e))))) (q (q (q (q (w 0x2b840358c61188e 0x3dc08f81190246 0x11bc60c88a101ba 0x72468b401f988e) (w 0x69c41684b909ba 0x232c17382ed0ee6 0x31843b38777072a 0xcc41a28c6f0b9a)) (q (w 0x32fc22983ad0772 0x311c2378c2b003e 0x15040328c190ee2 0x2cc068401f8186) (w 0x12e464181cd0396 0x1d1c2478351060e 0x764594819f13d6 0x2a942718ae10462))) (q (q (w 0x37407b811f0232 0xb9427789b10686 0xb144508c19003e 0x30ac03282ab0586) (w 0x15043b88c4708de 0x1134271401f8186 0x2f4594841103b2 0xbf464183510e8e)) (q (w 0x1dc46158c471a22 0xf02032c0dd05ba 0x23ac00d8c7d0086 0x56c3bb85cd14c6) (w 0xcc41a2876718c2 0x30ac6238065154a 0x2b8401380dd05be 0x3dc08c81230462)))) (q (q (q (w 0x30ac00f82df075e 0xb0c1558c4708de 0x30c2a08c191142 0x192c456887a804f) (w 0x19664d8c8318aa 0xb743b88d110789 0x226c325406b85be 0x326c62a83951952)) (q (w 0x1ac641877718c2 0x32fc22983450ece 0x30ac15588a1004e 0x30c2a08c4708de) (w 0x3dc5ff4027803e 0x5d41ca84328127 0x4a41a2803f0ece 0x326c6158453025a))) (q (q (w 0x311c0498ae102b6 0x21dc1ca8766807f 0x320c62a8285128e 0xf1403584e305fa) (w 0x326c16f8c2b089a 0x10cc64d4119988e 0x173404b8820823f 0x47c0ba8d1101a2)) (q (w 0xe545318c7d0042 0x227c22787670662 0x56c01f80dd0232 0x93c129809315c2) (w 0x318428f87630a5e 0x1dc4013855b0eee 0xebc16e80c30a82 0x11bc615801f05be)))))) (q (q (q (q (q (w 0xd144124027988e 0x1d9c1038838807f 0x2a942e6889f152e 0x1d8c0ad8d11078a) (w 0xb7c16e877118c2 0x139c623846f003e 0x150461580270eee 0xd4c56340938186)) (q (w 0x31540de80651266 0x15043b2876f1886 0xa1416585db109a 0x19664181531936) (w 0xadc2f0820b059d 0x120426385230c6e 0x1dbc1ca883f023e 0x320c64d82850e26))) (q (q (w 0x28d208cc54118aa 0xd144128aa5160e 0x56c03281190ece 0x4140498c610ec6) (w 0xc2416f8c4708de 0x9c3bb84e7003e 0x9e06185411856 0x10c00d83d70ee5)) (q (w 0xf14475887505fa 0xa1462a816b072a 0x326c63087631906 0x1ddc00f82df00d6) (w 0x1d9c19880f7197e 0x9c5708b0d068a 0x30c2a08c471856 0x2cbc29f8c52803f)))) (q (q (q (w 0x9e404e8904804f 0x1ae1988b8480cb 0x2f244f9409389fe 0x23b456140c3988e) (w 0xe840a786e90582 0x2d3c10a880d0d52 0x75c3f387d9165e 0xd1a08ccc4713e6)) (q (w 0xd6c47f82e300b6 0x7d430f82a3091e 0x46415f8b5f16ae 0x311c4f981d70186) (w 0x81c13d88488187 0x2f24408875f01ba 0x63c15d89b7054e 0x27cc0eb80c30316))) (q (q (w 0x30e3f3815b188e 0x46613d89b91045 0xa8c408875f0436 0x56c0c782bb136e) (w 0x804103892f0fce 0x10c01c819703ae 0x47e62389f30186 0x6545af8bdd16ad)) (q (w 0x30c021892f023e 0x311c4f981d70ff2 0x123c02b88fe8187 0x47e0eb8b5f16ae) (w 0x311c4f98057125d 0x311c08f80268247 0x2f0c41e411f93e6 0x9ec0f885d3035a))))) (q (q (q (q (w 0x1d7c103821909ce 0x2f24406855b1022 0x63c15d8251136e 0x30c3858123023e) (w 0x1f9c4f98c4703ae 0xb0407a82a68187 0x3594061801a823f 0x48e5e4801a8187)) (q (w 0xd7a096cbc30a01 0x1384471848f1aa6 0x311c2a8801b03ae 0x1b72061c0c313e6) (w 0x55c0b086fd023e 0x1a7c5908d0c829f 0x75c061853f029e 0x53e6b28c4713e6))) (q (q (w 0x1544fd848f12b5 0x7c649781d7042a 0x24e1cc809306e9 0x2f246a481f91aa9) (w 0x238c27284f1091e 0x14c44748b2d0662 0x53c6b281d7072a 0x1f343eb8c4713e6)) (q (w 0x10c061853f0fb6 0x94602d8cac8463 0xafc01342318462 0x1682013cc470576) (w 0x98408c8751024a 0x65c01382a30436 0x75c118892f0072 0x311c4f9814f1aca)))) (w 0x53e061853f0fb6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(2,134706483552362),(13,174),(15,16241868957),(19,133055538241704),(20,65288746528713412862705809),(21,4624854908588223342843527471177865),(24,843872),(25,114363101405199),(27,8966104026902922125513),(28,1058448728514674830),(31,1058466322848489614),(41,8412683683694915084441),(48,1589806406348177440),(49,1058459724436398255),(50,19647073926776208520060942),(52,239478555724302879372056982676053456799775627191435274),(53,1058448728514207819),(54,544756790596415182150296567953),(61,1094496220117393614),(62,708186330525489717430808944659),(65,3813882065134531181969828853543102339344777250),(73,61151262712802092014561812261497872398),(76,16241279009),(77,155185875094005305429377127046689518272544),(97,16242131058),(98,36574286196931021798768688),(99,16926990841650492131713038),(103,12215115830),(121,222849156487367541195838472202),(132,13577348635934461657136),(136,63169953139549035506647062),(137,212523165492200682788326650029407069528578917757329434),(138,128657491673142),(140,36572404367797585294180384),(143,102815747006621),(145,15772115120),(146,824257149844930711),(147,113256207884352),(150,111230104664568153537904688),(158,26297162157915291007500302),(159,113647513365766309310562358),(167,1089990968336392240),(175,702614872478982169),(177,85771571437601),(180,10201727009),(193,102816619552880),(195,14905419600110310195234),(204,161631833489447),(205,161635054714919),(210,1753174),(218,12215058489),(219,7870367244415686452791706793541649),(221,297137347494716231541116469282),(222,4464548965583463874585),(225,127008761372879),(234,129207784399021),(239,1040455770481934478),(241,532377691032703401500782886926),(242,114363102470286),(243,74055672631994579234283722),(244,500915584819723041118006952914951292125218),(248,73148683038287243408384145),(255,96768433111182),(260,8117553796211801309340),(267,534846318737317434148089176200),(271,12323339334091253866510),(273,11289920815357093109778),(285,1058448728716075162),(286,15089733922307694649371),(287,981871590655082529),(290,8966176086146227331247),(292,1094498968963571893),(296,1089990968336310350),(299,34155991763780352463994912),(304,12416606375),(305,102258474164279),(307,100617059385495),(308,828762948696850585),(347,247606446115881701997610811420),(356,1053956124741853350),(365,14794739153262386675778),(373,127005405601937),(375,113811735838895),(376,1468229558850879559),(377,1468229559387750471),(381,601708682971479263127449272524),(384,1040450275608486038),(399,1094502817254269129),(400,7416487435122425118868),(403,1058439931279917086),(407,65289669010057027776749704),(412,788217906391629969),(413,117571983916580067761995794),(414,12175328519691929477130),(416,129206509478058),(422,38884584207287975284874406033340432416),(424,2398346975798534291481),(427,8670992143371077992590),(428,15200626076826045120544),(431,121510666289355),(437,70424098443154899761487904),(438,118761685852343),(439,599234011744941140361359196274),(446,3547423),(447,14630518843),(449,968388282987135121),(455,123314603015258981840576578),(457,1058448728514551950),(466,100949475365906288218857546),(472,819702965232459799),(475,12470512453668838203410),(483,1089933789570408527),(489,824246703410585742),(491,8671010157771131052174),(493,2028471240184721324206693776793610),(496,963870386419859479),(501,34155733468823776454246414),(502,10551893430268634284049),(503,121508115742869),(514,35365286459710967164330002),(516,15638143153),(517,29319845686869884500394006),(518,945838393240854617),(523,8412557571909225906326),(532,2434136767347830231678982132613144),(536,14564376728),(540,123616354638624696635285538),(549,1042418959786412277015595376678),(564,1026942225773822109),(566,127008090284191),(569,1094503914618151085),(570,1292580927314640918),(571,111611974123661),(572,1950089428668399654),(579,30831297983199158429081634),(580,194621209395299),(582,15705358563),(583,16242229475),(584,16242262243),(585,16443400371),(597,2312457168331085211591417321242682),(599,32947139713123221101887532),(600,8523418197380820164758),(601,8523373161384681029832),(602,981870487184031777),(608,29319845722928921377816598),(612,13282196222757367775272),(613,129758144315579),(614,15638249672),(615,15638003880),(617,10551893412126692392977),(628,1094498968896454834),(629,240188176272891670371462545434),(630,500915750973232424705161973518060919259202),(634,130307833036972),(635,34155991763778151360233489),(645,1058459725644292241),(651,1099011915513651410),(658,1675403390463148084),(661,1058472916629209118),(663,134706416484532),(664,1020099166546597742856454406176),(669,127243907148985244444270679),(676,1751962934324183098),(677,1695887),(683,128657491427352),(686,1751936541212688394),(687,114363102060686),(688,1094478076094898346),(689,14315123789751604543522),(690,102816485294234),(691,2312442300355490579888528234397714),(692,1823994135250616330),(693,14631256171),(694,1842008533760098314),(695,15089887040847405711394),(696,15705350362),(697,3449143),(698,2292159902540120177943358770577479),(699,3514655),(700,3547451),(701,8412692695292820635790),(703,1040440377856114857),(704,103916332564659),(705,127007553347729),(707,3318037),(708,3350805),(710,3449113),(711,3514649),(712,3547417),(713,113811266068646),(714,3416349),(715,10604380193),(719,1099011913835569335),(720,101167352111254),(721,14499591230488700059682),(722,14794739135668052885538),(723,871575682010008341325995057232),(724,14499591248083033849922),(725,1783488131715776570),(726,133606032556210),(727,10884029392041627942946),(730,3350823),(731,3186995),(733,34456821090472030252523530),(734,12322888959833724805134),(735,2892087),(736,29319845682366284873023505),(737,12416557208),(739,3547447),(740,3383611),(741,3427974836415235819003942357270562),(742,133055269781593),(743,13872496542762075086873),(744,127558852591791),(745,1058448728514674833),(746,130307833077937),(752,3547457),(753,117581244339748101828427814),(754,1396207697397170198),(755,1837531327244222522),(756,14647165200672710262850),(757,3187015),(758,14942313105852063088706),(759,15052993570294320398402),(760,3252579),(761,96768768655375),(762,3318087),(764,454634856505781752285016908601761049657410),(765,1860102650487038022),(767,10588940058399664103456),(768,11437733493362508881970),(770,3481935),(771,3514703),(774,3187027),(776,3318099),(778,127008090284182),(779,3449175),(781,96768768680078),(783,129206173704365),(784,120409073991837),(785,1058466323519627465),(788,4316799350066922192914),(790,127008761258150),(793,36574286156395326617550880),(794,3579064710499651502097),(796,3579060201952221806617),(797,122408203798455938494070850),(798,133604757094517),(799,153824247165813226898073070772647151149090),(801,8966176092744169619654),(802,2941263),(803,8375664079363223412878),(805,11806461196059701379097),(807,8929287102147990094004),(808,10551893412126692425745),(809,11409866894),(810,133605830910133),(811,2373324208112046637570627813646370),(812,100617260548239),(815,133053592027315),(816,36573843362462369485094944),(823,11806208973589243494429),(825,819754099772031030),(826,8043627195683594027164),(830,1053945129088696474),(831,1445717610041311280),(832,34156139261156903793066016),(833,4464634531228745654297),(834,120410483581133),(835,1544778107864006670),(836,100953866267494516076961806),(840,118208171557006),(845,113259362132049),(846,15237276345301798739990),(849,102815075917981),(857,10201014327),(862,128657223270486),(887,1058466322915647630),(903,1058459725644046478),(908,995409330659524750),(916,133605831155925),(917,11812593815),(920,96768768655505),(921,299615645461932311582263738393),(922,11806704430571753766944),(923,117570471175457090184601610),(924,1044962120431952041),(925,118761685901462),(926,119859251167286),(927,819708463931842614),(930,1967611635298214628990811881299983),(935,26296534923593984359268377),(948,963872582959571002),(985,128656686399566),(989,8043744286519219970071),(991,279798327561780294207553060881),(992,599232802892764369244948463766),(994,8634040080387332194393),(1014,1035926881885814886),(1016,968375087236767897),(1033,1094495120471548102),(1034,113652751966364216383176756),(1035,968374535870169230),(1036,8929061902373466005673),(1037,1094495670428688586),(1038,12322934001327489499206),(1039,125359158403281),(1040,29319698112917294823981078),(1041,11437526296992653131814),(1042,113813011112078),(1043,127008090284185),(1044,1058449279075868826),(1045,118211527385238),(1047,3383655),(1048,3383583),(1049,2629919),(1050,19647258430245742634549270),(1051,126451421356128),(1053,10201464921),(1055,34156139369260888915304480),(1056,1094503917571219669),(1057,819740898450939932),(1058,1950094376537817120),(1059,2941215),(1060,19647110820264355939172366),(1061,103366643826715),(1062,3449209),(1063,188030850195478),(1064,11812520078),(1065,1026940026280878283),(1066,12654903332112488210463),(1067,10551974489564368805902),(1068,837722313356206107),(1069,119311240405144),(1070,14631256184),(1071,1094503917638443206),(1072,11806735945873540644896),(1073,14497276047),(1074,12987052816778589241376),(1075,3288653839),(1076,7490080713748104462364),(1077,127008023134361),(1078,1026940026482163865),(1079,119859250970654),(1080,3088671),(1081,1697910392007360544),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,986391685037965469),(1085,12986944725439260139551),(1086,127007485984943),(1087,13872496542763753201752),(1088,927841585306673206),(1089,36574175471422335722389542),(1090,11806461178465904492561),(1091,14631256176),(1092,1089973926376063130),(1093,8523422700980246069390),(1094,126458468450406),(1095,1044962122311065775),(1096,16309330098),(1097,85769423691809),(1098,3481959),(1099,109413152407694),(1100,3793243927188003799253202512371734),(1101,1445708812606111776),(1102,11806208971389213605905),(1103,1058466873409683663),(1104,103914385440826),(1105,1026937277300465809),(1106,932341340871843994),(1107,34156139261164601313984526),(1108,824251651280019604),(1109,3514721),(1110,2892097),(1111,29319845686888028321480733),(1112,1040449725382910154),(1113,120410416455834),(1114,3383607),(1115,36574286084320138514333728),(1116,2629943),(1117,2398324453952576544793),(1118,26296202859679909463449626),(1119,16926990787607296603275286),(1120,127005942538289),(1121,26599578080272879938953242),(1122,3383639),(1123,86441553801710807428620317),(1124,2547999),(1125,26599578134329822517215302),(1126,3579060206902842753046),(1127,1040432131183337622),(1128,125359158419656),(1129,117659958714422),(1130,2892119),(1131,12214599737),(1132,963869287847886934),(1133,14315123807345938333762),(1134,29319845722916825407553568),(1135,986391133402873998),(1136,8670811988390934077609),(1137,1062978718233223343),(1138,932341340804694166),(1139,1094504467595583658),(1140,3383631),(1141,34155733468823776722681870),(1142,8670811988941159653545),(1143,968388282987126926),(1144,24181431311140196295327758),(1145,24181431293125797785845777),(1146,2941271),(1147,15705260218),(1148,86871888822305),(1149,569517103203079228234748051470),(1150,1044962120432017583),(1151,1040432130981970062),(1152,8929061886975671803965),(1153,13208413754460270542886),(1154,19647110820264355939139598),(1155,121508115734677),(1156,113811198918822),(1157,15369650290),(1158,8486340030308973068315),(1159,977394931881607310),(1160,3481969),(1161,1053944579131490446),(1162,1044962122311000233),(1163,14295900304),(1164,299615645646426784365235789894),(1165,127007553347726),(1166,1053962173465280654),(1167,716158662750707862),(1168,968361341596418201),(1169,12416630957),(1170,1053962723422486682),(1171,1544801199621603384),(1172,1058442131310518414),(1173,102816753819802),(1174,842269349196734606),(1175,1058448728514699406),(1176,247607957051759260403119570954),(1177,13872496542212319518776),(1178,13872496542762679066649),(1179,102816283836477),(1180,6789163015433742418073),(1181,936862535235526815),(1182,96720965453179301778620448),(1183,124526259304315772796862496),(1184,83567246254135),(1185,1026938926433222798),(1186,990912328639144095),(1188,113810192195734),(1189,129207784259693),(1190,12987052816778052313120),(1191,1058466322848465038),(1192,13872496541113814548536),(1193,1508768004556062768),(1194,109413219557518),(1195,1058448728581857422),(1196,127008761307311),(1197,8670987648019868377263),(1198,711635265403674654),(1199,1026941125658230984),(1200,1103514964042612886),(1201,19647258430258388293386262),(1202,103915594293390),(1203,96218677321870),(1204,134706416500947),(1205,7711671378445182664856),(1206,788222854663643278),(1207,1693488158186602552),(1208,113647550331341190040584248),(1209,11806699912678475235360),(1210,1089990971021205705),(1211,120409073909919),(1212,133605495554226),(1213,113810661957786),(1214,972895730905194646),(1215,8080624275417260540046),(1216,1094495120404332698),(1217,3449191),(1218,1044962121573064870),(1219,14430126247),(1220,1026942225639637192),(1221,936862535503962271),(1222,113813010833550),(1223,118211594494102),(1224,120410617782426),(1225,99517681959056),(1226,118211594543254),(1227,1040432681274704047),(1228,10671480896),(1229,8412710711890890293448),(1230,13872496542762007986201),(1231,1693488158186733624),(1232,932356186829086879),(1233,8929278094399113904282),(1234,127008761110703),(1235,1094477526070509718),(1236,1094477526070542490),(1237,12987016787981636993041),(1238,34156139369260889183739936),(1239,1094495120471548054),(1240,129207314784410),(1241,1026938926232289433),(1242,1094498968963555482),(1245,824254950418817166),(1246,118211660873787),(1247,26599578134303431016529942),(1248,29319808829440772280672285),(1249,10551929440923711389721),(1250,1094498968359362743),(1251,127007620407462),(1252,8634067138824709456076),(1253,26296202859679909463449614),(1254,23879015370781403396653070),(1255,986391685037965471),(1256,599233709292125307270466224332),(1257,34155733486843123370377230),(1258,1544788004408262688),(1259,29319698144468883111936022),(1260,100616052662417),(1261,1094477526137757862),(1262,29319698112917294823981070),(1263,127558852665527),(1264,846779546229530781),(1265,68916704768358342830153928),(1266,1040449725517127830),(1267,133055538471123),(1268,1040450275608510671),(1269,129207784661197),(1270,129207784562893),(1271,788217356233130129),(1272,12282306713),(1273,16242262234),(1274,103916399558752),(1275,73450656103665879947215002),(1276,1099011914909311159),(1277,1040428282691272873),(1278,932347937874485393),(1279,986376289995956366),(1280,12322861933837510909966),(1281,1589814654229102662),(1282,29319698112943136233275424),(1283,102815746965565),(1284,1589895470011703334),(1285,13577312604388730871887),(1286,1292595222710714416),(1287,35365286378646173804355594),(1288,534854176828936409132123234440),(1289,118208238706833),(1290,222109201236019),(1291,127008761389254),(1292,1441253589946695712),(1293,824251651682672790),(1294,114363102445713),(1295,118211460325521),(1296,29319845686895725909377038),(1297,15638044840),(1298,127005942538393),(1299,963869287847886937),(1300,127004733939783),(1301,837753099548024890),(1302,102815746203675),(1303,34156139369260888311283782),(1304,14497276114),(1305,1067478470241165512),(1306,13960339658),(1307,1026941125658214554),(1308,3579082724901046706193),(1309,1049452525919731854),(1310,542278793642921171429886263318),(1311,134706416238771),(1312,10551929453568162258970),(1313,87421711761553),(1314,289712427268365160154757873716),(1315,13208413754460270772294),(1316,824256049930616982),(1317,120407194837137),(1318,15705260128),(1319,11437373169657520209951),(1320,133606435258599),(1321,133056612122702),(1322,1094492921246490777),(1323,1089973376687325334),(1324,128657491869774),(1325,1441249191900184608),(1326,1089998115900416150),(1327,8966144560948835467414),(1328,127000640020519),(1329,34155069322960886986653713),(1330,71032804604059206840533146),(1331,819734301381173264),(1333,127008023134358),(1334,127008023134367),(1335,8670996655768945770638),(1336,1089998115900416159),(1337,130305953980587),(1338,1094498968359354550),(1339,118761685827751),(1340,118761684787223),(1341,12618009843415447429145),(1342,990912328102273183),(1343,1441253589946597408),(1344,8634058125027579388063),(1345,986404330831208603),(1346,101167352037529),(1347,87971601694743),(1348,708168201471936029885886365727),(1349,120960976576587),(1350,10552235715936553009183),(1351,34155991687204313848217632),(1352,85769960300575),(1353,14430126223),(1354,827009236169709322316370542671),(1356,16242262245),(1357,125359158263965),(1358,2744641),(1359,65889888668765151050661916),(1360,981886980864598043),(1361,1026938926433427615),(1362,8929215044004330766538),(1363,1292663392767180848),(1364,1441249191900151840),(1365,1094498968963571890),(1366,1094504467595583690),(1367,1040450275608436886),(1368,8966135553749580988598),(1369,133605831139541),(1370,133605830860978),(1371,133605830877365),(1372,215511124475943),(1373,1012735900393213761054998544402),(1374,846853145309220565352855535686),(1375,123314123386407213708361757),(1376,1040432681274695830),(1377,8929070911221921120426),(1379,247616118703174372530829410332),(1380,3579060207452397232153),(1381,101716571005079),(1382,7564079388915934544008),(1383,127008023134391),(1384,11806208973588706598929),(1385,133605361385687),(1386,29319845722916825407619104),(1387,65288746528717261354746001),(1388,11806956639297712128032),(1389,118211795869846),(1390,10551785325185745502233),(1392,133053390503966),(1393,127005875388566),(1394,1094478076094898330),(1395,53199119357155448965939336),(1396,118761685901495),(1397,10201276503),(1398,83567178948639),(1399,932332544577454225),(1400,1058466323519676623),(1401,8929215044004330725581),(1402,1089973376486047912),(1404,127007486197935),(1405,121510666248348),(1406,128107534688406),(1408,846849518089030855946956030024),(1409,1062970472500002995),(1410,15503999119),(1412,123616834470152191827386402),(1413,129207314809039),(1414,120410080534685),(1415,130874337527075411580936206),(1416,13873054991866326212696),(1417,10551929453568162258958),(1418,1026942225639629000),(1419,2028481148842970340611067096481802),(1420,133055739773139),(1421,4316911943906366947368),(1422,8966144560948097646746),(1423,56524034363536096271450254),(1424,10671562897),(1425,4178636939804741314811721683304474),(1426,206716307021912),(1427,12617969311018801094687),(1428,118209782366383),(1429,7600896314770914394139),(1430,12322934001327489499150),(1431,1089970077414260850),(1432,837768498281513018),(1433,96218006151321),(1434,11812593834),(1435,102816149790893),(1436,810742502202261534),(1437,1697973063901700118),(1438,6899893027719043416128),(1439,98967590600768),(1440,100617260753049),(1441,103915594293407),(1442,36574286124867380446691360),(1443,1094503917571063974),(1444,1035945575864393792),(1445,1094503917638443174),(1446,102816753819818),(1447,101716571013289),(1448,87421443293329),(1449,127008760971335),(1450,960671696029296936800586317853),(1451,8929066404873380405418),(1452,121510666354899),(1453,837765749569536142),(1454,8117346603139205382289),(1455,129207784300717),(1456,118209245339802),(1457,842269349196808334),(1458,113256207884305),(1459,100617059385486),(1460,702645111263797276),(1461,981868288160776281),(1462,1914087023149891622),(1463,36574175471427282584936465),(1464,6863008500583537827867),(1465,981886983817895994),(1466,986406528444915871),(1467,130307833036971),(1468,986391685037899935),(1469,7600878270131204579382),(1470,102816485359786),(1471,1058470170803527855),(1472,96218677297311),(1473,1892581),(1475,121510397894811),(1476,55617266144289887205113992),(1477,127008761053359),(1478,96768768680081),(1479,96218677321873),(1480,12987016787981905813536),(1481,13577348635934797389872),(1482,134705611301043),(1483,133055537987614),(1484,1950155949793017888),(1485,990912328639144093),(1486,14362542169),(1487,1094503917571219657),(1488,8117382631936224346265),(1489,53332287348800),(1490,7969961814928823419033),(1491,128104850071694),(1492,10738720922),(1493,12482723873),(1494,1094477526070108243),(1495,1089973376687399062),(1496,7600761199081552486428),(1497,113947088066166841755746318),(1498,12349530255),(1499,127008760987814),(1500,824246703410593945),(1502,101167352111263),(1503,927820695659610193),(1504,114363102257303),(1505,1089997561312190569),(1506,1053968764226060393),(1507,98967590600824),(1508,129205167063215),(1510,8043618117555973234715),(1511,846824436014648203379881992214),(1512,124806650757288),(1513,8412557571359201657000),(1514,13872496542763753201720),(1515,1099011914909573335),(1516,15089733908563597959195),(1517,990912328102273181),(1519,34456821103986127669518346),(1520,133056611729438),(1521,133603213639863),(1522,125904685375521),(1523,128658095661223),(1524,8412710711340798935190),(1525,1053969871388991654),(1526,562165413741641321675455296180960576946210),(1527,1040432681274720431),(1528,102816485359770),(1529,8486430102296889712670),(1530,8375664084311025746090),(1531,1053941280395296874),(1532,981870484633411611),(1533,12987597757831394820128),(1534,15704998003),(1536,711654509138894875),(1538,126456320385126),(1539,1094495120404390089),(1540,1094502817254269082),(1541,11437373169657520111647),(1542,113643491624268673533354039),(1543,15705260144),(1544,13208332681419566997542),(1545,6973711525362110013470),(1546,927841584031473721),(1547,6715425585332478287929),(1548,103915124400186),(1549,534845109737661303627906728072),(1550,1396214294466838550),(1551,93698687838172068329078806),(1552,10604478497),(1553,981870487184056384),(1554,12483190848),(1555,1026919682966642856),(1556,1053944579467083944),(1557,16242262202),(1558,133056612188246),(1559,13873005512194010202168),(1560,13872987473606244515896),(1561,15704998008),(1562,128655343992862),(1563,15705260152),(1564,126458467803238),(1565,128658297274470),(1566,128655344189494),(1567,133056343523430),(1568,83570400698401),(1570,129205167079578),(1571,16242131130),(1572,711652310518341665),(1573,119859250921496),(1574,133055537938456),(1575,98967590600816),(1576,1035889492785487943),(1577,981883686357368922),(1578,837753100084912186),(1579,1035894442332856384),(1580,8670987648569691291822),(1581,15704998000),(1582,1094477526070509711),(1583,128658297012326),(1584,16241868896),(1585,1026938926433222801),(1586,119310770569368),(1587,8929151952371149709393),(1588,96218677297201),(1589,119860593377358),(1590,118211661480048),(1592,702640713217220636),(1593,891791900586811473),(1594,8043483056850581823504),(1595,1067478468093370536),(1596,1058466322848006215),(1597,102264246001680),(1599,73148683047312037197529166),(1600,102264782872600),(1602,128655343943704),(1603,119859250855952),(1604,15680196381248863199246),(1605,113811735707807),(1606,1053959973032362073),(1607,8043492068451037167649),(1608,100949475365900790123339790),(1609,12483190896),(1610,16241868912),(1611,14362214489),(1612,12483231859),(1613,16241868920),(1614,117660227149882),(1615,15704260667),(1616,15704997984),(1617,12987016787981636984849),(1618,13208765039629923311714),(1619,86871619936289),(1620,837753100084658209),(1621,6899884020519587233856),(1623,119311039037584),(1624,133605092925618),(1625,16242262080),(1626,133056611680280),(1627,14630256699),(1628,14631256128),(1629,113262180851790),(1630,113260301500449),(1631,120410617389210),(1632,1035914782559707169),(1633,66497856869826268782346380),(1634,121510732693532),(1636,851282596235411485),(1637,133056612319334),(1638,83572547919905),(1639,8412670175095660576910),(1640,1053956124741918895),(1641,68915671633582329186009230),(1642,8929210538203599462559),(1643,8929291605748087439565),(1644,127558852591759),(1645,968370137823649937),(1646,7600743172038122463310),(1647,15680241426590918516753),(1648,911194596387658596399815712833),(1649,53499136950526345413591072),(1650,6862837375893064073265),(1651,113810125045910),(1652,15772459210),(1653,65289816399338940839149704),(1654,11812552846),(1655,129205166981262),(1656,128657491476510),(1657,927828391167139870),(1658,128649974259743),(1659,981871586695659553),(1660,968376734893449369),(1661,1053921484755968033),(1662,128653464518689),(1663,1089985472926007438),(1664,127558852731055),(1665,127008761372847),(1666,128653061865505),(1667,837756952133451792),(1668,1058456975590146147),(1669,38884584207287975284874406033407541280),(1670,119857371365409),(1671,981897974974726225),(1672,1026938926232314009),(1673,129205167005838),(1674,129207449002171),(1675,11812552870),(1676,15772115115),(1677,599232802117798418224710410263),(1678,86869472190497),(1679,511822898926746058105587992600947309428764),(1680,1053928081825996833),(1681,279798327561762279809043578897),(1682,15705260096),(1683,1053900591283314717),(1684,1053928081825734689),(1685,819741997962543137),(1686,114363102445727),(1687,13892837519),(1688,15503646887),(1689,1441962),(1690,11806753962473153822752),(1691,1585388571379499040),(1692,96722736381154319414001696),(1693,113261912113209),(1694,12618117929806504124441),(1695,1010262438977979510750339252296),(1696,11806974655895244832800),(1697,1058466323049865370),(1698,710614156725252678529719926816),(1699,15237366406848918536209),(1701,767609264619321277598606286870),(1702,12987016787981905428497),(1703,12987016787981637378080),(1704,1058466322714157231),(1705,127007485976746),(1707,7305658334849832984718),(1708,4949509651067026421044859769364655),(1709,1012721392766666868564733173774),(1710,8633923006042299809964),(1711,1288108110657085466),(1712,108207346902780901425987648),(1713,14630674496),(1714,16242131008),(1715,123314123386405015691821122),(1716,123323051700608133906350132),(1717,128655075205174),(1718,4462672393109938779050617539387414),(1719,1000285777286429109445917474850),(1720,29319698144469983294652438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c118c2071791 0x27ca0a7c9f3188e 0x24a118cc470462 0x177448885d711d2) (w 0x27cc128892e8127 0x10c1188093188e 0x27cc0f8869f125e 0x30c29f87d7188e)) (q (w 0x75c5a788ec8127 0x24c16682ab1586 0x62c0f8869f02ce 0x27cc0eb80c30a7e) (w 0x8c40a78c4d188e 0x123c3e087508127 0x2e5c647895b00ca 0x15c2e9800b00b6))) (q (q (w 0x31343e8804303f2 0x14fc5e48231029e 0x19662389f30186 0x2f4c0d5848f16bd) (w 0x1b740ae82ce83e3 0x1bf445a811f0bae 0x1d4413c88bb04b2 0x19401c819703e2)) (q (w 0x24c01382a30436 0x75c061853f0fa2 0x53c6268c4713e6 0x2622013cd650462) (w 0x19606880d50656 0x314a049c2c113c1 0x1a0a061c289050e 0x1b206ac5090a1a)))) (q (q (q (w 0x12fc3eb406d80de 0x106c2848536823f 0xba40f4414f949e 0x9e013801a83d3) (w 0x2f4c15f84f10ab5 0x344446841f193e2 0x31dc59a423188d6 0x6544b2855b03ea)) (q (w 0x1684144828712c2 0x9c118801b016a 0x346457a4251834a 0x64424f8a9909c2) (w 0x94e0c9849b031a 0x69405a81f10cb1 0x12fc6718b3683e3 0x9cc1448ccb032a))) (q (q (w 0xe5400d85a1134a 0x7c42488cb314a6 0x69411880b512c2 0x89413641f1804e) (w 0x94c12881f1050e 0x123a0f8c1a5016a 0x156c0f784e114ba 0x2d44b08af509e2)) (q (w 0xa241438c2b034a 0x8c412881f1176a 0x7c60d2802704a6 0x8c623584ef0ab5) (w 0x138c14f801f01f9 0x13bc4d883430462 0x21b44314231804e 0x3362118c9610462))))) (q (q (q (q (w 0x133c227848f0806 0x10b4235834313d6 0x8c40c5886310da 0x2c3c31b4231804e) (w 0x23ac240846b0662 0x218c1ca841310da 0x10c1188a5317c2 0x255400d4231804e)) (q (w 0x12143ad4251840e 0x20bc13d8a470ebe 0x94e25f8531151e 0x94c161c20710a1) (w 0xb9c30a80151996 0x1d7a129c395081e 0x12fc29c827b1ad6 0x6c4268d031996))) (q (q (w 0x94c20984810c5e 0x12446598a53072a 0x19c40a742538462 0x53e30e88c50b8e) (w 0x141c22884571689 0x3740a78b27075a 0x53e20d8d451482 0xba6250849f0ab5)) (q (w 0xbd605484751625 0x2bb2184c1570f7d 0x329c36086ff02a6 0xebe1b1804086b7) (w 0x1f7a1e0c1830e81 0x2efc3f2442d97ca 0x75c27044338d36 0x136e1bf876c890b)))) (q (q (q (w 0x6a270c1d30035 0xe641bb450d83a2 0x1d0605083fe8cc7 0x1efe1c4835d070d) (w 0x1f823e0c72b0035 0x4c4d3482d8062 0x6a400d4839802a 0x12e44e384ce907b)) (q (w 0x153c57248ed8afe 0x12344e28519089a 0x3fa4a3c22b0696 0x13742b082a90582) (w 0x23b44a3894f09d2 0x2c1c387bf0712 0x8ac00880bd016e 0x20f413848ed9072))) (q (q (w 0x23b647689478456 0x35724c4c00d18b9 0x14a42a785c319a6 0x26fa4d8c22b0a32) (w 0x24ac2cf80dd075a 0x1ee41468421049e 0x8ac4d8848d0afe 0x1e9c4d380970f5e)) (q (w 0x33bc35d877f02a6 0x2c405e80b70df2 0x26245f18839134e 0x16b22bfc8ed107a) (w 0x153c28c459f97a2 0x1e4c4ce86b68b5b 0x20c442685d70596 0x2eb469e48ed8b36)))))) (q (q (q (q (q (w 0x1c1c5dc86c49363 0x1c1e0a4814d02ba 0x1f9a4dbc18f16ad 0x26e622b8bfb0836) (w 0xe2c1ca838714a5 0x2044359803110ea 0x32d404c880d0086 0xc42138d44938b)) (q (w 0x203465988110d66 0x2744e2813b196a 0x26454c8d11196a 0x13d2359c2fd05ba) (w 0x6924e2cb77136e 0x340c66546b38d66 0x6c24881a50d66 0x271e0d6862c8d67))) (q (q (w 0x17842e38d4b059d 0x9ec6068d450cf6 0x20445e180310836 0x2a404c880d1966) (w 0x12444e389e19996 0x102a359c6b30036 0xdc41ca89a301ba 0x135c5234a5d93e6)) (q (w 0xb9c17f8a051996 0x6a40218025002e 0x27c00d81390d92 0xe5452e80dd012e) (w 0x115c4068a531346 0x18dc1be87e70836 0x30b44dc862b105e 0x264359875f1022)))) (q (q (q (w 0x4b2012c9f31012 0xe1c25d82070716 0x4b60d4805b0406 0x244401282f90036) (w 0x202424889b90c62 0x20446168099101a 0x1b22012c6b30ebe 0x20441398285150a)) (q (w 0x80c5cc866485ff 0x6a402d812d05fe 0x944e882f90036 0x20344f984911966) (w 0x1d7c16f82dd0132 0x2dbc35440258d66 0x340c00b8ccb009a 0x2f440684910352))) (q (q (w 0x1f9c65982850036 0xdb465a832b1022 0x1d7c01282fd1a22 0x9616e8a990d66) (w 0x268c586805302f5 0x164025800f0692 0x3ec05b8141028e 0x76c0c7822e80a7)) (q (w 0x32fc4b5412d8cfa 0xf144d180ab1782 0x15c5ba81470286 0x3ec0298889025a) (w 0xb7416f80250e16 0x966158a9913e6 0x176c029c84d1819 0x256416587e71786))))) (q (q (q (q (w 0x268c4b4855b0556 0x2644068491146e 0x2344659827b185a 0x20444f98a99004a) (w 0x84439886a8825b 0x65c2eb82cf040e 0x2a452088bf1062 0x4b406e80fb17c2)) (q (w 0x27144088cb304f6 0x1d7c4f98099101a 0xbaa096cc2b185a 0x9ec16789e1040e) (w 0xbfe65980991022 0xafc14f8b8f165d 0x20c42eb82fe8657 0x2f845318a410d52))) (q (q (w 0x268c4a2833101ba 0x2bcc1e28aa514a6 0x2034615812d05c6 0x2a6401288d10132) (w 0x6c616875f13e6 0x28fc2a782a4825b 0x80c395823085ff 0x2a3c43a82070d92)) (q (w 0x332c5e1827b072a 0x340c40887e7033e 0xbfc2ad82bb165e 0x7445ba8a531966) (w 0x114c44488b306c2 0x234404c880d0922 0x1d7c4f98a99004a 0x8c6615801b025a)))) (q (q (q (w 0x94a17fc32b0c9d 0xe5443a86c90166 0x2a6468087e71996 0x1d7c13d8a53101a) (w 0x340c266432b9966 0x26424888110656 0x3ec00d812d004a 0x8c611889f31856)) (q (w 0x16c181833f0711 0x4b44f982310657 0x318c35442318036 0x2a3c10382110e56) (w 0x9ec1c38bc30716 0x32cc02d83030386 0xb941dc88111392 0x1d7c096801b0462))) (q (q (w 0x234404c880d0922 0x4b64f98a99004a 0x8c605e83b91329 0x309c15d852d0ab5) (w 0x106c27b86a91376 0x30b44d287e71786 0xb9427a88110462 0x2a64468880d0922)) (q (w 0x81c48481d113e6 0x30ac02d81a90406 0x8c41958af28463 0x2a6401288d10132) (w 0x218a118c12d13e6 0xc466981f1086a 0x2ca411283f30352 0x168417180991022))))))) (q (q (q (q (q (q (w 0x12446818ccb017a 0x4b454c8025101a 0x9aa0f8c2311856 0xaec112855b049e) (w 0x2f8453186a905fe 0x2a9406e80fb0662 0xb8c0f889a319ae 0x944688099101a)) (q (w 0x6a461589f31532 0x7c61188a53025a 0xbb441f84d51409 0x1f9c6658bc30836) (w 0xee461683c7134a 0x124417289c91022 0x234404c880d1012 0x4b44f98a99004a))) (q (q (w 0x6c0f8823114a6 0x4b61768cca804b 0x11f20f8c215184d 0x269400d42318836) (w 0x53407d8be085ff 0x1b9465989f30e0e 0x30ac012853d0582 0x12fc6708a5286db)) (q (w 0xa6c6658909171e 0x32cc2488b291a06 0x2fdc00d819d1016 0xaec012853d057e) (w 0xb2c2ee89111856 0x202c65982ab050a 0x9429e880706da 0x1b1405a8a1a886b)))) (q (q (q (w 0x2fdc00d819d086a 0xaec012853d057e 0x27c45fb44359856 0xaec012853d057e) (w 0x4b452944cd9856 0x12f407d88e5111e 0x34f429c809717c2 0x231442683fb07fa)) (q (w 0xb2c28385d70bb6 0x32d43e28285116e 0xdb421a8c2d099a 0x32cc15589f30922) (w 0x9429e880b1856 0x354405412d8036 0x4b43ad8c2d0e9e 0x14f416086e502ba))) (q (q (w 0x30ac65982ab004a 0x142449a87e281ab 0x2dd45f0809d12c6 0x21344f980d51016) (w 0x1d6c13c82cb0bb6 0xb04372815d025a 0x32cc15580250a7a 0x2b5206ac01b1856)) (q (w 0xaac22b87e302ca 0x30ac16086e51966 0x1f8a1b6c0250a7a 0x10c3528a531402) (w 0x25c0a389ef11ca 0x14242eb896311d2 0x1b1415588b70596 0xcc407d801b01aa))))) (q (q (q (q (w 0x9ec1b689f314fa 0x9429e812d0eb6 0x43a1b6cc2b1966 0x2f642b6808b006a) (w 0xc4c55f85890ade 0x14e43f1887b08fa 0x165442688ab0146 0x176c2ef8be112c6)) (q (w 0x142429185210bb2 0x349c45b82cb06da 0x1c843f7880b04f6 0x1b9465982ab0f3e) (w 0xafc5fb81b10582 0x4b43ad8c2b0576 0xd6012853d01aa 0x17bc23f839b100d))) (q (q (w 0x20c44558d5b157e 0x108c16585d70bbe 0x1f8c405827b084a 0xaac3cf87210fde) (w 0x1d6c16086e51966 0x9429e8035025a 0x29e44b1436d9856 0x12fc2828509094e)) (q (w 0x213448a8ccb185e 0x6942eb85db105e 0x202c13d841b0596 0xaac2488ba7100e) (w 0xaec15f8bf71966 0x9429e812d0eb6 0x10c61580350826 0x9429e87e306da)))) (q (q (q (w 0x15c0558146806b 0xd45f080fb025b 0x14f406a86c513e6 0x34a400d8c2b004a) (w 0x14f461582c11966 0x2dc0a34035804a 0xdb607d80d580ae 0x124c2ad836109e9)) (q (w 0xa94228845303a2 0x2b2c138439b854e 0x7441508bf704d6 0x9cc54744358352) (w 0x81c5298bb5072a 0x10d459a8909040a 0x6a41b68be119ea 0x12444d28ccb097e))) (q (q (w 0x1f8c40588071966 0x6c1cd80250a7a 0xdb64f98c2b006a 0xcac52982530699) (w 0x2a644b0855b138a 0x9ec0a781a51a06 0x3e4610875b17c2 0x32cc40587e301f6)) (q (w 0xe6c248836d100e 0x27cc61580350036 0x31ca195c0250a7a 0x2c3958d0b042a) (w 0x340c19580b30026 0x7440a78bf7034a 0x1d6c5618be104f6 0x3e41b680fb1842)))))) (q (q (q (q (q (w 0x27cc248801b0736 0x201c65980351856 0x9429e87e31016 0xd366a281368657) (w 0xa94213809d01ba 0x30ac688822f196a 0x2a64468846b006a 0x1d6c13d814f034a)) (q (w 0xcac23786e502ca 0x32cc40587e313e6 0xdb6012853d100e 0x2f8407d822f0549) (w 0xd461589f306da 0x1a941088256845f 0x201c02d804d14a6 0x11bc372816508ae))) (q (q (w 0x9429e87e313e6 0x2e7427b436d9966 0x16844f886a5017a 0x8141038c27042a) (w 0x6a41b6820319a6 0x8bc4d28ccb097e 0x201c6158a990922 0x11bc37281651016)) (q (w 0x14f43f189f30656 0x8be00d8cb3004a 0x5240ad897717c1 0x1f8c6598c2b13e6) (w 0x15d2195c0250a7a 0x14e41aa84a70622 0x14142908a8f181a 0x332c61784bf1726)))) (q (q (q (w 0x124408c8197176e 0x175c41788070fde 0x177448885db109a 0x14f4405827b059e) (w 0x6b45db4355804a 0x21341aa8509185e 0x1f8c24882cf0bb6 0x202c3ad827b0316)) (q (w 0x32cc00d80250a7a 0x94c04e8cb486ab 0x6940cb8943117e 0x1cac026814f0406) (w 0x27cc06e80fb17c2 0x1d6c13d87e31532 0x201c10886a51016 0x9429e8355040e))) (q (q (w 0x8bc195801b1856 0x35c0bb414f9966 0x51c03a8071103e 0x1cac02680410042) (w 0x91c23588d108de 0x53c152839b1256 0xd5410382110d4a 0x30ac54c89f30036)) (q (w 0x14f44038cb3006a 0xcac117818f004a 0x9cc6a289c28083 0x9ac6168cb5173a) (w 0x2f840d48b291682 0xa946ae80dd01f6 0x63c1958041044a 0x201c40587e3045e))))) (q (q (q (q (w 0x14f461589f31966 0xb2a012c035004a 0x5da01ac0c9021a 0x10603b8075003a) (w 0x1d61088a0d0ca1 0x9203bc04d0035 0x8fc41a414f97c6 0x1e4a117c6fd0f06)) (q (w 0x1adc3c088ed1362 0x20c430b85d70596 0x8fe13981370b36 0x23144268bcf0a6d) (w 0x1c342eb85db0842 0x1abc37d86f50596 0xaac13988f9047e 0x2dc160814f004a))) (q (q (w 0x26a406e80bd0162 0x8fe04b80250ac2 0x23f42ad8a2309e9 0x2ad40ed848d1ab2) (w 0x62c0c781930a52 0x334a129c0251072 0xcae10181c50b3e 0x26240a7826503b6)) (q (w 0x2f414f8253004a 0x2c40a785c3047e 0x19f40f7832a83b7 0x26240ed8ae51256) (w 0x8fc0a78265004a 0x76e2cf8194829f 0x53e012814f128d 0x7be3b185450f19)))) (q (q (q (w 0x147c28e8b3b1339 0x94e698826a847f 0x94c246823f0a31 0x32146198c8d050a) (w 0x25c05d80ad034a 0x53c01281ef04da 0xa345f38ab4847f 0x30411f80250382)) (q (w 0x30405b82708183 0x106c64f8c9c8183 0x104c5698253834a 0x1232132c8f7004a) (w 0x9b655583bf0962 0xcae0128be70a39 0x14dc28f8be70a31 0x8fc13988c50ce2))) (q (q (w 0x3214056827104ca 0xd56012814f0182 0x25ca1b6c0ad15c5 0x5240b985e10352) (w 0x1ecc29b89490cf6 0x317c28c82ed0a3e 0xd541fd836d091a 0x9b40d2832b075a)) (q (w 0x3214056827104ca 0x9447b81ef0182 0x30cc11f8273029e 0x1d9407940c1829e) (w 0xa5401681070e26 0xb2c09d807d0192 0x18742f0837d0b22 0x27c0a989bf07fa)))))))) (q (q (q (q (q (q (q (w 0x41c38980f2847f 0x1f40648295005a 0xdf42c881370276 0x30cc29b88b70cf6) (w 0xeb416a851b0a3e 0x10dc012809f047e 0x30461a815311ee 0x2f4138407d829e)) (q (w 0x93c14681c1013f 0x1f40d283bf0a36 0x321447b802503de 0x92079c273029e) (w 0x8fe0a788f715a6 0x53c0798413191a 0x3234142807c81e7 0x7bc6198c850d7a))) (q (q (w 0x2304167407d829e 0x147c29b867b0bc2 0x8fc246851b0826 0xa1403e8aab077e) (w 0x9461981ef02a6 0x32140608c3511ee 0x146a03ec0f3029e 0x1db2060c527077a)) (q (w 0x7bc67a815b0a8a 0x1a542a286a481e7 0xbdc6af8386829f 0x8fe22889c901ba) (w 0x1f600d8b4100f9 0x1af465082531ae1 0x23dc0608024849f 0x3214590814e84cb)))) (q (q (q (w 0x3cc0b5816d186a 0x1b92079cca103de 0xd22146c6d30a8a 0x21e217bc03d15de) (w 0x25dc610432b8582 0xd2607981490656 0xd5625a85431a41 0x24c67b854319f9)) (q (w 0xd240798a4d06aa 0xd2610a82ea81e7 0x17021b6c2dd1a21 0xa84092443582b2) (w 0x1d61cc8074824b 0xdb201ac15d0069 0x55c69142e185c2 0x1d60ab807486db))) (q (q (w 0x2aac20883070919 0x4dc0d28097077e 0x129e07980251482 0x25ba258c05b1ad9) (w 0xefc569851b0826 0x97c252819a896b 0x16d430783b70112 0x118c1e78abf05b6)) (q (w 0x14da16dc30f08fa 0x1142266c3fd1636 0x14da26bc2a50ab2 0x14160168a4f141e) (w 0x1426176804705e9 0x5ea296c05b0c35 0x17841658b3d042a 0x80c5ce83fd0c3a))))) (q (q (q (q (w 0xaa45f883f301e6 0xa9403e81b50556 0x942a7851b075a 0x25c0a182a50126) (w 0x156602b81470022 0x8dc1ee807f0809 0x9fc2e780c904b6 0x171c2c884210142)) (q (w 0x101646286710c3a 0x14a410181c903b5 0x146c02b81ad0972 0x6522b6c0250ffe) (w 0x146c32381c90a52 0x6b425d84b900ae 0x15b42a187d10fa6 0xeb45408a5905da))) (q (q (w 0x10141ff83fd05ce 0x140c0e88c370842 0x284012828f01e6 0x12ee03e80fb022a) (w 0x22d412e81971701 0xaac13c82cb0bae 0x28425d82a31a4a 0x156407d8557022a)) (q (w 0x12ee00d80f300fa 0x3ec2acc12d0035 0x1a6c2d3456d8976 0x9ec16585df1156) (w 0x23941558d25149a 0xfcc07982a50282 0x15b461b807d022a 0x303a2bac4bb13de)))) (q (q (q (w 0x18dc2f082cf0422 0x1b94352845d08fa 0x45413d80f30a86 0x156a2cfcc3700fa) (w 0xf0c5c382e309ea 0x172a27ac0250a36 0xacc2308463073e 0x2d1443b8195056a)) (q (w 0x13d428f8529116e 0x1e643e786dd0d3e 0x9ec2cf87d10e36 0xa7c5268d250836) (w 0xfcc07989ef0aea 0x1f408a84bb0126 0x15b401281d1186e 0x314a14fc4bb0156))) (q (q (w 0x15c4b38bf70a86 0xa7c15182bf0576 0x247a14fc01b0ada 0x26ac62d439f81ee) (w 0x104c650814f0977 0x25449c80d702e6 0xbdc23b41738156 0x11bc0b78b0d0256)) (q (w 0x62447b817301ee 0x3dc0b78ba882e7 0x177c4558173058e 0x23dc10381c5059e) (w 0x2ccc00d41738312 0x15c0cf81fa85ef 0x6240ee81730036 0x30cc13d826501e6)))))) (q (q (q (q (q (w 0x316a0b9c07d187a 0x1ecc62f82ed1106 0x5c49d8197035a 0x35c21783210646) (w 0x15c1cf809504a6 0x30cc05588f707e6 0x9940b9828b0036 0xa7c61e8c3304f6)) (q (w 0x12ec650417380fa 0x316a0fdc5df1156 0x53c0fd82cf0422 0x9ec0798173003a) (w 0x30cc129807d187a 0x2cd20b9c3f3053e 0x2ac00d89ef0432 0x7ee0c781dd0316))) (q (q (w 0x99600d89ef0d29 0x5ce14f81fb02e5 0x114401a80f70519 0xeb422b85e10b22) (w 0x26743418b450cf6 0xd613c80a111ee 0x171c165829104b5 0xff430e84050bc2)) (q (w 0xd428f851b075a 0x9e46198c8d1942 0x140c0b98c850142 0x30f41f980f3004a) (w 0x17b201ac07d053e 0xf6418981870eca 0x6cc148823506a6 0x2c9429b853902fa)))) (q (q (q (w 0x19c412e825b08fa 0x187446285c70c56 0x106c1f9824f07fa 0x2d440a7417383c2) (w 0x1fbc2a2876e829f 0xb2c0b982ce83f7 0x9ec1fe861d0bc2 0x15143b241738836)) (q (w 0xf64522424f8f3e 0x11f4240830b06a6 0x213445583fb0a6e 0x175c2ed85df118a) (w 0xd40f743218836 0x106c5a24035853e 0xeb40b98ca0853f 0xd461a80a901e6))) (q (q (w 0x5ce0f7807d187a 0x24c225dc3f304a5 0x21c016817d046a 0x96c59381e10366) (w 0xb3c5208b1304ba 0x17841be85c7118a 0x22dc29b867b0ce2 0x5cc28d851f0976)) (q (w 0x7ec079802504f6 0x30d405481ef049e 0x30cc03e8c3d006a 0xafc15d8bd0810f) (w 0x1aac021896c82e7 0x12ee176850905ea 0x21f40e4805b1475 0x290227ac3050ba2))))) (q (q (q (q (w 0x356406e855b154e 0xfcc0b98a2713ee 0x2540bc80da8a13 0x62c01181c5042a) (w 0x81410381ed0a12 0xfcc5ce84130406 0x33aa04ac48d035a 0x2c001804d02f2)) (q (w 0x13d43dc8395012a 0x203c5ce848d0036 0x3cc3f485190656 0x1c343fe808707e6) (w 0xef403e8761006a 0x2560128413186e 0x12ec2008b531009 0x67c2cd87b90c2e))) (q (q (w 0x11345e38a410962 0xa8c15281d101ba 0x2a41d6854f0a9a 0x25400d850f0a52) (w 0x943868761186e 0x21c01a80f300fa 0xaac52d861a812b 0x2d8c5f882a5178e)) (q (w 0xdf458980430036 0x26fc30e80dd0bc2 0x1d843c980a9164e 0xd4079807d0e1a) (w 0x25604a83ad010e 0x26fc2f080dd1279 0x12c659380a90c3a 0xb744e4800d0af5)))) (q (q (q (w 0x147424684b9063a 0x153418e8329004a 0x942938c370ffa 0x1aac0f88646863b) (w 0x2cb4531801b0086 0x1ff43f4880f0546 0x29042ce86050a9e 0xcc419f80dd0f72)) (q (w 0x21c079844f08a2 0x1f43b080350e1a 0x149c172851d0a52 0x1ff461b88d10a36) (w 0x27220f8c025012a 0x25428d8c370a9a 0xdc40f882dd004a 0xca627a801a83e3))) (q (q (w 0x1ee4012851d091a 0x1a4a04ac09503e2 0xb34103821105d6 0x1f46a786370bc2) (w 0x9428e848d01e6 0x6c3ae80950836 0x25403e88d704f6 0xb9c39c8caa83e3)) (q (w 0x20844eb84bd01ba 0x106c3c783950c66 0x142605484bb8036 0x147c07981f10e92) (w 0x146c28e88d7091a 0x25403e8025010e 0x15b64ae86f083e3 0x2f4431a83490d25))))))) (q (q (q (q (q (q (w 0xa8c15281d101ba 0x9ec25d45758036 0x7c415585750152 0x1f446b841b0ada) (w 0x14a4246851f01e6 0x25428d8035010e 0x1e120f8c0250a3a 0x2f4225dc7490a12)) (q (w 0xdb435088990692 0x2a41f9841b192e 0xa941be8a8c8693 0x22dc29b82ab0cf6) (w 0x21da1a4c01b0692 0xd2446987530e7e 0x21da1a4c3f30976 0xd2437f841b19e6))) (q (q (w 0x147c079807d03e2 0x146c294851d091a 0xd4043809506e2 0x22b411841f1804a) (w 0x12ee17682f48693 0x2c4a284c41b0f09 0xbb40cd45758a0a 0x61460584010b66)) (q (w 0x16ec45a88c50ad2 0x258c2eb817f010a 0x37415282ab0596 0xa3c5898a41005a) (w 0xfcc46940858152 0x4fc0d68a28830b 0x231442683fb0a72 0x353c00d862b0c5e)))) (q (q (q (w 0x3cc03e875d0ea6 0x234c0f883ad012a 0xbaa2cfc3f300fa 0x20c435085d71552) (w 0x1f8400d808506da 0xc43c2879b192e 0xfcc07985030836 0x7c41d68095010e)) (q (w 0xc62cf80a9004a 0x2c4c28284b10ef9 0x23141be85c70ce2 0xc459389bf0c3a) (w 0x94281859f0152 0x254043828f01e6 0x1bfa018c1f1075a 0x21631587091a9e))) (q (q (w 0x14e400d84bd0ba1 0x1bfc6a7862f109a 0xfec1738bf30e12 0xeb41b88085118a) (w 0x21420d86fe810b 0x25401a80f30062 0x9ec0c2403183e2 0xdd4052833a810b)) (q (w 0x24dc47484d3036e 0x18dc31585e106fa 0xe5c31a887b01ba 0x299c0428753008e) (w 0x9ec3aa87110e96 0x6b40268d56810b 0xbb404b87590036 0x23141fd83fd05ce))))) (q (q (q (q (w 0x1d4c3ae8d4f0c56 0xd42b6875b010a 0x6d40798087075a 0x254018827b03e2) (w 0xfcc13d88d300fa 0x21603e80950062 0x23143158d4f0f1d 0x1d243c2841b164e)) (q (w 0xeb4018856d010a 0xd4079807d03e2 0x9f416d4031812a 0x15cc31585370a66) (w 0x230c2cd8831109a 0x147c36a80dd1482 0xeb428d8b9b08a2 0x1df421b80f30a06))) (q (q (w 0x1f43a480a90f0e 0x9404380950836 0x18ac651878e810b 0x1d240428b27118a) (w 0x1e1420d869700fa 0xeb44bc4185812a 0x8c431588c5164e 0x1e1420d818508ae)) (q (w 0x1d2404a80f3004a 0xcc1ff418580fa 0x18ac1be88c51626 0x8c4451841b0c6e) (w 0x3cc22b84670f0a 0x1d240548789012a 0x614018877f00fa 0xcc04287848067)))) (q (q (q (w 0xe9c02181e48067 0xdf44598b1d1626 0x2c9c4df861d01ba 0x1d24054878901e6) (w 0xc43bf818500fa 0x2542848033004a 0x2a3c2e888368067 0xc9435082110036)) (q (w 0x325c0f2838b1146 0x235c0798b130086 0x25403e88d30836 0x24fa042c2f907e6) (w 0x2c741de80851062 0xcc07988b308a2 0x106c01288d7010e 0xbc2042c09500fa))) (q (q (w 0x2242004185894a 0x16dc40a8223030a 0x15bc2b185f50cda 0x8d415a81b3030e) (w 0x175c044c2cb059e 0x166c418884d0c2e 0x290445e88bf0dbe 0x2a404280dd01f2)) (q (w 0x1f7438e88d311ae 0xfcc079850300fa 0x106c0198031051e 0x940438095083e) (w 0x25420d87df0f56 0x351454440858062 0x1eac25887b5075a 0x3cc03e874d182a)))))) (q (q (q (q (q (w 0xcc0188095010e 0x21c45204185810a 0x114428f80dd0a6e 0x9425883ad0a36) (w 0xcc04a808701e6 0xe2c11f41e5810a 0xcfc246887705ca 0x146c227851d0a3e)) (q (w 0x940608891030a 0x1f40f2875d1a8a 0x3cc0198095010a 0xa941c58a8283e3) (w 0x8fe28f854f10ee 0xe2c1d085830d25 0x2c242628d3e84fb 0xb2c16785390566))) (q (q (w 0x18bc2f088c5109a 0x9f443d86370c56 0x8fc28c848d0946 0x1d7436881f1075a) (w 0x1f40f287110eaa 0xcc018809501e6 0xcac0128185010a 0x2c4428c41f1810e)) (q (w 0x2134194848d0eb2 0x9ec3ae80250c5e 0x333a11fc07d012a 0xe2c3498685009e) (w 0x1d7411f84811946 0x224406081f104f6 0xcc04a80f300fa 0x2160128185010a)))) (q (q (q (w 0xcc04a827b03c9 0x21603e80850ea6 0x15740db82b316a9 0x1a4c05280e1110a) (w 0x10c027813b0272 0x1d54388874b104a 0x61622389788183 0x18dc2f0837d0182)) (q (w 0x1d4c36888d10462 0x1f401287570e9a 0xcc018809501e6 0x306042846f08ae) (w 0x1e6c1be85c70ae9 0x2c9c4df8a3d0c3a 0x146c1d68b87088e 0x9428185370a3e))) (q (q (w 0x21c14783f301e6 0x30413d80a9010a 0x2f7a0f2c0950066 0x2904527884f005a) (w 0x171c46282cb1626 0x19ec33885e106fa 0x3cc012850303ca 0x2a4043828f07e6)) (q (w 0x25401980c104f6 0xacc01685ba83cb 0xb2c5898a41149e 0x7c62f0837d0b8e) (w 0x2c4c02181851049 0x234406080f3004a 0x2540f2841b0fbe 0x2245274185810a))))) (q (q (q (q (w 0x20c42b985d71816 0x22613d80a90b36 0x7c430e867b030a 0x1f743cd871d0dbe) (w 0x140c0f2841b083e 0x21c14780f3004a 0x9ec042846f0062 0x61604a80330182)) (q (w 0x1b6411881f10c6d 0x9ec0c287950f56 0x21422b846f0182 0x3cc01285030066) (w 0xc404a8087051e 0xb2c45c88228067 0x2c041598237094a 0x19ac1d68abd0a4a))) (q (q (w 0x2b1c28d85eb0c1a 0xc4c28f88db0bda 0x14e429b835307b2 0x18dc33d82310902) (w 0x3cc01285030c3a 0x1bd43788031086e 0xcc2b687010dee 0x25420d807d006a)) (q (w 0x182c44e83a2810b 0x2afc2d48b090ade 0x1c22060c46106a6 0x8c424080c1073a) (w 0x106c38086f70dda 0x129431488228183 0xc3c1fe8b01014e 0x146c2fb8d69075a)))) (q (q (q (w 0x14dc0dc851f0ade 0x18bc462884d0a72 0x9415980c10c56 0x1bb43788087051e) (w 0x171c20d80310e02 0x178416582cf03c2 0xcc2b686f5010a 0x3cc03e8035012a)) (q (w 0xcc19586cd0dfe 0x1332019c087006a 0x107c15a80858366 0x175c04482cb059e) (w 0x22fc418861d0cf6 0x39446381f1117a 0xada053c0a904f6 0xb3c11a81e10366))) (q (q (w 0x20c42eb82cb0183 0x2a445e88bf1482 0x1b940c2c2c11096 0x9428180a703cb) (w 0x9ec043828f01e6 0x254692807d022a 0x1c8401a803319e2 0x29e2a1879f0fde)) (q (w 0x21c14780f303c9 0x33c404a8d2504f6 0x1f40198115006a 0x7962a187ef0e42) (w 0x117c19983b50889 0x13342dc863b0446 0xad40d985a5030e 0x175c16582cf0566))))))))) (q (q (q (q (q (q (q (q (w 0x20c430e86250cf6 0x231c0f888bd117e 0x1e7c05381e501ca 0x140c2a187210fde) (w 0x21c14780f3004a 0x2a404a8d2504f6 0xcc08a803519e2 0x219c60540a780fa)) (q (w 0x79620d8a4c830f 0x6c44c8bf10329 0x3cc0d8820d0d3e 0x254692827b010e) (w 0x45401a8cf10152 0xcc05387d100fa 0x3cc0c286dc841b 0x349413d8087051e))) (q (q (w 0x45401a8cf1012a 0x29c3e7871b00fa 0x79428241858066 0xaac16585d7116a) (w 0x6140f8867b054a 0x25413d80a70f32 0x33c4692807d022a 0x21c14780350066)) (q (w 0x374012850301e6 0xb2c15a84cc83cb 0x22410685d7083e 0x2c4c48289cb1062) (w 0x1c6c05480dd03ca 0x19ec30e80310f9e 0x29c3cc818503e2 0x1f408a809504f6)))) (q (q (q (w 0xd40198cf11a4a 0x140c0798087051e 0x21416741e5804a 0x20c404485d7083e) (w 0x22f445f8a41056a 0x187433d81e5045e 0xc40c2810503e2 0x29c38d87990f9e)) (q (w 0x349413d8cf10152 0xa3c04a8033022a 0x140c03e8035010e 0x2932018c0f3004a) (w 0xefc29283d908fa 0x147c2b7851b0cda 0x19c429c85370372 0xc40d285030c56))) (q (q (w 0xce07982cf004a 0x1234555867511ed 0x16c412c819b0946 0x69428185a30ace) (w 0x30e201ac0250062 0x9424687ff1556 0x80a042c031034a 0x83c00d8c0f04da)) (q (w 0x25c0518043006a 0x20c445a81370272 0xacc15a82070066 0x3cc16582cf0556) (w 0x4140128031034a 0x1e6458b40338262 0x293423e894d08ba 0x12344458a590092))))) (q (q (q (q (w 0x147c28d8519077e 0x14dc04b80a30086 0x213445581370272 0x175c2ed85df1062) (w 0x69444880f30066 0x129a019c0250062 0x150c33d87cf06fa 0xce01987ef164a)) (q (w 0x23dc45b83bf0c79 0x694079828f0562 0x29aa01ac0250062 0x19ec1be8137012e) (w 0x146c246851f0a6e 0xcc08a83bf1556 0xc40d280f3006a 0x692019c02500fa))) (q (q (w 0x94018808795a6 0xacc15a84868113 0xb2c16784950372 0x20c442685d70a6a) (w 0x25609b88bf0b36 0x1852053c2070be5 0x6940798137012e 0x2ae412c41858062)) (q (w 0x12540dc85670b46 0xb3c04a85350146 0x25616582b50566 0x22fc41180a30445) (w 0x19a42db85a50366 0x12641ea85250cce 0xb3c15982b5012a 0x21342b985d70596)))) (q (q (q (w 0x128c0c2859b1062 0x45407980250a06 0x22447b828f00fa 0x303a04ac0330826) (w 0x19d2051c535097e 0x23dc09881050556 0x176c42680a2830b 0x21407981850596)) (q (w 0x9424685190a3e 0x25401984130112 0x1c6c2bb84a68067 0x1c8441185430b8a) (w 0xcc0bf817d0e22 0x21ac246403380fa 0x9ec08a83bf1556 0x1f401881a5036a))) (q (q (w 0xefc5354095804a 0x9740d9848682ff 0x61638086ed0b8e 0x1bc40c2809702fd) (w 0x159a0c2c4a3139e 0x32140d980c900fe 0x25c057825d04b6 0x7ec61a871302fe)) (q (w 0x171c1678185187a 0xacc15a85e10b22 0x14dc45b867b0556 0x1234209851f006a) (w 0xefc55580890a36 0xc40d280f30a06 0x254019802500fa 0x29641b58d00806b)))))) (q (q (q (q (q (w 0x13cc1b38a351aba 0x3cc2738b7706c2 0x29346078031034a 0x22c20c2c8f70546) (w 0x1ec57d8b15103e 0x11b420981850ab6 0x1234536850f1122 0x7960128031034a)) (q (w 0x11b40d3841312e1 0xc40d2848d012a 0xb2c2ed884d060e 0x12340f282ab02e6) (w 0xc40d2809501e6 0xc1c50b41e591ee 0x81c30d41fb88da 0x74402b82cf032a))) (q (q (w 0x14d433d801b0bc2 0xa8c0fd8085097e 0x2244079854f181e 0x147c55a88f7012a) (w 0xc40d280250a32 0xcc01a8cf103ca 0x1b72019c095020a 0x24c01ac6e50a86)) (q (w 0x32fc146409391ee 0x123405c817e83cb 0xc40d280931556 0x129c61a4093804a) (w 0x1b420bfc07d187a 0x5fc19586cd094e 0x147c29b867b06fa 0xefc044851b0826)))) (q (q (q (w 0x9403e8031034a 0x5fe0198093012a 0x8c5d2811701ad 0x218c2ab8cd30166) (w 0x6542098427033e 0x9428f852910ee 0x155a011ca4d11ee 0x104c213840f0166)) (q (w 0x156c2468185060e 0x9401881a50a32 0xe5452c4117949a 0x293408b80050046) (w 0x69444880f3181e 0xa940e880250062 0x25400d88f70582 0x5fc01980350a86))) (q (q (w 0x45e4518a1e8047 0x23dc16080230545 0x8e0bf8033006a 0x274213834d181d) (w 0x2a6c1708a4d0aae 0x69444880f30046 0x45404a80250062 0xd40498cf100fa)) (q (w 0x96a011c03302fe 0x20c42b985d70182 0xd4409b88bf0b36 0x351460740c1813a) (w 0x4e40218942830b 0x103c5268413030a 0x2cc01288910606 0x1c6c3e780c10aae))))) (q (q (q (q (w 0x33c447b828f0046 0x25401981150126 0xc40d2817f01e6 0x23c613418580fa) (w 0x5d4038812f042a 0xf443680d283f7 0xa8c15281fb023a 0x1a7c00d8175003a)) (q (w 0x2cc09c86510086 0x147c0518084823b 0x69432385191a06 0x21647b80250062) (w 0x25342118335153d 0x293421a86351402 0x214021804d0d3e 0x166c42687d50546))) (q (q (w 0x81c315859d0c0a 0x47441885d7059e 0x155c0c28a5900f6 0xa3c38d87cf0182) (w 0xd41608023022a 0x23dc019809319e2 0x694012889102fe 0x254079807d0062)) (q (w 0xce69280238036 0x213405981b50969 0x129c183859b0822 0x12341df89cf0dea) (w 0x9401881a51556 0x8c03e80330e92 0x6941df851b0a9e 0x7bc01980250062)))) (q (q (q (w 0xc7425940238046 0x123428d80891962 0xc40d283bf1556 0x8c61b8033804a) (w 0x209451983848047 0x23dc42580228127 0x100c2e8848c8147 0x147c25e851b0a32)) (q (w 0x69420988b70a72 0xb2c2ed884d0062 0x9400d8c37012a 0x3cc0518d250556) (w 0x7245f585ac8183 0x76c431819f010a 0xb2c2ed884d0576 0x3741548c37012a))) (q (q (w 0xaac15f801b0046 0x3cc47b80a31a4a 0xc40d280250182 0x1e1408382ca810b) (w 0x1b042f085910192 0x14dc5a2867b0dbe 0x104c65f803301e6 0x114422b8a5f012e)) (q (w 0x3744c8889110da 0x146c28f80890046 0xc40d28085077e 0x9fc6424095804a) (w 0x21b404a84d7187a 0x22401989910a36 0x8c06e8085077e 0x1f401881a51122))))))) (q (q (q (q (q (q (w 0x8ac47b4023804a 0x2fe45e6403180fa 0x1f6654876c8067 0x21635f809d0ea1) (w 0x22635a82850ef5 0x25648a81c913f5 0x1d9a051c92d0035 0x30637c87a901e2)) (q (w 0x2922079c1d31669 0x34743c94107837e 0x5fe2b6870c823b 0x203a0c2c2630e8d) (w 0x7ee3ae878f04f6 0x2dba106c28510e9 0x1abc384868f04fe 0x1bfc38286f10e1a))) (q (q (w 0x23840e289da845f 0x9fc399419d833a 0x4a60818128846b 0x258a11fc2ed07f5) (w 0x1a8c678426384f6 0x23dc0a4835502b6 0xc0c48e426d9a4a 0x139c33f427d80b6)) (q (w 0xa6c103855b059e 0x218c28982050406 0x9f452c83951462 0x349413d8c0f032e) (w 0x9b461b822b022a 0x9c47b8023149a 0x218c30d42a58036 0x175c39a81d1032a)))) (q (q (q (w 0x208c08c88b5040e 0x9ec136801b054a 0x8a410d8d25186e 0x9c011822b022a) (w 0xa96526857111ee 0x1ec13ec27d0035 0x121a152c027054a 0x6cc1058241097e)) (q (w 0x126416782cb0a72 0x18bc43b85e1109a 0xe546a7827b0c6e 0x9f452c8c0f186e) (w 0x8ac08a8d2504da 0x293447b80270046 0x6ce0be82a50826 0x19c424084f90a71))) (q (q (w 0x9ec2e288b51156 0x303c61b88230232 0x104c0d98d2504da 0x8ac08a8a4d054a) (w 0x8c47b80270436 0x9b60b889d88367 0x9f62298b1908a9 0xa961bb86451205)) (q (w 0x1741c28bc112fd 0x5ec160839a856f 0x244c4d0806f088e 0x23944bd80130e56) (w 0x244a16dc05d056e 0xb6c07d844d131a 0x32fc0bd42db80ba 0x2f04395806f05e3))))) (q (q (q (q (w 0xc3e47288a5025a 0xc3e18780fb03dd 0xc3c1a2882512bd 0x244a187c05d0f12) (w 0xc760088013129e 0x4b4009894f05b5 0x4b6187805d11ca 0x137c163850f0ab5)) (q (w 0x86457983670316 0x244c5ad806f0756 0xe2418180150406 0x113422482b7104a) (w 0x17407d80f7061e 0x3ec18e412d825a 0x1740968143028a 0x50e00a8038825b))) (q (q (w 0x1ed2083c1070431 0x2a438242b798a2 0x15043af42db8eb2 0x64457a430f8e8e) (w 0x1e4218ec193031a 0x1dc2192c7630a82 0x1b0a199c7d10a8e 0x8fc1fe87590142)) (q (w 0x1e140b086a0866b 0x1dda0b0c1630dbe 0xb4c2fc4163872a 0x1f219dc373069e) (w 0x32e4625816b06fe 0xc8619082ca867f 0xfec5938b7b05b5 0xb6e1fd8bf307fa)))) (q (q (q (w 0xe543d88b930f71 0x235411f435589fe 0x16c01f43619a9e 0xdb60b789fe86d7) (w 0x21a089c3110225 0x2ce2043c4130836 0x2e34188c213042a 0x6b4102437f8316)) (q (w 0xe8e07c8cf08737 0x1c0c1d189f70049 0x442e943a39826 0xa3c1938b4d01a2) (w 0x304c381802b0746 0x1954012402b811e 0x2f2459a804d0c8e 0x74573402b8056))) (q (q (w 0xc4459c8327809a 0xd6c1bf8c210056 0x121400d402b8292 0x1e2c084879286ff) (w 0x93406941098f1e 0x3004369424d81b2 0x20a400d40e581ca 0x2fe4072876a8747)) (q (w 0xed6489801a81cb 0x1b521eccb710ea1 0x44c23e441f850a 0x18ac16682cb08fe) (w 0x166441885950bae 0x5943f441138562 0x1fa40b686aa888b 0x107e20f86ac8893)))))) (q (q (q (q (q (w 0x117e01282290045 0x1ab436081650d6d 0x5760ae86de88db 0x121e3a988bd0dfd) (w 0xe5c0238c890b39 0x5448e44a589a6 0x12c602e8205094f 0x12ce578862305c9)) (q (w 0x6a25ac31507b5 0x15c00d44c580a2 0x12944c483b0899b 0x1dfc34b81591972) (w 0x6c026805b0f0a 0x3c5a3878b0f02 0xec64cc86f5001a 0x1d8c4ad85150475))) (q (q (w 0x1dfc31a80dd01e2 0x1bd4026805b0d2e 0x104c54987831332 0x1e141d8800b081e) (w 0x1e02078c01b001e 0x27742de84131026 0x8ee09c859d0c0a 0x1a5a1d8c3bf1525)) (q (w 0x10c11d839700ee 0x1dfc3c589990dea 0x340078b4701e2 0x1a1c11f423b8a96) (w 0x12962fe8d67067a 0x180c30b8ba3047d 0x3b4252838d0b7a 0x1d244d38763047a)))) (q (q (q (w 0x1c543be878705ea 0x4ec1fa847c85eb 0x1824474837d0c56 0x1144198845706f2) (w 0x37417a83ad08aa 0x2c26880430476 0x1e0421b89990dea 0xec45a4877f0f16)) (q (w 0x340078b4701e2 0x2cfa078c7850a96 0x1dc2cb423b850e 0x6a078c99901e2) (w 0x2e7c17242f580aa 0x25544d944a59082 0x2e340ca44d3809a 0x135e4ab892d08be))) (q (q (w 0x14f43c68345004d 0x13ce02783890f22 0x13c282c6ef004d 0x35c014823a8a13) (w 0x257c26f83e509e2 0x9c3c482e50966 0xdec3c28ac90d6e 0x1e0438785090716)) (q (w 0x24009804f091e 0x94173830505f2 0x4b400d400989e6 0x1bd43c88d630053) (w 0x322c1ad40098012 0x15143b1412d8292 0x257a11dc3710afe 0x339c0808345077a))))) (q (q (q (q (w 0x15fc3c480b704da 0x29bc65b410186e2 0x1d8c027878901fa 0xc16234889e84db) (w 0x4041368cb9077a 0xe9c451823b0f1a 0x4061b8857f0f12 0xdc42bf8b0b1971)) (q (w 0x15fc1da80090202 0x4041c3801506e2 0x3f2004c04f0012 0xb7c53783bd060a) (w 0x8ee668801a8203 0x32e44a78013020d 0x6a4484820303a6 0x74e00d823b00b6))) (q (q (w 0x240e980630035 0x9b42bf802484db 0x261b8800903a6 0xdc42bf80630049) (w 0x322c2cb40638036 0x21943f041d38292 0x6a136c7c3100a 0xc401343058b26)) (q (w 0x1b2c0a9870c8063 0xed6005855e86f7 0x11a63c480f11285 0x26cc4518acd0705) (w 0x10b400e804f0606 0x2c456d814913b2 0x13ce1438b888707 0x24406983e700d9)))) (q (q (q (w 0xec0f980731146 0xbe4217406d95ce 0x22a456b80170122 0x13cc03681950346) (w 0xe0c6458c21085a 0x5240e9804f003a 0xbbc00d406d8162 0xbbe1d8894283a7)) (q (w 0xe0e0c681911851 0x94011822b0475 0x2bc4177842e8477 0x140410381d285df) (w 0xf9e24086311222 0xf7c217c0bd1329 0x22321efc85b0862 0x10c625e84bf13be))) (q (q (w 0x221c42e84db07ce 0xf7c058806d05de 0xe2c11d84130646 0x2174218888685df) (w 0x1b6036812c8647 0x136c191841b07cd 0x1b40d2888710ba 0x138c5a081d8825b)) (q (w 0xb944f584ef0a2a 0x6a0ecc95f077a 0x2e740ec836b86d6 0xbbc574812d068a) (w 0x20b20ecc23b0716 0xef417289eb0916 0xf7e1a2836b12be 0x27ac4a785150cb1)))))))) (q (q (w 0xff417282e7012e 0x257c1d683bd07f6 0x120431588c506d6 0xf7c1a281a503b2) (w 0x2ba4036838b025a 0x74a0ecc23b05de 0x4b41a281d90c3e 0xbbc574838b0476)) (q (w 0x12fc5388c3e83a7 0x173413e83e701fa 0x8ec1a28c9b192a 0x31840368027003e) (w 0x3b3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231652362),(2,134706483552362),(4,117661637206080),(13,174),(15,16241868957),(17,1917106),(18,1982698),(19,1982682),(20,120410416078912),(21,6899870500373311791134),(24,15705260215),(25,8043618171432042995739),(26,128657491460124),(27,8966104026902922125513),(28,1058448728514674830),(31,1058466322848489614),(32,62870636585529175610343564),(41,127243907094933251748798519),(48,1589806406348177440),(49,13893066935),(50,564567458592767445992035500180),(52,239478555724302879372056982676053456799775627191435274),(53,1058448728514207819),(54,13893034017),(58,34156139256653302219358225),(59,1187983),(61,1094496220117393614),(62,102264782405665),(65,3813882065134531181969828853543102339344777250),(66,8043600154838469697559),(67,1094495114095239257),(68,837753097937174585),(73,8744783628215493673102),(74,1040455770481967273),(76,16241279009),(77,155185875094005305429377127046689518272544),(79,118209782366374),(81,102815948218510),(83,96218407903247),(96,8043708259925788049435),(97,8043613682685285965914),(98,36574286196931021798768688),(99,16926990841650492131713038),(103,12215115830),(106,100617059295386),(114,8043618172539943247899),(120,133606434529344),(121,129204428857517),(128,4929207434422672393067064959680654),(131,824256050131812496),(132,1657451112078770224),(136,63169953139549035506647062),(137,390660774542806199975480254115423709274138),(138,128657491673142),(139,1026938926769234065),(140,36572404367797585294180384),(142,10604183585),(143,981851246267523162),(145,15772115120),(146,6899906540717217112215),(147,113256207884352),(148,544759510679549847462653173908),(150,8043744300269559013456),(158,26297162157915291007500302),(159,113647513365766309310562358),(161,1058455326389821582),(167,8633913983448204361744),(174,702614322790277145),(175,702614872478982169),(176,10470162465),(177,837722862441324602),(180,10201727009),(185,124807254859944),(191,100066161795102),(193,102816619552880),(194,102266795671609),(195,93694961005834405492809743),(204,161631833489447),(205,161635054714919),(206,8966176068551893704873),(210,1753174),(217,15705260247),(218,12215058489),(219,7870367244415686452791706793541649),(221,297137347494716231541116469282),(222,4464548965583463874585),(225,127008761372879),(233,8966144555450740719799),(234,129207784399021),(236,8929188015807617491024),(237,1094473677444317352),(239,1040455770481934478),(241,532377691032703401500782886926),(242,8634062630275668721692),(243,74055672631994579234283722),(244,33615875857147258226051416261281351975910085296162),(247,15704997952),(248,589388002770738417019819339684221330645021),(253,12214730809),(255,96768433111182),(260,8117553796211801309340),(262,299615645461932312132623532057),(267,534846318737317434148089176200),(271,12323339334091253866510),(273,11289920815357093109778),(279,8486322015910195494942),(280,12987052816778924843040),(282,299615645461932311582196629529),(285,15705170103),(286,15089733922307694649371),(287,12618036865563303231567),(290,8966176086146227331247),(292,1094498968963571893),(294,7969808679346279465096),(295,15704997955),(296,13355827249),(297,1053959973032108121),(299,34155991763780352463994912),(304,12416606375),(305,36572404390318332344270870),(306,6862904951883411439632),(307,100617059385495),(308,828762948696850585),(310,12987543773460409483296),(318,1089991520709853338),(326,128655343976476),(335,36574286124867380379582496),(338,299615645461855750389538013198),(347,1035941171509780551),(353,11141234737),(356,1053956124741853350),(365,846820507706706249576388157522),(368,14430052505),(372,15369732284),(373,127005405601937),(376,8080619748727553458320),(377,1468229559387750471),(378,13892722831),(379,10738720921),(381,601708682971479263127449272524),(383,15503999159),(384,1040450275608486038),(386,13892976806),(388,34155069282443883503075345),(391,133053390700598),(392,6641625099887354978334),(398,16242221242),(399,1094502817254269129),(400,1349350269887736204471605127866178319371632672),(401,981898530703990889),(402,16241868864),(403,53199193202680189032800401),(404,1892559),(405,120409074057373),(407,65289669010057027776749704),(409,15369715898),(410,846820506821127387566534443087),(412,788217906391629969),(413,55497419007054343473973257905663180870),(414,12175328519691929477130),(415,119859250921505),(416,129206509478058),(420,11843354684208932642848),(422,20106865588719031604152231754050256918),(424,2398346975798534291481),(426,111229661834623443360555056),(427,8670992143371077992590),(428,15200626076826045120544),(429,10604445729),(431,121510666289355),(432,279805582297415733729571758112),(438,986375740105891982),(439,599234011744941140361359196274),(445,711652312061845537),(446,3547423),(447,129758144512187),(449,128658229903540),(455,123314603015258981840576578),(457,1058448728514551950),(461,127005338452110),(463,986375740105891990),(465,129205234262170),(466,100949475365906288218857546),(471,111611974221965),(472,133605361377423),(474,13960339607),(475,12470512453668838203410),(480,12550856816),(483,1089933789570408527),(489,824246703410585742),(491,8671010157771131052174),(492,8043618185727237677083),(493,2028471240184721324206693776793610),(496,963870386419859479),(499,512562488789827391444805615648),(501,34155733468823776454246414),(502,10551893430268634284049),(503,121508115742869),(514,849263441162063704976221536281),(516,15638143153),(517,29319845686869884500394006),(518,945838393240854617),(523,8412557571909225906326),(527,702645112874147868),(532,2434136767347830231678982132613144),(534,15369224225),(535,118211594543287),(537,13825605713),(538,3579082724898160984081),(540,123616354638624696635285538),(546,65975060013085),(548,79172890796065),(549,1042418959786412277015595376678),(559,15705006261),(564,8966176083946666901568),(566,85772107784216),(569,1094503914618151085),(570,1292580927314640918),(571,111611974123661),(572,1950089428668399654),(578,1062978719843836079),(579,450657930411919904025178538010),(580,194621209395299),(582,15705358563),(583,16242229475),(584,16242262243),(585,16443400371),(594,8966176092744169758924),(595,1053962173465026702),(597,2312457168331085211591417321242682),(599,32947139713123221101887532),(600,8634058125026035843231),(601,8670996655769617293516),(602,16617236411973846406574652797659201545),(605,255041945254986797511415685134),(608,29319845722928921377816598),(610,10671497359),(612,13282196222757367775272),(613,129758144315579),(614,1302671),(615,15638003880),(617,68916704736816650817577105),(619,8412557567510642303118),(621,14631256160),(624,15772000427),(628,1094498968896454834),(629,240188176272891670371462545434),(630,500915750973232424705161973518060919259202),(633,55315034689386229911437448),(634,15503843503),(635,34155991763778151360233489),(642,1090000316400263310),(645,1058459725644292241),(646,12550774955),(651,1099011915513651410),(661,1058472916629209118),(662,113811266068649),(663,134706416484532),(664,1020099166546597742856454406176),(669,127243907148985244444270679),(676,1751962934324183098),(677,1695887),(683,128657491427352),(684,10671571097),(686,1751936541212688394),(688,1094478076094898346),(689,14315123789751604543522),(690,102816485294234),(692,1823994135250616330),(693,14631256171),(696,15705350362),(697,3449143),(699,3514655),(700,3547451),(701,8412692695292820635790),(703,133603213631566),(704,103916332564659),(705,127007553347729),(707,3318037),(708,3350805),(710,3449113),(711,3514649),(712,3547417),(713,113811266068646),(714,3416349),(715,10604380193),(720,101167352111254),(721,14499591230488700059682),(722,14794739135668052885538),(723,871575682010008341325995057232),(725,1783488131715776570),(727,10884029392041627942946),(733,34456821090472030252523530),(734,12322888959833724805134),(735,2892087),(737,12416557208),(739,3547447),(740,3383611),(742,133055269781593),(744,127558852591791),(745,1058448728514674833),(746,130307833077937),(752,3547457),(753,117581244339748101828427814),(754,1396207697397170198),(755,1837531327244222522),(756,14647165200672710262850),(757,3187015),(759,15052993570294320398402),(760,3252579),(764,454634856505781752285016908601761049657410),(765,1860102650487038022),(767,10588940058399664103456),(768,11437733493362508881970),(770,3481935),(771,3514703),(776,3318099),(778,127008090284182),(779,3449175),(783,129206173704365),(784,120409073991837),(785,1058466323519627465),(790,127008761258150),(793,36574286156395326617550880),(794,3579064710499651502097),(796,3579060201952221806617),(799,153824247165813226898073070772647151149090),(801,8966176092744169619654),(803,8375664079363223412878),(805,11806461196059701379097),(809,11409866894),(810,133605830910133),(811,2373324208112046637570627813646370),(815,133053592027315),(816,36573843362462369485094944),(817,12322933991431280402446),(823,11806208973589243494429),(825,819754099772031030),(832,34156139261156903793066016),(833,4464634531228745654297),(836,100953866267494516076961806),(840,118208171557006),(845,113259362132049),(846,15237276345301798739990),(849,102815075917981),(887,1058466322915647630),(903,1058459725644046478),(908,995409330659524750),(916,133605831155925),(917,11812593815),(921,299615645461932311582263738393),(922,11806704430571753766944),(923,117570471175457090184601610),(925,118761685901462),(926,119859251167286),(927,819708463931842614),(928,12617969311017995788313),(930,1967611635298214628990811881299983),(935,26296534923593984359268377),(948,963872582959571002),(985,128656686399566),(989,8043744286519219970071),(991,113813212414094),(992,1441943),(1014,1035926881885814886),(1016,968375087236767897),(1033,1094495120471548102),(1034,113652751966364216383176756),(1035,968374535870169230),(1036,8929061902373466005673),(1037,1094495670428688586),(1038,12322934001327489499206),(1039,125359158403281),(1040,29319698112917294823981078),(1041,11437526296992653131814),(1043,127008090284185),(1044,1058449279075868826),(1045,118211527385238),(1046,1884256),(1047,3383655),(1048,3383583),(1049,2629919),(1050,19647258430245742634549270),(1051,126451421356128),(1053,10201464921),(1054,1499303),(1055,34156139369260888915304480),(1057,819740898450939932),(1058,1950094376537817120),(1059,2941215),(1060,19647110820264355939172366),(1062,3449209),(1063,188030850195478),(1064,11812520078),(1065,1026940026280878283),(1066,12654903332112488210463),(1067,10551974489564368805902),(1068,837722313356206107),(1070,14631256184),(1071,1094503917638443206),(1072,11806735945873540644896),(1073,14497276047),(1074,12987052816778589241376),(1075,3288653839),(1076,7490080713748104462364),(1078,1026940026482163865),(1079,119859250970654),(1081,1697910392007360544),(1083,36574286124865180886564896),(1086,127007485984943),(1087,13872496542763753201752),(1088,927841585306673206),(1090,11806461178465904492561),(1091,14631256176),(1092,1089973926376063130),(1094,126458468450406),(1096,16309330098),(1097,85769423691809),(1098,3481959),(1099,109413152407694),(1101,1445708812606111776),(1102,11806208971389213605905),(1103,1058466873409683663),(1104,103914385440826),(1105,1026937277300465809),(1106,932341340871843994),(1107,34156139261164601313984526),(1109,3514721),(1111,29319845686888028321480733),(1113,120410416455834),(1114,3383607),(1115,36574286084320138514333728),(1116,2629943),(1117,2398324453952576544793),(1118,26296202859679909463449626),(1121,26599578080272879938953242),(1122,3383639),(1124,2547999),(1125,26599578134329822517215302),(1126,3579060206902842753046),(1127,1040432131183337622),(1128,125359158419656),(1129,117659958714422),(1131,12214599737),(1132,963869287847886934),(1133,14315123807345938333762),(1134,29319845722916825407553568),(1135,986391133402873998),(1137,1062978718233223343),(1138,932341340804694166),(1139,1094504467595583658),(1140,3383631),(1141,34155733468823776722681870),(1143,968388282987126926),(1144,24181431311140196295327758),(1145,24181431293125797785845777),(1146,2941271),(1147,15705260218),(1149,569517103203079228234748051470),(1151,1040432130981970062),(1152,8929061886975671803965),(1155,121508115734677),(1156,113811198918822),(1157,15369650290),(1158,8486340030308973068315),(1159,977394931881607310),(1160,3481969),(1161,1053944579131490446),(1163,14295900304),(1164,299615645646426784365235789894),(1165,127007553347726),(1166,1053962173465280654),(1168,968361341596418201),(1169,12416630957),(1170,1053962723422486682),(1171,1544801199621603384),(1172,1058442131310518414),(1175,1058448728514699406),(1177,13872496542212319518776),(1178,13872496542762679066649),(1184,83567246254135),(1185,1026938926433222798),(1186,990912328639144095),(1188,113810192195734),(1189,129207784259693),(1190,12987052816778052313120),(1191,1058466322848465038),(1192,13872496541113814548536),(1193,1508768004556062768),(1195,1058448728581857422),(1196,127008761307311),(1197,8670987648019868377263),(1199,1026941125658230984),(1201,19647258430258388293386262),(1202,103915594293390),(1203,96218677321870),(1210,1089990971021205705),(1214,972895730905194646),(1216,1094495120404332698),(1217,3449191),(1218,1044962121573064870),(1219,14430126247),(1220,133603213631631),(1221,936862535503962271),(1223,118211594494102),(1224,120410617782426),(1225,99517681959056),(1226,118211594543254),(1227,1040432681274704047),(1229,8412710711890890293448),(1231,1693488158186733624),(1232,932356186829086879),(1234,127008761110703),(1235,1094477526070509718),(1236,1094477526070542490),(1237,12987016787981636993041),(1238,34156139369260889183739936),(1239,1094495120471548054),(1241,1026938926232289433),(1242,1094498968963555482),(1243,1089973926376087722),(1245,824254950418817166),(1246,118211660873787),(1248,29319808829440772280672285),(1251,127008761258159),(1252,8634067138824709456076),(1253,26296202859679909463449614),(1254,23879015370781403396653070),(1257,34155733486843123370377230),(1258,1544788004408262688),(1259,29319698144468883111936022),(1260,100616052662417),(1261,1094477526137757862),(1262,29319698112917294823981070),(1265,68916704768358342830153928),(1266,1040449725517127830),(1267,133055538471123),(1268,1040450275608510671),(1269,129207784661197),(1270,129207784562893),(1272,12282306713),(1274,103916399558752),(1275,73450656103665879947215002),(1276,1099011914909311159),(1277,1040428282691272873),(1278,932347937874485393),(1279,986376289995956366),(1281,1589814654229102662),(1282,29319698112943136233275424),(1283,102815746965565),(1284,1589895470011703334),(1285,13577312604388730871887),(1288,534854176828936409132123234440),(1289,118208238706833),(1290,222109201236019),(1291,127008761389254),(1292,1441253589946695712),(1294,114363102445713),(1295,118211460325521),(1296,29319845686895725909377038),(1298,127005942538393),(1299,963869287847886937),(1301,837753099548024890),(1302,102815746203675),(1303,34156139369260888311283782),(1304,14497276114),(1308,3579082724901046706193),(1310,542278793642921171429886263318),(1312,10551929453568162258970),(1313,87421711761553),(1314,289712427268365160154757873716),(1315,13208413754460270772294),(1317,120407194837137),(1318,15705260128),(1319,11437373169657520209951),(1320,133606435258599),(1322,1094492921246490777),(1323,1089973376687325334),(1324,128657491869774),(1327,8966144560948835467414),(1328,127000640020519),(1329,34155069322960886986653713),(1330,71032804604059206840533146),(1331,819734301381173264),(1333,127008023134358),(1335,8670996655768945770638),(1336,1089998115900416159),(1337,130305953980587),(1338,1094498968359354550),(1339,118761685827751),(1341,12618009843415447429145),(1343,1441253589946597408),(1344,8634058125027579388063),(1347,87971601694743),(1349,120960976576587),(1351,34155991687204313848217632),(1352,85769960300575),(1353,14430126223),(1354,827009236169709322316370542671),(1358,2744641),(1360,981886980864598043),(1361,1026938926433427615),(1365,1094498968963571890),(1366,1094504467595583690),(1367,1040450275608436886),(1368,8966135553749580988598),(1369,133605831139541),(1370,133605830860978),(1371,133605830877365),(1373,1012735900393213761054998544402),(1375,123314123386407213708361757),(1376,1040432681274695830),(1377,8929070911221921120426),(1383,127008023134391),(1384,11806208973588706598929),(1385,133605361385687),(1388,11806956639297712128032),(1390,10551785325185745502233),(1392,133053390503966),(1396,118761685901495),(1397,10201276503),(1404,127007486197935),(1405,121510666248348),(1406,128107534688406),(1409,1062970472500002995),(1410,15503999119),(1412,123616834470152191827386402),(1413,129207314809039),(1414,120410080534685),(1417,10551929453568162258958),(1422,8966144560948097646746),(1423,56524034363536096271450254),(1424,10671562897),(1425,4178636939804741314811721683304474),(1427,12617969311018801094687),(1428,118209782366383),(1429,7600896314770914394139),(1430,12322934001327489499150),(1431,1089970077414260850),(1432,837768498281513018),(1434,11812593834),(1439,98967590600768),(1440,100617260753049),(1441,103915594293407),(1442,36574286124867380446691360),(1443,1094503917571063974),(1444,1035945575864393792),(1445,1094503917638443174),(1447,101716571013289),(1448,87421443293329),(1452,121510666354899),(1453,837765749569536142),(1454,8117346603139205382289),(1455,129207784300717),(1456,118209245339802),(1457,842269349196808334),(1458,113256207884305),(1459,100617059385486),(1460,702645111263797276),(1461,981868288160776281),(1462,1914087023149891622),(1463,36574175471427282584936465),(1465,981886983817895994),(1467,130307833036971),(1468,986391685037899935),(1470,102816485359786),(1471,1058470170803527855),(1473,1892581),(1477,127008761053359),(1478,96768768680081),(1479,96218677321873),(1480,12987016787981905813536),(1481,13577348635934797389872),(1482,134705611301043),(1484,1950155949793017888),(1486,14362542169),(1488,8117382631936224346265),(1492,10738720922),(1493,12482723873),(1495,1089973376687399062),(1496,7600761199081552486428),(1497,113947088066166841755746318),(1498,12349530255),(1502,101167352111263),(1506,1053968764226060393),(1507,98967590600824),(1508,129205167063215),(1512,124806650757288),(1513,8412557571359201657000),(1514,13872496542763753201720),(1515,1099011914909573335),(1517,990912328102273181),(1524,8412710711340798935190),(1525,1053969871388991654),(1526,562165413741641321675455296180960576946210),(1527,1040432681274720431),(1530,8375664084311025746090),(1534,15704998003),(1538,126456320385126),(1539,1094495120404390089),(1540,1094502817254269082),(1542,113643491624268673533354039),(1543,15705260144),(1544,13208332681419566997542),(1546,927841584031473721),(1547,6715425585332478287929),(1548,103915124400186),(1549,534845109737661303627906728072),(1550,1396214294466838550),(1551,93698687838172068329078806),(1552,10604478497),(1553,981870487184056384),(1554,12483190848),(1555,1026919682966642856),(1560,13872987473606244515896),(1561,15704998008),(1562,128655343992862),(1563,15705260152),(1565,128658297274470),(1566,128655344189494),(1568,83570400698401),(1570,129205167079578),(1572,711652310518341665),(1573,119859250921496),(1575,98967590600816),(1578,837753100084912186),(1579,1035894442332856384),(1580,8670987648569691291822),(1581,15704998000),(1583,128658297012326),(1584,16241868896),(1586,119310770569368),(1587,8929151952371149709393),(1588,96218677297201),(1589,119860593377358),(1590,118211661480048),(1592,702640713217220636),(1593,891791900586811473),(1594,8043483056850581823504),(1596,1058466322848006215),(1597,102264246001680),(1599,73148683047312037197529166),(1600,102264782872600),(1602,128655343943704),(1603,119859250855952),(1608,100949475365900790123339790),(1609,12483190896),(1612,12483231859),(1614,117660227149882),(1616,15704997984),(1618,13208765039629923311714),(1623,119311039037584),(1624,133605092925618),(1628,14631256128),(1629,113262180851790),(1630,113260301500449),(1631,120410617389210),(1632,1035914782559707169),(1633,66497856869826268782346380),(1634,121510732693532),(1636,851282596235411485),(1638,83572547919905),(1642,8929210538203599462559),(1645,968370137823649937),(1646,7600743172038122463310),(1647,15680241426590918516753),(1649,53499136950526345413591072),(1650,6862837375893064073265),(1651,113810125045910),(1652,15772459210),(1654,11812552846),(1655,129205166981262),(1656,128657491476510),(1657,927828391167139870),(1660,968376734893449369),(1661,1053921484755968033),(1662,128653464518689),(1663,1089985472926007438),(1666,128653061865505),(1667,837756952133451792),(1668,1058456975590146147),(1670,119857371365409),(1671,981897974974726225),(1673,129205167005838),(1674,129207449002171),(1675,11812552870),(1676,15772115115),(1677,599232802117798418224710410263),(1679,511822898926746058105587992600947309428764),(1682,15705260096),(1685,819741997962543137),(1686,114363102445727),(1687,13892837519),(1688,15503646887),(1689,1441962),(1690,11806753962473153822752),(1691,1585388571379499040),(1692,96722736381154319414001696),(1693,113261912113209),(1696,11806974655895244832800),(1697,1058466323049865370),(1698,710614156725252678529719926816),(1699,15237366406848918536209),(1702,12987016787981905428497),(1703,12987016787981637378080),(1704,1058466322714157231),(1705,127007485976746),(1709,1012721392766666868564733173774),(1712,108207346902780901425987648),(1716,123323051700608133906350132),(1719,1000285777286429109445917474850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac532805901f9 0x76405e83031286 0xe2c0e98027003e 0x104c57441d38476) (w 0x1b409684db07ce 0x74c5858323110e 0x89c613412d8476 0x164c48489bb1682)) (q (w 0x164a0ecc04f0036 0x14e400d867b1732 0x106c0ec8c4b050a 0x287c1c381a5002a) (w 0x136c1d08c87009e 0x221c013812d00da 0x2c2c1918cb910ba 0x1b6031823b03a6))) (q (q (w 0xd1401389f90665 0x1b424d84a119d2 0x23141fd406d8476 0x74e1c386d8825b) (w 0xe546388a1f0db1 0x1b620ecc6e70716 0xe2c1ca8c710b06 0x2c84236423b8dce)) (q (w 0x5860b08c2102d6 0x6a177c1970585 0x62c4c9432396c6 0xf7e51881a486d7) (w 0x1a3420f8b6f0d59 0x814613821513e2 0x6a437586e10406 0x10c61088a8e87cf)))) (q (q (q (w 0x9cc26dc68d18e2 0x5841f38bb5009a 0x1b8c25f8ab70dbe 0xf9e37386eb134a) (w 0x1a3463884bf0861 0x1bac582804d0dc6 0x142636f81610dce 0x1b6a26dc4db0dcd)) (q (w 0xb3c0ec85db00a6 0x58442186d1151e 0x1bac37384bf0dbe 0x253c6a786d880a7) (w 0xa342a386dd010e 0x112c31784d70da6 0x81c1618197002a 0x1b8425f84db00a6))) (q (q (w 0x58436886e70dd6 0xf9c42185090dbe 0x77e0d681de80a7 0x210c28480530dc6) (w 0x2c140ef405387ce 0x14e029801a83bf 0x74e1c5839503a5 0x133a029c0530da9)) (q (w 0x210a0e6c32d039a 0x2c4a196c27304de 0xdf42e382cf030e 0x218c0d241878bc2) (w 0x1b7c37584130836 0x136c02786d887cf 0x19e445581611a9e 0x1bac25f83e70a72))))) (q (q (q (q (w 0x136a1f3c6d50dbe 0x12e436684bd0096 0x3400786db1396 0x8ac54986d102c2) (w 0x8c146821b0a2a 0x14c1f386e30916 0x12e02186d50dbe 0x2cc5478251081d)) (q (w 0x2da40d281d902c2 0x1b7c37584130836 0xb0c28041d98daa 0x12a4173819703a6) (w 0x19dc4178911148e 0x12fc0ec85390ce2 0x1b7c02984830dd6 0xbbc41141d38096))) (q (q (w 0x171c36881d9859e 0x18dc10d822b0bc2 0x1bac2408023051a 0x12e02586d50dbe) (w 0x1b540b0c1610dbd 0x1b7c11d804a84a3 0x12e029848b04a2 0x106c5b488270349)) (q (w 0x1b7c375804b0826 0x12c0e986e28097 0xcb40d486ce8097 0x12c20f88430162) (w 0xf7a025c6eb0daa 0x2c9a029c4130836 0x1b9a0c3c1870c3a 0x338c101404b8096)))) (q (q (q (w 0xe5436a832d0d9e 0x1b6405986eb097e 0x5418186e30dce 0x2cc20788630c2a) (w 0x1bac20d8b69034a 0x1b4a0e9c6df0826 0x12c374823b8a82 0x1b540b081d285df)) (q (w 0x6a458f814682c3 0xcb605b81d380ae 0x12c374823b0d9e 0xb3c10886e68477) (w 0x2ec424086370bc2 0x584028805d0d1a 0x3ec1c9814680a3 0x9c01285410da6))) (q (q (w 0x944028804b0dd2 0x1b5411d88430dbe 0x1bbc36c40518d9e 0x22ac2408d4f0716) (w 0x9469c85df0dbe 0x58402582ef004e 0x168211dc6d50dce 0x9cc20f88430162)) (q (w 0x1b3c36a86eb0476 0x353c43484528477 0x177c41488ab0aaa 0x14f409c8d3901ba) (w 0x351401380250a7e 0x1b3c36f86e705de 0x584375804b0dd2 0x10c02886cd0daa)))))) (q (q (q (q (q (w 0x2ed4421404b8476 0x1b5411d804b04e6 0x250a025c0511842 0x160466140518022) (w 0x7e43444161845a 0x18441db423b8086 0x350c0134251942a 0x2c2c3db42ef804a)) (q (w 0xe4e2408d4f0716 0xffa1efc46f17b5 0x28821f3c2ed0836 0x1154228833108ae) (w 0x18ac69b844e87ff 0x4e447888310662 0x12aa1ffc3ff01ba 0x13443fb87a308c2))) (q (q (w 0x107e0138437004a 0x2402225c0b30601 0x14c440844ab803e 0x20a407d802689af) (w 0x1e4415587430956 0x106c22587c889b7 0xd1451e444b8826 0x264410802701ba)) (q (w 0x15428245098fce 0x14241c583a10d52 0x1d0c40887e70896 0x20a43bc444b8152) (w 0x208414a80dd0a0b 0xaac3a1841b072a 0x112c3db87e70a13 0x112e40880990152)))) (q (q (q (w 0x17841398d390955 0x353c04b86371582 0x1e4404c87430a12 0x1b43db45098836) (w 0x112c3af87e70a12 0x204426d870b101a 0x354418389b28897 0x1e443fc80270956)) (q (w 0x112e22587c90e86 0x213440a84c70ac5 0x176c33382b3056a 0x188469c85490dd2) (w 0xa14255828f03ae 0x1b2401384370f22 0x1fdc39288110896 0x26440684d10e86))) (q (q (w 0x65c13b84788897 0x13f42e9875f0cca 0x6c426186a917a6 0xad43db856300ea) (w 0x86c27383450566 0x152410380dd0dd2 0x1884151848516fe 0xa3c0eb8bc91052)) (q (w 0x1fe43fb87250956 0x1d0c5af82ab09a2 0x20343c88027086e 0x123c40184db0e16) (w 0x2c01c444b8896 0x9fc12e44798022 0x130e2f0866e890b 0x3740738a6f0fb1))))) (q (q (q (q (w 0x10843a040e78ff2 0x17409c870a8843 0x4da263c7430086 0x33fa26dc4c71a36) (w 0xe2c1ca87b7098e 0x1f9c3748113115e 0x1e8c392845708de 0x1e44406828f0fee)) (q (w 0x15467f44c7804e 0x43c03f808a89fb 0x2afc21381eb0b12 0x22ac4a68d4f095e) (w 0x11842ec85df0b2a 0x22bc16686810532 0x172400f86e91202 0x20343fb87a30a62))) (q (q (w 0x204426882330f22 0xf1c045c7e7051e 0x20343a184fd0f6e 0xc843e4410f851e) (w 0x1f9c1d683b904f6 0x228c44f875f0896 0xe2c04587b700da 0x9c40884c7021e)) (q (w 0x1e443fc87f70f46 0x86459780250466 0xb9c1eb408b840e 0x23a426783730476) (w 0x1f9c297853105be 0x20442ad87b70866 0xcc401384c7068a 0x945af84e3091e)))) (q (q (q (w 0x7b40f9821303ea 0x20343a1808b031e 0x1b22045c791040e 0xf8c2e6840d0166) (w 0x147c29788b7126a 0x139c2ad827b109a 0x1a04163875f0bb6 0x112c00f8819059a)) (q (w 0x1f9c0c4818b0e86 0xe8440688110f22 0x714103880d0fce 0xa3c3a182150d52) (w 0x940458207098e 0x9414a85048117 0x43e15580dd0e86 0x1d0c1098215165d))) (q (q (w 0x7ae12188ce8313 0x8ce36484271021 0x236c2fc85eb05e5 0x2534211846309da) (w 0x2444455848108fe 0x175c2ee85df11d2 0x1fc43af423b872a 0x192c139827b0d92)) (q (w 0xbce04c87430cde 0x25f21dcc87d0e85 0x123c4f5836f0966 0x9c1a287f90772) (w 0x1edc3a1872b004a 0x1ba440882f30476 0x1e8c3bc84ab003e 0x9426880990fee))))))) (q (q (q (q (q (q (w 0xfcc3c88027086e 0x20343a180251792 0x1edc1b0880285e7 0x9ec3af806d132e) (w 0x1d0c3fb87a30642 0x6a4134436f8132 0x192c13d86c90ebe 0x9a604c87430cde)) (q (w 0x8c46a7845718fd 0xee601380250132 0x86c14c81cf1669 0x18dc2f0857904d2) (w 0x20341b783ad0772 0x1de4255874301ba 0x9a6408801f0dd2 0x80c13d81a90ebd))) (q (q (w 0x274c2f080430cde 0x1edc22b83310c6e 0xbbc22884550772 0x9c04c836f075a) (w 0x12ac3bc82690e86 0x9a6408801f0dd2 0x177c1d688ab0771 0x9a413982cb0642)) (q (w 0x12ac04c87f70f46 0x22ac1c942699022 0x9a414082cb0bbe 0x12ac40885cd101a) (w 0x1e4401280270132 0x945e482f30f92 0xe5440642698e86 0x9a415d81888503)))) (q (q (q (w 0x7cc0c582188533 0x23a410f88e28317 0x10c34084d709ce 0x62c597892f0f22) (w 0x81c01280990e86 0xa0414c81f30556 0x123a0c5c80d04d2 0x1edc1a28b7f1aa6)) (q (w 0x940eb80270316 0x351c26b418b8e86 0x20343c88b650f6e 0x62456186a900c6) (w 0x37413482070132 0x62c5bc870b1052 0x9c3a1802503ae 0x23341a7841e843f))) (q (q (w 0x1edc6338375086a 0x174c48480430d52 0x181412f81970072 0x29042cd859d0ae6) (w 0x87c112875f0152 0x86c06e828f0132 0x75c5bc870b0546 0x62c41480f90dd2)) (q (w 0x87e0138743004a 0x18d4231830d083d 0xa3c04c843511e6 0x75c5bc870b01ba) (w 0x62c41480f90dd2 0xa040138743004a 0x65c08c88108533 0x1d0c35487910ba6))))) (q (q (q (q (w 0x46610380250132 0xd14181805b0711 0x89408c875e85df 0x1edc14c86a90312) (w 0x86c10f87c905de 0x1d0c0eb818b0546 0x4661348027004a 0x2640c4c2cd0f21)) (q (w 0x2a520c5c269040e 0x104c2e68233015e 0x177c47488ab0902 0x374087818b0bae) (w 0x43e14081190132 0x120420d823b1019 0x1fdc3d185df1156 0x10dc01284d10132))) (q (q (w 0x204400f86e9004e 0x22a10fc2810232 0x264087818b0526 0x87c08c877904d2) (w 0x22c1498188821f 0x87c087870b01c6 0x1de413482070132 0x43e08c801f0dd2)) (q (w 0x136c41885d70311 0x73c14984e5091e 0x81c04c80e30116 0x7c374877904d2) (w 0x9c01283450232 0x43c3db806d0ebe 0x73c00a89088313 0x1744d080e70116)))) (q (q (q (w 0x1edc1a281890e16 0x1de400f86e9021e 0x9401382690232 0x12e2045c0990e86) (w 0x174a04cc1c9037e 0x22c3f340e7835a 0xa8c0f98bf48117 0x43e0d581fd17de)) (q (w 0x12e41ba84bd12a5 0xcc434b800f0732 0x7145e9861f0426 0x81c01c80430f12) (w 0x6ac484877f03fa 0xe45da81d70f1e 0x99c46741198356 0xc9208cc1d70232))) (q (q (w 0x6ac4678013168e 0x7d447341898232 0x2e2c0e48c27167e 0x1e245a5848b044e) (w 0x46419281890356 0x62601281198e5a 0x62408c898903dd 0x7144ed81ee8317)) (q (w 0x7b40c481190432 0x6ac0c5820311fe 0x89c011418b8e5a 0x1cb41098215167e) (w 0xbac0c581890232 0x307208cc72d0316 0x11e400d41898ae6 0x73e5a3808a8317)))))) (q (q (q (q (q (w 0x7b622c845b11b5 0x31240a486a3067d 0x1ac210fc46d0d82 0x10dc10f42258672) (w 0x1afc07b8224843f 0x3334624846d043e 0x22a10fc6c10292 0x11c3a642259556)) (q (w 0x11c3dc42338d26 0x5643f442678d56 0x22a0acc70d0d56 0x11c64842698a3a) (w 0x75c15080228503 0xa4c02889088527 0x40a028c05b0ffa 0x16c3fe894f1546))) (q (q (w 0x1460288c330606 0x29042cd81890045 0x3e43868a910152 0x62606e891d01f6) (w 0x166c2b98c19183d 0x4c40548a4101fe 0x253c4b3828f01ba 0x65c03187610312)) (q (w 0x5402d80510f96 0xaec60b40639212 0x9743c98b3503e6 0x65c16685d7116a) (w 0xaac1008205040e 0x1b402d87610f26 0x35a149c2a70403 0x2e54430855b07de)))) (q (q (q (w 0x13c43c98261121e 0x9c1148bc716be 0x86c12f88b50bae 0x3d44a482a300de) (w 0x6241c3870d129e 0x1b43b0820100c6 0x2cd40fc8197040e 0x1f2c00a80070022)) (q (w 0x24246a9829300a2 0x62602d896681af 0xa9c5e3805b12c9 0x18a0fcc1890aca) (w 0x7cc5e382b91522 0x1e4a100cb350312 0x4400380d106f6 0x90c12380630292))) (q (q (w 0x24240988189178e 0x8060fc82010546 0x1e4c355815700c5 0x7e459a82010426) (w 0x22742f1856280c7 0x178441782b3056a 0xfd431b862b11ba 0x13ac23f83b307f2)) (q (w 0x35c3f4879308ba 0xe2c03781490d56 0x25243b084d10662 0x1f6c0cb88050f96) (w 0x1bac48e8389070e 0x14400880150352 0x3d407d82051aa6 0x81c031870d00b6))))) (q (q (q (q (w 0x1fec0fc80dd166a 0x2f1a028c1890e4e 0x7f40cf8063857e 0x1f6a06bc2a70aca) (w 0x1f2c1ba8a5f0886 0x2c4c09c8399012e 0x23a413386ab0276 0x2f1c2eb8b8f1062)) (q (w 0x81c0f982cd101e 0x1443dc87fd01ae 0xa9c3b0870d0556 0x2f1a06bc9a90aca) (w 0x55c15e86ab171e 0x15943c980d71522 0x2f1a06bc70d054e 0x35c02b8b4312ce))) (q (q (w 0x9206bc565054e 0x55c1cc86811296 0x1c345b3804d0d56 0x1e4c634880f01aa) (w 0x1ee4155865f0352 0x35606b848f00a2 0xa9a06bc9870409 0xa9a06ac2a901aa)) (q (w 0x18e0eb856500c6 0xaa423c8ac10cbd 0x7245a58b4f054e 0x18c06a89fb0342) (w 0x1ac03a406383ae 0x203c3c9815714c6 0x1c3403187b901ba 0x1340eb80510d56)))) (q (q (q (w 0xec4012406380ae 0x18c012406b80c6 0xa040f4866280eb 0x203c1cc82110612) (w 0x9dc13a89110c0a 0x2a458989cb0b3a 0x8c10d822b0ec2 0x1f2c03a87b90e4e)) (q (w 0x1aac0ac879300d6 0x1c340318043009a 0x18c61b406b80ae 0x36a035c05b00d6) (w 0x1d60e684cf0396 0x1ada0acc8470959 0x54c3454189843e 0x55c35741538d1e))) (q (q (w 0x201a0a9c15302ce 0x35843c74157978a 0x6861df808a82cf 0x22a0e4c2270115) (w 0x14a404541cb8452 0x7a628c808a839b 0x14ba0fcc48b0115 0x140c24842018a06)) (q (w 0x8a6288808a844f 0x22a121c5150115 0x149c04542818a1e 0x16002808a8527) (w 0x22a14cc3bb0115 0x140c1e242b9877a 0xaf628183c88577 0x22a179c5130115)))))))) (q (q (q (q (q (q (q (w 0x2604045422b8456 0xc86281848e8613 0x22a192c9b50115 0x2acc0454339934e) (w 0xdee42f808a86df 0x22a1c9ca550115 0x204c04543b3955a 0xeee2818a708773)) (q (w 0x22a1dec50312e9 0x1ca404543bf8c86 0xde01b808a878b 0x22a1e3cab10115) (w 0x140c52b42498492 0xf5e58e808a8793 0x22a1f1ca510115 0x2f5c04543ef95a6))) (q (q (w 0xfe64fc808a87eb 0x22a20fc5610115 0x29d40454435956a 0x916122808a8897) (w 0x22a22ac9af0115 0x301c045446d9812 0x123e52f808a8917 0x22a248c6550115)) (q (w 0x13a4045431f863e 0x12ce28b808a8957 0x22a263c50318c1 0x140c57044cf9962) (w 0x136e2818cd489af 0x22a271c5030b99 0x206c045407b80f6 0x13ae4fb808a89d3)))) (q (q (q (w 0x22a239c4730115 0x2d2c04542fb85f6 0x14162bf808a89fb 0x22220edc1db0115) (w 0x140c4f345098a06 0x9e28180268a1f 0x22a012c5030049 0x140c4db45119122)) (q (w 0x9f6281827c8a27 0x22a187c503061d 0x140c00f41e783ce 0x21e043808a803f) (w 0x22a18ec5030639 0x1294045419d833a 0x3c6078808a894b 0x22a281c503175d))) (q (q (w 0x404045446988d2 0x22e1d8808a8203 0x21721d8ca670d2d 0x74a28ac73d04f6) (w 0xe40d941d38172 0xa8424881da8a2f 0x255c59a848d03a2 0x5cc2a781e883a3)) (q (w 0x256a28cc2a303b7 0x9ec15180510486 0x75c46e87350556 0x146e23e86370bc2) (w 0x146c23481270211 0x255c31882071222 0x52441681b308fa 0x104c0d681d3019e))))) (q (q (q (q (w 0x143c02b80b9028a 0x29dc5b080fb130e 0x7d42ad41d3802a 0x72c24982e9032a) (w 0x7440fb8519053a 0x261c28781d308ae 0x6b400a819f14ee 0x145c02b8b6101f6)) (q (w 0x74602b8b6101f6 0x1f6a0e9c1a11249 0x4aa0fbc7cd0836 0xe7431f41038206) (w 0xa761ca8a048257 0xea2174c2dd18c9 0xd76274848b06ba 0xe760678d2b0e91))) (q (q (w 0x11163c984450dd5 0x1db2224c4490f25 0x11a63b186d302ca 0x34940d2827b053d) (w 0x1bca14fc1b3149a 0x1dac3b687691382 0x962245c1a50da6 0x5ac0ae419b8336)) (q (w 0x5740af878482bb 0x147c1fa415d8312 0x1d64523887f0906 0x1d5c1dc82fb05ce) (w 0x21b40da813e82bf 0x11ac3ae815f094a 0x18ac417875708ce 0x115c23e862f109a)))) (q (q (q (w 0x8fa09fc761073a 0x23141ca8bed07a2 0x1d4c0da8b4482bf 0xe74209886d0ec2) (w 0x12343ab83f50a3e 0x68422884571322 0x1cfc501847e8313 0xb9c3a68753073a)) (q (w 0xcc40c483b9006e 0xc244c882e508ae 0x12340d0832508a2 0xd343ae41898eae) (w 0x1bc41ce8749036a 0x1d4c20980970ec2 0x2cc4a280dd0772 0x68420883c708a2))) (q (q (w 0xbee04b813684b3 0x11ac31b8be906fa 0xfbc209875308fa 0x6841ce80fb0de2) (w 0xc2622b8757078e 0x104c25b813f0311 0x11b41f789870026 0x6843a98757091e)) (q (w 0x62406e83088313 0x1d4c39f8a048313 0xc0c20983098e9a 0x96419882e707de) (w 0x6261ce818909d2 0x7e44e481111235 0xc22088c45101ba 0xe74208899505ce)))))) (q (q (q (q (q (w 0x104c27483310342 0x353c3ae425987de 0x104c27483450e9a 0x20c4315875307de) (w 0xe7405c86f1026e 0x114406e8259012e 0xba408843098342 0x1bc43a98309091a)) (q (w 0x96404b80b30172 0xe7404583ef0826 0x2344088c1a10312 0x261c5f542598eae) (w 0x104c3a98189027e 0x6840888259063e 0x234c096411187de 0xd3c1db8b910c56))) (q (q (w 0x17f4309833d05b2 0x20741bb8abb005e 0x10dc1ce874b0e22 0xe542688111034a) (w 0x18ac4698d4e805f 0x4441ce802f11d2 0x4b61e7823e805f 0x694052802f0eb9)) (q (w 0x156a017c7530222 0x12cc0f484470b02 0x18cc273851f0766 0x1d843a98395107e) (w 0x7e41fb839d0eba 0xbb43ac837b097a 0xbc1738111034a 0x15e02b839a805f)))) (q (q (q (w 0x15a09fca7f1581 0x89c0ef418983ae 0xb2a0c4c01b0312 0x74400d425984f6) (w 0xba6452801a85b3 0xdfa184c34904b1 0x1b8218fc49f0936 0x5942168331161a)) (q (w 0x1fb417683611196 0x1b43d783e3072a 0x236451383ad045a 0xc741fa85111216) (w 0x1274250849b063e 0x6440c9818d167e 0xcca18ec7f50fbe 0x127c24d831d06fe))) (q (q (w 0x6c07d88e4863b 0x8fc04b87030f5e 0x171c462825b149e 0x12fc29c867b0ce2) (w 0x2cfc3fe8c17144e 0x6340c9819111b2 0x86c3fa87ed0eae 0x6442b883f50046)) (q (w 0xfe448583ad031a 0xe0c24d84a1004a 0x6365c18193063a 0xff20c8c0bd0a05) (w 0x56c3c74193924e 0xc7e32d8500863b 0x24242ea829b0ab5 0x6c00882c90e56))))) (q (q (q (q (w 0x111c1da802305e6 0x2c009894f0712 0xb2448b82ba8593 0x9415c42bb876a) (w 0xed44a782bb1146 0xaee0c6800b0026 0xb8c16f83ab0769 0x21ba164c2bb0786)) (q (w 0x21541fe43258316 0x4a219ec41b0667 0x122c19981751142 0x62c42e873d193a) (w 0x6941d680970a8e 0x2fc16483c307ca 0xaec5ac806d0716 0xf0c171834b064a))) (q (q (w 0xed400580130712 0xcf43c141298576 0x20b2164c7db0f9a 0xc9404b82c90252) (w 0xb8c1a58011039e 0x2c00983890786 0xaec15e83b50716 0x2872094c3ad034a)) (q (w 0x4a414c84071146 0x140f442bb831a 0xb2626e8908800b 0x13441b5822d0009) (w 0x4415d82c90b26 0x4a4203800b0712 0x9c036801b08f2 0x14005894e800b)))) (q (q (q (w 0x682002c129080e 0x6cc0028129004a 0xaf2002c0050252 0x5ec5d480b901f6) (w 0xac402f8d350446 0x15f40468019020a 0x16942d185850b72 0x90418c83dd00fe)) (q (w 0x32412d81b903c2 0x171c43082590196 0x64c30e85e10b22 0x2bac3f483fd0d06) (w 0x1f7438e83ad012e 0x1d4c360878504f2 0x69200cc06d000a 0x6600280190172))) (q (q (w 0xed41fe838b13a9 0xeb404b81a5173a 0x17c05c800480bf 0x6600280ab0032) (w 0xcfa02fc9a10035 0x640b4815d13fa 0xba2094c0050156 0x4c1c48129089a)) (q (w 0x640a4800500b2 0x660c682e4800b 0x21b202cc18d10a5 0x6344684129831a) (w 0x6e60c689e282f7 0x6520f0c18d0af5 0x63440f4195831a 0xaee0c683be8447))))))) (q (q (q (q (q (q (w 0x2a8a15ec18d1285 0x6341eb42c9831a 0xb960c6895e85c7 0x105a18cc18d17a5) (w 0x6342474325831a 0xd260c6899a867b 0x309a1a5c18d09d5 0x634032434f831a)) (q (w 0xdde0c688a280cb 0x24a08bc18d022d 0x6345374093831a 0xe0e0c684a486f7) (w 0x4021cdc18d09a5 0x2842424101831a 0x32425a80ca831b 0x2a4427435386a6))) (q (q (w 0x1418043b38f2e 0x151c3cc430193d2 0xefe0e8872e876f 0x1e6a1e1c4bd133d) (w 0x106c3cd43cf82b6 0x1e5c16a82d107f6 0xf8e01f82e487af 0xd141728623006d)) (q (w 0xdc17243e58342 0x1d941db81a1068a 0xdc23c873a806f 0xfbc48e40378e5e) (w 0xde01b88630606 0xc0e02d830303c1 0xdc397848d078a 0xaf602d82bc806f)))) (q (q (q (w 0xfde39783b788f2 0x1d942a382ef0f31 0xde397803707ee 0x1e9452388f507ad) (w 0x1e743d082d705a2 0xd145bf4037806e 0xfde3978025004e 0xc841fb85410ec9)) (q (w 0x20743cd4037806e 0x291c324860707ef 0xb4c16887a507f3 0x1e543d0879d05ae) (w 0x18141fb4037806e 0x62437b83b30c32 0xdc3d082d305a2 0x207454e8d388767))) (q (q (w 0xf3c3d2879b04f6 0xecc0e886f70efa 0x943d082d305a2 0x74639785410eca) (w 0x75c0e88d530f29 0x1cbc2a080250eca 0x2540ca41d1806e 0x7e40eb849103aa)) (q (w 0xb4c16883f6812b 0x7544ac879483ab 0xf1c1eb86190c0a 0x1d942a387a50f32) (w 0x1e8412a81f9012a 0x165c4e641d58e5e 0x1bdc1028043009a 0x249406e80fb0542))))) (q (q (q (q (w 0xb440d681df0486 0x1cbc27a879505a6 0x93c01185430f32 0xdc0e881d50f3e) (w 0x7e404a83c683a3 0x75620d87a4812b 0xb4c16883951196 0xece3cb824f85aa)) (q (w 0x1d2c127806d0f29 0x1e843cb879b03a2 0x291c567879c849f 0x207430189830f4a) (w 0x1d2c16b82d305a2 0x6843d0879b03a2 0x10bc3ca43cf849e 0x1d2c12781a1079e))) (q (q (w 0x2f43a5424f83a2 0xecc3cd43cf83a2 0x1d2a1d9c7a1079e 0xece1d981d10a0a) (w 0x1d2c1d981af0671 0xfe43ce43b383a2 0xb5c16982d10766 0x1d2c28287a10f4a)) (q (w 0x7e44d242d783a2 0xb5c2a387648767 0x103a127c24f0f32 0xf244c380150a1e) (w 0x2ec12780f701ea 0x281216bc1d10e96 0xb443d28397084e 0x52449086b905a6)))) (q (q (q (w 0xb5c0a081710d32 0x2ee0e8874b0176 0x2ec3ca805d0e5d 0x7443a582d7102e) (w 0x744036874a8177 0x9c02189fe8283 0x1a64302817106f2 0x232c1fd83970c32)) (q (w 0x1e5c16a82d305a2 0x5043ca824f0176 0x2b41cf80268283 0x1d2c0a0841d0d72) (w 0x93c05d879703a2 0xa743d040ad8f36 0xb4c168806d0f2a 0x7443a5877d02ca))) (q (q (w 0xefc3b240bb83aa 0x2ec3cb824f0a82 0x2b63cd80ad0dae 0xdf416780a70275) (w 0x20743d040a78bc2 0xb3205dc2d305a2 0x81c2f089cd145a 0xe40fe86090086)) (q (w 0xb440d581d70176 0x2b437b815b05a6 0x1b43ca879b0efa 0x15043b28037004a) (w 0x1cbc0e8874b049e 0xd842838632806f 0x11a4198829c815b 0x9c2a0801f04fa)))))) (q (q (q (q (q (w 0x69417684e3098e 0xe5425f80ac8177 0x5060d6801a815b 0x59602480ef0271) (w 0x7461f484710ab5 0x75c5af810703f9 0x1dda083c321004a 0x49450341838306)) (q (w 0x175c135826f059a 0x4e4424883104e6 0xe40fe8043040e 0x7560d5811903ae) (w 0x12e42ce84bd19bd 0x32ec63d82e707da 0x4640d581d51646 0x9403685410262))) (q (q (w 0x20c429884c683fb 0x31ec10883ed0732 0x1b46128cbb1932 0x6a423c8106849f) (w 0x940c181fd049e 0x940d485d30a82 0x2f407e80ba820f 0x15040c1801f0a06)) (q (w 0x2ee602806d1976 0x4fa083c131020e 0x10c04b85e10586 0x353c4ee88210c6e) (w 0x4fe1ca81ab0232 0x138c62a80b50791 0x32ec0c184c7027e 0x9408381ab03aa)))) (q (q (q (w 0x2d600d806d0a82 0x3202083c0fb0d21 0x6b466d8c05046a 0x81c10882030d2a) (w 0xc3c6128185059e 0x7c369823b09b6 0x14fc1f985410ede 0xbbc65d853d1932)) (q (w 0x1db401b8027004a 0x5140a488df0a82 0x237c00d8777004e 0x60e0218541004e) (w 0x174207ec0fd08a5 0x2bf426f832105fa 0x9c07e817b0aa2 0xa720eac025003e))) (q (q (w 0x7f6208840d05ce 0x84170817700e5 0xebc0fe81b91056 0x32ec02386951252) (w 0x1bcc6498c990086 0x7c61084c70a82 0x60c0ea83430662 0x7541a28025004e)) (q (w 0x6c0c18025004e 0x261c22685088043 0x6c0eb80390352 0x840218025004e) (w 0x2dfc0d68320808f 0x11c01cc01b0072 0x8602180250042 0x2182023c0250316))))) (q (q (q (q (w 0x309426382070476 0x14f429f872b1926 0x1dbc64c80bd07e6 0x1bcc00f86d30296) (w 0x2cc64085410172 0x11c00d8cbb006e 0x9c0108013129e 0x652010c043004a)) (q (w 0x75c4978b630aca 0x1a5c0a886f4808f 0x35320a5c1530d6e 0x2912030c16d00c2) (w 0x54601b845b08b2 0x7e427e83c303d1 0x97410d81970046 0x54e2b9884d04b6))) (q (q (w 0x5b60d981a114d5 0x5de00c8383155d 0x5dc16e83070575 0x5b60b681f906de) (w 0xc1c50b82430821 0x10fc23e41778c2a 0x604608871e8307 0x374023417d82fa)) (q (w 0x6065898a410086 0x6b612d88c9026d 0x2df20c3c15b030d 0x316a0dcc1950632) (w 0x75601280230456 0x68c68c84730371 0x68e0ea80bd0672 0x189c2e18cc908c9)))) (q (q (q (w 0xaac2f4826f037a 0x28142ad8391071a 0x1b1c62084d90392 0xf2c1e283e9099e) (w 0xcc41a180190252 0xb9417380150fca 0x263c208841302f6 0x31b4407854708aa)) (q (w 0x1fcc0d18777110e 0x2f403687b50f1e 0x324a0d1c03703aa 0x3fa0d1c1a30782) (w 0xaa415182c105b2 0x261c0d081b99a32 0x9c2268038837b 0x261c00681bd188a))) (q (q (w 0x340458cee801b 0xedc00d400d8372 0x2a4c06b4039981e 0x3400d895b0486) (w 0x303c0138d190072 0x11f411b8150801b 0xc2c426862b0a6e 0x208445e859b1062)) (q (w 0xe60548a411186 0x11f411b831302a1 0x213431585370a72 0x20840d6859b1062) (w 0x3444340d7826e 0x601b8000801b 0x13b20a8c0370ad1 0xdc46d41b9806e))))))))) (q (q (q (q (q (q (q (q (w 0x75e01b85ee837b 0x17e20f4c0370ab9 0xdc11e41fd806e 0x20e01b8082847b) (w 0x12ba127c0370e6d 0xdc55f426b806e 0xaee01b85ba84fb 0xf6a168c03717d9)) (q (w 0xdc6ad42d3806e 0x1a601b806885ab 0xe3a16bc0370851 0xdc04d42dd806e) (w 0x7c601b81f08137 0x44a095c0370255 0xdc11d4113806e 0x7b601b81ec8477))) (q (q (w 0xd4a0afc03702bd 0xb409b4037806e 0xdf42c8806910ae 0x11f44a086370bc2) (w 0x2cc22b875d0d8e 0xcf42288097017a 0x104c0d087230fe6 0x11f2034c15b07de)) (q (w 0x163431580c9021a 0xd4456e859b1062 0x4360ad8279013a 0x313a04fc22b013d) (w 0x6c10982150492 0xd8c1a18041091a 0x11ac1ae82e50d4e 0x10443da83070c6a)))) (q (q (q (w 0xb840598129132a 0x3e4373810d0d8e 0x1e3c098806901ba 0xfbc209808b0fca) (w 0x6844c3809f0eba 0x10408387088083 0x1c22006c00d0116 0x224c620815b19f2)) (q (w 0x6a020c7e50f1e 0x41401940698606 0x27e09880e48067 0x39605484751481) (w 0x6f2082c1a108a1 0x96c499822103d2 0x6f64ab801a820f 0x120418a845b05a5))) (q (q (w 0x22ac06580c908fa 0x6b401685c50b1e 0x2740aa80c704b6 0x12040778036805b) (w 0x15dc455813708fa 0xde04e81550b1e 0xf7404685871429 0x8dc0aa80c900fe)) (q (w 0xc4c08382ba80ff 0x11f424080ef08b6 0x16444188637026e 0x14e411b807f0b16) (w 0xdc33c85c5126a 0x109c0aa809d005a 0x1ee413f86ba805b 0x1fe0f48562806f))))) (q (q (q (q (w 0x1c22046c1f90895 0x56c37940c7863a 0xb1409740cb8ec6 0xe541ff40ef8076) (w 0x1b1c15b8420820f 0x8e418b81ba82ab 0x18ac16682cf1a9e 0x7ac56041bb8bae)) (q (w 0x13241358a0a83d7 0x7b2110c20f0416 0x10f41b9830d03d2 0x165a075c16501d6) (w 0x7412641658426 0x24400c41ed8166 0x5960b2801a846f 0x1c2057c0af16a1))) (q (q (w 0x512038c07906d2 0x8e605c84cd0292 0x4a401e807700e5 0x165c00e8c210292) (w 0xcba124c23906b6 0xec00c819505fa 0x218c039403b807a 0x34c06c80910076)) (q (w 0x2cc00e824903da 0x5241ad8c210b2e 0x33043f0403b8472 0x1ce065876c807b) (w 0xd6a065c2390b2d 0x32e11c80cb003a 0x80c10281c5069d 0x6a102c01b0407)))) (q (q (q (w 0x9ae0e28249971a 0x3640e281650329 0xb8400c807103da 0x2cc069809110c6) (w 0x165c610835b0196 0xa2a048c2390292 0x156c10082f304e2 0x92c135819481a7)) (q (w 0x52406680ef025e 0x4a41b482231842 0xd6c048803b0b2e 0x9242cb40cd8472) (w 0x19c0df801681df 0x165c162819501de 0x30840a480d1011e 0x137c0d9406786b6))) (q (q (w 0x156c10082810342 0x334068808f00ce 0x308406581490806 0xd9c02c82230166) (w 0x24401d842b0252 0x102033c23906b6 0x156c081851f018a 0x4742098c210716)) (q (w 0x88c227836706d2 0x2a4c038820700b2 0xf40a481290196 0x2cc0338411060e) (w 0x165c1ad80910856 0x6a01dc03b0472 0x23c0ca8041842a 0x30841ad814901a2)))))) (q (q (q (q (q (w 0x7140ca40598b2e 0xec16280590496 0x5240338a9300e2 0x165c0598c210196) (w 0x8e41ad80910252 0x1664c780188077 0x19e369814d0de5 0x3092047c46f0209)) (q (w 0x19e00f854100ce 0x284a015c02b0035 0xef403d409182e2 0x2ce1b283770032) (w 0x33f46828b2119f5 0x140a240c58f1a 0x6e45c840cb80ba 0x3462e3825a819b))) (q (q (w 0xb32077c34b0035 0x77c00d4103855e 0x5360a9862e825f 0x96a068c0d10c39) (w 0x19ec33885c70d3a 0x6e60c0801a82cb 0x6e20dfc7350035 0x20cc0c041df86fa)) (q (w 0x6a0c0c01b1a72 0x67400d4047808e 0x7b65de801a833b 0x2b02100c8590f99) (w 0x84c07942158406 0x48408d806481e7 0x2a4017874c80cb 0xb2c10883b0805f)))) (q (q (q (w 0x231416d411b859a 0x2e4411887b88243 0x6ac0f582148447 0x75e21181d683d7) (w 0x25c054816d0349 0x22141578d6e842b 0x6de0f48151036e 0x327211cc24f0ac5)) (q (w 0x1402125c4130602 0x6a0ddc3950376 0x9e647b826b8766 0x4dc5c880eb1a9d) (w 0x54c2cd862f0c06 0x6143b68395042a 0x1dbc389877b0e8e 0x221c13c8547004e))) (q (q (w 0x4da075cc6b004e 0x176c2cd8259052a 0x1d4413d821502a6 0x9e4075876b0fb6) (w 0x9e603680eb804e 0x54c06b862f0305 0x6143b6824b042a 0x3ac3b7877b0e8e)) (q (w 0x35e2a3802704f2 0x4dc2ed829504b1 0x7dc0c1cd4502a6 0x8543e681c3034a) (w 0x9ec3eb876b03f2 0x35c3a888f70fb6 0x32e401380eb04f2 0x35c098807281af))))) (q (q (q (q (w 0x6ae0d5891281d7 0x4c4686854701d5 0x8dc03a40d781ae 0xe0c0fc84fd0c5a) (w 0x9cc512808880eb 0x83c03f4089859e 0x2e4431b85e10112 0x38415a82b30216)) (q (w 0x2d400f86d301be 0x1fe3b787130eee 0x177c11d88ab10c9 0x1b4c03f8ad90113) (w 0x1dbc2688437003e 0x1d9c3b683950ef6 0xe54044407f8eee 0x38406f81e88113))) (q (q (w 0x2084212827c816b 0x10940eb40eb8816 0x12447889dd066e 0x158c05a80eb049e) (w 0xad4159820f1612 0x22405ac259059e 0x1d1c0c2801f0da6 0x134406b843700fe)) (q (w 0xe543bd87130ede 0x1fe3bb87670eda 0x1fa075c65b0375 0x534432407f8a82) (w 0x614085c1a5042a 0x6c1d980950e8e 0x1dec3b68777072a 0x290204ac07f01ae)))) (q (q (q (w 0x176c2cd8259052a 0x70e13d81530377 0xb8a0ebc07f04d5 0x3aa0f4c0dd138e) (w 0x258a075c5d70206 0x168c156821d04ea 0x884105820f0c9a 0x20c420a891101d6)) (q (w 0x2904410840b0b3a 0xe544f5801b03d2 0x1fec3938761101e 0x23340fc84d10946) (w 0x2341d6818681d7 0x69420d875d03f6 0x23606b81f9078e 0x178465f82590da1))) (q (q (w 0xeb406e80e3052a 0x353c19988210c6e 0x3ac20d808d072a 0x35c0fc83c7034a) (w 0x75c1e381a5005e 0x25403f81f901ae 0x54c0dd81a4811b 0x1d4c46b83c7042a)) (q (w 0x25404687e904d6 0x23603f81f901ae 0x8540d2841b0305 0x75c3a68d3b078e) (w 0x1d9c3dc87ab0f6a 0x35c03f81f9011a 0xd1457c801a80ff 0x309403fc0d700fe))))))) (q (q (q (q (q (q (w 0x25603f8118811b 0xa5c2e385e5039d 0x275c410863705ce 0x8540d2841b10ca) (w 0x7e404a8749078e 0x1d8c06b8127011a 0x1fe03f87850f26 0x2340fc8af918b1)) (q (w 0x1fe06b807f068a 0x23612c81530bb5 0x25603f813100cd 0x7e40d789eb00e9) (w 0x69c21a8c1a81d7 0xe0c03a82170022 0x7407581f913d6 0x30841ad814901ae))) (q (q (w 0x25403f81310b2e 0x8c4111880e80eb 0x125424b8a0a80ff 0x3ae03a8024812b) (w 0x6a081c0751865 0xffc0c1c0430356 0x4ea0c3c7670342 0x90c1ff413b8306)) (q (w 0x6c0f58043160a 0x18dc1be813b012e 0x61c0d288650046 0x1d9c3b68777072a) (w 0x40c06b80eb00ea 0x60e0d08ace8277 0x4fc06e80e303c9 0x1ecc01181d50486)))) (q (q (q (w 0x26940c181a50836 0x3ac03a80d70036 0x1d4650813b0206 0x6c02681aa8277) (w 0x1d4098813b0b2e 0x4fe05481c28277 0x54a0c1c33d0349 0x353c0b6862f012e)) (q (w 0x42c0c28747010e 0x1d1c0c28777072a 0x40c07580d70ece 0xa54046410b8276) (w 0x5b410d8097035a 0x61e088827b0046 0x61c0d2813f1879 0x40c07580d70216))) (q (q (w 0x1d465080750276 0x1cc2a28cfc8217 0x1d4098810b00e7 0x8b209dc06d0217) (w 0xed20c3c3f1048e 0x104c06e88210716 0x9720d3c0970602 0x115c0cb847d0b7e)) (q (w 0x69c2368105130a 0x104c13d89e5012e 0x69e18081110342 0x6ae09d80751879) (w 0x22d427c86711819 0x18bc52782cf10ca 0x8c0a9821b0bb6 0x2a413d813f0eee))))) (q (q (q (q (w 0x1d40d381a50356 0x3ac081813b0216 0x1cc03a8ca101ae 0x7ba039c13100ea) (w 0x114a039c07300ea 0x35e06e80e3198a 0x2ee09880bb0035 0x2ec3a381850169)) (q (w 0xe5400f86d30112 0x326421b84d10ece 0x1ddc389876f004e 0x84403040b580e6) (w 0x24c02a869500c3 0x3f40c2845708ce 0xd1426f801f00da 0xc843bb80b518b2))) (q (q (w 0x150403980270262 0x6a05ac025098e 0x2d461240bb8322 0x16845d08202816b) (w 0x1ad40ba804d0352 0x28e41068c870036 0x1d9c03d80bd072a 0x3ae446885d00da)) (q (w 0xe4c03d80b3143d 0x213468f82588167 0x18dc317820b0bc2 0x1c4c3b78b9104ae) (w 0x3f408b876681fb 0x2e845ae81950362 0x321c1c981750166 0x61401680610d6a)))) (q (q (q (w 0x37405a80eb0e8e 0x12fc389876f0066 0x1dac21f84431542 0x1cc446885d013e) (w 0x1b459387468067 0xd843158767118a 0xcc0d28c9d0462 0x2a84039888d10ba)) (q (w 0x1db43b5843f0882 0x13c416280d28067 0x30c1c982891526 0x9bc0e48c4b0406) (w 0x6a405e8b29041a 0x1ec00d82011a1e 0x217404f88f700da 0x2d43eb8073111a))) (q (q (w 0x3294207409f8a8e 0x14e432084130912 0x25c417884d047a 0x9644b185d70bb6) (w 0x12fc04f83d90a2a 0x21742b580b50fae 0xa5414b8073111a 0x258a04fc5470e36)) (q (w 0x30e1ec87bb0a2a 0x34e0fb8d0f0135 0x30c03680c10402 0xa5438d809f034a) (w 0x22340198547052e 0xce05a80730262 0x123426880010b55 0x38406f80bd078e)))))) (q (q (q (q (q (w 0x68419e8cbf0da6 0x638980dd086e 0x106c1ca874507d5 0xbb43bb876d013f) (w 0x6943b9806d0ece 0x2d4019877b0002 0x32fc36940c180e6 0x64c33d83ad03e2)) (q (w 0x1db4054841b181a 0x1d1c0c28777097e 0x1dcc00081a50182 0xcc05a80730ef6) (w 0x2f419e400181ba 0x178450c826e8183 0xe9457586090162 0x6940d487e906c2))) (q (q (w 0x32fc08283ad0036 0x1ee4407833108de 0x37440280d70dd6 0x30e036829501c6) (w 0x2cac37382ed013d 0xcca06bc131121a 0x37e4758395026a 0xb2c25682830331)) (q (w 0x186424485e1112a 0x8fc32085b30c3a 0x200415b823d02a2 0x3a407680df0e46) (w 0x168405886ba81bf 0x6c070c273050a 0x1ed43d884bf0cc2 0x114c1d6833101be)))) (q (q (q (w 0x69406b846f197e 0x38c06e80c1010e 0x1514061882d04aa 0x2d4039806d052a) (w 0x60a060c0010066 0x1b444b180970152 0x18141d240c39086 0x100430c87e901af)) (q (w 0xd1405487b905da 0x2014619880f0ec2 0x220443240df8662 0x23142f0862b04b2) (w 0x3a620d82db0c3a 0x1d6c0ab827b0cc1 0x20b420d80e9068a 0x4141d681a501be))) (q (q (w 0x30c2378cbf08a6 0x38c14b82950182 0x37401980010a8a 0x605a80730262) (w 0x80c547804d19c9 0x16840d48273050e 0x83435a80b10036 0x12fc0368767072a)) (q (w 0x1dec3bb882d0ee6 0x2cc40e6855a8067 0x3cc1cd8b8d09de 0x244445580cc8183) (w 0x17742ef8423084a 0xe5425f82590cc2 0x1ee03d80c08187 0xe60d28c9d0071))))) (q (q (q (q (w 0x321c06182ab00f6 0x2a3c00d82070422 0x1dbc11a83950d6a 0x1d1c2b588f70ed6) (w 0x1dec3bb84bf0066 0x1ee41687670ee6 0x1ad462a810d0059 0xb63bd87130ede)) (q (w 0xd22060c3a10861 0x2ce09480b315f6 0x3361bb88ef0031 0xa641498187099d) (w 0x15409480b3019a 0x321c00d88f70a16 0xe4059c4bf0182 0x1dac3bd876f005a))) (q (q (w 0x1ddc03d882d0e8e 0x43b98033030a 0x2772016c073016a 0xce02188630826) (w 0x2ca413781c90405 0x6a01cc0bd0352 0x7245e3407b857a 0x6a45a089f116b6)) (q (w 0x11602281b6817b 0xce1ca80330071 0x3362d081a90405 0x6a406681c904e1) (w 0x6c019882c819b 0xce0368c6b0346 0xcc0d280d31059 0x1c6c446806d18d6)))) (q (q (q (w 0x195c44340338a8e 0x96429a83d5055a 0x21342eb811f0a72 0x4e4424859b1062) (w 0x151c3e7871b10ba 0x83c11c81ac81a7 0x2a3c14882ad055e 0x1f3c38d8d0f0186)) (q (w 0x221c41684bf0a8e 0x21742b58c6b0092 0xcc39e851501a6 0x40168073111a) (w 0x59429c4049816a 0x151c059808516d6 0x217425f85150e7a 0x20d414881ac810b))) (q (q (w 0x2234042882c8167 0x221c05987bb0066 0xcc39e85150092 0x2d4039802d0a8e) (w 0x74402c402d8002 0xaac104834309b2 0x964246817b05ca 0x4441e38455131e)) (q (w 0x135414e40338342 0x22c01c4049907e 0x1661a182e48073 0x20b2042c0390035) (w 0x201440785bd072a 0x30e09c859d0c0a 0x1341f380970199 0x21946a7869b1002)))))))) (q (q (q (q (q (q (w 0x185c036882d010e 0x136418862b0b36 0x2140d280c30036 0x3846a240c38272) (w 0x1ed400d882d010e 0x1b409c80c30f72 0xbb431c86ca8187 0x33205ec805017a)) (q (w 0x20b405e804d05f6 0xd32026c0430036 0x334043809701c2 0x1b43da87b9105a) (w 0x30c021804d0036 0x40398085034a 0x1baa026c02d016a 0x41c3f440bd8226))) (q (q (w 0x41c3bb40c3901e 0xcc04b80b30eda 0x20c42eb80c304f6 0x4440d081310272) (w 0x353c20983ee8187 0x16602c8128819b 0x27422a898f0d96 0x18dc1be8137012e)) (q (w 0x68440787e9019a 0x1db4066877681a7 0x18ac01980970166 0x44413d81310bae) (w 0xb9400a83568067 0x4dc04b898f0822 0x6c06980331062 0x4441e380c30086)))) (q (q (q (w 0xe5419d40338342 0xf343f4807f119a 0x1d8417680e51186 0x1cc3fd8805101e) (w 0xdc4026802d086e 0x20c4315859d0c0a 0x200203fc001026e 0x30e20d83e71a9e)) (q (w 0x185c315807f105a 0xbc09b859b1062 0x1cc1b88033034a 0x2d4016804d0002) (w 0x11bc05e403389a2 0x1fe39387fb08ae 0x6c02d8c790279 0x31e202dc89f075a))) (q (q (w 0xeb402d84010086 0x1fc3f4405b913e 0x29042cd861700b6 0x1ee41f281a50152) (w 0x1aea03fc77b0ec2 0x27422a898f00b2 0x9ec3b380b3012e 0x1660d0811107ca)) (q (w 0x1d9c69d802f0165 0x2c22017c0b50e9a 0x30c412c82cf0482 0x1d1c0c287770bce) (w 0x166c426876f0e26 0x1d4a04ec8310bae 0x185c02d84570462 0x4dc418862b0b36))))) (q (q (q (q (w 0x16c13d80b280b7 0x2d40398137013a 0x2c2a02dc4d1086e 0xdda04ec8650716) (w 0x11437786930202 0x17841be81390086 0x1c443a9809d0c6e 0x2a405287470eaa)) (q (w 0x1640d2802f00b6 0x134000803300fe 0xbe09880b5005a 0x86c13d88bd0349) (w 0x8c61e83c70067 0x134017848d1866 0x2d40398001005a 0x27a016ccb90003))) (q (q (w 0x23c3bf81a51692 0x1d8c06e80e30daa 0x120c1738166805f 0xe404b83c70822) (w 0xdf4417801b026e 0x68406686370c56 0x1e3c05a802d005e 0x43c980730efe)) (q (w 0xe620d809a805f 0x49c01c802f0349 0x1d8c38a80b50efe 0x1e14039878b0f26) (w 0x3c4080402f8002 0xeb407287488073 0x13a444f81a50012 0xb9c01c83770e32)))) (q (q (q (w 0xdec4a786ef01ba 0xbc0788131068a 0x7bc0168001016a 0x15468440018002) (w 0xe041c282e7148e 0x56c039882c8013 0xbe65c802d8002 0x196c32e815f0a75)) (q (w 0x219c5b640458836 0x1e2c1f388fb0c32 0x1365a4877f0836 0x4cc00b81970549) (w 0xea418d804d012e 0x424103807900e2 0x1e3c09384bf008a 0x19c0f780f1003a))) (q (q (w 0x1c540a4877f1692 0x165c1ad80730f16 0xb43c987850262 0x10dc000803b034a) (w 0xddc3774045805e 0x19c0f780f10072 0x4c42cb802f008a 0xb3a000c02d0002)) (q (w 0x58c3b3402d841e 0xb613b802c805f 0xe649489bb0329 0xe22022ccdd0f71) (w 0xae4172404d912e 0x20bc0048377074e 0x261a2809d0c56 0x6601f81010031)))))) (q (q (w 0x1ee401b804512a1 0x14e201bc7b50f62 0x1741f1404584fe 0xcea02ac3450196) (w 0xe545c882ed012a 0xf1a02cc419082a 0x69202dc0cd1412 0x94202cc0cd00b2)) (w 0xf44064825b0102 0x262c01f83aa80cf 0x17600d834500ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(2,14161666199),(4,2620635682578318239384603840447389027709673504),(6,118210050277488),(12,581898014790623513254827245682),(13,174),(15,12483534963),(16,14429347855),(17,1917106),(18,1917043),(19,1785971),(20,120410416078912),(21,842260001467932702),(22,11806425149669825126432),(23,927843784329928762),(24,15705260215),(25,529892440708975342364601344026),(26,128657491460124),(27,113647513473874140777267255),(28,8670793972343089799310),(29,1761313),(30,126454441230369),(31,1058466322848489614),(32,11879653521),(34,13872496536165005320217),(35,129205166882958),(36,279806791481530298336880934944),(37,1277980),(38,932356185285542030),(40,932347938948333688),(41,115456841883737),(42,8670956116773082235039),(43,127005338452127),(44,33618463044419340643590562003483323048448003530784),(45,2442224272982897823908383250905566832826302496),(46,8670956116775028383888),(47,113813011087519),(48,4169401060404111015953),(49,1058448728514486392),(50,66800678634038988901654678),(51,3456996641465469893922132745279047234392104982),(52,119311441756367),(53,102816082419832),(54,1695927),(58,129208119935007),(59,1187983),(61,14430101654),(62,102264782405665),(65,465561775529117575924051373723523234783266),(66,120410953146482),(67,986354846498824281),(68,53337727782238280354887999100576595997),(69,120410952818802),(70,4685536234389827135951622015025174),(72,118208171581585),(73,1067469673812541582),(76,127006882013353),(77,18943588268311194510422012578471624736),(78,871580820129416288927610495008),(81,102815948218510),(83,1072108970650359255324858507286),(86,2454456322406842629050850762940448),(87,118208171548817),(93,118209983733875),(96,34155991763765507513384977),(97,7140255000989958366141476623351830),(98,15704342561),(99,86868935581729),(102,871575984278145038657843224608),(103,12215115830),(104,1544765462205054998),(105,39050514756235592355887597340688900122),(106,8486344543255389225080),(107,128452537762139101943423050),(114,26297162157928485549760538),(115,1058472918575866001),(119,846779545558401138),(120,129202213765184),(121,129204361732241),(130,990912328974418034),(131,542281209981927381692559122446),(132,1657451112078770224),(135,69823841746828046554751146),(136,986406528108871734),(138,128657491673142),(140,15503646784),(141,96720780832593637364170784),(142,10604183585),(144,1022607993285230248612063797330),(145,15772115120),(146,6899906540717217112215),(147,113256207884352),(149,2292159902540046377447467346436130),(150,103366958025213128301256783),(151,1892578),(160,1892519),(161,1058455326389821582),(165,86871620321313),(166,106696226521751309313826838),(167,8633913983448204361744),(170,846820507706571121248212541495),(171,128658296356969),(172,1292589724481404966),(174,10470228001),(176,66497783087353573571510412),(180,10201727009),(182,127008022642802),(185,124807254859944),(187,1040449723436286066),(189,14832853192),(190,1612415116274950179),(191,100066161795102),(192,581888338956221946707763789855),(194,102266795671609),(196,127006143668339),(197,15772115095),(198,11437526309087280939033),(202,12081004712),(205,93702598165047054264844328),(206,1058448729051570290),(208,120410953375858),(210,1753174),(217,15705260247),(218,12215058489),(220,86446866914381592246091807),(222,129205167063182),(223,1441245343609454624),(228,100617462112370),(229,102816485367922),(233,8634062633025789968498),(236,6491138638914222472583497078161440),(237,851283145856974962),(239,130874890785219214416543775),(240,977397681265098894),(241,532377691032703401500782886926),(243,74055414373065701268734066),(246,12349530271),(247,15704997952),(252,129208120270962),(253,12214730809),(254,55497419007053436558229603100800909382),(255,96768433111182),(258,101716906524814),(262,299615645461932312132623532057),(271,83567246057496),(273,106393072693605826090950688),(274,1017933926738837618),(275,15705333875),(276,134705409581170),(277,102816619585650),(279,8486322015910195494942),(280,12987052816778924843040),(281,7600878292668978028559),(282,299615645461932311582196629529),(289,124808731189362),(290,8670956121171934175346),(292,11812544657),(294,7969808679346279465096),(297,1053959973032108121),(300,11806461178467179749408),(304,12416606375),(305,36572404390318332344270870),(306,6862904951883411439632),(307,927820696128839695),(308,124258908258418),(310,12987543773460409483296),(318,15052993577442286829597),(326,128655343976476),(335,70730203772871276845522976),(348,120410819158130),(353,11141234737),(356,118211392954527),(360,68623707732133950399835851584589914146),(362,123623216746345976574484494),(363,297135835857889432578000748568),(364,14429937823),(366,15053052125886106181711),(369,986400482003206258),(370,120410617757896),(372,113810192195738),(373,127005405601937),(376,8080619748727553458320),(377,134704335839346),(378,13892722831),(379,10738720921),(383,15503999159),(386,13892976806),(388,299610809352780439751368302624),(391,102266796138550),(392,6641625099887354978334),(396,842273747646120104),(399,1855545175863590960),(400,15436898419),(401,102815948292238),(402,842274297670369430),(403,53199193202680189032800401),(404,1892559),(405,120409074057373),(406,102816619552927),(410,846820506821127387566534443087),(415,119859250921505),(416,129206509478058),(426,111229661834623443360555056),(428,15200626076826045120544),(429,10604445729),(431,121510666289355),(437,12148154512),(438,986375740105891982),(439,124259244089458),(443,116562259992721),(446,3547423),(447,129758144512187),(462,12214255649),(465,129205234262170),(466,100949475365906288218857546),(476,986407080079966322),(477,1040433780786192499),(480,12550856816),(483,8338914727845095194738),(489,824246703410585742),(495,120410080764061),(496,963870386419859479),(498,1058466323385409650),(499,103367622153040725921095702),(503,120411020517490),(506,1099002568590942322),(514,849263441162063704976221536281),(516,15638143153),(527,846779546565165170),(528,12618117929805699014681),(536,34155991687204313848086545),(537,13825605713),(540,123616354638624696635285538),(546,10469965857),(548,9664659489),(559,15705006261),(564,102265050841121),(571,111611974123661),(579,450657930411919904025178538010),(580,194621209395299),(582,15705358563),(595,1053962173465026702),(597,1017933376915914866),(600,8634058125026035843231),(605,255041945254986797511415685134),(608,29319845722928921377816598),(609,15975173134247602159645),(610,10671497359),(611,12483190880),(613,129758144315579),(614,1302671),(619,102265185525790),(624,15772000427),(625,117660227362905),(633,55315034689386229911437448),(635,34155991763778151360233489),(642,102816619053134),(644,842273197286178931),(646,12550774955),(649,842273197487636595),(661,1058472916629209118),(662,113811266068649),(664,1020099166546597742856454406176),(677,1695887),(683,128657491427352),(684,10671571097),(690,102816485294234),(693,14631256171),(697,3449143),(712,3547417),(715,10604380193),(723,871575682010008341325995057232),(725,1783488131715776570),(727,10884029392041627942946),(739,3547447),(752,3547457),(760,3252579),(765,1860102650487038022),(767,10588940058399664103456),(768,11437733493362508881970),(770,3481935),(779,3449175),(783,129206173704365),(784,120409073991837),(803,8375664079363223412878),(809,11409866894),(816,36573843362462369485094944),(823,11806208973589243494429),(825,819754099772031030),(849,102815075917981),(887,1058466322915647630),(903,1058459725644046478),(921,299615645461932311582263738393),(935,26296534923593984359268377),(948,963872582959571002),(991,113813212414094),(992,1441943),(1040,29319698112917294823981078),(1041,11437526296992653131814),(1046,1884256),(1047,3383655),(1048,3383583),(1051,126451421356128),(1053,10201464921),(1054,1499303),(1055,34156139369260888915304480),(1058,1950094376537817120),(1060,19647110820264355939172366),(1062,3449209),(1064,11812520078),(1070,14631256184),(1073,14497276047),(1074,12987052816778589241376),(1075,3288653839),(1079,119859250970654),(1081,1697910392007360544),(1083,36574286124865180886564896),(1088,927841585306673206),(1091,14631256176),(1094,126458468450406),(1101,1445708812606111776),(1107,34156139261164601313984526),(1109,3514721),(1113,120410416455834),(1114,3383607),(1116,2629943),(1117,2398324453952576544793),(1118,26296202859679909463449626),(1122,3383639),(1129,117659958714422),(1131,12214599737),(1135,986391133402873998),(1140,3383631),(1144,24181431311140196295327758),(1147,15705260218),(1155,121508115734677),(1156,113811198918822),(1160,3481969),(1164,299615645646426784365235789894),(1169,12416630957),(1170,1053962723422486682),(1171,1544801199621603384),(1178,13872496542762679066649),(1184,83567246254135),(1188,113810192195734),(1191,1058466322848465038),(1197,8670987648019868377263),(1203,96218677321870),(1217,3449191),(1219,14430126247),(1221,936862535503962271),(1223,118211594494102),(1237,12987016787981636993041),(1238,34156139369260889183739936),(1246,118211660873787),(1260,100616052662417),(1270,129207784562893),(1274,103916399558752),(1277,1040428282691272873),(1279,986376289995956366),(1282,29319698112943136233275424),(1285,13577312604388730871887),(1288,534854176828936409132123234440),(1301,837753099548024890),(1303,34156139369260888311283782),(1310,542278793642921171429886263318),(1312,10551929453568162258970),(1313,87421711761553),(1317,120407194837137),(1318,15705260128),(1319,11437373169657520209951),(1324,128657491869774),(1328,127000640020519),(1337,130305953980587),(1341,12618009843415447429145),(1344,8634058125027579388063),(1347,87971601694743),(1349,120960976576587),(1351,34155991687204313848217632),(1384,11806208973588706598929),(1409,1062970472500002995),(1414,120410080534685),(1424,10671562897),(1430,12322934001327489499150),(1444,1035945575864393792),(1448,87421443293329),(1455,129207784300717),(1456,118209245339802),(1465,981886983817895994),(1467,130307833036971),(1479,96218677321873),(1480,12987016787981905813536),(1481,13577348635934797389872),(1486,14362542169),(1492,10738720922),(1493,12482723873),(1497,113947088066166841755746318),(1498,12349530255),(1512,124806650757288),(1514,13872496542763753201720),(1530,8375664084311025746090),(1534,15704998003),(1542,113643491624268673533354039),(1543,15705260144),(1546,927841584031473721),(1552,10604478497),(1553,981870487184056384),(1554,12483190848),(1561,15704998008),(1562,128655343992862),(1563,15705260152),(1565,128658297274470),(1570,129205167079578),(1573,119859250921496),(1578,837753100084912186),(1579,1035894442332856384),(1581,15704998000),(1583,128658297012326),(1589,119860593377358),(1593,891791900586811473),(1594,8043483056850581823504),(1597,102264246001680),(1600,102264782872600),(1602,128655343943704),(1603,119859250855952),(1609,12483190896),(1612,12483231859),(1614,117660227149882),(1616,15704997984),(1623,119311039037584),(1628,14631256128),(1629,113262180851790),(1630,113260301500449),(1631,120410617389210),(1651,113810125045910),(1654,11812552846),(1655,129205166981262),(1656,128657491476510),(1657,927828391167139870),(1667,837756952133451792),(1670,119857371365409),(1673,129205167005838),(1674,129207449002171),(1675,11812552870),(1676,15772115115),(1682,15705260096),(1686,114363102445727),(1687,13892837519),(1688,15503646887),(1689,1441962),(1693,113261912113209),(1696,11806974655895244832800),(1703,12987016787981637378080),(1705,127007485976746),(1716,123323051700608133906350132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24d2038c98b0035 0x201413f80a100ce 0x5f404d83350d86 0x2314417884d006e) (w 0x18ac31785910b8e 0x6945ce84810c6e 0x1ad4022877a806f 0x29ec19a86ba808b)) (q (w 0x1ce25f815480cf 0x6a03fc19f0035 0x259c00d40818426 0x256323801a811f) (w 0x6a04fc2c90035 0x27ec00d40a19502 0x2ce5c7801a814b 0x6a05ac95b0035))) (q (q (w 0x2fd400d40bd848a 0x32e484801a8193 0x6a06fc2eb0035 0x49400d40e196be) (w 0x3a66a9801a81c7 0x6a075c52d0035 0x50c00d40ed864e 0x406188801a81fb)) (q (w 0x6a081c4b10035 0x2d8400d410b865a 0x39e073801a821b 0x6a087c10f0035) (w 0x1ac00d40d581aa 0x18e031801a80d7 0x6a028c0510035 0x29c00d405780ae)))) (q (q (q (w 0x15602a801a814f 0x6a01cc0390035 0x3cc00d404d809a 0x3ce01d81a48037) (w 0x1142108a610319 0x44e3bd86b51456 0x165c027870f0031 0x303433c88ab013a)) (q (w 0x1bd437f83e5034a 0x135c4378705097e 0x66000870d0e12 0x11ec079812d0105) (w 0x23a446288ab1a9e 0x12fc29c86710cf2 0x106c1f786fa809f 0x21bc2a3804f0826))) (q (q (w 0x135c00c86f919e6 0x1bfc37686f30e12 0x40bf87050e1a 0x54182401984aa) (w 0x1c402f805500de 0xc844f6834500ba 0x31cc41d848080bb 0x51400a816f02e2)) (q (w 0xb3c10387c110a2 0x9a02fc5d70c56 0x31ea02ec01900ba 0x8d40608c811642) (w 0x1d9c25f801f08d2 0x9ec3b687730eee 0x17400c8541184a 0x240d2405d9932))))) (q (q (q (q (w 0x21cc022400987ca 0x2440578b7318aa 0x1c03c40458eda 0x2dcc1c5885102e2) (w 0xb3c23e8865040e 0x19ec33c85e11156 0x1140d28769181a 0x17406086950012)) (q (w 0x9540c287630eda 0x34bc3b9877b097e 0xbdc03e40098032 0x6400480458292) (w 0xa465c40098eee 0xb9c2fd40298032 0xfc4a7862b05ca 0x1be20d8345013a))) (q (q (w 0x171c0b88a8704b5 0xa44643867b0dba 0x19840608c0d0562 0x106c2a3827b097e) (w 0x694037888d0fae 0xa40048547013e 0x2641680191a5e 0x52417b8055067d)) (q (w 0x156a004c0190012 0x24c1b581e7058e 0x5415c885106ee 0x1340bd82e509c2) (w 0xfc377894f161a 0x174697885d068a 0x78a004c0090032 0x13dc0d0805b10ce)))) (q (q (q (w 0x2c8404d86970f02 0x1adc65c80870156 0x49c3bf84bf046a 0x1c543c587850f1e) (w 0x1ad2014c2550ec6 0x12fc10680c11a0e 0x12a01fc773005e 0x43433080f70562)) (q (w 0x76202ac1a100a6 0xa4402dc5e10b8e 0x106c60686610cf6 0x15613d8055034a) (w 0x2112037c4bf099a 0x3344c386370586 0x130c37140718342 0xdc136836d0c6e))) (q (q (w 0x6412a805d00e2 0x243d883950a8e 0x9ec01f806f099a 0x64004805d0052) (w 0x2ac5a88c86807f 0x1ccc25f8c4b0182 0x9ec01f8c6b111a 0x6402e80090052)) (q (w 0x10cc21886a0807f 0x2e74493842080df 0x20b203cc7bd0d82 0x1374172403f807e) (w 0x2e44c3898f0ca6 0x13343bb89bd078e 0x19bc373407d910e 0x187446285e100be)))))) (q (q (q (q (q (w 0x26c2198b2100e6 0x154043807d034a 0x20043da84cd110e 0xfc3bb87e50e46) (w 0x2402e802904f6 0x572014c01904aa 0x3c44ff81450156 0x87a01fc1491972)) (q (w 0x1560a4816b05ee 0x20dc17682f700f1 0x1543f087e50f56 0xec079803f04f6) (w 0x2402e80290292 0x23a40fe40298032 0x19bc03085d708c6 0xdb459086eb0d56))) (q (q (w 0xbb404d84150832 0x133403881a5006e 0x1fec393879309a2 0x203c3f487b9072a) (w 0x24402854710ba 0x1dec12a801900ba 0x16424040378052 0x177c47489111156)) (q (w 0x84456885d70bba 0x2c841b686ab0dd6 0x151c01b8941099a 0x6402e84d110ba) (w 0xe5440287930ef6 0x203c3f480090f72 0xdb442e40098052 0x11140b584c5043e)))) (q (q (q (w 0x1e4c3f480090892 0x293a004c0190052 0x2200cc2cb1172 0x37c63d40298652) (w 0x22416782070422 0x1d9c00f853f0da6 0x1dec3b181850eee 0x1504268876f0eda)) (q (w 0x7e12a80090052 0xa6004807509ad 0x7c01485410089 0xa60fc812e803f) (w 0x652004c009003e 0x36412689230382 0xde0048bfc803f 0x3034262805b0cf5))) (q (q (w 0xf1c06081a50d2a 0xdc62f848d097e 0x15ac61987770ec6 0x24011821b0eea) (w 0x43798255030a 0x44c4d582648077 0x213445581a5193a 0x177c0b688b5118a)) (q (w 0xb2c04b85d70bb6 0x30cc3b68763011a 0x1bcc12a81850012 0x2e40b6403f8002) (w 0x82c2d74045806e 0x171c01682cf0336 0x21dc31b82410bc2 0xca43b3802f1a9e))))) (q (q (q (q (w 0x128c01f8045193a 0x40c286f30076 0x1db40118c330436 0x243b7871304aa) (w 0x2eac01b87770ec6 0xac4525828c805b 0x30412986a50cc2 0x9ec0ab80c5078e)) (q (w 0x316c2a288f7186a 0x12340f78c331942 0xdc016800904aa 0x63c23b402f8002) (w 0x2c345218161045a 0x53a01dc46f01ee 0x22ac04b8c851356 0xac42ef808d0e9e))) (q (q (w 0x316c01d86e50cde 0x8c10d802d0a8a 0x9ec47b8045034a 0x95401b800903de) (w 0x30d4062804504a6 0xbc6198ca10a8a 0x2601680090002 0x33a016c00109ad)) (q (w 0x1b4378402f80da 0x2401780010012 0xde00480ce805f 0x214043809b0349) (w 0x14ac1ca870510de 0x1bb437c87090dfe 0x438686f10de6 0xb6016802f0012)))) (q (q (q (w 0xb601680011869 0x1dca01dc009061d 0x138c65d80ad0776 0x6940178c990a82) (w 0x324c016803b0176 0xde01b802c805f 0x812017c02f098d 0x13340f682710392)) (q (w 0xdc016883d016e 0x7740ff402d805e 0x40441e80ed0072 0x2c400e84f300ee) (w 0x165c0a48009073a 0x4016835b1842 0x5a426683d28003 0x24016839d0292))) (q (q (w 0x241ce814913b2 0xa3c000c02d0002 0xdf401082d48013 0x10943328b4904fa) (w 0x20fc5058a2f135a 0x315c3bf87870e2a 0x1e4c3c28c210daa 0xcc41a2878f0dea)) (q (w 0xdfc27284e70c42 0x760008d190642 0x253c4178127063d 0x65c00a82070952) (w 0x12fc3298ced0912 0x1e143c580f10be2 0x10dc2d5878f0f26 0x240008d1909a2))))))) (q (q (q (q (q (q (w 0x1484095401d803a 0x2f541aa84fb0a46 0x176c2ee884d1222 0x1eb43d58d41097e) (w 0x30543da87b90e2e 0x4190837f09ce 0x6940108b2c805b 0x28bc32d82ed11d2)) (q (w 0x2122017c4bf1416 0x34cc0d282070042 0x7ec284818101ba 0x468c875d0e12) (w 0x2f5429082dc806f 0x23a442682d506ea 0x175c2ed80211062 0x235c0c08d41034a))) (q (q (w 0x1bfc3ee871d0dbe 0x4610802f0ea6 0x19940ef87ca805f 0x81c08384ff0042) (w 0x1fa4699844d072a 0xbc3b080d50e1a 0xcc41a28037005a 0x30841bf84e709ca)) (q (w 0x7468c83210c42 0x2246a040218002 0xbe371827b005b 0x20143f587b10fc2) (w 0x308401b80210eb2 0xc842728621068a 0x7468c84d1086e 0x152c02640218002)))) (q (q (q (w 0xde0008d19068a 0x1be40c080bd0f4d 0x401b8d3b0e9a 0x104c1dc81a4806f) (w 0x246441f82e705da 0x6043e34039897e 0x1d74006870903f6 0xb4025400d8002)) (q (w 0x134421b811104f6 0xbb4502402d8002 0xcc401681a50836 0xe5427384970996) (w 0x6e2016c0010072 0x65c0d282ed02b2 0x18c06e865301a6 0xb43b080d50e1a))) (q (q (w 0x40068d190c42 0x20143f5802e805b 0x34416802d0eb2 0x30842f88489006e) (w 0x134421b86210b56 0x4010801d1a32 0x9cc19240218012 0x19942f08d410316)) (q (w 0x139c07083c11726 0xb6000832106fe 0x1f843d88395114d 0x1ac1038c21005a) (w 0x188419883450086 0x13942738cef1a2e 0x3464190837f107a 0x401083c1003a))))) (q (q (q (q (w 0x67411581da803b 0x3464010801d083e 0x29cc581401d8002 0xf7c195846f197e) (w 0x8600080f90582 0x2016c1cb0001 0x3e4000402f9a32 0xe607d8000806f)) (q (w 0x201dc2a10001 0xa8c000403f81ea 0x12e1538000808b 0x2026c2c10001) (w 0x8ac00040558552 0x16e286800080b3 0x202ec29b0001 0x132c000405f857e))) (q (q (w 0x18e04a800080c3 0x2038c0b50001 0xc8c000407399de 0x1f6310800080eb) (w 0x2041c3190001 0x3240004085883e 0x2264fa8000810f 0x2046c0a30001)) (q (w 0x3454000409181de 0x2561d180008127 0x204dcc450001 0xdfc000409d8782) (w 0x28e0918000813f 0x2055cd130001 0x38c00040ad9a82 0x2c62828000815f)))) (q (q (q (w 0x205ac32b0001 0x6f400040b782e6 0x2ee28480008173 0x2004c0090809) (w 0xac00040bd8a26 0x31622f80008057 0x2064c0fd0001 0x42c00040cd833a)) (q (w 0x37e0c5800081a7 0x2071c0e70001 0x35400040e7821e 0x3b62b2800081ab) (w 0x2035c06b0001 0x1a8c000405180a2 0x3d616c800081df 0x207bc1890001))) (q (q (w 0x11c00040f991be 0x60dc8000808f 0x1d407dc08f0329 0x7401240fd81da) (w 0x2ddc179855a8203 0x2d423788b3197e 0x41201bc037009a 0x2fa05ac3f50a9a)) (q (w 0xbe400b81e11422 0x71c171817905be 0x22cc05a8041038a 0xec2a580eb00fe) (w 0xdc0628023032a 0x16c080801d091a 0x89401d81d2802f 0x106c090862a816b)))))) (q (q (q (q (q (w 0x12ec3dc40bf90ca 0x10cc05f880504ce 0x416020824881d7 0x2fc3b080eb0e19) (w 0xeb441681050866 0x8c0ca803b124a 0x2d40d2805b018a 0x742468101002e)) (q (w 0xdbc03483ee802f 0xf84410822e80d3 0x5e400f882d173a 0x2341c58caf01ba) (w 0x3ec3df838700ea 0x152c00380150022 0x1f403480c50196 0x5c080801d091a))) (q (q (w 0x22c4c38652800f 0x4600b81010342 0xbb41d28a8b01c9 0x88c0618457100a) (w 0x34ec30b86050c56 0x166c2ce883103f6 0x7e0548a41117a 0x234c25f82ed0091)) (q (w 0x1d843ac874d0eb6 0x13a024c1a50eba 0x1c34679817f0836 0x1c2437686f90e0a) (w 0x49c5a48a04809f 0x28f413183310efe 0x354025841b0556 0x13c00f80a901ba)))) (q (q (q (w 0x8c10d84370092 0x374025401f834a 0x2a413184870556 0x1bfc3f4878511ae) (w 0x8c10d801f0ea6 0x40400e8011034a 0x1f2003c007002e 0x4040038c21006e)) (q (w 0x846104011803a 0x3082008c011000e 0x1e003801100fa 0x4601280590045) (w 0x92003c01d000e 0x1c0134017805e 0x3034053867a803b 0x69425f807f0152))) (q (q (w 0x6cc61d819504f6 0x303c08a8d2519e2 0x30dc017805b018a 0x414048401f805e) (w 0x866108597009a 0x1c017801f1499 0x65200fc01d0042 0x12c065805f00fe)) (q (w 0x46a010c01f01da 0x3c402984331136 0x11c038824300ee 0x640d240378556) (w 0x349467881b304f6 0x343c74019822a 0x8400c8037001b 0x15410d82ab01aa))))) (q (q (q (q (w 0x12c003804d1842 0x1ba00cc01d003e 0x235c41b87850166 0x30840ca80190fca) (w 0x3b4025804d00be 0x8a00cc021003e 0x64017801f8076 0x32c2a584a68043)) (q (w 0x156c03283e0806f 0x384278822900f6 0x1140168261032a 0x1cc05580ff009a) (w 0x4e409b8043012e 0x3fa027c34101ba 0x422029c045009a 0x81c1c3838b0a62))) (q (q (w 0x32c699854b002a 0x1442ce88311222 0x15601680fa802b 0x1a3c17a801b00a6) (w 0x5fc37a84bf0182 0x14400a804f0e0a 0x640138021001a 0x840038037000e)) (q (w 0x6c02a8044802b 0x30842cb804d05ea 0x13c0038036809f 0x1c0108015004e) (w 0x2dc1218044802b 0x69403980ab130e 0xbc09c80010086 0x308c5c8877e8003)))) (q (q (q (w 0x86155804d04b2 0x1842ad8093068d 0x81c114835509ce 0x18ac01080a3008a) (w 0x167441889110bae 0x1c401780dd0002 0x19cc01680448043 0x8cc055801b016e)) (q (w 0x17fa00dc02f0086 0x6c47881390876 0x8444087510e9a 0x28a00dc07101ba) (w 0x1bd425f8a8f040e 0x6c3828cf302fe 0x116416b401b801a 0x11fc24080a9062e))) (q (q (w 0x18ac10d825f0952 0x1141ac85731306 0x81c2cd88311176 0x41ca8197016e) (w 0x1f6c03980ab0172 0x20143b087930f72 0x6c3fd870d00d6 0x120c01780dd001a)) (q (w 0x5400c800700e2 0x6cc0194001803a 0x8c692811519e2 0x3740038001186e) (w 0x10ec06b40018032 0x2a41f384c10c32 0x106c1ca82ed0056 0x34340638cbd0b2e)))))))) (q (q (q (q (q (w 0xe74079811d007a 0x20b400380150002 0x32c45a86008003 0x6fc02285d70436) (w 0x1b4038400d84f6 0x5600080070642 0x2141b880b700e1 0xbc00a80b1019a)) (q (w 0x1c0188001000e 0x154c04a40018002 0xc840128039013e 0x11a003c0270002) (w 0x1041784015899a 0xb40ca87c10ab2 0x339c03a800504d2 0x542468d2f05d2))) (q (q (w 0x1600080070072 0xe407a85591739 0x19c04b80d08033 0x13342ac80f9036a) (w 0x3d40d28925075a 0x12410d8039002a 0x5400c8023000a 0x5600080f50072)) (q (w 0x20dc0378b2100f1 0x235c3d582ed0fca 0x1d4c3f087e90f0a 0x3d40d28005002a) (w 0x5245d440058002 0x160008039000a 0x42200ac27b0159 0x34bc0648d2d0716)))) (q (q (q (w 0x18c42f08911002a 0x1407a85a70c6e 0x1446998207019e 0xe2c01780df1292) (w 0x469780c91a5a 0x2240068784802b 0x34bc028808f002a 0x360178001019e)) (q (w 0x13c430f835f0ab5 0x114016822917a2 0x1c426680ab016e 0x40178d33001a) (w 0x12aa006c005000e 0x4c673848d0076 0x3408180a101ea 0x560008007000a))) (q (q (w 0x10e2004c0090841 0xb3c4118d6902fa 0x17842e388c5105e 0x18ac15a82b30932) (w 0x8c4184829f0c6e 0x349413d80230436 0x6620d8c3b05da 0x1c6c168862b0b4d)) (q (w 0x31d422e8461072e 0xd459082f70032 0x242ab8559007e 0x30ec61b82ed0836) (w 0x3d40d2811514b2 0x3400a8005000e 0x340028a4d0002 0x3bc17b815c800b))))) (q (q (q (q (w 0x1600080050292 0x600280d30001 0x1602d81050329 0x20a003c09b0045) (w 0x1f02004c0410102 0x360bb83070132 0x2a4432827b0299 0x33c461b8d25022a)) (q (w 0x560d28433149a 0x249400685970002 0xca409780050486 0x17400b802d0122) (w 0x160038001005e 0x17c025400d8176 0x3c04c4017800a 0x5c0ca80fd014a))) (q (q (w 0x40068007005a 0xbc00f8005800a 0x2f404c8218800f 0x194c00780e31a66) (w 0x9400080070282 0x400380e8801b 0x2e745d98538802f 0x5e406d81b507c2)) (q (w 0x10cc00a846f120e 0x11411480290ab6 0x10240f981f510c6 0x12e45e8828b097a) (w 0x3c001836b0132 0x194c021806b00ee 0x5c0a0812f1a66 0x40068007000a)))) (q (q (q (w 0xa2c20480d8800b 0x52c1b580990972 0x1dc005800f0006 0x52469981410ca6) (w 0xe0038001000a 0x12c0f980871769 0x89c039802f1a2e 0x40018d3105fe)) (q (w 0x12e425e8a8e800b 0x3c13985970866 0x32c00280af04de 0x345c07382070012) (w 0x464113802f00e6 0xc17f809d1a62 0x7e400840058002 0x400182ff000a))) (q (q (w 0x18c00980988007 0x654266812f028e 0x15c001800100b6 0x312002c0030002) (w 0x400280f70052 0x7c02b40058006 0x400280f70052 0x6)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h23 h59 h61 h67 h95 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456980 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4154 u120 120),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3680⟩,⟨(R u1 Z415 1),Z1407,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨(R (R Z669 u69 69) u73 73),Z1789,(R (R Z2884 u55 55) u64 64),Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z3397,(R Z4068 u96 96)⟩⟩,⟨⟨(R u67 Z174 67),Z1251,Z2233,Z3733⟩,⟨Z522,Z1490,(R u98 (R u82 Z2587 82) 98),(R Z3909 u112 112)⟩,⟨Z704,(R u98 Z1829 98),Z2968,Z4007⟩,⟨Z950,Z2031,Z3467,(R Z4095 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),(R u61 Z2295 61),Z3774⟩,⟨Z565,(R u126 Z1536 126),Z2653,(R Z3931 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1881,(R u63 (R u61 Z3137 61) 63),(R (R Z4030 u23 23) u120 120)⟩,⟨(R u82 Z998 82),(R Z2111 u97 97),Z3575,Z4117⟩⟩,⟨⟨Z377,Z1369,Z2342,Z3830⟩,⟨Z620,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨Z791,(R u98 Z1937 98),Z3320,(R Z4048 u124 124)⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3619,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4159,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1196,(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨(R u1 Z426 1),Z1428,Z2513,Z3881⟩,⟨Z679,Z1799,(R u61 Z2919 61),(R Z3977 u120 120)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3420,(R Z4072 u96 96)⟩⟩,⟨⟨Z184,Z1268,Z2247,Z3756⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z720,(R u98 Z1839 98),(R u126 Z2998 126),(R Z4017 u23 23)⟩,⟨(R u67 Z960 67),(R (R Z2058 u112 112) u120 120),Z3493,Z4104⟩⟩,⟨⟨Z315,(R u82 Z1323 82),Z2309,Z3791⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),Z2671,Z3937⟩,⟨Z777,(R (R Z1901 u69 69) u97 97),(R (R u61 Z3149 61) u62 62),(R Z4035 u96 96)⟩,⟨(R u82 Z1009 82),(R (R Z2116 u73 73) u97 97),Z3589,Z4121⟩⟩,⟨⟨Z391,(R Z1388 u95 95),Z2362,Z3847⟩,⟨Z630,Z1751,Z2756,Z3958⟩,⟨Z795,(R u98 Z1944 98),Z3325,Z4054⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3635,(R (R Z4139 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4165 u124 124),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1202,(R (R Z2222 u111 111) u123 123),Z3704⟩,⟨Z498,(R u61 Z1454 61),(R (R Z2539 u81 81) u97 97),(R Z3900 u23 23)⟩,⟨Z693,(R u34 Z1810 34),Z2947,Z3983⟩,⟨(R u82 Z912 82),Z2016,Z3439,(R Z4076 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u73 73) u81 81),(R (R Z2272 u112 112) u124 124),Z3761⟩,⟨(R u67 Z546 67),Z1503,Z2636,(R Z3922 u23 23)⟩,⟨Z724,Z1852,Z3091,(R Z4022 u23 23)⟩,⟨Z970,Z2068,Z3500,Z4108⟩⟩,⟨⟨Z334,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3810⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2700,Z3944⟩,⟨Z782,(R u34 Z1911 34),(R u128 (R u126 Z3217 126) 128),Z4040⟩,⟨Z1051,(R u34 Z2125 34),Z3601,Z4126⟩⟩,⟨⟨Z400,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3858⟩,⟨Z634,(R Z1769 u3 3),(R u126 Z2788 126),Z3964⟩,⟨Z805,Z1958,Z3331,Z4058⟩,⟨(R u82 Z1109 82),Z2166,Z3642,Z4144⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z1234 u96 96) u120 120),Z2228,Z3721⟩,⟨Z513,(R Z1468 u31 31),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z700,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R (R Z938 u3 3) u23 23),Z2021,Z3462,Z4083⟩⟩,⟨⟨Z262,(R u18 Z1299 18),(R u61 Z2282 61),Z3765⟩,⟨(R u67 Z556 67),Z1532,(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R (R Z748 u31 31) u47 47),Z1867,(R (R Z3096 u59 59) u64 64),(R Z4026 u23 23)⟩,⟨(R u18 Z983 18),Z2091,Z3559,(R Z4112 u124 124)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1363 u31 31) u59 59),Z2330,Z3823⟩,⟨Z616,(R u34 Z1723 34),Z2732,Z3949⟩,⟨Z786,(R u34 Z1922 34),(R u126 Z3222 126),Z4044⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2134 34),Z3615,Z4130⟩⟩,⟨⟨Z404,Z1400,Z2453,Z3863⟩,⟨Z654,(R u67 Z1779 67),Z2878,Z3969⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1984 u47 47) u55 55),Z3339,Z4062⟩,⟨Z1161,Z2185,Z3661,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4155,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1180 u95 95) u119 119),Z2198,Z3683⟩,⟨(R u1 Z421 1),Z1412,Z2488,Z3869⟩,⟨(R (R Z670 u69 69) u73 73),(R u67 Z1790 67),Z2912,Z3974⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),Z3399,(R Z4069 u96 96)⟩⟩,⟨⟨(R u67 Z175 67),Z1260,Z2235,Z3735⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),Z2594,Z3912⟩,⟨Z705,(R u98 Z1836 98),Z2969,(R Z4009 u120 120)⟩,⟨(R u67 Z951 67),Z2034,Z3488,Z4097⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u61 Z2296 61),Z3784⟩,⟨Z571,(R u126 Z1545 126),Z2654,Z3934⟩,⟨(R (R Z774 u95 95) u111 111),Z1886,(R u63 (R u61 Z3138 61) 63),(R Z4031 u23 23)⟩,⟨(R u82 Z1000 82),(R (R Z2112 u73 73) u97 97),Z3577,Z4118⟩⟩,⟨⟨Z379,Z1370,Z2344,Z3831⟩,⟨Z621,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z792,(R u98 Z1938 98),Z3321,(R Z4050 u96 96)⟩,⟨(R u18 Z1088 18),(R u98 Z2151 98),Z3620,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4160 u124 124),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1197,(R Z2218 u111 111),Z3690⟩,⟨(R Z483 u2 2),(R (R Z1442 u96 96) u124 124),Z2525,Z3895⟩,⟨Z681,(R u34 Z1800 34),Z2920,Z3978⟩,⟨(R u82 Z907 82),Z2011,Z3432,(R Z4073 u96 96)⟩⟩,⟨⟨Z185,Z1274,Z2253,Z3758⟩,⟨(R u67 Z543 67),Z1500,(R (R Z2619 u55 55) u59 59),(R Z3916 u124 124)⟩,⟨Z721,(R u98 Z1840 98),Z3001,(R Z4018 u23 23)⟩,⟨Z961,(R (R Z2063 u112 112) u120 120),Z3495,(R Z4105 u112 112)⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1325 82),Z2311,Z3792⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),Z2683,(R Z3938 u124 124)⟩,⟨Z778,(R (R Z1903 u69 69) u97 97),(R u128 (R u126 Z3214 126) 128),Z4036⟩,⟨(R u82 Z1011 82),Z2117,Z3593,(R Z4122 u124 124)⟩⟩,⟨⟨Z393,(R (R Z1389 u95 95) u123 123),(R u126 Z2363 126),Z3848⟩,⟨Z631,Z1752,Z2757,(R Z3959 u124 124)⟩,⟨Z796,(R u98 Z1948 98),Z3326,Z4055⟩,⟨(R u18 Z1095 18),(R u98 Z2158 98),Z3637,Z4141⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1211,Z2223,Z3706⟩,⟨Z504,(R u61 Z1456 61),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z694,(R u34 Z1811 34),Z2948,Z3985⟩,⟨(R u82 Z914 82),Z2017,Z3445,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z247,Z1288,(R (R Z2274 u112 112) u124 124),Z3762⟩,⟨(R u67 Z547 67),Z1512,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z729,Z1854,(R (R Z3092 u59 59) u64 64),(R Z4023 u23 23)⟩,⟨(R u18 Z971 18),Z2076,Z3505,Z4109⟩⟩,⟨⟨Z335,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3813⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),(R u61 Z2705 61),Z3945⟩,⟨Z783,(R u34 Z1916 34),(R u128 (R u126 Z3218 126) 128),(R Z4041 u112 112)⟩,⟨Z1053,(R u34 Z2128 34),Z3602,Z4127⟩⟩,⟨⟨Z401,Z1394,(R u126 Z2375 126),Z3860⟩,⟨Z643,(R Z1770 u3 3),(R u126 Z2799 126),Z3965⟩,⟨Z808,(R (R Z1979 u47 47) u55 55),Z3333,Z4059⟩,⟨(R u82 Z1113 82),Z2170,Z3644,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1235,Z2229,Z3722⟩,⟨Z516,Z1478,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z701,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R (R Z940 u3 3) u23 23),Z2025,Z3463,(R Z4085 u112 112)⟩⟩,⟨⟨Z287,(R u18 Z1302 18),(R u61 Z2284 61),Z3769⟩,⟨Z557,(R u126 Z1533 126),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R (R Z749 u31 31) u47 47),Z1868,(R Z3097 u64 64),(R Z4027 u23 23)⟩,⟨(R u18 Z985 18),Z2093,Z3560,Z4114⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1364 u31 31) u59 59),Z2331,Z3826⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),Z2736,Z3950⟩,⟨Z787,Z1929,(R u126 (R Z3228 u125 125) 126),Z4045⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2135 34),Z3616,(R Z4131 u124 124)⟩⟩,⟨⟨Z405,Z1401,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨Z660,Z1780,(R (R Z2880 u55 55) u64 64),Z3970⟩,⟨(R (R Z829 u96 96) u112 112),Z1985,Z3341,(R Z4063 u124 124)⟩,⟨(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3668,(R Z4149 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4156 u124 124),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1181 u95 95) u119 119),Z2200,Z3684⟩,⟨(R u1 Z423 1),Z1413,Z2499,Z3872⟩,⟨Z671,(R u67 Z1791 67),(R u61 Z2917 61),Z3975⟩,⟨(R u18 Z891 18),(R (R Z2008 u111 111) u119 119),Z3417,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u67 Z176 67),Z1262,Z2240,Z3741⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),Z2604,Z3913⟩,⟨Z706,(R u98 Z1837 98),(R Z2990 u62 62),Z4011⟩,⟨Z952,Z2041,Z3489,(R Z4099 u124 124)⟩⟩,⟨⟨Z302,(R u82 Z1319 82),(R Z2298 u47 47),Z3787⟩,⟨Z573,(R u126 Z1546 126),Z2664,Z3935⟩,⟨(R (R Z775 u95 95) u111 111),Z1892,(R u63 (R u61 Z3139 61) 63),(R (R Z4032 u23 23) u124 124)⟩,⟨(R u82 Z1007 82),(R (R Z2114 u73 73) u97 97),Z3578,Z4119⟩⟩,⟨⟨Z381,Z1375,(R Z2354 u62 62),Z3832⟩,⟨Z622,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨Z793,(R u98 Z1942 98),Z3322,Z4051⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3632,(R (R Z4137 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4162 u120 120),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1199,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨(R Z484 u2 2),(R (R Z1446 u96 96) u124 124),(R (R Z2537 u81 81) u97 97),Z3896⟩,⟨Z690,(R u34 Z1801 34),(R u61 Z2931 61),(R Z3979 u124 124)⟩,⟨(R u82 Z909 82),Z2013,Z3434,(R Z4074 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1282 u73 73) u81 81),Z2258,Z3759⟩,⟨Z544,Z1501,(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨Z722,(R u98 Z1841 98),(R u126 Z3010 126),(R (R Z4019 u23 23) u96 96)⟩,⟨(R u67 Z962 67),Z2064,Z3496,Z4106⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1328 82),Z2320,Z3794⟩,⟨Z607,(R (R Z1630 u31 31) u64 64),(R (R Z2694 u120 120) u124 124),Z3940⟩,⟨Z780,Z1905,(R u128 (R u126 Z3215 126) 128),Z4038⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3594,(R Z4124 u112 112)⟩⟩,⟨⟨Z395,(R (R Z1390 u95 95) u123 123),Z2364,Z3849⟩,⟨Z632,Z1763,(R Z2778 u62 62),Z3961⟩,⟨Z797,(R u98 Z1949 98),Z3327,(R Z4056 u112 112)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z3639,Z4142⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1214,Z2224,Z3716⟩,⟨(R (R Z510 u66 66) u73 73),(R u61 Z1457 61),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z695,(R u34 Z1812 34),Z2958,(R Z3987 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2019,Z3452,Z4079⟩⟩,⟨⟨Z255,(R u18 Z1293 18),(R (R Z2275 u112 112) u124 124),Z3763⟩,⟨Z548,Z1514,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z735,Z1855,(R (R Z3093 u59 59) u64 64),(R Z4024 u23 23)⟩,⟨(R u18 Z981 18),Z2077,Z3506,(R Z4110 u120 120)⟩⟩,⟨⟨Z336,Z1341,(R (R Z2328 u111 111) u125 125),Z3816⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),(R u61 Z2708 61),(R Z3946 u96 96)⟩,⟨Z784,(R u34 Z1917 34),(R u128 (R u126 Z3219 126) 128),Z4042⟩,⟨Z1058,(R u34 Z2131 34),Z3613,Z4128⟩⟩,⟨⟨Z402,Z1395,(R Z2377 u112 112),Z3861⟩,⟨Z647,Z1777,(R Z2802 u120 120),(R Z3966 u96 96)⟩,⟨Z814,(R (R Z1982 u47 47) u55 55),Z3335,Z4060⟩,⟨(R u82 Z1115 82),Z2174,Z3649,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1236,Z2230,Z3724⟩,⟨Z518,Z1479,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z702,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨Z948,Z2028,Z3464,Z4091⟩⟩,⟨⟨Z288,(R u18 Z1303 18),Z2285,Z3771⟩,⟨(R u67 Z558 67),Z1534,Z2647,Z3929⟩,⟨(R (R Z750 u31 31) u47 47),Z1877,(R u63 (R u61 Z3135 61) 63),(R Z4028 u23 23)⟩,⟨(R u18 Z986 18),Z2096,Z3561,(R Z4115 u112 112)⟩⟩,⟨⟨Z346,(R (R Z1366 u31 31) u59 59),Z2333,Z3828⟩,⟨Z618,(R u98 Z1735 98),Z2745,Z3951⟩,⟨Z789,(R u98 Z1932 98),Z3317,(R Z4046 u120 120)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2137 34),Z3617,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z411 1),Z1403,(R (R Z2458 u47 47) u64 64),Z3865⟩,⟨(R (R Z665 u69 69) u73 73),(R u67 Z1781 67),(R (R Z2881 u55 55) u64 64),Z3971⟩,⟨(R u18 (R u1 Z833 1) 18),Z1988,Z3352,(R Z4065 u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3670,(R Z4150 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4158 u120 120),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1182,Z2211,Z3686⟩,⟨(R u1 Z424 1),Z1423,Z2511,Z3875⟩,⟨Z677,(R u67 Z1792 67),(R u61 Z2918 61),Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2009 u111 111) u119 119),Z3418,(R Z4071 u96 96)⟩⟩,⟨⟨(R u67 Z177 67),Z1265,Z2242,Z3745⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3914 u120 120)⟩,⟨Z715,(R u98 Z1838 98),(R u126 Z2997 126),(R Z4013 u124 124)⟩,⟨(R u67 Z953 67),Z2044,Z3491,Z4103⟩⟩,⟨⟨Z309,(R u82 Z1322 82),Z2307,Z3789⟩,⟨Z579,(R Z1547 u96 96),Z2665,(R Z3936 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),(R u63 (R u61 Z3140 61) 63),Z4034⟩,⟨(R u82 Z1008 82),(R (R Z2115 u73 73) u97 97),Z3579,(R Z4120 u120 120)⟩⟩,⟨⟨Z389,Z1381,(R u126 Z2361 126),Z3842⟩,⟨Z628,Z1746,Z2753,(R Z3957 u120 120)⟩,⟨Z794,(R u98 Z1943 98),Z3324,Z4053⟩,⟨(R u18 Z1093 18),(R u98 Z2154 98),Z3633,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z4163 u120 120) u124 124),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1200,(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z497,Z1447,(R (R Z2538 u81 81) u97 97),Z3897⟩,⟨Z692,(R u34 Z1802 34),Z2946,(R Z3981 u23 23)⟩,⟨(R u82 Z910 82),Z2014,Z3437,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1285 u73 73) u81 81),(R (R Z2270 u112 112) u124 124),Z3760⟩,⟨Z545,Z1502,Z2623,Z3919⟩,⟨Z723,Z1850,(R Z3015 u124 124),(R Z4020 u23 23)⟩,⟨(R u67 Z963 67),Z2065,Z3498,Z4107⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3800⟩,⟨Z609,(R (R Z1631 u31 31) u64 64),(R (R Z2699 u120 120) u124 124),(R Z3943 u23 23)⟩,⟨Z781,(R u34 Z1910 34),(R u128 (R u126 Z3216 126) 128),Z4039⟩,⟨Z1023,(R u34 Z2122 34),Z3596,Z4125⟩⟩,⟨⟨Z399,(R (R Z1392 u95 95) u123 123),(R u126 Z2365 126),Z3854⟩,⟨Z633,(R Z1768 u3 3),(R u126 Z2787 126),(R Z3963 u23 23)⟩,⟨Z804,Z1955,Z3328,Z4057⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3641,Z4143⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1230 u96 96) u120 120),Z2226,Z3719⟩,⟨Z512,(R u61 Z1466 61),(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z698,(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨Z917,Z2020,Z3460,Z4081⟩⟩,⟨⟨Z256,(R u18 Z1297 18),Z2276,Z3764⟩,⟨(R u67 Z555 67),(R Z1525 u62 62),(R Z2644 u123 123),(R Z3925 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),Z1856,(R (R Z3094 u59 59) u64 64),(R (R Z4025 u23 23) u112 112)⟩,⟨(R u18 Z982 18),Z2089,Z3553,Z4111⟩⟩,⟨⟨(R u67 Z343 67),Z1349,Z2329,Z3817⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R u61 Z2717 61),Z3947⟩,⟨Z785,(R u34 Z1918 34),(R u126 Z3220 126),Z4043⟩,⟨Z1064,(R u34 Z2132 34),Z3614,(R Z4129 u120 120)⟩⟩,⟨⟨Z403,Z1399,Z2446,Z3862⟩,⟨Z648,Z1778,Z2872,Z3967⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z1983 u47 47) u55 55),Z3337,(R Z4061 u120 120)⟩,⟨Z1156,Z2179,Z3651,Z4147⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1248,Z2231,Z3726⟩,⟨Z519,Z1481,(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨Z703,(R u98 Z1828 98),Z2965,Z4005⟩,⟨(R u67 Z949 67),Z2029,Z3465,Z4093⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1305 18),(R u61 Z2286 61),Z3773⟩,⟨(R Z561 u73 73),(R u126 Z1535 126),Z2652,Z3930⟩,⟨Z751,Z1880,(R u63 (R u61 Z3136 61) 63),(R Z4029 u23 23)⟩,⟨(R u82 Z997 82),Z2102,Z3572,Z4116⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),Z2338,Z3829⟩,⟨Z619,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨Z790,(R u98 Z1936 98),Z3318,Z4047⟩,⟨Z1076,(R u98 Z2145 98),Z3618,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z414 1),Z1404,(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨(R (R Z666 u69 69) u73 73),(R u67 Z1782 67),(R (R Z2883 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,Z3395,(R Z4067 u96 96)⟩,⟨(R Z1178 u119 119),(R (R Z2195 u47 47) u59 59),Z3672,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
