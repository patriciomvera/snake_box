import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 1745101) (lf 119858981978166) (lf 17314234378)) (node (lf 1269787) (lf 16443416787) (lf 1269787) (lf 1269787)) (node (lf 12416524455) (lf 4353927054535982366758) (lf 12416524455) (lf 12416524455)) (node (lf 12416622741) (lf 8255266875) (lf 12416622741) (lf 12416622741))) (node (node (lf 112710479126669) (lf 14564335817) (lf 133054732320846) (lf 112710479126669)) (node (lf 8117414157133615939732) (lf 118761685926038) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128655344107691) (lf 15906726093) (lf 128655344107691) (lf 128655344107691)) (node (lf 3825655833) (lf 549504033107984446) (lf 3825655833) (lf 3825655833))) (node (node (lf 114910844690577) (lf 14832738507) (lf 114910844690577) (lf 114910844690577)) (node (lf 2214846493) (lf 121510733439131) (lf 2214846493) (lf 2214846493)) (node (lf 792729753094504590) (lf 134706483716307) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4501284809600976371738) (lf 113259361976336) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 100615985504407) (lf 114912858316945) (lf 100615985504407) (lf 100615985504407)) (node (lf 12081004712) (lf 6376087639) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 974903) (lf 1466419) (lf 1466419)) (node (lf 12684992669) (lf 100066161770526) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 1237135) (lf 118211393167559) (lf 133053121708086) (lf 1237135)) (node (lf 120407194837147) (lf 16443482325) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524425) (lf 127008761233574) (lf 12416524425) (lf 12416524425)) (node (lf 4353710855362368127014) (lf 2007229) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 43433863553039) (lf 15638012041) (lf 133055269191766) (lf 43433863553039)) (node (lf 1302559) (lf 5973401685) (lf 1302559) (lf 1302559)) (node (lf 11611234445) (lf 909415) (lf 11611234445) (lf 11611234445)) (node (lf 466969) (lf 3309875) (lf 466969) (lf 466969))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2214830105) (lf 120960977617050) (lf 2214830105) (lf 2214830105)) (node (lf 96218677297294) (lf 134156727894226) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826858) (lf 126453501706256) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 118209782161559) (lf 1728595) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617059377319) (lf 6376054815) (lf 100617059377319) (lf 100617059377319)) (node (lf 133602945179827) (lf 7986798679) (lf 133602945179827) (lf 133602945179827)) (node (lf 516127) (lf 119857371365406) (lf 516127) (lf 516127)))) (node (node (node (lf 1630359) (lf 14430052551) (lf 1523770) (lf 1630359)) (node (lf 119857371906203) (lf 4353854988144777773126) (lf 119857371906203) (lf 119857371906203)) (node (lf 1400875) (lf 1925227) (lf 1400875) (lf 1400875)) (node (lf 101717107859607) (lf 1007735) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11745239183) (lf 120410416455883) (lf 1884262) (lf 11745239183)) (node (lf 3468267126078467915790) (lf 119311441666201) (lf 3468267126078467915790) (lf 3468267126078467915790)) (node (lf 15906218125) (lf 7449960527) (lf 15906218125) (lf 15906218125)) (node (lf 101717040857240) (lf 3309923) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 117108525703317) (lf 4058707078566841499718) (lf 117108525703317) (lf 117108525703317)) (node (lf 88521357631633) (lf 14832853205) (lf 88521357631633) (lf 88521357631633)) (node (lf 3288719377) (lf 2007157) (lf 3288719377) (lf 3288719377)) (node (lf 1548349) (lf 102264782405656) (lf 1548349) (lf 1548349))) (node (node (lf 14429905047) (lf 133605361361107) (lf 14429905047) (lf 14429905047)) (node (lf 127005875314855) (lf 194621209395299) (lf 127005875314855) (lf 127005875314855)) (node (lf 133053122248883) (lf 64878971519032) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228243487) (lf 100067235512366) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 11342651529) (lf 15503843527) (lf 119860592590926) (lf 11342651529)) (node (lf 103914386186389) (lf 119311441748119) (lf 103914386186389) (lf 103914386186389)) (node (lf 129205167038635) (lf 129758144512202) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135830) (lf 974943) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13892968591) (lf 119860593524939) (lf 133056342933606) (lf 13892968591)) (node (lf 87971601793166) (lf 4501428942933745877018) (lf 87971601793166) (lf 87971601793166)) (node (lf 4058562945784431853606) (lf 7449731119) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 67624059232299) (lf 85771570872336) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 47832447000599) (lf 114363102478478) (lf 47832447000599) (lf 47832447000599)) (node (lf 160532187676712) (lf 14832853149) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318457409704) (lf 134706416484532) (lf 97318457409704) (lf 97318457409704)) (node (lf 4094009373) (lf 128653061865496) (lf 4094009373) (lf 4094009373))) (node (node (lf 6789122479188201341064) (lf 133055538430163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503581351) (lf 16242262243) (lf 15503581351) (lf 15503581351)) (node (lf 12685058227) (lf 8255332459) (lf 12685058227) (lf 12685058227)) (node (lf 34088618950688) (lf 128654538260526) (lf 34088618950688) (lf 34088618950688))))) (node (node (node (node (lf 1171593) (lf 14228750536) (lf 1490998) (lf 1171593)) (node (lf 50031738724379) (lf 14295916693) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637749927) (lf 127558852821190) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 8255135803) (lf 16443187381) (lf 16443187381))) (node (node (lf 1171471) (lf 15638077641) (lf 119861129461846) (lf 1171471)) (node (lf 8117414157133615939724) (lf 118761685827734) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 15906726061) (lf 4094009387) (lf 4094009387)) (node (lf 466999) (lf 3162371) (lf 466999) (lf 466999))) (node (node (lf 6493974569610265067656) (lf 15906480331) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 18144022437905) (lf 121510733373595) (lf 18144022437905) (lf 18144022437905)) (node (lf 96768768688294) (lf 134706483716275) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399648939) (lf 117657408552976) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 118208171548823) (lf 114912858284177) (lf 118208171548823) (lf 118208171548823)) (node (lf 1368103) (lf 6376087631) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 7986896999) (lf 63225878470707) (lf 63225878470707)) (node (lf 516155) (lf 102265185058846) (lf 516155) (lf 516155)))) (node (node (node (lf 1368207) (lf 127007486189767) (lf 113262180548666) (lf 1368207)) (node (lf 120409073885339) (lf 14832803989) (lf 120409073885339) (lf 120409073885339)) (node (lf 15637881001) (lf 1908841) (lf 15637881001) (lf 15637881001)) (node (lf 4353710855362368126998) (lf 1941725) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 25840603750411) (lf 8560262142083443769480) (lf 1785946) (lf 25840603750411)) (node (lf 3468267126628559306774) (lf 5973401673) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 15906218155) (lf 909391) (lf 15906218155) (lf 15906218155)) (node (lf 101717107974297) (lf 3293509) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1812127763) (lf 14027432077) (lf 1812127763) (lf 1812127763)) (node (lf 2214830097) (lf 120960977551514) (lf 2214830097) (lf 2214830097)) (node (lf 1450033) (lf 134156727894194) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 85772107743256) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12282224791) (lf 63228026216531) (lf 12282224791) (lf 12282224791)) (node (lf 11745435815) (lf 6375989279) (lf 11745435815) (lf 11745435815)) (node (lf 133603213615283) (lf 7986798647) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228341791) (lf 1294366) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1630375) (lf 15503794375) (lf 126456320278586) (lf 1630375)) (node (lf 119859250954395) (lf 4353854988144777773078) (lf 119859250954395) (lf 119859250954395)) (node (lf 58827831894059) (lf 4501501008774590709802) (lf 58827831894059) (lf 58827831894059)) (node (lf 100617327796375) (lf 1007727) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13892722831) (lf 129206509478091) (lf 1917034) (lf 13892722831)) (node (lf 88521357615255) (lf 119311374647496) (lf 88521357615255) (lf 88521357615255)) (node (lf 8707709976289488486540) (lf 7449960495) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101717040758936) (lf 3285391) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 116560313417877) (lf 4058707078016750108686) (lf 116560313417877) (lf 116560313417877)) (node (lf 88521357598865) (lf 121510733455517) (lf 88521357598865) (lf 88521357598865)) (node (lf 401425) (lf 1675403390463148084) (lf 401425) (lf 401425)) (node (lf 4094124085) (lf 113259898847256) (lf 4094124085) (lf 4094124085))) (node (node (lf 963870386419859607) (lf 133605361377491) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 15503532199) (lf 133606435250403) (lf 15503532199) (lf 15503532199)) (node (lf 133053390684339) (lf 64878971387960) (lf 133053390684339) (lf 133053390684339)) (node (lf 34088887451696) (lf 102266258800686) (lf 34088887451696) (lf 34088887451696)))) (node (node (node (lf 92919001391241) (lf 15503909063) (lf 1687630) (lf 92919001391241)) (node (lf 121506572230805) (lf 119311441649815) (lf 121506572230805) (lf 121506572230805)) (node (lf 129205167055019) (lf 129758144512170) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 974911) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113811198828687) (lf 128656686547147) (lf 113811198828687) (lf 113811198828687)) (node (lf 87971601760398) (lf 4501428942933745811482) (lf 87971601760398) (lf 87971601760398)) (node (lf 4058562945784431853582) (lf 1990771) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 67623924883483) (lf 86871082516496) (lf 67623924883483) (lf 67623924883483))) (node (node (lf 47830836371475) (lf 114363102445710) (lf 47830836371475) (lf 47830836371475)) (node (lf 1417385) (lf 14832803997) (lf 1417385) (lf 1417385)) (node (lf 97318457409680) (lf 974963) (lf 97318457409680) (lf 97318457409680)) (node (lf 12685107381) (lf 86871887822876) (lf 12685107381) (lf 12685107381))) (node (node (lf 7969714099905612644488) (lf 133055538446547) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 1892455) (lf 15503646887) (lf 15503646887)) (node (lf 12148170901) (lf 8255332443) (lf 12148170901) (lf 12148170901)) (node (lf 178126521466952) (lf 102266795671606) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1237129) (lf 1630279) (lf 126456051843126) (lf 1237129)) (node (lf 50031738740763) (lf 14832836821) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416589993) (lf 127558852821158) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 2007277) (lf 16443220149) (lf 16443220149))) (node (node (lf 25840603766799) (lf 15638143177) (lf 1753174) (lf 25840603766799)) (node (lf 8117414155484147122316) (lf 118211594469526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 130307833036972) (lf 11879686315) (lf 11879686315)) (node (lf 3825655833) (lf 3293443) (lf 3825655833) (lf 3825655833))) (node (node (lf 7674566190327676371080) (lf 13758980237) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2214846489) (lf 120410684874907) (lf 2214846489) (lf 2214846489)) (node (lf 96768768688270) (lf 134706483585203) (lf 96768768688270) (lf 96768768688270)) (node (lf 103916399583387) (lf 119856431841296) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12282175639) (lf 114912791199944) (lf 12282175639) (lf 12282175639)) (node (lf 56628003282983) (lf 6376087583) (lf 56628003282983) (lf 56628003282983)) (node (lf 11289920813158069854226) (lf 7986896983) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 516151) (lf 113260301500446) (lf 516151) (lf 516151)))) (node (node (node (lf 1630351) (lf 13893181639) (lf 117660227125306) (lf 1630351)) (node (lf 120409073901723) (lf 1761367) (lf 120409073901723) (lf 120409073901723)) (node (lf 15637749897) (lf 860263) (lf 15637749897) (lf 15637749897)) (node (lf 4353710855362368028694) (lf 1941693) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 43433863667727) (lf 1663051) (lf 126458467762266) (lf 43433863667727)) (node (lf 3468267126628559306766) (lf 5973401625) (lf 3468267126628559306766) (lf 3468267126628559306766)) (node (lf 12685025453) (lf 909359) (lf 12685025453) (lf 12685025453)) (node (lf 101717107875993) (lf 3318163) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 3422740499) (lf 15906611405) (lf 3422740499) (lf 3422740499)) (node (lf 2214797329) (lf 120410617757850) (lf 2214797329) (lf 2214797329)) (node (lf 3288719377) (lf 134156727763122) (lf 3288719377) (lf 3288719377)) (node (lf 103366643761306) (lf 86871619387416) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14429708439) (lf 120410953392339) (lf 14429708439) (lf 14429708439)) (node (lf 127005338443943) (lf 1859683) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213631667) (lf 7986667575) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228309039) (lf 126454441230366) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 891803995751956616) (lf 127008023109831) (lf 128655343566906) (lf 891803995751956616)) (node (lf 119859250970779) (lf 4353854988144777674774) (lf 119859250970779) (lf 119859250970779)) (node (lf 102816082665643) (lf 130307900334283) (lf 102816082665643) (lf 102816082665643)) (node (lf 828762948696850582) (lf 1007711) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11745353871) (lf 129207314784459) (lf 1982578) (lf 11745353871)) (node (lf 88521357582479) (lf 119311240331416) (lf 88521357582479) (lf 88521357582479)) (node (lf 1433647) (lf 7449927759) (lf 1433647) (lf 1433647)) (node (lf 101716906541208) (lf 3277173) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 1237015) (lf 114363102478534) (lf 1237015) (lf 1237015)) (node (lf 88521290514576) (lf 14832853197) (lf 88521290514576) (lf 88521290514576)) (node (lf 97318524526737) (lf 16443662549) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124061) (lf 119856968712216) (lf 4094124061) (lf 4094124061))) (node (node (lf 119309428007061) (lf 119861130461395) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282355879) (lf 15705358563) (lf 12282355879) (lf 12282355879)) (node (lf 4094107701) (lf 64878166081592) (lf 4094107701) (lf 4094107701)) (node (lf 34088887451680) (lf 1425454) (lf 34088887451680) (lf 34088887451680)))) (node (node (node (lf 2885902347) (lf 14027399367) (lf 126457662455886) (lf 2885902347)) (node (lf 121506572230797) (lf 118211661586583) (lf 121506572230797) (lf 121506572230797)) (node (lf 102266259734699) (lf 129758144315562) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617260679318) (lf 909407) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 114910844559503) (lf 128657491853515) (lf 114910844559503) (lf 114910844559503)) (node (lf 87421510402190) (lf 4501428942383386017818) (lf 87421510402190) (lf 87421510402190)) (node (lf 4058562945784431820814) (lf 67627817787491) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 2287666513556575436826) (lf 100065222246416) (lf 2287666513556575436826) (lf 2287666513556575436826))) (node (node (lf 47832447049751) (lf 113813011087502) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482921) (lf 14832738461) (lf 1482921) (lf 1482921)) (node (lf 97318457376912) (lf 974951) (lf 97318457376912) (lf 97318457376912)) (node (lf 12685107373) (lf 1277980) (lf 12685107373) (lf 12685107373))) (node (node (lf 7969822190145161576584) (lf 14564368595) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825541159) (lf 4353927054535982596166) (lf 3825541159) (lf 3825541159)) (node (lf 16443154611) (lf 8255332411) (lf 16443154611) (lf 16443154611)) (node (lf 1679561) (lf 113261912113206) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1368201) (lf 56630687948871) (lf 128655075131446) (lf 1368201)) (node (lf 102815008792731) (lf 16443449557) (lf 102815008792731) (lf 102815008792731)) (node (lf 15637815465) (lf 127558852591782) (lf 15637815465) (lf 15637815465)) (node (lf 1499191) (lf 2007261) (lf 1499191) (lf 1499191))) (node (node (lf 43432789811215) (lf 14564270217) (lf 126458199326806) (lf 43432789811215)) (node (lf 8117414157133615890572) (lf 1777753) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 909419) (lf 12684992683) (lf 12684992683)) (node (lf 466997) (lf 3178789) (lf 466997) (lf 466997))) (node (node (lf 7674638256168252850312) (lf 14832771277) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2214846481) (lf 120960977617098) (lf 2214846481) (lf 2214846481)) (node (lf 96768768655502) (lf 133605898215603) (lf 96768768655502) (lf 96768768655502)) (node (lf 102816351084699) (lf 1179664) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14429659287) (lf 114912656949392) (lf 14429659287) (lf 14429659287)) (node (lf 56628540203047) (lf 6376054863) (lf 56628540203047) (lf 56628540203047)) (node (lf 102816619602099) (lf 7986896951) (lf 102816619602099) (lf 102816619602099)) (node (lf 516143) (lf 117658348077086) (lf 516143) (lf 516143)))) (node (node (node (lf 1368215) (lf 127008023060679) (lf 119859250413626) (lf 1368215)) (node (lf 102265185861787) (lf 47834326425623) (lf 102265185861787) (lf 102265185861787)) (node (lf 8560118009301034123400) (lf 15638003880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107957911) (lf 134156258083004) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10671497359) (lf 58829979639883) (lf 128657491050586) (lf 10671497359)) (node (lf 3468267126628559273998) (lf 119311441764505) (lf 3468267126628559273998) (lf 3468267126628559273998)) (node (lf 15906250925) (lf 7449960551) (lf 15906250925) (lf 15906250925)) (node (lf 101717040857256) (lf 3260771) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 99516339658901) (lf 1695823) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521357631641) (lf 1810525) (lf 88521357631641) (lf 88521357631641)) (node (lf 401455) (lf 133605831098546) (lf 401455) (lf 401455)) (node (lf 102816283967642) (lf 100065759117336) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 118209782210711) (lf 133605092925651) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282306727) (lf 63229100089443) (lf 12282306727) (lf 12282306727)) (node (lf 102266796671155) (lf 64878971519064) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228309023) (lf 128653464518686) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 10268844169) (lf 14430101703) (lf 117661569302606) (lf 10268844169)) (node (lf 121506840682651) (lf 119311441748167) (lf 121506840682651) (lf 121506840682651)) (node (lf 129204361732267) (lf 129207851638955) (lf 129204361732267) (lf 129204361732267)) (node (lf 101167352135846) (lf 1007679) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892837519) (lf 129207314800843) (lf 128658296356966) (lf 13892837519)) (node (lf 87971601793174) (lf 4501428942933745877066) (lf 87971601793174) (lf 87971601793174)) (node (lf 26941189316623) (lf 7449927727) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531963) (lf 3187075) (lf 1531963) (lf 1531963))) (node (node (lf 30238650343447) (lf 936862535504150670) (lf 30238650343447) (lf 30238650343447)) (node (lf 88521156264080) (lf 121510733389981) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318524493969) (lf 16443662517) (lf 97318524493969) (lf 97318524493969)) (node (lf 4094074909) (lf 1245208) (lf 4094074909) (lf 4094074909))) (node (node (lf 119309428072601) (lf 133055269994707) (lf 119309428072601) (lf 119309428072601)) (node (lf 127005875364007) (lf 16242229475) (lf 127005875364007) (lf 127005875364007)) (node (lf 12416622771) (lf 63778654453816) (lf 12416622771) (lf 12416622771)) (node (lf 34088887386144) (lf 126455514972206) (lf 34088887386144) (lf 34088887386144)))) (node (node (node (lf 95118293082253) (lf 14564270279) (lf 128656685744206) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 118761685926086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128654538801323) (lf 129207784521898) (lf 128654538801323) (lf 128654538801323)) (node (lf 1515577) (lf 778303) (lf 1515577) (lf 1515577))) (node (node (lf 114910844559501) (lf 14027432139) (lf 114910844559501) (lf 114910844559501)) (node (lf 1318945) (lf 121510733439179) (lf 1318945) (lf 1318945)) (node (lf 97318524510375) (lf 4501537041969656250418) (lf 97318524510375) (lf 97318524510375)) (node (lf 4501284810151336230938) (lf 102264245534736) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 10671562903) (lf 5436465229) (lf 10671562903) (lf 10671562903)) (node (lf 1482925) (lf 995415378645057692) (lf 1482925) (lf 1482925)) (node (lf 97318323159184) (lf 974935) (lf 97318323159184) (lf 97318323159184)) (node (lf 12685107357) (lf 95668115193886) (lf 12685107357) (lf 12685107357))) (node (node (lf 7969822190145161560200) (lf 14832804051) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11879653543) (lf 4353927054535982596134) (lf 11879653543) (lf 11879653543)) (node (lf 12685090997) (lf 8255266907) (lf 12685090997) (lf 12685090997)) (node (lf 1745097) (lf 117659958689846) (lf 1745097) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd221dc273053d 0x94221ec3c702a2 0xcac20e42518656 0x884101443f8652) (w 0x97410e82588883 0x111603382a28887 0x111e11982030412 0xfda224c35d05f9)) (q (w 0x10c21fbc329065a 0x1124218444b861a 0x113e1308258889b 0xdc2228c15303f1) (w 0x100c225835d0346 0x3c03883090862 0x85c14f82a30682 0x1042229c351054e))) (q (q (w 0xbcc1814455810a 0x1166185844b08af 0x96c22dc0090545 0xf5c0d4837688bb) (w 0xdde22c845306a2 0x80a229c0670549 0x8cc223845f8562 0xe1422983410632)) (q (w 0xd741b7444786aa 0x7941f84453861a 0x6a40fc43f183ce 0xdde223837688c3) (w 0xdda223c1e9015d 0x2c12d4377842e 0x82c18483030446 0xd7419483a088c7)))) (q (q (q (w 0x7940d1818888cb 0xdde1bb842488cf 0xb1a234c00904b9 0x40c187446b846e) (w 0x11be13982c688db 0x96c238c23f0881 0xdde1bb843288e7 0x98423ac2630405)) (q (w 0x112c194844c84c3 0x8cc18c82ed0862 0x81410c820d0406 0x11d2226c38506aa) (w 0xcc12e825b0466 0x11de08d814888eb 0x44409c447981ea 0xfd418d81e708f7))) (q (q (w 0x66407180f50686 0xf5c20180650336 0xdc4156819f0346 0x10c4194815308a6) (w 0x11341c2835108b2 0x5b40e4415386be 0x11d40a983c6870b 0xd542198377089a)) (q (w 0x40c231830e82a7 0x54c17983030612 0x7e20a9c433089a 0xe042074377829e) (w 0xd7c213444d86fe 0xb84215445986ba 0x2140564463884a 0xd7c1b083fe88eb))))) (q (q (q (q (w 0x11ce239825c88fb 0x11fe1ae83610809 0x3c4183810b032d 0x10ac17283ea8903) (w 0x1216089813a8907 0xfca243c0c7078d 0xc1a1f9c1e703c6 0x1bc05e448981f2)) (q (w 0x12360a781388917 0x123e10e82210545 0x11c2248c17702dd 0x3dc182449384fa) (w 0x125e01d80b8892b 0x7da24cc1ad00f1 0xabc22f449b83c6 0x1276173842488bf))) (q (q (w 0x67224fc36107f9 0xb5410144a181ee 0x12960d184028947 0x512253c35f0849) (w 0xd7c20644a98076 0x12b61af83e68957 0xf82257c36107c1 0xba41f544b183ca)) (q (w 0x12d604680bc8967 0xc7225bc11b0285 0x79420144b98236 0x12f601d80bc8977) (w 0xc6a25fc3610805 0xe0c21744c185e6 0xfba20ac44d082a 0x3dc183442f864e)))) (q (q (q (w 0x7a40f383de889b 0xa2c04d805287bf 0xa2e25984248137 0x12ce21a82ef0865) (w 0x10a2261c1f10279 0xfe2262c36906c6 0x99a1fcc32d064e 0x96a263c1ff0402)) (q (w 0x3740d844c98432 0x33c05b41b18366 0x10b2265c0630367 0x8aa266c40101ce) (w 0x5fc0e5422b8216 0x23405c44cf82ee 0x106c171842a89a3 0xe9c1db83a289a7))) (q (q (w 0x96a06cc0d90002 0x49409043a38022 0xede0b0818a874f 0x63226ac1d103e9) (w 0x58c0e044d781c6 0x104226cc39f072a 0x8dc12e44db839e 0x118c11b841a89bb)) (q (w 0x39c09e44df893a 0x106c17583ea89c3 0x1396241823709c7 0x1362273c1630311) (w 0x10f409d44d98222 0xb1c16884a289d3 0x127624e841a85a3 0xe7c1ce84e907e9)))))) (q (q (q (q (q (w 0x49c09681448947 0x13ae07f814489d3 0x134a0c4c1610311 0x13540e544ed806e) (w 0x13be1a8837089ab 0x972278c03704b9 0xc341b844f3842a 0x3c00982a489eb)) (q (w 0x13e6142820289ef 0xa8a27dc03b04b1 0x37c0af44fd8026 0x124e24982a289ff) (w 0x672280c2170549 0x36c0da450382c2 0x141e12082c88a0b 0x56a284c00d04b1))) (q (q (w 0x9720adc15d01b6 0xd441b9415d8076 0xd2a285c34d06e7 0x5b40ce450d85da) (w 0x14460b681ce8a1f 0x144e16a82350595 0x126a222c45f0889 0xe5c0fa451583aa)) (q (w 0x146611b82548a2f 0xb3228dc3950155 0x5b41a745078a0e 0x88c10e83068a3b) (w 0x148604681ca8a3f 0x148e04281eb0155 0xc4a292c0850575 0x9c0564527845e)))) (q (q (q (w 0x14a610a82a4804f 0x952275c4eb0291 0xd741d045098a12 0x14b619083188a57) (w 0xd32297c16d0695 0xedc1a6453182c2 0x14c61a88530876f 0x14ce0f7805d0155)) (q (w 0x66a29ac2070529 0xc1229bc0ef035a 0x112229cc3030026 0xc3417e4449861a) (w 0xa7c00882a08a77 0x140410b84688a7b 0x65c00781988a7f 0x150e10382908a83))) (q (q (w 0x6722a2c1050335 0xbc05d45478022 0x152e07883048a93 0xc222a6c2190611) (w 0x702236c30308da 0x5c02241c1810a 0x7ee1d581fa8a9f 0x2e21d5c3830a49)) (q (w 0x21c292c0b70012 0xdc03580ba8aa3 0x155611c83188aa7 0xa7a2abc2850a79) (w 0xda42a14559842a 0x13b627684828a87 0x14da291c2e50a45 0x7bc0c5453780ca))))) (q (q (q (q (w 0x9e17580268ab7 0xeba000c3a50001 0xeb400043a58766 0x7ee1d681fa8003) (w 0x119a1d6c2490649 0xba429943af86c2 0xeae17283aa8767 0x7ea173c2e70a85)) (q (w 0xe820fdc2ab0552 0x8bc15b42ab86fe 0x72c093811e856f 0x41d44467839e) (w 0xd2c140834e8003 0xea602e855a8503 0x972155c3310555 0x42c18745338432))) (q (q (w 0x14360b0850c8a87 0xa922adc05d015d 0x20c15c455d8436 0x157e01b80b88573) (w 0x7da2b0c06d0175 0x814152456383aa 0x159e00682a48acb 0xb6e16d82dd0405)) (q (w 0xa8a2b4c279053d 0x6ac0cc456b80c6 0x86c07d83088adb 0x15c617983188adf) (w 0xd222b9c20f0545 0xa8a2bac35504de 0xd5c1a5457780d2 0x1122bdc1690af3)))) (q (q (q (w 0x1c42ae4245848a 0x15fe139853c8afb 0x2da2c0c2a70a79 0x5f41ac4583811a) (w 0x161e10983088b0b 0xc140cd82130a85 0x77408f45898612 0x22c0e5458b839e)) (q (w 0x15c412085548b1b 0x86c151455585e6 0x7340bc81708ae3 0x5ac1a5458f839e) (w 0x8ec165459186ae 0x16560b681968b27 0x3822cbc05300fd 0xb4c101459983ba))) (q (q (w 0x1b42b842d385ae 0x167603682a28b37 0x6740cd817702e5 0x167e03580fb02e7) (w 0x110614282470881 0x14b22d0c277058d 0x5c40e4452d846a 0x6e00d807c82e3)) (q (w 0x72a2d1c2470405 0x7c02145a582da 0x15060b685408b4f 0x4722d4c27d08d5) (w 0x85c22e45ab8256 0x16a614285a888bb 0xb7a2d6c2370a11 0xcc12d45af83fe))))))) (q (q (q (q (q (q (w 0x16ce01b80bc8b63 0x113a2dac2170545 0x804159444f8466 0x5e40b745b783fa) (w 0x16ee07d854c8b73 0x16f607d8219060d 0x11b22dfc27d04f1 0x80a181c303044a)) (q (w 0x9ac14945c18492 0x15ae22f856a84d7 0xbfa2e1c0610175 0x41c18745c585da) (w 0xbcc23645c7844a 0x51c07c82f488db 0x1b405e45c98236 0x17361bf84068b97))) (q (q (w 0x73a2e7c1110275 0x3c0a345d18236 0x1756179831e8ba7 0x85c151827d08e5) (w 0x53c0fb45d78a02 0x7340bc81ce8bb3 0x177604581cc8bb7 0x177e143827d0691)) (q (w 0x177a2f0c031028d 0x4c0a445e385e6 0x51c1d381488bcb 0x179e0768304874f) (w 0x8f22f4c03b04b5 0x90c11c45eb847e 0x17b618f82438636 0x178c29c82250405)))) (q (q (q (w 0x3b40a145e385e6 0x514005814281db 0x9ae1b2826a8bdf 0x138a15dc22f0575) (w 0x17022f8c28b042e 0x123e28c8319091e 0xcfc07385030805 0xe641ce839f027a)) (q (w 0xcc12b4503872a 0x85c2d845c1842e 0x17ce071813c8b63 0xa2a2fac0710515) (w 0xa7a29fc4e30a7e 0x17de23585190882 0x17e62fb820905a1 0xbdc2f88469091d))) (q (q (w 0x13942fc827304da 0x17e624184e30516 0xdda2fdc1110625 0x2423945fd8352) (w 0x180600782a28bff 0xbe226bc4d70611 0xf5c0d284d7076e 0xe641cf82af050e)) (q (w 0x17d420180550bee 0x14a424182150ab2 0x15642ff84e30516 0x138c1458529042a) (w 0x714192838e876f 0xb240048149022a 0x39c0b183f50822 0xe641cf818d0316))))) (q (q (q (q (w 0x1542fb83b70862 0xa942fa8403034a 0x14fc118845f07ae 0xa1c142848309c6) (w 0x634071828b053e 0x69402a8399073e 0xf5c15285f50806 0xa7c29f823108be)) (q (w 0xa2c2718483086a 0xa7c27182a50bfe 0x177c2ff42878516 0xa7c15282f5050e) (w 0x120c271828b0bee 0x138c1458217076e 0x10d41348502850f 0x120c1458273053f))) (q (q (w 0x12cc21e83f5050e 0x9cc17d82f7091e 0xb1400580230532 0x9b423980390066) (w 0xa1c14582970906 0x173c18e43b789c6 0xedc218830905f2 0xcc12483f5087a)) (q (w 0x88410180390016 0xb1423982550046 0x9cc271839d073e 0xa2c14b848304da) (w 0x139416543b7850e 0x2c184448f8906 0x120c13684e308e6 0x140e143828b052e)))) (q (q (q (w 0x9b4271803908e5 0xa1c14582970906 0xfd414c829e8a7f 0xbe428184310966) (w 0xa2c241828704e6 0x14fc21e83b7091e 0x8c271800b0066 0x120c13684e308e6)) (q (w 0xa7e143828b052e 0xa7c14584690545 0xa2c271821709c6 0xe541cc833e876f) (w 0x10c4259843504d2 0x80c10486010a3e 0xa7c271826d0462 0xa2c241828704e6))) (q (q (w 0x73a247c3b709ca 0x5840b184110bf6 0x147c21884b3091e 0x9cc21a8395073a) (w 0x139421982c5045a 0xa8c2fa84030c02 0x9b411882030412 0xedc14f828b050e)) (q (w 0xa7c22e84e30906 0x136a118c28b09c6 0xcfc088811302c2 0xcfe01984e2853f) (w 0xe541cc829f0945 0x8c4160843504d2 0x9cc2fc84b30866 0x10c41458483050e)))))) (q (q (q (q (q (w 0xa7e19f802307ea 0xafc27185f104a9 0xcfe24182870462 0x138c15f829f0885) (w 0x9b411882470406 0xa2c2418287067e 0xa7c2f9851e853f 0x9421e839d073e)) (q (w 0x80c13183c707ea 0xa1c1368231048e 0x138c19f84830516 0xe412e429f87d6) (w 0x91c1018209053e 0x9b411882bf067e 0xa2c2718483050e 0x13da118c0350413))) (q (q (w 0x2f404683a7058a 0x134c24e823500da 0xb4426942478412 0xa2e0a58514850f) (w 0xa2a14fc0bf028e 0x13640a2428b817e 0x3d4201828b8516 0xa1c1398435053e)) (q (w 0x10441ee806d0176 0x1274040808d0112 0xa1e104823109a6 0xe7c19fc1a103e9) (w 0x91c14385ca872b 0x91e1048231093a 0x82424e82310b95 0x13dc14f80ba850f)))) (q (q (q (w 0x22420883dd00da 0x80c1368287011a 0x8c4269849d048e 0x68c27342478412) (w 0x5407180f50806 0xa8c1398227086a 0x10440368211054a 0x12741cc839f011a)) (q (w 0x91c104823109a6 0x91e0ea8394844f 0x172a0d0c1a10315 0x82424e8231044e) (w 0xf5c05f8394844f 0x104404680bd00be 0x100a143c2090462 0x23405e828700d6))) (q (q (w 0xa1e10484110462 0x18c201839507ad 0x175c05f820900de 0x89c118828708c6) (w 0x8c403685d680c7 0x100a143c209044e 0x5841eb806b0342 0x2f40e5805500be)) (q (w 0x7441438463011a 0x8241cc839f00c6 0xa8a031c4110462 0x1b423142878b7e) (w 0x82405d80b9011a 0x1b410443b78822 0x8c403183b68907 0xb2c13f85a280c7))))) (q (q (q (q (w 0x123e10e83b7859a 0x3c0ae84df074d 0x128e104806d0022 0x18c0db82270462) (w 0xd240be816e8967 0x136621a817d869e 0x8dc16282f50516 0x3d4009840302ba)) (q (w 0x2241ee829f01f2 0x12cc05e80bb0102 0x6dc11382310412 0x17ac12d428b80c6) (w 0x96a259c15d053f 0x14040ae84938926 0x8c4104815d842e 0x128c1458463044e))) (q (q (w 0x8c41138063036e 0x12742b0820880c7 0x8c6139834e844f 0x682091c12301b1) (w 0xe520d0c399073e 0x66a145c1cd03a2 0x1ac05e439581ee 0xec036815c8733)) (q (w 0x1b427680ba82bb 0x91a251c4630412 0x67420142478192 0x32c28a44db81ce) (w 0x9f415144e3829a 0xc4a272c2170a02 0x157c1044313845a 0x13b62a9820889cf)))) (q (q (q (w 0x82402f824707ad 0x10441ee80370176 0x128c104808d0112 0x91e27384ed0806) (w 0xf7401784e3078d 0x82404680890822 0x2da271c06307ea 0x127411384e300da)) (q (w 0x89e2518209048e 0x91e18f85ab0631 0x962251c2150611 0xfd212cc25d091e) (w 0x362247c063029e 0x2cc2eb40d981ca 0xefa059c2270412 0x120c05e40e582a2))) (q (q (w 0xa2a059c0b30412 0x124c294428b817e 0x158a241c21509e6 0x104411380bf073e) (w 0x134c04483dd011a 0x2cc05e848f0412 0x2ce104806d0412 0x1dc0d1819b0805)) (q (w 0x3415182b506ee 0x2fc1cf81fd0016 0x159c136806307ea 0x2cc1138209016a) (w 0x17f41eb40b589a6 0x2fc1cf800d0ad6 0x89c104806307ea 0xc2205ac0b50166)))))))) (q (q (q (q (q (q (q (w 0x4ea136c00b001a 0xdc05a4493829e 0xfd2059c2090166 0x4418440b580c6) (w 0x127426f825889a7 0x118212cc0b308c6 0x123c11380bf073e 0x7541ee80cf07ae)) (q (w 0x126a230c2270412 0x118411380bf091e 0x2cc01b849c88c3 0x1ac0cd44df8412) (w 0x73c0c980bc89c7 0x4e409e81110046 0x9fc13b44e781c6 0x23427384e289db))) (q (q (w 0x2cc230841108c6 0xe7410480b5091e 0x63c2d944e7873e 0x118c104808d093a) (w 0x96408f418f8166 0x444093813b0046 0x139c0c781cb039e 0x2d4031839d073e)) (q (w 0x1044104808d091e 0x2d6059846308c2 0xf5a0c7c08d0b15 0x63c0e1805f0516) (w 0x2d4201822700c6 0x23426f80bd04b2 0x118c10484610822 0x6841eb40638166)))) (q (q (q (w 0x18c0e5816100be 0x100c26f80bd00aa 0x1184208808d016a 0x18e05984630412) (w 0x1322059c0e70861 0x71c0ce40b5806e 0xeea0d0c149031f 0xf02104c029005a)) (q (w 0x82610483e5004a 0x100a113c02d015d 0xd405d40b38166 0x7a4258425980be) (w 0xe7608a80e08517 0x6721e0c1e907d5 0x51a230c0f500ca 0xd40a44463806a))) (q (q (w 0x127601a80bc891f 0x52258c0770175 0xbcc18444df8432 0x140e179830489cf) (w 0x50a29fc17f0391 0x15222afc1050202 0x7740b8456181a6 0x158e08081ae82e3)) (q (w 0xe9a2b5c27f04e9 0xc6a2d1c149022e 0x45e08b85ab8646 0x13a608a84e90399) (w 0x14fa2e5c1e707e9 0x3d40a4453f82ee 0x172c1e080350976 0x38408a85ca8bbf))))) (q (q (q (q (w 0x12ec0d581ad0bbe 0xfcc07a84628bd7 0x6b407081250bd6 0x177c1e084bb0356) (w 0x2c25886008bbf 0x1840e3819d0026 0x17ae07a81a08963 0x8ee16685070475)) (q (w 0x6722f8c06d0939 0x21c2f845f381ea 0x3414385668beb 0x17de04681cc850f) (w 0x15aa2f6c11b0bd9 0x3e40a342c18582 0x178607585e08ad7 0x55c07580310281))) (q (q (w 0x50600485d281d7 0x174e06d81210abd 0xae22eec1df0bb9 0x87c22b42b98706) (w 0x7f418745f9844a 0xf4615683d08bf7 0xf5a2fec223061d 0x180e21285ff855a)) (q (w 0x18160838103028d 0x1fa243c48707d5 0xccc2424607809e 0xeb609783ac890b) (w 0x1582135c2e104d5 0x1c42f942e180be 0xb9617284748ac3 0x146a174c2e90ab5)))) (q (q (q (w 0x242b34475872e 0x156e0f3813a8a37 0x135a2b3c1e706ed 0x7ac17244d786c2) (w 0xb960f782e883d7 0xaaa174c3310a4d 0xec25942ab85c6 0x4ae09583248967)) (q (w 0x11220b9c0f502e5 0x3d40a344498652 0xc142c3830e8a4f 0x182e004819a8c13) (w 0xe7e1cf839b0a69 0xc6a05bc061016d 0x3d42714535823a 0x3d403581948c1b))) (q (q (w 0x10ac1358424832b 0x1a40cc426b886a 0x183e0b380e080d3 0x14ca308c0910399) (w 0x9cc1a445338072 0x185601881488c27 0x66230bc0110335 0x186600780ef0c1e)) (q (w 0x13e230dc0390291 0x13e615082a5043e 0x182a30ec1670369 0x83412b460b8016) (w 0x65e07b819684af 0x157e29f855f01c1 0xcce19b8333086d 0x10aa242c1e30909)))))) (q (q (q (q (q (w 0xf1a30fc41b045e 0x39c26140c38186 0xefc20983e3004a 0x141c27c82c8877f) (w 0x88421d43e384e6 0x1740c6421d843a 0xf1c24380268877 0x52401c80310836)) (q (w 0x9e1f581e901ea 0x146c21281a30751 0x13dc1d984248a0f 0xf7406085070292) (w 0x100c0be836b0116 0x5841f58081004e 0x78c0df4027869e 0x38c032819a837f))) (q (q (w 0xc04301819f094a 0xe441c9845306e2 0xd44180c2fb0896 0x54c20d8425040e) (w 0x13de1be84350702 0xbec225839106dd 0x9cc29e82a706a2 0x10ac1be843509ee)) (q (w 0x1594224436f8706 0xe3c0bc816f00e2 0x5e617682c3062a 0xb6427c806d011d) (w 0x23e0bc82c705aa 0xf8c03884a506e9 0x10cc0db8391011e 0x184c17d844b0702)))) (q (q (q (w 0xe0c2158273069a 0x16041b7837d086a 0x10ac1be843504e6 0x81c29d408f8706) (w 0xe441c982370836 0xe0421983830856 0xdf421a834905da 0x5e6047842506de)) (q (w 0xf7408881d50379 0xe2c16c8081063a 0xe5c0bc82c7059a 0xe0421983830856) (w 0xdf421a834d02c2 0x1941eb417986de 0xa42161c1a90336 0x23c212839100c6))) (q (q (w 0x942148c17904d2 0xbc41d881fb04be 0x81c148853b00c6 0xe4c11682370836) (w 0x10941c084330722 0xe0c215837d011e 0xd4c0e981bc83f7 0xed416580810602)) (q (w 0xe940b0838b0222 0xbc41a58319063e 0xe5c10382fd05da 0xe0421983910726) (w 0x7ec1b782fb0896 0x10d404784250552 0x6f61c1842b06fa 0x91c10180390885))))) (q (q (q (q (w 0x136c1fa422d8a5a 0x97401c800904a3 0x14ec17f820501c6 0x106c11682ed068e) (w 0x6dc1c88393037a 0xbec22583810866 0x10d40bc81fb04e2 0x6f61c1842b06fa)) (q (w 0x2c004825105fd 0x97417683470072 0x814103841b045a 0xe4c0fd81bd0522) (w 0xe0421981b70722 0x23c21282fb0896 0xdf421a817904e2 0x7ca047c3830856))) (q (q (w 0x5e60a78397094a 0x3ac1e380cb03e9 0xe5c0e1817907ea 0x77407081d1094a) (w 0x10440ef83dd03b6 0x123c04840eb811e 0x12e42f782c501fe 0x7ca0bcc11b0ba2)) (q (w 0x5e40dec3f5029e 0x3ac1a5834d05ea 0x744252839705f6 0x3841c681df0712) (w 0x23c20881db03ba 0xc6c08d81bc81d7 0x10d417b83790866 0xbec0e8838d01d6)))) (q (q (q (w 0x12940478411072e 0xdc419e82fe81d7 0x10d40bcc3910726 0x6240e441bd861a) (w 0x10441c883970222 0x39c07584a5011e 0xd4428641898806 0xdc41d782ff03f7)) (q (w 0x39c0c48138845b 0x100c1c98397029e 0xbfc0fd84348273 0xe4c0bc8371075e) (w 0x1294201830d0722 0xd424381f882f3 0x11dc2f7814b0062 0x9cc21241898236))) (q (q (w 0x5841f580270752 0xe440e481cd0bee 0x10ac17d82f50806 0x10cc1bc843506fe) (w 0xfd40bc80e30312 0x104425280eb0272 0x1142013c397011e 0xc401a83c7090e)) (q (w 0x134424340eb872e 0x52c0fc80bf02ae 0xdfc21580eb028e 0xde421a859101c2) (w 0x38c0c482f50866 0xbec1cb84a502f2 0x4e41fa8027022a 0x622013c08f0822))))))) (q (q (q (q (q (q (w 0x414070413981ea 0x15040c4c11502f3 0x10d40a481470b22 0x10cc17a837901d6) (w 0x3ae07a83970272 0x3d4075819f0585 0x4e6062856681d7 0x1941f583d70352)) (q (w 0x3ac1fa819b09c6 0xbec0478411004e 0xfac09c83d683f7 0xfaa09cc06b00ca) (w 0xddc05f80c50b06 0xdec215839707ae 0x67c09c850f086a 0xbec07583f503f6))) (q (q (w 0x9460478411004e 0x38412fc1190b55 0x10cc12885370523 0x59c21a82f706f2) (w 0x67c09c819d0a1e 0x9c07583f503f6 0x4e617d808f0822 0x7ee0ee847b0709)) (q (w 0x7ec07085c50af1 0xe4c1cb81bd02da 0x3ac1fa814f0722 0xbec0478411061a) (w 0x9c09c80ef01c6 0xde412f843281d7 0x150430c843505ee 0xbec09c80eb033e)))) (q (q (q (w 0x9e013808f0822 0x66a047c1190709 0xb420d40eb8c32 0x6f60f183a08273) (w 0x5620fdc0630741 0x5b41a64251820a 0xb0e06f85048553 0xe6c0e981a703e5)) (q (w 0x74e07c854c834f 0x41c08581410729 0x7ce24a80f70c12 0xb1e18286050c11) (w 0xc4a16ac5870405 0xe41d342f18222 0xbf601c852685f7 0xa061a7828104e9))) (q (q (w 0xb56179835505a9 0x152a17fc35b0851 0xbcc2bd43018216 0xb5619082d48627) (w 0x10da18cc02d03d5 0xfd2190c3270652 0x8c0718137028e 0xe42b541378296)) (q (w 0xd2608d8614867b 0x10121a7c36d0751 0xf3a1a9c36d06d2 0x51a0d4c1a30352) (w 0x13821aac15701d2 0x68c1bb4369866e 0xdc61bf843286df 0xdde20c837f083d))))) (q (q (q (q (w 0xef21c6c2ab0865 0x67c0cd439b8346 0xe8609e81f901c6 0x137a1d2c1110ab5) (w 0x5c032803301f6 0xebe02780788753 0x23a1d8c35b0841 0x6b400d408f83ba)) (q (w 0x6ac0b480688037 0xef62958430876b 0xbd217fc35f05fd 0xdac1ff43cf81f6) (w 0x10e21a9c353084e 0xf8e262842706ca 0x10aa1ffc35d07d9 0x6bc03e4421871a))) (q (q (w 0x70608981c0884f 0x1012214c12501c1 0x10021b1c36706c6 0xecc1f5440586c2) (w 0xaee1bf82ba8893 0x105a12bc23d04ad 0xd7c211441786be 0x112e11b82468847)) (q (w 0xad2228c0090a1d 0x3ec287447b8402 0x125617a848f80e2 0x10e61ad835d0871) (w 0xa8a262c5fd04b5 0xe0c20c44d1842a 0x1ac2a444db8816 0xbc03780ba89bf)))) (q (q (q (w 0x13de139851a89c3 0x10ea174c37f05d1 0x7b41b4443b86da 0x7b60f6836e86d3) (w 0x4ea0e0c37f0381 0xbac113436f8672 0xbae0f7843a844f 0x70215dc2e30575)) (q (w 0x7c411341c183c6 0x9fc1008592844f 0x47a171c23b04ee 0x2342924125824a) (w 0x11d604084748877 0x10ac27cc5230821 0x940a884c28a0b 0xf461e8840c82a3))) (q (q (w 0x6f2206c0e9096d 0x119421844b786ba 0x130e198841c88cb 0x10d2283c3290861) (w 0x10ca286c41106fa 0x14ee208852b8702 0xaea2a4c35d0861 0xa41b742bb8106)) (q (w 0x734095838e8a97 0xe961d281ce8257 0x292164c2d90591 0x33c05b40a582f6) (w 0x33e2618436816f 0x33c1978335083d 0xfb419783ee819f 0x8dc1db851882f7)))))) (q (q (q (q (q (w 0x91c10c82f6866b 0x12021f7c23709ba 0x3d417d44c382da 0x51c0c481488a9b) (w 0x139413c85008313 0x15ae141807a8acb 0x7e22bdc6010b0d 0x74419f45818352)) (q (w 0x1f40c08052867f 0xd84203405380f6 0x116e006845a880f 0x31e06380c10771) (w 0xfaa2c1c35d0839 0xeae219861f0756 0x30e1eb80c307d5 0x135a1e5c0c50795))) (q (q (w 0x15c29144d7834a 0xf5c06683c680af 0x164e05f8524819b 0x16ae193832b083d) (w 0x6f2155c1e30555 0x116c2a741bd80c6 0xf2e06083ca8a9f 0x1bc24580970175)) (q (w 0xa84037817c8b8b 0x18161ae843682fb 0x1812309c2110889 0x18c167838d056e) (w 0xaec1ee42b78856 0x107403184b68577 0x16ac20a81e3056e 0x166c17a817d04d2)))) (q (q (q (w 0x3041f5417d836e 0xb3c1d540c187ba 0x2aa0bec42b02fa 0xe2c2aa40ab80c6) (w 0x6dc21f83bc836f 0xe0c031817d03c6 0x9342ba82de82fb 0x10aa0dbc55505e6)) (q (w 0x7f42d7417d82fa 0x6f61c181bc856f 0xae603182b907b9 0x181a15dc2bb0835) (w 0x106a1c6c16f0922 0x10ca155c4330556 0x6fa15dc2cf0576 0x75413484530a62))) (q (q (w 0xf7415c84310106 0xb3c15d81b70706 0x20e215817d054e 0x106c2e2802306dd) (w 0xfac0628318836f 0xfd40a78113036e 0x12fc1ae8431089a 0x106c0f184330556)) (q (w 0x17e423241b787ae 0x117c112821f036e 0xb740be81e305b6 0x10ac03183830106) (w 0xf3406483da8107 0x13f4287417d8796 0x6fe1048492836f 0xe720eac1e70bb1))))) (q (q (q (q (w 0x8260e681cb02d6 0x47a056c0630159 0x21c2654225803e 0xae610d84888557) (w 0x6da15dc0810159 0x52c2f741b780e2 0x93412084b8859f 0x93613f85568483)) (q (w 0xaa2116c1a30459 0x8b213fc27f0512 0x1042073c0e7061a 0xb405640838106) (w 0x106c25f8420845b 0x32c1dd42898976 0x7b420142a987b6 0xb3e16781f885b7))) (q (q (w 0x32c1eb82e1078d 0x304186c3dd0192 0xb7c12083f505b6 0x9060418289049a) (w 0x93620d83610841 0x39e1b080e70861 0x100c1c585550499 0x12e407383f48513)) (q (w 0xa2421f824d0472 0x20c16e838b0806 0x8e425c40e78482 0xa2a11cc2dd0716) (w 0x90407383f10bea 0xdfc1ea40e78106 0x1734200424187b2 0xe1c24a852e849b)))) (q (q (q (w 0x6da144c0e70106 0x6b407041b7856a 0xadc0db83b500d2 0xa24047827f02da) (w 0x6fa034c0e70106 0x944003800b0086 0x4441ef83f50a1e 0x25c04e80710a82)) (q (w 0x16941c2843f010e 0x1a40ef8239091e 0x39c1448083011e 0x20e06382a880d3) (w 0x25e1b0835b0811 0x2c2057c063015d 0x18c14a40b180c6 0x39e0318292818f))) (q (q (w 0x94a0dbc0630579 0x18c22341bf80c6 0x64c004814880c7 0x8e61df83fa8327) (w 0x185a129c059018d 0x24143427f8026 0xa2630084a2850f 0x992145c0710b69)) (q (w 0x3f40914265847e 0x4f409d804b003a 0x7dc0ba80af015a 0xcb40fd401d83f2) (w 0x3f619c81fa8097 0x7ea01fc03f014d 0x16141c741238656 0x5d60f381fa827b))))))))) (q (q (q (q (q (q (q (q (w 0x5d2149c52d0405 0x87c28c4175865a 0xa7c12e421f8442 0xaa61bd81fa852b) (w 0xd3a15ac22f036d 0x94056416382c6 0xaf619981fa856f 0xb6e0f1837d03f5)) (q (w 0x6fa16ec11b059d 0x12620dfc0b1051e 0x56200cc01900ca 0x186a0acc0dd01be) (w 0xb041a6428f81f2 0xb0606e816b0412 0x7ea16fc11f0391 0x10bc0fd43338642))) (q (q (w 0xde4178434f8782 0x94a177c2ef065e 0x12c1fa4253855a 0xbc61c9813a8097) (w 0xb417881b90935 0x7be0f783ea8373 0x6e60f1814f0371 0x110a122c23f0489)) (q (w 0x3fc23b432f846e 0x10aa0a2c11b028a 0xdee21a836f86f6 0xe920edc1db0b31) (w 0x53c1c983970576 0xdf605f80ba8577 0xe3a01fc041007d 0xfdc0fd43878386)))) (q (q (q (w 0xf5c06283ea8717 0x2fc0218486873b 0xc6e08d831a874b 0xa021d5c3830855) (w 0x133c07043b582da 0x7bc05843bd8202 0xdc1cc40b18152 0x12ec03583ea83df)) (q (w 0x4140bb80e08733 0x3d40a385a3033a 0x6521dfc03b0c1a 0x3d430d85df038e) (w 0x2ec1df808701ae 0xec25d8399097a 0x24a06bc5cb07d6 0x17ca049c121046e))) (q (q (w 0x3d40a48093038e 0x10427d803b097a 0xec05d80d102aa 0xec06b852700d6) (w 0x24e25d85cb07d6 0x12ec0f185eb0815 0xfac05e80930b96 0x1ac2e583eb006a)) (q (w 0xf02049c3eb0976 0x96a049c0930152 0x7ea06bc25d047e 0x154c24341218126) (w 0x442874195817e 0x147c187423f8026 0x16921ccc481060e 0x14741a582c50712))))) (q (q (q (q (w 0xefe0b6823d05ea 0xe140e781df0121 0xefc26e8281062e 0x96c06b825d0732) (w 0x3c038806b0012 0x3821ccc23f02da 0xc5c29f83cb811e 0x5b40ce80ef0a82)) (q (w 0xf540a9834a87ab 0x35c12e83bf0622 0xe640ce800b01f6 0x11420a9c23f02da) (w 0x62416f43118016 0xd2c1ab83890586 0x11d40fd42df82da 0x120420b81b5099e))) (q (q (w 0x24c2d582df05ea 0x314287805502da 0x159c1fa42df87a6 0xf9406282df08ee) (w 0x194038806b07a6 0x15040cf823f0a1e 0x44424640c58622 0x150404983cb0a7e)) (q (w 0x3d41fa80ef01c6 0x54c06280fb087e 0xd442c184f485bf 0x107416f82f50696) (w 0x67c0a980c501f6 0xef2062c16d0a82 0x6742d28511024e 0x5c2093c16d0332)))) (q (q (q (w 0xde4219417181be 0x15041bcc43505bf 0x67c0be81f48733 0x77c1cc839703a2) (w 0xde41c2806500d6 0xe3c2fd8324877b 0x47c17a82c1089a 0x37406f83570af2)) (q (w 0x47a06fc379047e 0xc441cc81910312 0x1c40e280df06f2 0x1941cc82c3077a) (w 0x133c0c4846681bf 0x6441bc831101be 0x16440da40df8732 0x4a41d28566823f))) (q (q (w 0xfd40ee8385024a 0xc4407a800701c2 0x4040cf83cf0b22 0xe641bc80df0a1e) (w 0xe1429f8598800f 0xa04258811e824b 0x1c0468125079e 0x37c28781270202)) (q (w 0x142a003c3790732 0xdca06fc0e704d2 0x14ea08fc34d054e 0x77c2c64007800e) (w 0x49421d80c0824b 0x10aa092c53b017e 0x496092812986e2 0x12320c8c1fd0c25)))))) (q (q (q (q (q (w 0xe7c04941c583ce 0x4ee0f8813a83bb 0x64a0f8c3650551 0x78c1784193838e) (w 0x760f4801c8553 0x7120f3c1e70741 0x17c24e41c5865a 0xb0630180e683d3)) (q (w 0xd34134828d0722 0x1540e583790712 0x382146c035017a 0xc1c1ab8147020e) (w 0x10dc1a6803501f2 0xd5c07042c386f2 0xd41a685c9020e 0x10b407c8309060e))) (q (q (w 0xddc10382c306fe 0x39c10282690966 0xe4408a82ad018e 0x234126805906f2) (w 0xcfc0e440c7800e 0x234120824d018e 0x4940038397051a 0xab40d280de818f)) (q (w 0x93402c83790722 0x148206fc241000e 0x37c0d2c08d0b16 0x7a40d240c7818e) (w 0x31e09480c7011a 0x14ea06fc0890365 0xe426240c7818e 0x864244833d020e)))) (q (q (q (w 0x6ce00384a4834b 0xe5c1d9808109a9 0x1c201853b024a 0x1c25280c707d6) (w 0x49609b82ea818f 0xde4063857f0849 0x816139855c826f 0xe44139811f026d)) (q (w 0x6cc1bc80c7084a 0x9409d40c78252 0x9842d84025829a 0x1c0b68414823f) (w 0x4de1b081fa800f 0x4ee2f3810701d9 0xf9420c80850815 0x90604282b48367))) (q (q (w 0x100c1eb80570821 0x151202bc3eb0856 0x28c060428d81fe 0x68c1fd42b5817e) (w 0x103408285948587 0x4e41f542f181d2 0xb2c27682cc8273 0xb361b581fa8597)) (q (w 0xf1a192c01308ed 0x1042065c3dd0196 0x9c218433d8756 0xd5e01c832e867f) (w 0x1ea1b5c0f90291 0x6da0c0c07d0302 0xf041bf822f037e 0xab41e641b7805a))))) (q (q (q (q (w 0xde40b580c6855b 0xc24008858886e3 0xbfc179847d01f6 0x17e42bd437388b2) (w 0xf72107c2f3041e 0x112420140c98192 0x524009829486ef 0x87c14943918076)) (q (w 0x16a410f82028527 0xa1e19d8286843f 0xe721cbc5cf063d 0x11e21ccc0bf0aa6) (w 0x24c199439f8072 0xbe42dd83a186f2 0xe9612780c5073e 0xfd417c85bb0579))) (q (q (w 0x3141bc8093074a 0x2340f742bd849e 0x486127812083df 0x714055805b01b1) (w 0x7dc01581d703b2 0xee41e4843d0576 0x71c01283f50786 0xfd417b831f0222)) (q (w 0x150c30540258102 0x8642de851f09ba 0x16e11b850901f6 0x93c04980250241) (w 0x8dc165808b0106 0xcdc15b83c8804b 0x93c04983f5004a 0xb2c04580830102)))) (q (q (q (w 0xcbc1334025846e 0x53419b83970046 0x14b401283bb07da 0x8dc284805b05ee) (w 0x24c1d283f5057a 0x960f7824f018a 0x4c008818f063d 0x16c26e82cb05ee)) (q (w 0xcc12780c5046e 0x5c084861c81b3 0x42600a819d0336 0xe82090c27d00f5) (w 0x36417c85bb07c6 0x9206cc24f018a 0x93c06280d905fe 0x93c06282fe804b))) (q (q (w 0x4cc04e813c81b3 0x76c0ff8611039a 0x674085860f061e 0x1424004860b062e) (w 0x16f407d84c9016a 0x93c06285bb05f2 0x42c30580d6813b 0x3ec28f85fd04ce)) (q (w 0x272099c5bd0432 0x56c0998509062a 0x3142dd82f9073e 0x95a04ec025049e) (w 0xe2a099c1fd0446 0x31406c837b0126 0x35c11e839f049e 0x182c13f825d004a))))))) (q (q (q (q (q (q (w 0x59c2a3413d813a 0x3d41cf8189052a 0x4d41c5414d8072 0x5341fa824f0126) (w 0x93c062837b027a 0x27604e80d9004a 0x7ec003c00706f5 0xdec1c540d98642)) (q (w 0x24c012845902a6 0x130c135413d849e 0x16f401285fd0c06 0x3ec08480550752) (w 0x27409e82190066 0x274019813d0992 0x4ce099830e8213 0x4cc2de845901b1))) (q (q (w 0x42407a834906aa 0x24c012809d0066 0x8cc1234025849e 0x36600483a2813b) (w 0x111413082450b81 0x2fc00b8033042e 0xeba084c06509ca 0xa1401f41338356)) (q (w 0x114130805100f6 0xfe2d3801f025a 0x54028820d0565 0x38407780190036) (w 0x154c0608133007e 0x65401980170212 0xada00cc065017e 0x48200dc2a90376)))) (q (q (q (w 0x4c41c7403f8506 0x1042077c1e1014e 0x6e1f583c70036 0xde4063816d0a75) (w 0x6600c83988213 0x80c29682f3067d 0x6a090c2d104e2 0x8c01b83f5087a)) (q (w 0x484197835704c6 0xcf411b824f0126 0x6628681090032 0x42400c85ad0679) (w 0x16c17b82928033 0x140427280c504f2 0x64012828b00e2 0x13fa00cc109049e))) (q (q (w 0x3c269401b81ba 0x9b407c82c680b7 0x4c607d85888243 0x4f6182810b0c11) (w 0x436114810d061d 0x4960fc812505c9 0xd407a81a10179 0x80a0a9c06b029b)) (q (w 0x61c23f416781ae 0x5bc2dc80a48313 0x59e10a8166814b 0x67414681770851) (w 0xe1209fc13f0c1a 0x2423b418f83be 0x5dc2504195801e 0x41c07f83068343))))) (q (q (q (q (w 0x6ee07c83488357 0x65c0e4812d0abd 0xb6a0cbc0f70286 0x1bc0a641d78656) (w 0x7be273843483b3 0x152a0fbc2310869 0xfd41e3841b087a 0x8a604682ca841b)) (q (w 0x1fa072c0e50471 0x42e086830f0216 0x10d202cc05907ad 0x9cc21a42318982) (w 0x5a60b484348467 0x10d20b5c16b0869 0xd3421a42398696 0x99e179843484af))) (q (q (w 0xbe2135c33b06b1 0xd0c21a42738676 0xa161a3843484fb 0x9e2146c3410869) (w 0x9bc21a42798676 0x9c6138843484df 0x9ea13bc33b04ed 0xd1421a427b8676)) (q (w 0x5b60b684348527 0x10d2154c33b05ed 0x143c21a42b38a3a 0xaee19d8568856f) (w 0x10d215ec5750869 0xcec2cf42c788ae 0xb9619d85a085a3 0x10d2179c46d0869)))) (q (q (q (w 0x15fc21a42f78bc6 0xc162a0843485f3 0x10d218ac3850869 0x15e421a431f8b2a) (w 0x87610e8434865f 0x10d219bc5910869 0xa0421a43138626 0xd062ea84348503)) (q (w 0xbfa16ac2d50869 0xcec21c42ff8676 0xd1619d83b08687 0x15921a3c33b0a19) (w 0xcec1f743498676 0x25e19d80968697 0x10d2034c0690869 0x11bc21a434d891e))) (q (q (w 0x826104843486ab 0x10d2047c08f0869 0xcec17143578a22 0xd66281843485c7) (w 0x10d2062c0c50869 0xcec2c74127824e 0xdee19d85be86f3 0x10d2188c3110869)) (q (w 0xcec0b8423f847e 0xb2e19d82ca82e3 0x10d21c2c4c30869 0x63c21a42f185e2) (w 0x83e1078434831f 0x5ca102c2050869 0xed421a41738676 0xe5e27b84348717)))))) (q (q (q (q (q (w 0x10fa114c33b0451 0xcfc0fd415d82ba 0xe660ed81c88677 0xd840ae81e50675) (w 0x57607c81d90806 0x7ea10bc2170965 0x11dc09482170b56 0x100c1b081e502ba)) (q (w 0x76401a85f1011a 0x76616f81fa82bb 0x7ea10bc2330475 0x7f423d433b812e) (w 0xd5410e8264873f 0x32606483d6843b 0x79a132c03506d5 0x46c132436b8052))) (q (q (w 0xe8413981208743 0x1c40b943a187ea 0xd26038834882e7 0x39a156c0650559) (w 0x9a402a82ad095a 0xa6414540e787ce 0x1092073c0e70517 0x15422c82ad8582)) (q (w 0xb06032828b04d2 0x80a1d1c2690559 0x35c139851f04e2 0x2418484dd01b2) (w 0x108c29184aa8613 0x9403283090746 0xa2c07380550582 0x1941ce40e7801e)))) (q (q (q (w 0xe1a073c01101ce 0xbec0a0861b075a 0x67c28b428b801e 0x7440ef80d50b2e) (w 0x4ae24383370256 0xfd409582c30acd 0x31c1c082930516 0x9c4239832103f6)) (q (w 0x14039824f0126 0xafc16280d901ae 0x4426e82f504ba 0x121c07383530012) (w 0x1cc263827680e7 0x4426e843301b2 0x76413840738012 0xd4c03982610642))) (q (q (w 0x36426e824f0126 0xc2407380090022 0xcfa039c011001e 0x7ec008800f03de) (w 0x7bc1a984310652 0x9d4100823d001e 0x9ec004801104ba 0x93c04980e700e6)) (q (w 0x1cc137811e80e7 0xf14266815081b3 0x19c039411f87d2 0x394291811e8257) (w 0xa42072c3eb0186 0xcdc0ad81b1021e 0xe6208fc3f701ca 0xa140ad81b1021e))))) (q (q (q (q (w 0xfdc08f80e5062e 0x1406c805507ea 0x88c12e800f03de 0xa7400480d70406) (w 0x39c095845d04de 0x15a002c0730532 0x140ca80d90186 0x12a002c0e70256)) (q (w 0x25c1f58505032a 0x39c02a824f0126 0xe72002c00506de 0x1372002c0050256) (w 0x1cc14e80050012 0x9cc2518332800b 0xd8c127809305be 0x14139800f0946))) (q (q (w 0x12e039823301ce 0x39c1f082cd07d9 0x140bd804b0252 0x59a02bc24f0126) (w 0x1174007845b0a3e 0x1cc02b826f0532 0x35c139828881af 0x1cc14e829900ae)) (q (w 0x8f42344057800a 0xa6414e82bb0402 0x35e00280730096 0x36621984850821) (w 0xa52072c0670185 0x93c04980af0046 0x12c14e805501ca 0x160398057000a)))) (q (q (q (w 0x14130829d04b5 0x2403980d704de 0x12025c06d000b 0x154156405780d6) (w 0xc2414f407384d2 0xdc007805706a6 0x12c0398011000a 0x7bc1a980728127)) (q (w 0x44049823704f6 0x17c02b804b001e 0x13c4002404b800a 0x11ca002c0110096) (w 0x1a2025c29b055e 0xd1c0fd405784f2 0x80416b805680d3 0x156400284d080af))) (q (q (w 0x24e18584ee80e7 0xcdc12f813b01c1 0x52057c2670236 0xdc2eb40d7821a) (w 0x39e1b7833a81cb 0x8e2068c0d109c1 0x31c13383590126 0x62c0c6816101c6)) (q (w 0x814094409386c2 0x80c17b8572821f 0x7f410d82f2823f 0x43c13382bd023e) (w 0x12fc07e841a821f 0x86c10782f281fb 0xc0c14282a4823f 0x772095c5710436)))))))) (q (q (q (q (q (q (q (w 0x6d209dc42507a2 0x5460ce85df02ee 0x7941fd80f507e5 0x5440cd415b83c6) (w 0xfec1e0815b00d6 0x138a0a8c1e503c6 0x7941fd80e90ba6 0x78c0a883f30782)) (q (w 0xc04168826682b7 0x3a41e0815b09c6 0x78c1fd83f302a2 0x1bc09d415b83ca) (w 0xf040cd805500c2 0x7941fd815101d2 0x78c20981e307e6 0x3a423183c08277))) (q (q (w 0x7940f183fb02a2 0x56c09d810507e6 0x1ac1e040e982a2 0xf040a680e88277) (w 0x79420185cb0276 0x33c09dc1fb01d3 0x546074818a829b 0x4ea0adc29f09e5)) (q (w 0x3a405541678642 0x5ee07481f88157 0x632056c0e90159 0x3a40fa418b81d2) (w 0x6c60748580831b 0x135a0dac0e9059d 0x3a40f841d981d2 0x78e07482dc83bb)))) (q (q (q (w 0x6fa09bc0e9026d 0x3a409241bf81d2 0x796074820c824b 0x8b2091c0e90245) (w 0x3a419d41f181d2 0x1a6074806883eb 0x24a073c0e901cd 0x3a407e409381d2)) (q (w 0x10fc05785aa81d3 0x3f61af8252815f 0xd3a0dbc331036d 0xd0c09d41f9895e) (w 0x7f616f813a83f7 0x912031c05500c5 0xce409d4201802e 0xbd4142857c840b))) (q (q (w 0x83e04080ac841b 0x2b2111c25907e9 0x116409d422d8046 0x9161b7813a847b) (w 0x4ea127c0710bad 0x99c26c42538b56 0x7c0f080a684b7 0x9e600c813a84df)) (q (w 0x87e039839f043d 0xe5213dc32b0831 0x53c00e41a18342 0x7c60f883f4803b) (w 0xa2603380170301 0xb6a145c0510405 0x5d41fa429186ce 0x60c0bb8256852b))))) (q (q (q (q (w 0x60e0d283f482ef 0x4ea059c0b30315 0x15ac15042998252 0x1540c5405380a6) (w 0x120c02580728317 0x38414980ee8097 0xce409b40ef80ea 0x674077819a8537)) (q (w 0xa6c20185370266 0x106c0058003017e 0xaac19e82870196 0x146c065805701be) (w 0xfd4036859d088a 0x3401780bf04b2 0xcf409d40df806e 0xa8c1bd82a481df))) (q (q (w 0x11c12580428267 0x2fc06f80ba8087 0xbc066404780da 0xbe036804706fa) (w 0xe74243820108bd 0xbe401780bf06aa 0xac41ce4047872e 0x30417c804705a6)) (q (w 0x6441694047805e 0x1b6017839d0182 0xd6c01982050835 0xfd40458047068e) (w 0x117c01080450062 0xe7400b80bf0182 0x302023c02f090e 0x36206fc02f03be)))) (q (q (q (w 0x11c05180df0a26 0x8c018814b07ea 0x117c01080450092 0x5c060806d017e) (w 0x11e017839d090e 0x28c082812d01c1 0x844115406d8092 0x8400f820301c2)) (q (w 0x7c22d8044803f 0xa2403d807d00a2 0x121c0338017008e 0xbc05f839d0182) (w 0x121c05f854e808f 0x28e017839d005e 0x7a06cc02f0739 0xa2403e807b00a2))) (q (q (w 0x3640338487002e 0x7e01780bf0146 0x20c033801700a5 0xbc05f801f02fa) (w 0x8c1b48430803f 0x121c01883f50296 0x2540364053805e 0x14c20183110336)) (q (w 0x2c03385c7060e 0x5640238287001a 0x124019851b00ae 0x2fc00b80450062) (w 0x121c060845f0042 0xbc1ce802f003e 0x7e01784868017 0xbc00f80170739)))))) (q (q (q (q (q (w 0x5240828428803f 0x6740d74021828e 0x4b41c7826b0526 0x10c010810504a2) (w 0x80c02b80130492 0x64429e845b0546 0x1f403d805104c2 0x7c00580bf0512)) (q (w 0xe7403384870182 0xd1c14a4013805e 0x87404b85e10067 0x38404a81ad020a) (w 0x27c053817f03be 0x30405f807504de 0x117c12582610882 0x4c0058487055e))) (q (q (w 0x3a2022c02f073a 0xfd408e831d082a 0xe7429b84870bc2 0xf407f8014808f) (w 0x7841db80e1008e 0x924130809903be 0x2fc03c804f090e 0x10c201ec39d0182)) (q (w 0x9ac146830308a6 0x13c01e838f06a2 0x2fc14b804500f2 0xa9c03380c1003e) (w 0x92423882210882 0x4c00582af08be 0x114a01ec02f073a 0x924153838f06a2)))) (q (q (q (w 0x86c218845f0882 0x4c033803d054a 0x116005802f073a 0x38412b81570065) (w 0x1e40278099014a 0x3041ce80bf04fe 0xce218835d090e 0x784019817f02f1)) (q (w 0x86c022838903be 0xf428d82a50086 0x19c060801f017e 0x117c12584870882) (w 0x2c017839d0026 0x4e08380428017 0x4ea00ec32d0039 0x4541fa401f864e))) (q (q (w 0xce27483f4805f 0x4ea01ec14507e9 0x4841fa404385fe 0x11e253813a808b) (w 0xfd2024c1b507e9 0x24c09d404f83c6 0x14e22a842a80a3 0xe5202bc023041d)) (q (w 0x19e07b81a10042 0x2ac05680550046 0x1d6121834080db 0x47c21240798222) (w 0x20e055807b80ba 0x16ea04ac0710a51 0x214036409984ce 0x28e04281f1013f))))) (q (q (q (q (w 0x28c1a2809f0529 0x27e1b784110856 0x25c1b781230835 0x9ec09d409f813e) (w 0x1c60388482814b 0x912053c32d0305 0x27e04f80a706b6 0x106c215832b03b9)) (q (w 0x29e04f800b084a 0x2a424383a90739 0x100c252816281b3 0x2c212841101b2) (w 0x12a04fc0a7013e 0x83409e404b845a 0xfd407b83950942 0x13e402a811f0632))) (q (q (w 0x29e208835f084a 0x69c026800102c9 0xfd40a7802b0382 0x15408f841f00ce) (w 0x29c0f585230046 0x61c208835f084a 0x99c0f94001897e 0x6000842a8057)) (q (w 0xfd2026c0a30821 0x1b414a40678056 0x2a402681b309b6 0x6e4033404d8002) (w 0x106420780a5082a 0x24a026c001009a 0x48c033c41500f6 0x6f404f83fb0586)))) (q (q (q (w 0x27c02680010656 0x4ec04185aa80db 0x1b40d984db07fa 0x27c02680010152) (w 0x68c033813a80db 0x134036827b0802 0xdca000c09f0002 0x56a026c09f023e)) (q (w 0x109410a81eb0046 0x4208804d06be 0x74c000404d8856 0xe0c14a809f04ce) (w 0x10ca000c04d0822 0x1054026801f803e 0x156a000c42b0002 0xcac0a7802d00f2))) (q (q (w 0x99c015841b07ea 0x3dc01183a6809b 0x6dc12083f5037e 0x2a420d8433045e) (w 0xe0c042800b084a 0x27c208804d0b56 0x48a026c42b0002 0x2c23e841b067a)) (q (w 0x42a026c04d0002 0x99c1ac85870516 0xc8c118406785ee 0x3c40e280e10222) (w 0x274033831301c6 0x99c015839d07ea 0x27c05480c1017e 0x7a036c04d0002))))))) (q (q (q (q (q (q (w 0x64000800b094e 0x19a036c06d009a 0x8c22782eb01c6 0x14c252805d0162) (w 0x30405f839d090e 0x100c026809f0152 0x4005842500da 0x2c23e801e809b)) (q (w 0x4036804d082a 0xcac1ad82da8003 0x72026c4110836 0xae01583f5005a) (w 0x129403d80930245 0x13401584bf0806 0x15c19a402b8836 0x1cc10a80710562))) (q (q (w 0x15c1a5404d843e 0x69402682370596 0xfd2026c0010056 0x13420181ed0a66) (w 0x136000802b046e 0x13413381d30895 0x12a015c0010056 0x85415883350102)) (q (w 0x9c412d404b80e6 0x1460d18050809b 0x2c25381d70821 0x952029c02b0836) (w 0xfa02bc20b04c6 0x11ac1728005002e 0x14c11b805705a6 0xe7400580bf0002)))) (q (q (q (w 0x2a401584870182 0x3ec2968066807f 0xcbc213405384ce 0x19c1c6800f01e6) (w 0x14c133852d05ee 0xe7405f8001002e 0xac05484870182 0x15bc17f400f807e)) (q (w 0x3c16f813b04e6 0x5e00782df03ea 0x5a00ec1390039 0xfe2015c00f0b56) (w 0x3c139801703a6 0x8cc2be40178056 0xfe11980948057 0x72015c02b008d))) (q (q (w 0x14ec015401d8152 0x5c00780010b56 0x58402a81508057 0x11e09b80c7021e) (w 0x11a028c05d00a1 0x11e20183610346 0x109423e80510805 0x16ac0158017008e)) (q (w 0xd7c13c402b801e 0x6000803f084a 0x3c000854d07f1 0x7a000c0170056) (w 0x425f800f0a76 0x3e17f82788003 0xfd200bc32103f9 0x419f401f82e6))))) (q (q (q (q (w 0xfe23f813a8057 0x4ea023c1690ad9 0xac00080518a92 0xc601883f48057) (w 0x141a029c2fd07e9 0x106a000c02b0002 0x16dc17b402b8656 0x1b60e983f480af)) (q (w 0x8e2039c5e504b9 0x46c1fa407982de 0x20e07a83f480f7 0xfd201cc03907e9) (w 0xd41fa408581f2 0x24e0a183f4806b 0xfd204ac14907e9 0x4d41fb409d81ee))) (q (q (w 0xee01d83f4813f 0xfd2051c15707e9 0x4d41fc40a582aa 0x2a627583f4814f) (w 0x91a058c5c907e9 0x12cc1fa40d9826a 0x3a607683f481bf 0xfd2076c5ef07e9)) (q (w 0x11841fa40f18bda 0x3de23b83f481eb 0xfd207cc56107e9 0x18341fa40ff897a) (w 0x41e0a083f4820b 0xfd2085c5e907e9 0x7cc1fa410f8abe 0x46e09a8534822b)))) (q (q (q (w 0xfd208ec61b07e9 0x4d411241218412 0x4e615c83f48247 0xfd209ec5d107e9) (w 0x125c1fa41418952 0x51618d83f48287 0xfd208bc11707e9 0xa3c1fa41478326)) (q (w 0x5460f483f48293 0xfd20aac5e107e9 0xbc41fa4157864a 0x56e1c883f482b3) (w 0xfd209fc13f07e9 0x6541fa415382a6 0x58e0dd83f482c3 0xfd209ac13503c9))) (q (q (w 0x9941fa4165832e 0x5760ae83f482df 0xfd2057c0af07e9 0x1cc1fa40218042) (w 0x5ce005842480e7 0x4ea0bcc00107d5 0x141c0c48431004e 0x2e601a80b8804f)) (q (w 0x60c208802b0521 0xcb4034417d804e 0x112034c17d06c2 0x1a4013817d84ce) (w 0x14e20c4c1ed02ff 0x3820c8c267021a 0x6042b141018202 0xd84071818b00fa)))))) (q (q (q (q (q (w 0x1a40c88189017e 0x1e2071c187004e 0x37406d811b05aa 0x5fc13380e30c12) (w 0x1e60c3802700d2 0x8d402682130405 0x76409d80d9067a 0x68c03c83d700b2)) (q (w 0x99c196817306c2 0x624005805702fe 0x9e0348187004e 0x9da026c0a70275) (w 0xb6416480a10506 0xd84013816680af 0x16620880270a56 0x9c09b81830b55))) (q (q (w 0x1641b08027009a 0x9e20880270a56 0x59a026c14b0361 0x4fc08e40598686) (w 0x100c035808300a6 0x100a029c02702f2 0xffc0ba4069804e 0x39411e40018002)) (q (w 0x14c04f800100d6 0x264000c0690032 0x1a4168817880a7 0x14e03480530002) (w 0x16f410c803701ad 0x1a42dd806b079e 0x6000817900a6 0x100a01bc32d0085)))) (q (q (q (w 0xd1c0218027003e 0x79a00fc0010056 0x14e0378023029e 0x106c196836b078d) (w 0x14541ee4079829e 0x26406880788133 0x100c000841100de 0x7c0a78179004e)) (q (w 0x7e00f8347006e 0x4140ce81690041 0x5e4041806b006a 0x4c201bc01f00d2) (w 0xcfc028406984ce 0x262015c0010056 0x10cc089813501a2 0x5d2028c14f023e))) (q (q (w 0x100a037c0370a76 0x1bc035802700d2 0xac01b8051094e 0x7c01384030822) (w 0x137a00fc00102f2 0x7c2018179017e 0x224077402b804e 0x33419580b706be)) (q (w 0x5cc000841b0196 0x5e4013801f0806 0xe403940018056 0x7e000807b046e) (w 0x3aa013c33f007d 0x45c0278161033e 0x177406080010552 0xae000802700f6))))) (q (q (q (q (w 0xac18a815903b5 0x10fc000807b004e 0xde4000401f803e 0xde0b580008057) (w 0x201fc1190001 0x22c000404f80f6 0x1a6046800080a3 0x2037c1c70001)) (q (w 0x7240004073810e 0x1ee0e6800080f3 0x2041c1cb0001 0x73c000408783be) (w 0x22e0b680008113 0x2017c02f0001 0xacc000408d8386 0x28615b80008133))) (q (q (w 0x2058c0b10001 0x3c400040b78bee 0x34607b8000819b 0x2019c0330001) (w 0x133c00040d78bba 0x36e307800081b3 0x2071c31f0001 0x43c00040e5866e)) (q (w 0x3be1a6800081d7 0x2078c1210001 0xd5c00040f78aa2 0x43e09e8000820b) (w 0x2089c43b0001 0xf40004117828a 0x4660a38000807b 0x2062c0c50001)))) (q (q (q (w 0x49c000411b84be 0x4861888000823b 0x2093c23f0001 0xe14000413182e2) (w 0x4de1b88000826b 0x209ec3050001 0x54c000413f82ae 0x51e1c58000828b)) (q (w 0x2012c0250001 0x58c000415382c2 0x5660b2800082af 0x20b0c5db0001) (w 0x23c00041638452 0x5760ae8000811f 0x20b2c3a10001 0x12d40004167831e))) (q (q (w 0x6057800082d3 0x58401980a901c1 0x2a605181548067 0x2be00f8321004d) (w 0xe60128039049d 0x17fa02cc10900b1 0x10c421282e701ea 0x22c04c81f704d2)) (q (w 0x2bc17a8059018a 0x12940c6401f803e 0x266063813a80b3 0x332013c507004d) (w 0x68c02440af8552 0xe601c80268093 0x33600f82a9019a 0x33408281670121)))))))))) (q (q (q (w 0x246013801f009e 0x1c1a180390299 0x1e013801f0122 0x1c04580f9028d) (w 0x9c00f809105ea 0x1a4027802a800f 0x58c17780b6803f 0x10c4219805903a2)) (q (w 0xe6003815d003e 0xe405f814305c5 0x1c0ae8069003e 0x57c02080ba803f) (w 0x4fc01e810b02a6 0x2bc0a0803b025e 0xe6154804f022e 0x7c01c8459002d))) (q (w 0x13200bc00702ba 0x1a407f810702a2 0x5441eb401f800e 0x1c0ae842501fa) (w 0x10c420d82070806 0x1a40ae8425003e 0x1f800e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,113257348980782),(2,14161666199),(3,15436333102),(5,1761313),(7,963884131992625262),(9,70427492918818678030581896),(11,126456051949614),(12,13893034107),(13,12148154512),(14,113252852039711),(15,1035948323032645664),(16,833264898251276334),(18,14362992823),(19,1884342),(21,100066967896179),(23,11611234350),(24,9731956782),(25,93468824289326),(26,10671480878),(27,12148170866),(31,15772000427),(33,117655932395630),(34,15503999022),(35,824258247879999602),(36,93462179725344),(37,581901642010853766051817324575),(39,15771983918),(40,14698127515),(41,64986515028768259052003360),(43,66196584677129196416483443),(45,15503999127),(49,83015275634702),(51,581901641457230741620535795826),(52,14698143899),(54,127008761307182),(55,12013887643),(56,1040449725315604622),(57,10671595675),(58,71032915316054894205812850),(60,12617924778),(61,12617859226),(65,12617924762),(66,15503515694),(67,1548445),(68,11946770586),(69,12282388594),(70,12685041835),(71,129204898603122),(73,96768433111086),(74,93469629595694),(75,12214788211),(76,128654806794350),(77,121508115734677),(78,127005875298350),(79,15435948079),(80,100616455241842),(81,97318121644078),(82,97318390079534),(83,15704383535),(84,11342585902),(85,17594266632214),(86,17594266632206),(88,1022413883913125934),(89,69519949774139553869062166),(90,127007553347743),(91,120409141100703),(92,87971601793070),(96,10604478497),(97,86871620321313),(98,12281856078),(99,15704932475),(100,10470228001),(101,10470162465),(103,128658297176175),(104,129203757498414),(107,14698234013),(108,12416622746),(109,100617327837352),(111,8634058125027579256878),(113,101167352037490),(114,15168086130),(115,119858982183022),(116,1040428282355720238),(117,101716369686574),(118,11812552750),(119,127008022913138),(120,846769099258085422),(123,10738720925),(124,118209782366254),(127,932332544376094766),(128,101716906573991),(131,11812397102),(132,15704973435),(134,1908873),(135,129204562903086),(137,14698152095),(138,127008761110574),(140,824257148502597678),(141,15772434605),(142,100615649935474),(143,129208120172658),(144,12282093682),(145,8633846428353745231919),(146,391843957598060575),(147,13356163186),(148,15705260155),(149,1040449723436286066),(152,100067169353843),(153,981902929555538035),(154,1040440377856041074),(155,15704957051),(156,127558852730926),(157,8188248174),(158,12349530226),(162,12282224686),(163,1017933376915955826),(164,127007485935662),(171,129208119599150),(172,1040432131183296558),(173,8634058125025700208686),(174,14429708334),(178,127004264259630),(179,100616723734642),(180,120407194779790),(183,127005002817582),(185,704545),(186,8188248111),(187,115461137539186),(189,3758489632),(190,129208119345198),(193,15503843374),(200,129208119533682),(212,12215058489),(213,127006882013353),(216,100065759068192),(234,4026916896),(243,55313890766013748052492302),(246,3691372576),(247,1058472919313989746),(252,1053942378967023646),(253,126452025417838),(258,67078128787503),(267,8634062633025789968498),(271,8671010166568365187224),(273,87971601784878),(275,355810211233259542),(284,134155586650226),(285,1053962723422486682),(294,1053962171786944566),(297,128656685875318),(299,134154512908402),(307,129208120270962),(310,15503999119),(313,15705333875),(318,134705409581170),(320,1017933376915914866),(322,124808731189362),(332,128657491148910),(346,8117414156033902870561),(355,1058473471284658290),(367,15704481907),(368,10671562897),(372,481939042305957930),(390,10671587361),(420,981902930159788147),(428,1058473471284396146),(439,14630740083),(443,819741999438757914),(461,100065222270992),(462,10604445729),(511,126454441369630),(514,119858982215770),(515,128655075237994),(556,15436791927),(557,14497276047),(574,14362787959),(579,10604380193),(581,968374535870169230),(591,113261912449102),(594,1491001),(598,117658348347422),(607,1491063),(658,10738720922),(685,495422350444281870),(691,3758481440),(699,972895730301067417),(713,10671570977),(725,15705161839),(729,113810125045910),(737,824246703410585742),(739,15638143153),(766,15638077608),(769,14362542169),(773,12349530255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1a400f80bf0171 0x124201401f800e 0x1bc1404039809e 0x57400880ff05ea) (w 0x7c01c815b01be 0xa6200bc007002e 0x7c003815d08b2 0x5e01c8017019e)) (q (w 0x2fc07b82230191 0x1a00bc007002e 0x382003c017028a 0x36a00bc02f0152) (w 0x26200fc0a3014a 0x60c0034039812e 0xec2d580388077 0x16ac04c4039821e))) (q (q (w 0x101201ec03b021e 0x101c24f821705d2 0x8e4176803d08fa 0xe4041810f0712) (w 0xe604481110076 0x13c139806d000d 0xb7c01ec09704a6 0x6ac0834041809e)) (q (w 0x492024c12b0436 0x10940fc8403094a 0x124243804d8252 0x11400b82850476) (w 0x10401b80f10306 0xe4003804f011a 0x24a020c02b002f 0x5c03d812d010a)))) (q (q (q (w 0x340d54049800e 0x124070803301d2 0x1c0208039006e 0x31c01e4017802e) (w 0xce027801700de 0x15405680230029 0x86c08681f90156 0x31c04080850272)) (q (w 0x1c027801700de 0x541bb8424802b 0x30200ac0170102 0x409d403980a2) (w 0x1bc063803b007b 0x5400b800b08fa 0x57a00ac04f0066 0x55c07681310356))) (q (q (w 0x540428095001a 0x5241294033800e 0xb7c04b8015000e 0x180c1ba40338066) (w 0x26c06a807f0352 0x5f41c7804d05b2 0x116c03c827d08fa 0xc2c2e3812d025e)) (q (w 0x6ac18380e1035e 0xc400680030036 0x21402280ed012a 0x1c0198015002e) (w 0x6bc2e3807c802f 0x30c00d81ab060e 0xc4004800d0006 0x2fc0768085012a))))) (q (q (q (q (w 0xe00a8007002e 0x1ec09680eb0c15 0x9cc068804f0126 0x1c001809d022a) (w 0x67c243817a8013 0x7c00481190336 0x13c04981590296 0xc08a809d04e6)) (q (w 0x4840104009800e 0x3604e80e301b2 0xe409d80ab0959 0x5dc18781ff04ea) (w 0x49c0108135060e 0x3e400680810242 0x38c084832b00aa 0x99c062808b0142))) (q (q (w 0xc04e81150012 0x440d54003800e 0xd402280bd0162 0xc003802f01c2) (w 0x26001800702de 0x95c01e800501fd 0xdc0788137030a 0x2406e816502fa)) (q (w 0xc0ae847d000e 0x1bc0008098800b 0x5940be816f0306 0x574003847d000a) (w 0x600181450006 0x21c02b400383da 0xd940ba8000800b 0x262b38000800f)))) (q (q (q (w 0x100a006c04b043d 0x7400040038006 0x18c0f3401187d6 0x560018001029e) (w 0x540118071001d 0x640fd80110006 0xd22007c0030022 0xc0538011001a)) (q (w 0x940078001013e 0x361f580030022 0x2fc06080510009 0x5ca002c00d0016) (w 0x141b7800d000e 0x1e10d8132800b 0xc32005c0530915 0x53c0d8400d80e6))) (q (q (w 0x2f4011855a801f 0x40a7800f00be 0x3e002802b0222 0x14007806901cd) (w 0x2e0058042801f 0x156c0e88111016d 0x8c1b7801183aa 0x53c005806b017a)) (q (w 0x2e00780050002 0x1a41b7800703f5 0x3c1b7804300d6 0xcb4002800b00d2) (w 0x3429240078002 0x1600380bf000a 0x1e1ce81a90011 0x24005c19f0279)))))) (q (q (q (q (w 0x361ce80050013 0x2b402a80810239 0x140628001044e 0x1e0068006801f) (w 0x314000802d001d 0x1408f400d800a 0x3240398592801f 0xa040378074802b)) (q (w 0x9b402d8169017a 0x159a00bc00504ce 0x1c00081a9002a 0x2e0058566802b) (w 0x2600280090029 0x1403581210175 0x1c00a8009017e 0x7bc08185fc800f))) (q (q (w 0x1405a8219058e 0x1400580028013 0x4c033400b8002 0x99c003835904da) (w 0x39407080f3000a 0x2fc13381910236 0x1400580c1090e 0xdb402e81a30166)) (q (w 0x400581730806 0x194003401387d6 0x6640238100802b 0x59c01f80150142) (w 0x4c00380050116 0xa005c00b0182 0x814062400d801a 0x4e00281090002)))) (q (q (q (w 0x4c1ff80ef0959 0x2c0028003001a 0xad409180d68007 0x21c215805105b2) (w 0x10cc060800106fe 0x4ec00184870016 0xdb40058001014e 0x3600181730806)) (q (w 0x4ec001835f02e5 0x4053800d0212 0x17c2d940038016 0x3c00b400b80d2) (w 0x42004c0030012 0x5ea006c14f0726 0x53c00680290736 0x408980d30836))) (q (q (w 0x1c0058003000e 0x7b4126400b8006 0x26004800b0002 0x2400084bf02e9) (w 0x3dc17080ca8003 0xc0038001017e 0x23c17a4001804e 0x170c03b8577028e)) (q (w 0x384090812701f6 0x6640238069035a 0x22c03080a1023a 0x1c00280030002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h67 h69 h95 h126 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u98 Z1739 98),Z4040,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z618,(R u98 Z2151 98),Z618,Z618⟩,⟨(R u82 Z998 82),(R Z2619 u179 179),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3139 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z288,(R u98 Z1836 98),Z4111,Z288⟩,⟨Z720,(R (R Z2219 u111 111) u123 123),Z720,Z720⟩,⟨(R (R Z1074 u69 69) u81 81),(R u126 Z2787 126),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1400 32),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z399,(R u98 Z1936 98),Z399,Z399⟩,⟨(R u32 Z780 32),Z2309,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R Z1176 u95 95),Z2946,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1473 u157 157),Z3906,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z544,Z2041,Z544,Z544⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2394 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R u63 (R u60 Z3025 60) 63),Z1235,Z1235⟩,⟨(R u126 Z1546 126),Z3964,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1777,Z4047,(R u67 (R u65 Z125 65) 67)⟩,⟨Z648,(R u98 Z2160 98),Z648,Z648⟩,⟨(R u82 Z1010 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1363 u155 155),(R u128 (R u126 Z3216 126) 128),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z310,(R u98 Z1841 98),Z4121,Z310⟩,⟨Z724,(R u60 Z2226 60),Z724,Z724⟩,⟨(R u82 Z1108 82),(R u63 (R u56 Z2811 56) 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3560,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨Z405,(R u98 Z1943 98),Z405,Z405⟩,⟨(R u32 Z789 32),(R (R Z2325 u111 111) u125 125),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3912,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z548,Z2064,Z548,Z548⟩,⟨Z948,(R u63 Z2401 63),Z948,Z948⟩,⟨Z1265,(R u63 Z3035 63),Z1265,Z1265⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3971,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u67 Z1781 67),(R (R Z4056 u48 48) u112 112),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z666 u69 69) u73 73),(R Z2191 u171 171),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1023,Z2700,Z1023,Z1023⟩,⟨Z1375,(R u63 Z3237 63),Z1375,Z1375⟩⟩,⟨⟨(R u67 Z332 67),Z1880,(R (R Z4135 u48 48) u112 112),(R u67 Z332 67)⟩,⟨(R Z750 u143 143),Z2258,(R Z750 u143 143),(R Z750 u143 143)⟩,⟨(R u82 Z1121 82),(R u63 Z2820 63),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3773,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨Z498,(R Z1979 u167 167),Z498,Z498⟩,⟨Z805,(R u126 Z2361 126),Z805,Z805⟩,⟨(R u56 Z1192 56),Z2965,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1500,Z3924,Z1500,Z1500⟩⟩,⟨⟨(R u67 Z558 67),Z2096,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z952,(R (R (R Z2513 u17 17) u33 33) u50 50),Z952,Z952⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R (R u60 Z3093 60) u64 64) u188 188),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1573 63),Z4017,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u67 Z1791 67),Z4104,(R u67 Z175 67)⟩,⟨Z703,Z2200,Z703,Z703⟩,⟨Z1058,(R (R Z2747 u119 119) u125 125),Z1058,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3242 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1900 u69 69) u97 97),Z4155,(R u67 Z345 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R Z2299 u173 173),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1151 u151 151),(R u63 Z2826 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1456,Z3896,Z1456,Z1456⟩⟩,⟨⟨Z522,(R (R Z2008 u111 111) u119 119),Z522,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u126 Z2365 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z3015 u114 114) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u32 Z1514 32),Z3935,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z612,(R (R Z2115 u73 73) u97 97),Z612,Z612⟩,⟨(R u67 Z962 67),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1319 82),(R u63 Z3135 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R (R u32 Z1631 32) u64 64) u160 160),Z4029,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R (R u32 Z1631 32) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4041 u48 48) u112 112),(R u67 (R u65 Z115 65) 67)⟩,⟨Z628,(R u98 Z2152 98),Z628,Z628⟩,⟨(R u82 Z1000 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3140 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z4114,Z300⟩,⟨Z721,(R (R Z2221 u111 111) u123 123),Z721,Z721⟩,⟨(R u18 Z1081 18),(R u126 Z2788 126),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3317,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨Z400,(R u98 Z1937 98),Z400,Z400⟩,⟨Z782,Z2311,Z782,Z782⟩,⟨(R (R Z1177 u95 95) u119 119),Z2947,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1478,Z3907,Z1478,Z1478⟩⟩,⟨⟨Z545,Z2044,Z545,Z545⟩,⟨Z917,(R u63 Z2396 63),Z917,Z917⟩,⟨Z1248,(R u63 Z3029 63),Z1248,Z1248⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3965,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1778,Z4053,(R u67 (R u65 Z126 65) 67)⟩,⟨Z654,(R u98 Z2161 98),Z654,Z654⟩,⟨(R u82 Z1011 82),Z2647,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1364 u155 155),(R u128 (R u126 Z3217 126) 128),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z314,Z1850,(R (R Z4124 u48 48) u112 112),Z314⟩,⟨(R Z747 u143 143),(R u60 Z2231 60),(R Z747 u143 143),(R Z747 u143 143)⟩,⟨(R u82 Z1109 82),(R u63 (R u56 Z2814 56) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1423,Z3639,Z1423,Z1423⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1944 98),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z791 32),(R (R Z2326 u111 111) u125 125),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1182,(R (R Z2960 u123 123) u125 125),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z3918,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z555 67),Z2076,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u67 Z949 67),(R u63 Z2402 63),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1268,(R u63 Z3036 63),Z1268,Z1268⟩,⟨(R u63 Z1569 63),(R (R Z3972 u48 48) u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u67 Z1782 67),Z4059,(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R Z2193 u171 171),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1038,(R Z2726 u181 181),Z1038,Z1038⟩,⟨Z1381,(R u63 Z3238 63),Z1381,Z1381⟩⟩,⟨⟨(R u67 Z333 67),Z1881,(R (R Z4136 u48 48) u112 112),(R u67 Z333 67)⟩,⟨Z751,(R (R Z2270 u112 112) u124 124),Z751,Z751⟩,⟨Z1126,(R u63 Z2821 63),Z1126,Z1126⟩,⟨(R (R Z1445 u96 96) u124 124),Z3823,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1984 u167 167),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z808,Z2362,Z808,Z808⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2990 u50 50) u62 62),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u32 Z1501 32),Z3928,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R Z561 u73 73),Z2102,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u67 Z953 67),Z2525,(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R (R u60 Z3094 60) u64 64) u188 188),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1628 32) u64 64) u160 160),Z4018,(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R (R u32 Z1628 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z184,(R u67 Z1792 67),(R (R Z4105 u48 48) u112 112),Z184⟩,⟨Z704,Z2205,Z704,Z704⟩,⟨Z1064,(R (R Z2748 u119 119) u125 125),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3243 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z346,(R (R Z1901 u69 69) u97 97),Z346,Z346⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2300 u173 173),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1153 u151 151),Z2912,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1467,Z3897,Z1467,Z1467⟩⟩,⟨⟨Z525,(R (R Z2009 u111 111) u119 119),Z525,Z525⟩,⟨(R u82 Z906 82),(R u126 Z2374 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u63 (R u60 Z3019 60) 63),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u126 Z1533 126),Z3940,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z613,(R (R Z2116 u73 73) u97 97),Z613,Z613⟩,⟨(R u67 Z963 67),Z2594,(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u82 Z1322 82),(R u63 Z3136 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4034,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1746,Z4044,(R u67 (R u65 Z116 65) 67)⟩,⟨Z634,(R u98 Z2154 98),Z634,Z634⟩,⟨(R u82 Z1007 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u128 (R u126 Z3214 126) 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z308,(R u98 Z1839 98),(R (R Z4115 u48 48) u112 112),Z308⟩,⟨Z722,(R (R Z2222 u111 111) u123 123),Z722,Z722⟩,⟨(R u82 Z1103 82),(R (R Z2802 u114 114) u120 120),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1404 60),Z3325,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z401,(R u98 Z1938 98),Z401,Z401⟩,⟨(R u32 Z783 32),Z2320,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2948,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1481,Z3908,Z1481,Z1481⟩⟩,⟨⟨(R u67 Z546 67),(R (R Z2058 u112 112) u120 120),(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z924,(R u63 Z2398 63),Z924,Z924⟩,⟨(R Z1259 u17 17),(R u63 Z3030 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3969,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u67 Z1779 67),Z4054,(R u67 (R u65 Z127 65) 67)⟩,⟨Z660,Z2170,Z660,Z660⟩,⟨(R u82 Z1012 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1366 u155 155),(R u128 (R u126 Z3218 126) 128),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z320,Z1852,Z4127,Z320⟩,⟨(R Z748 u143 143),(R u60 Z2233 60),(R Z748 u143 143),(R Z748 u143 143)⟩,⟨(R u82 Z1113 82),(R u63 (R u56 Z2815 56) 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1428,Z3756,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1948 98),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z794 32),(R (R Z2328 u111 111) u125 125),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1190 32),(R (R Z2961 u123 123) u125 125),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3919,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z556 67),Z2091,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z950,Z2488,Z950,Z950⟩,⟨Z1274,(R u63 Z3037 63),Z1274,Z1274⟩,⟨(R u63 Z1571 63),Z3975,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1789,Z4060,(R u67 Z139 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R Z2195 u171 171),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1051,Z2732,Z1051,Z1051⟩,⟨(R Z1388 u95 95),(R u63 Z3239 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u67 Z343 67),Z1886,(R (R Z4138 u48 48) u112 112),(R u67 Z343 67)⟩,⟨Z755,(R (R Z2275 u112 112) u124 124),Z755,Z755⟩,⟨Z1129,(R u63 Z2823 63),Z1129,Z1129⟩,⟨(R (R Z1446 u96 96) u124 124),Z3847,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z512,(R (R Z2005 u111 111) u119 119),Z512,Z512⟩,⟨(R (R Z827 u96 96) u112 112),(R u126 Z2363 126),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨Z1211,(R u126 Z2997 126),Z1211,Z1211⟩,⟨(R u32 Z1503 32),Z3930,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z607,(R (R Z2112 u73 73) u97 97),Z607,Z607⟩,⟨(R u67 Z960 67),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u18 Z1299 18),(R (R (R u60 Z3096 60) u64 64) u188 188),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R Z4025 u48 48) u112 112),(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R (R u32 Z1629 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z1826 98),Z4108,(R u1 Z211 1)⟩,⟨Z706,Z2211,Z706,Z706⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2750 u119 119) u125 125),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3244 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z389,(R (R Z1903 u69 69) u97 97),Z389,Z389⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2302 u173 173),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1154 u151 151),Z2917,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1468 u157 157),Z3901,(R Z1468 u157 157),(R Z1468 u157 157)⟩⟩,⟨⟨Z531,(R (R Z2010 u111 111) u119 119),Z531,Z531⟩,⟨(R u82 Z907 82),(R u126 Z2375 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u63 (R u60 Z3023 60) 63),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u126 Z1535 126),(R (R Z3952 u48 48) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨Z616,(R u98 Z2145 98),Z616,Z616⟩,⟨(R u18 Z972 18),(R Z2615 u179 179),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),(R u63 Z3137 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1735 98),Z4038,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1763,Z4045,(R u67 (R u65 Z117 65) 67)⟩,⟨Z647,(R u98 Z2157 98),Z647,Z647⟩,⟨(R u82 Z1009 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1341,(R u128 (R u126 Z3215 126) 128),Z1341,Z1341⟩⟩,⟨⟨Z309,(R u98 Z1840 98),Z4118,Z309⟩,⟨Z723,Z2223,Z723,Z723⟩,⟨(R u82 Z1107 82),(R u63 (R u56 Z2808 56) 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z3488,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨Z404,(R u98 Z1942 98),Z404,Z404⟩,⟨(R u32 Z785 32),(R (R Z2323 u111 111) u125 125),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2958,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R (R Z3909 u48 48) u112 112),Z1490,Z1490⟩⟩,⟨⟨(R u67 Z547 67),(R (R Z2063 u112 112) u120 120),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z935,(R u63 Z2399 63),Z935,Z935⟩,⟨Z1262,(R u63 Z3031 63),Z1262,Z1262⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3970,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1780,Z4055,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),Z2185,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1021,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1021,Z1021⟩,⟨Z1370,(R u126 (R Z3228 u125 125) 126),Z1370,Z1370⟩⟩,⟨⟨(R u67 Z331 67),Z1866,Z4128,(R u67 Z331 67)⟩,⟨(R Z749 u143 143),Z2253,(R Z749 u143 143),(R Z749 u143 143)⟩,⟨(R u82 Z1115 82),(R u63 Z2817 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3771,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z497,Z1958,Z497,Z497⟩,⟨Z804,Z2329,Z804,Z804⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2964 u123 123) u125 125),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3923,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z557,Z2093,Z557,Z557⟩,⟨(R u67 Z951 67),Z2499,(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R u60 Z3092 60) u64 64) u188 188),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1572 63),Z3976,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u67 Z1790 67),Z4103,(R u67 Z172 67)⟩,⟨Z701,Z2198,Z701,Z701⟩,⟨Z1053,Z2745,Z1053,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3240 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z344 67),Z1892,Z4153,(R u67 Z344 67)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2297 u173 173),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1135,(R u63 Z2824 63),Z1135,Z1135⟩,⟨Z1447,Z3866,Z1447,Z1447⟩⟩,⟨⟨Z518,(R Z2006 u111 111),Z518,Z518⟩,⟨(R (R Z829 u96 96) u112 112),Z2364,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1214,(R u126 Z2998 126),Z1214,Z1214⟩,⟨(R u32 Z1512 32),(R (R Z3931 u48 48) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z610,(R (R Z2114 u73 73) u97 97),Z610,Z610⟩,⟨Z961,(R (R (R Z2538 u81 81) u97 97) u114 114),Z961,Z961⟩,⟨(R u82 Z1316 82),(R (R (R u60 Z3097 60) u64 64) u188 188),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z4028,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z1827 98),Z4109,Z287⟩,⟨Z719,(R (R Z2217 u111 111) u123 123),Z719,Z719⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2752 u119 119) u125 125),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1394,(R u63 Z3246 63),Z1394,Z1394⟩⟩,⟨⟨Z395,(R u98 Z1932 98),Z395,Z395⟩,⟨Z777,Z2307,Z777,Z777⟩,⟨Z1156,(R Z2938 u185 185),Z1156,Z1156⟩,⟨(R Z1470 u157 157),Z3902,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u67 Z543 67),(R u56 Z2014 56),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u82 Z910 82),(R Z2377 u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u63 (R u60 Z3024 60) 63),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u126 Z1536 126),Z3963,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z617,(R u98 Z2148 98),Z617,Z617⟩,⟨(R u82 Z997 82),(R Z2616 u179 179),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u63 Z3138 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1736 98),Z4039,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
