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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 466999) (lf 7986798679) (lf 17314234378)) (node (lf 47832447049751) (lf 14564270279) (lf 117657945423896) (lf 47832447049751)) (node (lf 2214846489) (lf 1761367) (lf 1982578) (lf 2214846489)) (node (lf 15906218125) (lf 6375989279) (lf 15906218125) (lf 15906218125))) (node (node (lf 110512261177481) (lf 103916399648939) (lf 1941693) (lf 110512261177481)) (node (lf 7969714099905612644488) (lf 128657491853515) (lf 102265185058846) (lf 7969714099905612644488)) (node (lf 88521290514584) (lf 729175) (lf 88521290514584) (lf 88521290514584)) (node (lf 3288719401) (lf 127558852591782) (lf 3288719401) (lf 3288719401))) (node (node (lf 11745239183) (lf 12685107357) (lf 3293443) (lf 11745239183)) (node (lf 120407194837147) (lf 4058707078016750108686) (lf 102266795671606) (lf 120407194837147)) (node (lf 15503532199) (lf 4501428942933745877018) (lf 15503532199) (lf 15503532199)) (node (lf 102266796671155) (lf 15906726093) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 7674638256168252850312) (lf 1745101) (lf 83572547584016) (lf 7674638256168252850312)) (node (lf 3468267126628559306766) (lf 12470512453668838203410) (lf 126457662455886) (lf 3468267126628559306766)) (node (lf 1400875) (lf 121510733455517) (lf 1400875) (lf 1400875)) (node (lf 4353710855362368126998) (lf 134156727894226) (lf 4353710855362368126998) (lf 4353710855362368126998)))) (node (node (node (lf 1630345) (lf 101717107974297) (lf 64878971387960) (lf 1630345)) (node (lf 118208171548823) (lf 15638143177) (lf 1245208) (lf 118208171548823)) (node (lf 270367) (lf 4353854987594686316566) (lf 270367) (lf 270367)) (node (lf 61026184060967) (lf 1859683) (lf 61026184060967) (lf 61026184060967))) (node (node (lf 95118293082253) (lf 103366643826858) (lf 1007711) (lf 95118293082253)) (node (lf 1269787) (lf 15906480331) (lf 126454441230366) (lf 1269787)) (node (lf 1417385) (lf 729161) (lf 1417385) (lf 1417385)) (node (lf 97318457409704) (lf 15638249640) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 113811198713999) (lf 516143) (lf 3309861) (lf 113811198713999)) (node (lf 119859250954395) (lf 114363102445710) (lf 126456051843126) (lf 119859250954395)) (node (lf 15503646887) (lf 120410684874907) (lf 15503646887) (lf 15503646887)) (node (lf 4094107701) (lf 7449960527) (lf 4094107701) (lf 4094107701))) (node (node (lf 3422773267) (lf 1468229558850879559) (lf 100065222246416) (lf 3422773267)) (node (lf 88521357615247) (lf 133605361377491) (lf 119861129461846) (lf 88521357615247)) (node (lf 129205167038635) (lf 14832803997) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107957911) (lf 2007157) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 1368215) (lf 101717040758936) (lf 8255332411) (lf 1368215)) (node (lf 12282224791) (lf 1663051) (lf 113260167282716) (lf 12282224791)) (node (lf 270365) (lf 118211661586583) (lf 270365) (lf 270365)) (node (lf 4058562945234340462606) (lf 15705358563) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 1171471) (lf 1548349) (lf 974911) (lf 1171471)) (node (lf 50031738724379) (lf 14832738445) (lf 100067235512366) (lf 50031738724379)) (node (lf 1368103) (lf 119311441666201) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 130307900334283) (lf 1466419) (lf 1466419))) (node (node (lf 113811198828687) (lf 4228309023) (lf 3342661) (lf 113811198828687)) (node (lf 121506572230797) (lf 5436465225) (lf 113262180548666) (lf 121506572230797)) (node (lf 12416524455) (lf 120410617757850) (lf 12416524455) (lf 12416524455)) (node (lf 16443154611) (lf 7449731119) (lf 16443154611) (lf 16443154611))) (node (node (lf 116560313417877) (lf 14430052551) (lf 126453501706256) (lf 116560313417877)) (node (lf 87971601793166) (lf 133055538446547) (lf 133055269191766) (lf 87971601793166)) (node (lf 128655344107691) (lf 778327) (lf 128655344107691) (lf 128655344107691)) (node (lf 101167352135846) (lf 134706416484532) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 10268844169) (lf 33539064422427) (lf 2007277) (lf 10268844169)) (node (lf 963870386419859607) (lf 129207314784459) (lf 128653330300956) (lf 963870386419859607)) (node (lf 88521357631641) (lf 118211594469526) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768655502) (lf 61029942616135) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 25840603750411) (lf 4094074909) (lf 549504033107984446) (lf 25840603750411)) (node (lf 50029859659787) (lf 44535523106831) (lf 119858445107246) (lf 50029859659787)) (node (lf 11745435815) (lf 119311240331416) (lf 11745435815) (lf 11745435815)) (node (lf 102816619602099) (lf 129758144512202) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 6493974569610265067656) (lf 34088618950688) (lf 3318163) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 114912791199944) (lf 128655343566906) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 6241869853) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 134706483716307) (lf 16443220149) (lf 16443220149))) (node (node (lf 47830836387863) (lf 15503843527) (lf 86871619387416) (lf 47830836387863)) (node (lf 18144022470681) (lf 14295916693) (lf 128658296356966) (lf 18144022470681)) (node (lf 15906218155) (lf 6376087631) (lf 15906218155) (lf 15906218155)) (node (lf 100617260679318) (lf 974903) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1171593) (lf 3825655833) (lf 7986798647) (lf 1171593)) (node (lf 10256777044238889312274) (lf 15638012103) (lf 119856968712216) (lf 10256777044238889312274)) (node (lf 2214846489) (lf 4353854988144777773126) (lf 2214846489) (lf 2214846489)) (node (lf 8707709976289488486540) (lf 51683221241888) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 1812062219) (lf 103916399648923) (lf 134156258083004) (lf 1812062219)) (node (lf 7969822190145161576596) (lf 5436448843) (lf 113260301500446) (lf 7969822190145161576596)) (node (lf 88521290514576) (lf 5973401625) (lf 88521290514576) (lf 88521290514576)) (node (lf 3288719377) (lf 127008761233574) (lf 3288719377) (lf 3288719377))) (node (node (lf 13892722831) (lf 12684992669) (lf 3326211) (lf 13892722831)) (node (lf 120409073885339) (lf 114363102478534) (lf 113261912113206) (lf 120409073885339)) (node (lf 12282355879) (lf 4501428942933745811482) (lf 12282355879) (lf 12282355879)) (node (lf 133053122248883) (lf 15906726061) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 7674638256168252833928) (lf 14228750536) (lf 85771570872336) (lf 7674638256168252833928)) (node (lf 3468267126628559273998) (lf 120410953392339) (lf 128656685744206) (lf 3468267126628559273998)) (node (lf 58827831894059) (lf 14832853197) (lf 58827831894059) (lf 58827831894059)) (node (lf 4353710855362368028694) (lf 134156727894194) (lf 4353710855362368028694) (lf 4353710855362368028694)))) (node (node (node (lf 1237135) (lf 101717107875993) (lf 64878166081592) (lf 1237135)) (node (lf 12282175639) (lf 14564270217) (lf 86871887822876) (lf 12282175639)) (node (lf 2214830105) (lf 119311441748167) (lf 2214830105) (lf 2214830105)) (node (lf 61026184060943) (lf 63229100089443) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 112710479126669) (lf 103366643826842) (lf 1007679) (lf 112710479126669)) (node (lf 17044376608779) (lf 13758980237) (lf 128653464518686) (lf 17044376608779)) (node (lf 1482921) (lf 5973286937) (lf 1482921) (lf 1482921)) (node (lf 97318457409680) (lf 15638003880) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 11745353871) (lf 516127) (lf 3309875) (lf 11745353871)) (node (lf 119859250970779) (lf 113813011087502) (lf 128655075131446) (lf 119859250970779)) (node (lf 1035927981531660455) (lf 120960977617098) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12416622771) (lf 7449960495) (lf 12416622771) (lf 12416622771))) (node (node (lf 99516339658901) (lf 118211393167559) (lf 102264245534736) (lf 99516339658901)) (node (lf 87421577519247) (lf 119861130461395) (lf 126458199326806) (lf 87421577519247)) (node (lf 129205167055019) (lf 14832738461) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107859607) (lf 7852679221) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 1630359) (lf 101716906541208) (lf 8255266907) (lf 1630359)) (node (lf 14429708439) (lf 58829979639883) (lf 117658213859356) (lf 14429708439)) (node (lf 2214797329) (lf 118761685926086) (lf 2214797329) (lf 2214797329)) (node (lf 97318524510375) (lf 16242229475) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 25840603766799) (lf 4094124085) (lf 909407) (lf 25840603766799)) (node (lf 32437673615379) (lf 1695823) (lf 102266258800686) (lf 32437673615379)) (node (lf 56628540153895) (lf 119311374647496) (lf 56628540153895) (lf 56628540153895)) (node (lf 63225610018867) (lf 130307900334251) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 114909770817679) (lf 4228243487) (lf 3162439) (lf 114909770817679)) (node (lf 121506572181645) (lf 5436465169) (lf 117660227125306) (lf 121506572181645)) (node (lf 15637749927) (lf 1810525) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 1990771) (lf 12685090997) (lf 12685090997))) (node (node (lf 1237015) (lf 15503794375) (lf 128652524994576) (lf 1237015)) (node (lf 87971601760398) (lf 14564368595) (lf 126458467762266) (lf 87971601760398)) (node (lf 4094009387) (lf 778319) (lf 4094009387) (lf 4094009387)) (node (lf 101167352135830) (lf 974963) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 11342651529) (lf 67624059232283) (lf 2007261) (lf 11342651529)) (node (lf 119309428007061) (lf 129207314800843) (lf 1277980) (lf 119309428007061)) (node (lf 88521357631633) (lf 1777753) (lf 88521357631633) (lf 88521357631633)) (node (lf 96218677297294) (lf 4353927053985891008550) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 43432789794827) (lf 103916399665309) (lf 3162371) (lf 43432789794827)) (node (lf 50031738740763) (lf 4058707078566841499718) (lf 128654538260526) (lf 50031738740763)) (node (lf 127005338443943) (lf 1794139) (lf 127005338443943) (lf 127005338443943)) (node (lf 133602945179827) (lf 129758144512170) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674566190327676371080) (lf 178126521466952) (lf 3342691) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 114912656949392) (lf 1523770) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 6241820701) (lf 15637881001) (lf 15637881001)) (node (lf 16443154581) (lf 134706483716275) (lf 16443154581) (lf 16443154581))) (node (node (lf 47832447000599) (lf 15503909063) (lf 100065759117336) (lf 47832447000599)) (node (lf 2214846493) (lf 14832836821) (lf 1884262) (lf 2214846493)) (node (lf 12685025453) (lf 6376087583) (lf 12685025453) (lf 12685025453)) (node (lf 1515577) (lf 7986896999) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1237129) (lf 466997) (lf 7986667575) (lf 1237129)) (node (lf 10671562903) (lf 14564335817) (lf 126454038577176) (lf 10671562903)) (node (lf 2214846481) (lf 4353854988144777773078) (lf 2214846481) (lf 2214846481)) (node (lf 1433647) (lf 51683221176352) (lf 1433647) (lf 1433647))) (node (node (lf 5033287691) (lf 103916399583387) (lf 1007735) (lf 5033287691)) (node (lf 7969822190145161576584) (lf 14027432139) (lf 117658348077086) (lf 7969822190145161576584)) (node (lf 88521156264080) (lf 5973401625) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318524526737) (lf 1908841) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 96217938927759) (lf 516155) (lf 3211543) (lf 96217938927759)) (node (lf 120409073901723) (lf 936862535504150670) (lf 117659958689846) (lf 120409073901723)) (node (lf 127005875364007) (lf 4501428942383386017818) (lf 127005875364007) (lf 127005875364007)) (node (lf 133053390684339) (lf 130307833036972) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 1812127763) (lf 1630279) (lf 86871082516496) (lf 1812127763)) (node (lf 3468267126078467915790) (lf 133605092925651) (lf 1687630) (lf 3468267126078467915790)) (node (lf 102816082665643) (lf 121510733389981) (lf 102816082665643) (lf 102816082665643)) (node (lf 4353710854812276670486) (lf 134156727763122) (lf 4353710854812276670486) (lf 4353710854812276670486)))) (node (node (node (lf 1368207) (lf 101717040857256) (lf 8255332459) (lf 1368207)) (node (lf 14429659287) (lf 15638012041) (lf 95667980976156) (lf 14429659287)) (node (lf 2214830105) (lf 119311441748119) (lf 2214830105) (lf 2214830105)) (node (lf 4058562945784431853582) (lf 194620672491619) (lf 4058562945784431853582) (lf 4058562945784431853582))) (node (node (lf 112161729937549) (lf 103366643761306) (lf 974959) (lf 112161729937549)) (node (lf 32437673631771) (lf 14832771277) (lf 1294366) (lf 32437673631771)) (node (lf 1482925) (lf 729113) (lf 1482925) (lf 1482925)) (node (lf 97318457376912) (lf 1925227) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 13892837519) (lf 4228341791) (lf 3350935) (lf 13892837519)) (node (lf 121506840682651) (lf 1712209) (lf 1490998) (lf 121506840682651)) (node (lf 3825541159) (lf 120960977617050) (lf 3825541159) (lf 3825541159)) (node (lf 12685058227) (lf 7449927759) (lf 12685058227) (lf 12685058227))) (node (node (lf 117108525703317) (lf 13893181639) (lf 113259361976336) (lf 117108525703317)) (node (lf 720663361889681550) (lf 133055269994707) (lf 128657222615126) (lf 720663361889681550)) (node (lf 102266259734699) (lf 995415378645057692) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617327796375) (lf 16443662549) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1630375) (lf 1531963) (lf 8255266875) (lf 1630375)) (node (lf 118209782210711) (lf 120410416455883) (lf 119857237147676) (lf 118209782210711)) (node (lf 270361) (lf 118761685926038) (lf 270361) (lf 270361)) (node (lf 96768768688294) (lf 16242262243) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43432789811215) (lf 4094124077) (lf 909375) (lf 43432789811215)) (node (lf 50029859659795) (lf 61028331806795) (lf 113261375242286) (lf 50029859659795)) (node (lf 56628540203047) (lf 119311374647448) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225878470707) (lf 130307900137643) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 114910844559501) (lf 34088887451680) (lf 3342663) (lf 114910844559501)) (node (lf 8117414157133615939732) (lf 114912858316945) (lf 119859250413626) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 6241869909) (lf 12416589993) (lf 12416589993)) (node (lf 12416622741) (lf 4501537042520553046098) (lf 12416622741) (lf 12416622741))) (node (node (lf 30238247673875) (lf 127008023109831) (lf 1179664) (lf 30238247673875)) (node (lf 87421510402190) (lf 14832804051) (lf 128657491050586) (lf 87421510402190)) (node (lf 11879686315) (lf 778271) (lf 11879686315) (lf 11879686315)) (node (lf 828762948696850582) (lf 974951) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 92919001391241) (lf 4501284810151336230938) (lf 2007229) (lf 92919001391241)) (node (lf 119309428072601) (lf 119860593524939) (lf 95668115193886) (lf 119309428072601)) (node (lf 88521357598865) (lf 5973401685) (lf 88521357598865) (lf 88521357598865)) (node (lf 1450033) (lf 127558852821190) (lf 1450033) (lf 1450033))) (node (node (lf 43433863667727) (lf 12685107381) (lf 3187075) (lf 43433863667727)) (node (lf 50031738707979) (lf 4058707078566841499662) (lf 1425454) (lf 50031738707979)) (node (lf 12282306727) (lf 51133398278171) (lf 12282306727) (lf 12282306727)) (node (lf 133603213615283) (lf 129758144315562) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 3187075) (lf 7674638247921714299016)) (node (lf 1302559) (lf 1728595) (lf 117661569302606) (lf 1302559)) (node (lf 15637749897) (lf 6241755165) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 134706483585203) (lf 1499191) (lf 1499191))) (node (node (lf 30238650327059) (lf 5436416071) (lf 102264782405656) (lf 30238650327059)) (node (lf 2214846493) (lf 16443449557) (lf 133056342933606) (lf 2214846493)) (node (lf 11879686285) (lf 6376054863) (lf 11879686285) (lf 11879686285)) (node (lf 3825655861) (lf 7986896983) (lf 3825655861) (lf 3825655861))))) (node (node (node (node (lf 1368201) (lf 466969) (lf 64878971519032) (lf 1368201)) (node (lf 100615985504407) (lf 15638077641) (lf 128653061865496) (lf 100615985504407)) (node (lf 2214846481) (lf 4353854988144777674774) (lf 2214846481) (lf 2214846481)) (node (lf 26941189316623) (lf 51682952740896) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 2885902347) (lf 102816351084699) (lf 1007727) (lf 2885902347)) (node (lf 7969822190145161560200) (lf 14832738507) (lf 119857371365406) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 5973385241) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524493969) (lf 15638249672) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113810124972175) (lf 516151) (lf 3178789) (lf 113810124972175)) (node (lf 119857371906203) (lf 114363102478478) (lf 119858981978166) (lf 119857371906203)) (node (lf 15503581351) (lf 121510733439131) (lf 15503581351) (lf 15503581351)) (node (lf 3825639475) (lf 7449960551) (lf 3825639475) (lf 3825639475))) (node (node (lf 5570224147) (lf 56630687948871) (lf 95667175669776) (lf 5570224147)) (node (lf 88521357615255) (lf 133605361361107) (lf 133054732320846) (lf 88521357615255)) (node (lf 129204361732267) (lf 14832853149) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107957927) (lf 133605831098546) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 1630351) (lf 101717040857240) (lf 8255332443) (lf 1630351)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 100066027552796) (lf 118209782161559)) (node (lf 2214830097) (lf 119311441649815) (lf 2214830097) (lf 2214830097)) (node (lf 4058562945784431820814) (lf 133606435250403) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 112161730035853) (lf 102816283967642) (lf 974943) (lf 112161730035853)) (node (lf 50029859676187) (lf 15906611405) (lf 133051511095326) (lf 50029859676187)) (node (lf 12081004712) (lf 119311441764505) (lf 12081004712) (lf 12081004712)) (node (lf 97318323159184) (lf 4501501008774590709802) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 13892968591) (lf 4228309039) (lf 3178821) (lf 13892968591)) (node (lf 121506572230805) (lf 5436465229) (lf 133053121708086) (lf 121506572230805)) (node (lf 11879653543) (lf 120960977551514) (lf 11879653543) (lf 11879653543)) (node (lf 12148170901) (lf 7449927727) (lf 12148170901) (lf 12148170901))) (node (node (lf 116560313385109) (lf 127008023060679) (lf 119856431841296) (lf 116560313385109)) (node (lf 87971601793174) (lf 133055538430163) (lf 1753174) (lf 87971601793174)) (node (lf 128654538801323) (lf 778331) (lf 128654538801323) (lf 128654538801323)) (node (lf 828762948696850582) (lf 16443662517) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 891803995751956616) (lf 67624059232307) (lf 8255135803) (lf 891803995751956616)) (node (lf 14429905047) (lf 129206509478091) (lf 126454307012636) (lf 14429905047)) (node (lf 270353) (lf 118761685827734) (lf 270353) (lf 270353)) (node (lf 96768768688270) (lf 1892455) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 43433863553039) (lf 4094124061) (lf 778303) (lf 43433863553039)) (node (lf 32437673615371) (lf 44535523139599) (lf 117659421818926) (lf 32437673615371)) (node (lf 100617059377319) (lf 119311374549144) (lf 100617059377319) (lf 100617059377319)) (node (lf 11289920815357093109778) (lf 129207851638955) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 114910844690577) (lf 34088887386144) (lf 3342675) (lf 114910844690577)) (node (lf 8117414157133615939724) (lf 114912858284177) (lf 126456320278586) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 6241869901) (lf 11879653513) (lf 11879653513)) (node (lf 16443187381) (lf 4501537041969656250418) (lf 16443187381) (lf 16443187381))) (node (node (lf 30238650343447) (lf 14430101703) (lf 85772107743256) (lf 30238650343447)) (node (lf 1318945) (lf 16443416787) (lf 1785946) (lf 1318945)) (node (lf 12684992683) (lf 6376087639) (lf 12684992683) (lf 12684992683)) (node (lf 101167352037526) (lf 974935) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 110511187435657) (lf 4501284809600976371738) (lf 1941725) (lf 110511187435657)) (node (lf 6789122479188201341064) (lf 128656686547147) (lf 100066161770526) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 5973401673) (lf 88521223381137) (lf 88521223381137)) (node (lf 3288719405) (lf 127558852821158) (lf 3288719405) (lf 3288719405))) (node (node (lf 10671497359) (lf 12685107373) (lf 3195139) (lf 10671497359)) (node (lf 102815008792731) (lf 4058707078566841466894) (lf 133052584837166) (lf 102815008792731)) (node (lf 127005875314855) (lf 4501428942933745877066) (lf 127005875314855) (lf 127005875314855)) (node (lf 133603213631667) (lf 129207784521898) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638256168252850316) (lf 1745097) (lf 3219847) (lf 7674638256168252850316)) (node (lf 3468267126628559306774) (lf 63228026216531) (lf 119860592590926) (lf 3468267126628559306774)) (node (lf 8560118009301034123400) (lf 14832853205) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4353710855362368127014) (lf 133605898215603) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 47830836371475) (lf 14027399367) (lf 113259898847256) (lf 47830836371475)) (node (lf 18144022437905) (lf 16443482325) (lf 1917034) (lf 18144022437905)) (node (lf 15906250925) (lf 6376054815) (lf 15906250925) (lf 15906250925)) (node (lf 3825655833) (lf 7986896951) (lf 3825655833) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x98a281c2e90625 0xb2414b8505850a 0x9fc16345078596 0x23418b45098596) (w 0xa5c131826b0a17 0x13ec1e784bc84d7 0x143e0d182588a1b 0x1222288c0bb01bd)) (q (w 0xee41358513865a 0xc6c13b831307b2 0xce228ac3ed0832 0xf641898517850a) (w 0xfb420c83b90586 0x146e1c7839c8a33 0xb2428ec00b062d 0x148614382890a3f))) (q (q (w 0x98a291c08d0631 0xa5c13585258662 0x106429183d90772 0x91c258426b87da) (w 0x80420445238492 0x13ec26683f50a4f 0xc3400681f90a53 0x14a2295c3e90a0e)) (q (w 0xf742958317012e 0x14841ce851507d2 0x14641f6829704c6 0x2c283426b84d6) (w 0x9ac283c3130632 0xf64283426b87da 0x9ae13b83ed04d6 0xf66123820103bd)))) (q (q (q (w 0xd2a283c00b0595 0x9ac27745158536 0x14660a983aa84d7 0x1412290c2e90695) (w 0x14a61648505854a 0x98a135c26b09fd 0xb5616a82d785ae 0xfdc19085270999)) (q (w 0xa5c1dc83db03f2 0x9b400a801304c6 0x106620c83ed07d2 0xb2c164829705ad) (w 0x5ac0cd42d78086 0x1332295c1430a4f 0x10240fd820103ee 0x14b6164800b001a))) (q (q (w 0xe1a297c14303ed 0xfdc1f4852d059a 0x106408b832106e2 0x14c60df82288a5b) (w 0x106416b852d08e9 0x9ae1f684ff04d6 0xb5e27b83590935 0x102220cc2370935)) (q (w 0x1cc0f9452d8642 0xe6c09881f88a67 0x104c20a84d48a6b 0x91412384c089ab) (w 0xfd41fb84ea8a6f 0x14ee1e384fa8a73 0x14f61b7837109d1 0x131229fc0bb01c1))))) (q (q (q (q (w 0xb2a2a0c3f707f2 0xfe426445298a52 0x56c0f8454387ea 0x129a2a2c13f0742) (w 0x6322a3c36f06ea 0x914259454982c6 0x464249454b8492 0xcb4274848106b2)) (q (w 0x3dc1c383850642 0x153e0a383a08a9b 0xc5a2a8c09501e9 0x38a2a9c27f050a) (w 0x1556128810300ee 0xe7a282c2f30a09 0x1440784557828a 0x156e105809e8ab3))) (q (q (w 0xd3a2aec24504ad 0x149214ac363052a 0xfe42614525865e 0x15860a281f88abf) (w 0x65a2b1c36304c5 0x113c12d456580a2 0x159e1fb84d2889f 0x3d22b4c3f70949)) (q (w 0xdc4269456b818a 0x15be0b581948adb 0x3d22b8c16b0779 0x105c27a457380a2) (w 0xe8226ac4d509b2 0x5140cd44d9828a 0x92c124849c89eb 0x15d61e384fe893b)))) (q (q (q (w 0x15de20083fb09e1 0x135c25480ad092d 0xa1415282da892f 0x12f22bcc2c90596) (w 0x15f627f857b8796 0xb6a2bfc321096d 0xb222c0c25f04c2 0x4ac107458384f2)) (q (w 0x6d410e420f8422 0x87608c80ee8423 0x4b410645858112 0x9dc16545878252) (w 0x72c0e9822a8b13 0x111c22e843a8b17 0x22c6c1270002 0xb2221dc43d0876))) (q (q (w 0x80c0f1443d8026 0x16460ba81708b1f 0x139a2c9c19d04b1 0xdcc26144e786e6) (w 0xdbc1b984de8b2b 0x10a40da821e8b2f 0x7fc2404599886e 0x167602680f28b37)) (q (w 0x13722cfc29b0595 0x14f414d85a186e2 0x80412c45a386e6 0x4c40b0819a8b4b) (w 0x16a611b82548b4f 0x77a2d5c16b032d 0x5842cc45ad836a 0xd7e1af85628b5f)))))) (q (q (q (q (q (w 0xdcc2d045638696 0x16c617e83f08b43 0x16ce0bb817b032d 0xf5a2dac14f032d) (w 0x10cc0c645b785ba 0x11c0924433886e 0x16e60268596808f 0x11d22ddc29b06a1)) (q (w 0x16fe25e85bd8346 0xb2a203c3e9080d 0x4407a45c1809a 0xba41a845c3809a) (w 0x171e13a82ca8b8b 0x172600880150631 0xb1a2e5c2fb04c5 0x5418b45cd80a2))) (q (q (w 0x174614083148b9f 0xc5a2e9c12d035d 0x9dc18c45058a0a 0x175e09482128bab) (w 0xb1a2ecc2a70699 0x4a40d545db801e 0x14416541ab835a 0x17761f48408835b)) (q (w 0x6fc0fc45df87ca 0x178e0df822e8bc3 0x138a010c02104c5 0xba418a45e586e6) (w 0xd8c14c834e8bcf 0x142e292850a8bd3 0x9522aec2370ab9 0xa6c16145eb8856)))) (q (q (q (w 0x17462e883188bdb 0x105c28082e909ed 0xac402e45ef8822 0x17641a842b1855a) (w 0xdfc03c80de8bb3 0x17ce0df83e68be3 0x17d6143827f0741 0x17de0e883dd07e1)) (q (w 0x8ba2fcc0c50455 0x17ee0628351076e 0x17f605d824d01bd 0xeba2ffc0bb0685) (w 0xd407043af8526 0x93405680de8c03 0x181613a83188c07 0xb0a2dac5b50335))) (q (q (w 0xfd421c45db8bb6 0x18261e083b88c0f 0x6fc1f1460b852e 0x183e06080f08c1b) (w 0xc1a308c07b060d 0xd641c146138102 0x94404080de8c2b 0x186616883868c2f)) (q (w 0xe1a30dc32d0705 0x2a42f8461d85a6 0x4f410581f68be3 0x96e228825a8c3f) (w 0x11461ce8015073d 0x188618980130629 0x141a311c1150705 0x7ca312c5d504ee))))) (q (q (q (q (w 0xd02313c1f10022 0x99c18146298176 0x18b61b883028c57 0xe0a317c15503ed) (w 0x4c0fc46318afe 0x18d601f80f28c67 0xe8a31bc13f073d 0x14641d1463984f2)) (q (w 0x1dc06f4519873a 0x42e08582548c77 0x17fa31ec2990ac5 0x2c07845ff882e) (w 0x190605f863f81de 0x190e026809101e5 0x464322c0850b39 0x192614e83b88c8f))) (q (q (w 0x192e24e80c50a95 0xb2a326c2fb0c41 0x9d4189464f876e 0x18ae200862a8ca3) (w 0xafa329c20704a9 0x7fc12c465584ca 0x151e2dc85468caf 0x17f22aac3750aa9)) (q (w 0x22c30f45b986f6 0x153629e854c8bfb 0x180230fc371060d 0xdd406f46018702) (w 0x196e1b783408cb3 0x1842309c4050c25 0x110400046118646 0x110e22180008883)))) (q (q (q (w 0x49a000c43f0001 0x1124093443f888e 0x111e22e8452824f 0x1102000c45f0001) (w 0x1134221444188b2 0x112617b85f68887 0x185a1ecc3f907b1 0xdec2ff444d86fe)) (q (w 0x1166083860088a7 0x184222ec37f0c25 0xdf4315445f880a 0x17fe20984388bef) (w 0x5ba19fc293067d 0x1806117822b02ee 0xc12225c4410895 0xbdc1f3461180f6))) (q (q (w 0xf242ff461387c6 0x185e05f822a8bff 0x38c315c07f0885 0x197e13c82ca8cbb) (w 0x38a330c15b0755 0x23c18a46638102 0x199e13d83188ccb 0xc5a334c0b10681)) (q (w 0x104421c466b80e6 0x19be04980f28cdb 0x9a2338c07901c5 0x113222ac44308aa) (w 0xb7418a46738152 0x19de00783188ceb 0x98a33cc0890629 0xf5a33dc36906d6))))))) (q (q (q (q (q (q (w 0xbbc189467d8712 0x1a0610481f28cff 0x1a0e13d81490745 0xc5a342c38f0771) (w 0xb941f0468784de 0x23c18b468987da 0x1a361f783e28d17 0xafc15d80250885)) (q (w 0xc1c03382e108ae 0xaa414f42bb8606 0xc1e2bf838685c3 0x199a22bc2ab00b5) (w 0xba4310457f812e 0xc4e13783128d1f 0xe8a348c1d107e1 0x1a4e0a4827384e6))) (q (q (w 0x1a56117823f02dd 0x192234bc0c30455 0x19261c78685054e 0x70a342c27b062d) (w 0x1a66117822d039a 0xf8a34dc271062d 0xc5a34ec3ef037a 0xa7c1a7469f812e)) (q (w 0x1a8e0df81f08d43 0x4ba053c071014d 0xd8413146a5847e 0x24c342436186ca) (w 0x1aa604983168d4f 0x7e40fb81cb0389 0x1ab604881490d57 0x3d418b80310ca9)))) (q (q (q (w 0x1abe04b86848cab 0x8a2304c2990c11 0x7405246b18386 0x1ad61c784508d67) (w 0x8aa156c2ad04c5 0xa402c46b7837e 0x1aee0e986a48d73 0x3c235ec1bf0c4d)) (q (w 0x9d41ce46bf8236 0x1b0e16f83028d83 0x5b228ac2f30a29 0x9dc28f46c582f2) (w 0x184619186108a3f 0x197607080ab0cb9 0xc0a1b0c361069d 0xbec28a426984d2))) (q (q (w 0x1b1e22484228a2b 0xdb2364c29b0bb5 0x10c16446cb84be 0x1b3e02680f48d9b) (w 0xd02368c277062d 0xa5c16146758cea 0x97413083328587 0x1b560a486388da7)) (q (w 0x1b5e0a482790741 0x146236cc2f305dd 0xc121cec39d0512 0xd641a146db85be) (w 0x1b7e04380f28dbb 0x1b8614481590755 0xe4228cc38f0a31 0x1b8e0b58199028e))))) (q (q (q (q (w 0x132a372c09301e9 0x5840c646e78826 0x1bae0b5822e8dd3 0xefa376c0110331) (w 0xbcc29446ef871e 0x1bc62ea8277062e 0x1bce05980b70885 0x1bd60cf81a1087d)) (q (w 0x49a37bc3b70335 0x19b2093c19f0342 0x734117419f87f6 0x30c11641a1845a) (w 0x19b61ac865a839b 0x1be617e82f307c1 0x8b237dc0410331 0xe3c37c46fd82d6))) (q (q (w 0x1c0600a819a8dff 0x16460cc85910335 0xb22381c13b073d 0xa94150470580a2) (w 0xeec154829c8e0f 0xcda384c3bf0553 0x98a19ac33504be 0xe3c37f84510512)) (q (w 0x3cc0078316866f 0x4ee09d81948dff 0x1c2e0cb800d0329 0xd0a36dc3fd0db5) (w 0xdec070470d8526 0xdd4256470f815e 0x9dc02182c486eb 0x1b3613b86cc8e23)))) (q (q (q (w 0xc5a389c35f0699 0xf1421147158022 0x15760ce855c8e2f 0x157238cc0f70332) (w 0x16bc0cb455d81ee 0x7fc12a45af8aba 0x1c7636c83168e37 0xab238fc09306e9)) (q (w 0xab61a8834f05ea 0x168c2c8472184fe 0x24c0098011035a 0x7440e045a386ea) (w 0x65a391c3e707c2 0x1c1c164455d8aba 0xb22392c1ad0e0f 0x17540d685058a0a))) (q (q (w 0x19bc1ba472784ee 0x16861ba804b0b42 0xf9a394c2e907cd 0x74617483e103a2) (w 0xf9a0b9c1730b19 0x163617481d10382 0x172417485af09cd 0x134405485a10e32)) (q (w 0x3d40608491018a 0x12c1b884dd0126 0x16be1b983750b2e 0x134424881430e31) (w 0xdd406280c101d2 0x16542d0859706e6 0x12c2a840e98b5e 0xdd42d7859501d2)))))) (q (q (q (q (q (w 0x3a61b8837309ba 0x3d22cbc14503ed 0x24c27745a18122 0xdd4028837101ea) (w 0x166427845af81d2 0x5c409681c107ce 0xe442ae84c502c2 0x51c0d6829b0692)) (q (w 0x124c38c8143002a 0x30405483710ada 0x16bc06285a301e6 0x15761ba80e900a2) (w 0x9dc2ea83490359 0x16bc06285a30aba 0x15761ba80e900a2 0x166602880930e4d))) (q (q (w 0xdbc074855d09d2 0x3ca074c37506e2 0x14f41ba80930a8e 0x151e08a84828a7b) (w 0x9dc2ea82f3062d 0x6d40fc85948abb 0x1b141dc45958362 0x19f41df43b9877e)) (q (w 0x10bc0b081630bca 0xdcc07484b50852 0x68c219416389ce 0xba4273859502c6) (w 0x11b418c82dd0692 0x134401f800d001e 0x14f41ba80c501d6 0x12d41b884dd0062)))) (q (q (q (w 0xe82074c37301d2 0x3bc1ba40eb8512 0xe8a074c00b01d2 0x134074416384ea) (w 0x9941cd40e986ea 0x3a407983748737 0x3142d4856c8853 0xdd40788375086e)) (q (w 0x10be074853d021a 0x124a219c3710b35 0x1204219842f0c1e 0x3a429e8375010a) (w 0x1c8416340e986e2 0x3a426242c78596 0x10a41b883750122 0x3a61ba84290126))) (q (q (w 0x3a41ba80e70de1 0xdd438f80f481cf 0x141430240e781ce 0x14a2074c2750b8e) (w 0xc5a214c2f30616 0xc62141c2890506 0xdcc272442f8692 0xe8a073c0e70867)) (q (w 0xe9a249c00d001e 0x4d41cd42838506 0x137610181de874f 0xdd4073804d0865) (w 0x3041b3834e81cf 0x10ce00983a286eb 0xbb2273c09103ed 0x7a4367450585ea))))) (q (q (q (q (w 0x39c1b884ee8a7b 0x98c173871281cf 0x163e03d858e8adb 0x7e22cac04d0b05) (w 0x168e0cd859b844e 0x16a601b803d08c9 0x16a4251803308d9 0x16be01e80e28b53)) (q (w 0x179604084050609 0x126a307c4050c21 0x184626d84ad015a 0x19f621b842b0db9) (w 0x1b16042804b01e5 0x19f236ec2df0cb5 0x594097467d8526 0x1c7e12584ac8e33))) (q (q (w 0x3d2390c04b0331 0x27407947278096 0x83233cc6790e57 0x1cb60a881cb03ce) (w 0x5a397c2d30709 0xe3c1d1473184f2 0x1cd61c7839e8e67 0x65239bc1d30451)) (q (w 0x18d239cc15502a2 0x10ac36e473b823a 0x1ac611f86b08dbb 0xbaa39ec1510419) (w 0x59c2c8473f85ea 0xf0c1dd47418336 0x8b23a2c1670e87 0x1c7a2d9c1650b66)))) (q (q (q (w 0x10dc18347478e4e 0x3dc21b84350caa 0x119c02684b505a6 0x3bc04e80ef023a) (w 0x3d43a382490e3e 0xc1e38f80850e3e 0x196a21ac1cb0e6d 0x91c266465585ba)) (q (w 0x1d1e16984e48e6f 0x12c39b81430335 0x195433b47498e3e 0x12fc1ac86dd096e) (w 0x2a4215800d0bc2 0x192c25c8737010e 0x1c7c2a580bf091a 0x19563a48249060e))) (q (q (w 0xb7431880870cf1 0x192c25c8359086e 0x2fc24687370222 0x924183871f0a96) (w 0x1954318c3590cb6 0x152c25c80bf091a 0x92421587490c96 0x192e38f83070152)) (q (w 0x18c232ac3590db9 0x31425c80a90856 0x59412480bf091a 0x824105864b025e) (w 0x18c638f83070e6e 0x18c4026867d0969 0x59425c848d0976 0x92406280bf02d2)))))))) (q (q (q (q (q (q (q (w 0x82c325812f0152 0x1c7c18387370412 0x152c0a18720860f 0x82c0978175060e) (w 0x192c38f87370412 0x343958714860f 0x21c11381f9002a 0x1234215866c8977)) (q (w 0xcb424146318972 0x50c0e581f88c97 0x196e183854b0426 0x5540a887210a95) (w 0xd022a5c0950cb6 0x114337465b86b2 0x14de2a585368cdb 0x152e2e480150e39))) (q (q (w 0x168a337c307041d 0x3d433786798286 0x19be29b804b0126 0xa7e1a885d9053d) (w 0x7e233ec0930e4d 0x10d410946dd8286 0x1c86183853702a2 0x924233861d0969)) (q (w 0x13400783170636 0xfc07780f7086e 0x2540fc822301ea 0x119e33785230a6e) (w 0x1876007871d0ced 0x10dc25c86150919 0x185618a831b0492 0x92425c865b0919)))) (q (q (q (w 0x31405f861505ba 0x3cc2a880f70152 0x25429b84370856 0x8b230ac66f0a46) (w 0x185430e865b818a 0x14dc39085e108ce 0x18563378523012a 0x154411385c903f1)) (q (w 0x1c7604a8319001e 0xe0a390c3070425 0xb406c8353086e 0xc6c07b833904ba) (w 0x1bc3908129024a 0xbcc0fc84670396 0xfc0078317001a 0x1c7404a80ef01ea))) (q (q (w 0x14dc33785230c2a 0x924318402d860e 0xb405480c5017e 0x148c30a871d05ba) (w 0x130a016c66f0a6e 0x8f4114406f84ce 0x10de0b5870881b3 0x1cfa233c16b077d)) (q (w 0x51c0cc4347868e 0x185609c86fa8a6f 0x1ce2318c00b0dd9 0x732337c12902e2) (w 0x105c33441cd8482 0x188e07386228cd3 0x56c376c2890755 0xa24140851a8df7))))) (q (q (q (q (w 0x1c7612e83aa8e13 0x1202390c2870755 0x19a2395c321065a 0x7140f8474986b2) (w 0x5640a981988e97 0x3e607c863a8e9b 0x18ee084811708c9 0x15223a7c03d0985)) (q (w 0xdfc2f245498796 0x1b6e1bb86da8bcb 0x1b7239dc0850e75 0xdec29f4751812e) (w 0x14fe1fe86c286f7 0x117a331c37f0cc5 0x2c33b445f86e2 0x1d4e1bb83448d87))) (q (q (w 0x195a3aac2490319 0xdfc3384657848e 0xc0e1be83028ce3 0x183a3abc36f0705) (w 0x9341bd437186e2 0xdde1bb853e849b 0xeba1bdc2510cc5 0xde42ff43af8792)) (q (w 0x17fe08a86528a7f 0xf12307c0510e49 0x50c355417982f2 0x198e1a9834c8ca7) (w 0x662163c29b058d 0x99c18147258286 0xe7c13983aa8607 0x1d6e00581f68eb3)))) (q (q (q (w 0x139a0b6c16d0775 0xb7c3a9475d8286 0x50c04881ee8ea7 0x1d7e016875c83df) (w 0xc523b0c02d03e5 0x23c0f942f785ee 0x1d960dc812e8ec7 0x6621c5c38b07ad)) (q (w 0x31c1164767809e 0x197e027865e8ed3 0xd3a1f0c2e907c1 0xb74332476b8186) (w 0x1db6020819a8ccb 0x7ca3b7c01303ed 0x1dc6008813d0eca 0x172a3b9c04f0335))) (q (q (w 0x1dd618a83190502 0x1d6a3bbc27b0741 0x9b4162475b801a 0x1de60a281f0858b) (w 0x1d92331c2dd0cc5 0x1dee0f981f7027e 0x128a3bec09703ed 0x99c15d477f84ce)) (q (w 0x10d439c812e8577 0xf3c1e584f88f03 0x152612285488f07 0x8423c2c0e70705) (w 0xa4c22942118822 0x20403b84808527 0x6d41ff81e088a7 0x16b612285ac8903)))))) (q (q (q (q (q (w 0x2c605880bb0915 0x114c23d80790989 0x186e30d848688a7 0xba42ec87750699) (w 0x9fc14285028bb3 0xb061c082c084ff 0x14c2281c1690e85 0x4d42c7474382d2)) (q (w 0x1e1e3b881f68eeb 0x10e23c4c2450871 0x5540d4478b81ce 0x1e360df83e48353) (w 0xafe13383cd057d 0xe1a2ebc12d0bad 0x6623c7c0e70e56 0xc412647918272))) (q (q (w 0xca619486188f27 0x165a30cc1470c71 0x1d640ac815b0c62 0x1d622abc557028a) (w 0x98a3cac39f0e9a 0x13c2c8479784e6 0x1e6602787248b23 0xef23cdc24504a9)) (q (w 0xa641de4297852e 0xf9c30982ea8f3b 0x1e7e22d838c8c27 0x13b2108c2450421) (w 0x10b42d644ed882a 0x1f421d41898312 0x10b601e819080fb 0x1e5a2d6c13507b1)))) (q (q (q (w 0x12923cbc38f07da 0x5fc1de47a188a6 0x1cc2dc47a382ea 0x67e122819e8f4b) (w 0x652278c3f309e1 0x56c31b45938b26 0x1e5e1e087968c6f 0x1d523d3c03d0499)) (q (w 0x15d427c47a9806e 0x80412a453b8a76 0x123e100848e8f57 0x16920dbc44b036d) (w 0x1a40db444b8346 0x6de027853680d3 0x139229bc16b0ed9 0x1d1c23a476d8792))) (q (q (w 0x101420084c88e8f 0x5940d281968f5b 0x1d3e3a7849e8f5f 0x81e100820708f5) (w 0xc04229807b08f1 0x69c09b819888f7 0xa5e1e082968f63 0x1d5e24c83590ead)) (q (w 0xe0c06f833d0609 0xcf6018819081bf 0x1ece26f841309c5 0x13923d4c1a30f51) (w 0x80423447b587a2 0x1ede12b82550346 0x12aa170c3b505c1 0xd6c12d47b98a7e))))) (q (q (q (q (w 0x8dc3d5435d86ba 0x1d2e09f874a8f77 0x96409881fb03ed 0x42422647bd831e) (w 0x42412582588f7f 0xe1415183428f83 0x52439842a386ae 0x1cc600c808b0086)) (q (w 0x1d0a035c06b013d 0x82c3594743847e 0x20e22280828d67 0x111610481bb0ec5) (w 0x1f0e088811708c5 0xe42278c3f709e1 0xc8420547c58292 0x104c27b440b8402))) (q (q (w 0xfc07647c789fe 0x80426140ed810a 0x13ac20184c48f93 0xff427e44c58f5a) (w 0x95a2bbc57709d6 0xfd425447cb8492 0x5d60ba812e8f9b 0xfee1ff83fb0991)) (q (w 0x131a3e7c5430871 0x105425047d187f2 0x104c27947d38956 0x105426547d589f2) (w 0x104425744c18982 0x1f5e08a8488895f 0x1f66084811508f1 0x37a3edc3f90999)))) (q (q (q (w 0x11da06fc32300f2 0x122a191c10301fa 0x4361918479021a 0x1c32191c26709f5) (w 0xa84162470d8826 0x1f762898382858b 0x41e083811308f1 0x41c232810308c1)) (q (w 0x44e1fb84e8820f 0xee2274c3f709dd 0x105426d47df8536 0x2c2f047e189fe) (w 0x1f961ce83168fc7 0xce226bc3f509ad 0x5242f047e784c2 0x1fae1c887e9812e))) (q (q (w 0x13f61f983f509f9 0xb223f2c2750fc9 0x443ac47ed8e42 0x1d2e095874a8fdf) (w 0xc5a3f8c3f30a01 0x13b426947f384ea 0x13b62f784da89a7 0xc5418c82810671)) (q (w 0x1fde13a85288feb 0xfc2335c26f0cd5 0x125217bc5b105ee 0x18d22d8c6030b72) (w 0x25407946038122 0xba43614635807e 0x1d8604a87608ff3 0x87a23dc1dd08f5))))))) (q (q (q (q (q (q (w 0xdf415f421f848a 0xdbe1b78748857f 0x3e21d7c413075d 0xdcc19440f984a2) (w 0xdce124850e8653 0x163a205c3f90815 0x924225450f87f2 0x163e1e887a88897)) (q (w 0x16923a4c3d10319 0x93c0c847a9848e 0xe061c085ae849f 0xaea1bfc37f0cb9) (w 0x91424042bb86fa 0xde61bc870c86fb 0xaea240c2530701 0x98435042bb8802))) (q (q (w 0xbb614f82ed05ea 0x152a200c0c50c7d 0x118a2a5c095018a 0x12a22d7c46f06b2) (w 0x105423e465d8efe 0x105c23746a1890e 0x4dc2b7470d88d6 0x1dfe0a287588adf)) (q (w 0x1fee27d83cd09c9 0x1fba3fec3f50f11 0x1b040b187e502a6 0xc4e18982628d83) (w 0x12821e4c3c909c1 0x104426d44a1895e 0x1fbe19084ee895f 0x16c22dbc1b10b6d)))) (q (q (q (w 0x45423e45b180e6 0x1ffe12484bc88fb 0xf92332c6650681 0x424245480185ca) (w 0x42425148038222 0x201e1b3834c900b 0x13da404c1090951 0x203626d880b882e)) (q (w 0x13e233ac0bb0ce9 0xf3427143c98792 0x12aa1e4c3c9078e 0x11821e3c4a9078e) (w 0xb02230c117022a 0xab42f642c18522 0x9e41c942ad8536 0xee614d859f0772))) (q (q (w 0x1642271c1bf0a89 0x55438c45918286 0x712407c1990336 0x4ac09481f50ef6) (w 0x17520e2c3ab0df6 0x20020fac55d05de 0x18dc3a546fb87da 0x1d2e38a82728c6f)) (q (w 0x13ea23dc47b0f41 0xba2d6c4cd0b5a 0x18602d806102fa 0x9620bec5ad0979) (w 0x8c438d45ad840e 0x1dee13c859e8e37 0x13fa3d0c3f90995 0x3c28e476d8eda))))) (q (q (q (q (w 0x16c62d883148a3b 0x3ee08280fb08c5 0x118e25387b90945 0x1382314c0e70c51) (w 0x192c31147b987ea 0x14742a846238906 0x200608b846c8c97 0x11ca408c11708dd)) (q (w 0x4242534813822e 0x205608484aa894f 0x126240bc115090d 0x39c39748198cd2) (w 0x46608c86c48e5f 0x1bfa40dc0c90c95 0x18a423146ff819a 0x2076073878888c7))) (q (q (w 0x192e32580950dfd 0xe1235fc04b0d7d 0xfd427d46ff81ce 0x208619f84aa903f) (w 0x39c122853f1031 0xc5404a87229033 0x137c2dc84a29047 0xb742d884aa904b)) (q (w 0x39c058881906f2 0x12ae1fa84f886f3 0x186a2d8c2710a15 0x12aa30dc0e70a7e) (w 0x39c1a9861b067e 0x150c31a8460867f 0xcfc07b88170a7e 0x19ea19fc3530c46)))) (q (q (q (w 0xdbc248461b84e2 0x206427b44df89be 0xb7440d854309be 0xd4c35383911046) (w 0x39c3fe44df842a 0x186c18b44e189c2 0x914270833f0112 0xb7426f876d09aa)) (q (w 0x85435383911046 0xde64018378867f 0x157c23f808f0ce9 0x128c11b87890bfe) (w 0x124607382450922 0x1994251c0e70fb9 0x85426a87db01ce 0x135424883790162))) (q (q (w 0x13dc401876d042a 0x12aa1bcc33f06a6 0x1c8a149c7cd0526 0x124616e8315011e) (w 0x85426a824508c5 0x23c1c8872288c7 0x118c16e83150626 0x12ae07382150fba)) (q (w 0x137e412866b0cf5 0x138607386291041 0x135418982dd09be 0xd4c1b58369042a) (w 0x137c14987b889bf 0xda41b583530956 0xc4c16e84e08527 0xc4e1b4836b06a6)))))) (q (q (q (q (q (w 0x85423184910fb1 0xda408487cc86d3 0xa4c40283130722 0xcfc10a84d506a6) (w 0x1922149c4f706f2 0x1e9418b4313883e 0x12b219fc4ad04de 0xb7418a80730a22)) (q (w 0x2c420b82450682 0xcfc13140b181ce 0x19241c782af0d12 0xabc344836c867f) (w 0x1e6a1a0c649071e 0x19a424d4237846e 0x39c1a9862105ba 0xde612e86ca86d3))) (q (q (w 0xda424a87bb098d 0xda610a82451036 0xd4c1b480b109ed 0x161c0d480628163) (w 0x1e2a069c0a501a6 0x1fec32585431016 0x2c414982450626 0xcfe19f84f686d3)) (q (w 0x13dc231c4171039 0xa4c1b4833f0ff6 0x12ae04b869a8923 0xcfc24885430cf6) (w 0x2c614980b106d2 0x118c19fc1110929 0xc4c3fd881b0a86 0x85414980b11006)))) (q (q (q (w 0x105c32587ce86d3 0x9141b483130ff6 0x10e2231c0e70526 0x1fec12281090f9a) (w 0xc4c20b846301ce 0x282149c2930162 0x19b4325855301a6 0x20442538089003e)) (q (w 0xda433d82930a8e 0x126a044c0b101ee 0x39c1c180b18222 0x22418d835301a7) (w 0xe0c29287d68527 0x2241a980e70636 0x1782044c29306d6 0x16f40c642938b9e))) (q (q (w 0x6f438c43138b52 0x3821b4c22d0456 0xa40b740e181ce 0x10e605f85848707) (w 0x1b92231c27b0a9d 0x25c1494491817e 0x137e0ce870a8527 0xabe15782a70ae1)) (q (w 0x1e32270c2f50c99 0x133217ac2f505fe 0x3e217fc4fb026a 0x13841b640f981ce) (w 0x22604484da8a23 0x382237c44b08dd 0x14fc27f4547807a 0x161e08884988b0b))))) (q (q (q (q (w 0x13943ed858509ed 0x43c23245858e6e 0x1474158448b8916 0x34a004c3170012) (w 0x78c03980090636 0x4d42d2819d0b7a 0x150c1a984fb0402 0x137c12c4009899a)) (q (w 0x12f4058800881a7 0xd04270836d055e 0x1442004c0890b0a 0x16140048523055e) (w 0xd4c3ee40098112 0xdac33d85b101ce 0x16c43ec42af8012 0xabc07b86410cf6))) (q (q (w 0x26004808906d6 0xdac20f829d0ae1 0x121c2098482855f 0xd0637384c68563) (w 0x22420d87eb0c19 0xce4149436b8012 0xdb6105812e8527 0xde414984450ec6)) (q (w 0xdac3a182f5037e 0xc4a149c0090112 0x6a4003800d00b2 0x58424e84bd0bc2) (w 0x33406880970d7a 0x1adc29887fb017e 0xa4c12082af0fd2 0x241b580890e86)))) (q (q (q (w 0x22607d848a8013 0x3ee1fc83f3099d 0xd0c07382b50709 0x39c071429381ce) (w 0xabe073838681c7 0xc22072c0e701c9 0x39c18242b581ce 0xc16073834485eb)) (q (w 0x67a15ec0e70579 0x39c134419f81ce 0xa8e07382a284d3 0x181a06fc0e701bd) (w 0x2c0cd40e781ce 0x11ec24f41ed83da 0xb74316430988a6 0xd0e00a876e8627))) (q (q (w 0x58a1a2c00b0c39 0xcac12d436b8e2a 0x3fc0714327864e 0x2bc07c40ff806a) (w 0xcae01880e2815f 0x1bfa1bcc0970da1 0x1bfa167c2cf06ae 0xa9416c4385859a)) (q (w 0xe1e16682ae85b3 0x194013814d02e5 0x38c070818f031a 0x9e12c82570392) (w 0x53605f811b01dd 0x36a0b9c03d004d 0xf4072405580aa 0x726348842281cb))))))))) (q (q (q (q (q (q (q (q (w 0x98a20fc2490f15 0xb041a544458c12 0xa1414085ec8697 0x3d402380ee88a7) (w 0x139c35e854a808f 0x120e38382ca88f7 0xa72243c22103f1 0x8fc116429d854e)) (q (w 0x122e0da84da854f 0x1e2a24ec03301c1 0x10343c544c78f06 0x914208878a899f) (w 0x34e0b580d289bf 0x1962270c2410451 0xd4c3c244e78202 0x6c045855a8a23))) (q (q (w 0xda41a383e48a47 0x96a2a5c12b037a 0x13fa18ec31d063e 0x5ec09745498a92) (w 0x74e0e981950e72 0x14bc0a184870286 0x13ec1c584fe890f 0x6c402584f50a4e)) (q (w 0x13dc16f84310856 0x1d7c27784870cb6 0x7e40a185e10a02 0x89c393438b8286) (w 0x50c38f838b03f2 0x4140fd85930717 0x10423a804b095a 0x14bc0dc8143101e)))) (q (q (q (w 0x13fc3b684ce8863 0x203c027843102d6 0x14bc0dc838b0a02 0xe2e0a185e10fe2) (w 0x7e21b6c20906d9 0x2441c5c1430716 0x1cc195880e8863 0x10c425681010e3e)) (q (w 0xdb41c581eb0912 0x4042f8858a8657 0x24427784ad0e3e 0xe2c0f4832b0ea2) (w 0x8a2195c36d0912 0x7a4195816503a6 0x7c40e9c38b03d6 0x1e2a0f4c1ed0286))) (q (q (w 0x74c35e41f18a76 0x13fc26785008657 0x51431c44878656 0xe54243876d0a76) (w 0x5ac0f444878656 0x1c7c24341e98716 0x25c27783fd03d2 0x1d7419585010716)) (q (w 0x2ec26d41d383a6 0xffc40e41e989ee 0xe2e19087848657 0x98c010828500b9) (w 0xf2e1e5881c8043 0x115a243c0810569 0xd9c3b54457854a 0x142614d8508899f))))) (q (q (q (q (w 0x5ce213842b02e5 0x5ac0cb814f0a4d 0x17400c8120832f 0x28c14585ca8ab7) (w 0x90430b409f813e 0x15c607b80f28147 0xaba02ac05700a9 0x10ac12c45858642)) (q (w 0x103e20784f68b27 0x88421145a58a02 0x172e12980e28b53 0x12122e7c50d0f15) (w 0x12122f6c4a90206 0x13cc25484eb01be 0x1e1433182f489d7 0x123632a848c8be3))) (q (q (w 0x1e2a1ddc16b0775 0x1fec3c5460787e6 0x185e0df86128c1b 0x186e0a8858b025d) (w 0x12cc05480bf0919 0x14f4115448d848a 0x31424684b88a7b 0x12cc01684b70a7a)) (q (w 0x123425b402d848a 0x31425c847b091b 0x168223dc2450966 0xb423d84b7809a) (w 0x11a016c4b5097e 0x21c36740478122 0x9142598241008e 0x12e43b0848c808f)))) (q (q (q (w 0xb402380c50446 0x12fc25a82450966 0x11e25b84b4805b 0xe4435d864f0a61) (w 0x7cc0a48015027a 0x184c048804d0bc2 0x6fc3b08047018a 0x12d412284b3005a)) (q (w 0x92412384ad0962 0x1cdc04884ac805b 0x5540e5812e808f 0x50c0cc874103f2) (w 0x7ba23dc0510eba 0x50c3b98307044e 0x3cc23d80bf024a 0x14439b80470ae6))) (q (q (w 0x322023c02d095a 0x1b720b8c1710536 0x50c0cd8171044e 0x15c2e680510ae6) (w 0x144079811b034a 0x14402387250122 0x11e39b802d095a 0x1cdc122867909a1)) (q (w 0x12b407a8047005a 0x24401684ad0096 0x1c7a016c4ad0e6e 0xb6016804781ba) (w 0x5c616582a50591 0x18ea0f7c2310bfd 0x1782152c0f70c86 0x13ba183c0150026)))))) (q (q (q (q (q (w 0x17d41d5447b8b0a 0x1ada246c5450742 0x17cc1f18349083a 0x12c60df82a10722) (w 0x14c41178241018d 0x12c42cf8613076e 0xb240b882cb091a 0x4404b80910016)) (q (w 0x4ba246c307037e 0x1af41db84350e86 0x12ce0df81f9027a 0xeb4259826b07c5) (w 0x5240b882cb0962 0x6fc24681f9001a 0x343f1448d860e 0x12ce24684e48963))) (q (q (w 0x1adc2f181770c35 0x5de0df81f303f2 0xe2a25ac12d0d61 0x48403144b986a6) (w 0x97c171871280c7 0x42e0ff810a897f 0x13fa268c42b0f55 0x14f6280840d881a)) (q (w 0x14f202fc55b00bd 0x43412a45458d7a 0x1514215823103f6 0x14c404580910482) (w 0x1c741e2410d8a7a 0xe442a584d90846 0x4b41f7868d02de 0x4b629e83070256)))) (q (q (q (w 0x15140f5880f02dd 0x894096853d0962 0x15142eb810d012e 0x203c300410d8116) (w 0x14f4258810d0b16 0x84a086c54503d6 0x10ac216412d8d3a 0x14c40b084ad084e)) (q (w 0x50c09784bd047e 0x4c43e2869d0966 0x14f408685e102a2 0x10d4352416f8a8a) (w 0x12ec09641eb8a62 0x3140f587c50c26 0x17840bb815102de 0x43629e8545021a))) (q (q (w 0x4b617a82dd0bbd 0x14f20b7c42505e9 0x7ae08684d50d1e 0xf161f2831b0bb9) (w 0x10b6235841508e5 0x7ae18d81eb0fdd 0x10d60fd84250811 0x7e2235c1eb0c4e)) (q (w 0x1cc17a44738f8a 0xb740f5842508e6 0xfa41f282e909a6 0x43429e84d508d6) (w 0xfa421a853283d7 0x7ac39483e30fde 0x10d6086853d09aa 0xb7421287ef05e9))))) (q (q (q (q (w 0x7ac39484d307ce 0x10d4086853d09aa 0x1a8439d842c821b 0x42408a81170fa6) (w 0xf9e120869683d7 0x3dc1f384011005 0x104c2c3440183d6 0x104c40a433f867e)) (q (w 0x7ac19f80a3094e 0xacc3b641eb8802 0x100612e85b0867f 0x6321b9c10506e5) (w 0xff430f418d84a6 0x7b611381ec84a7 0xe0206fc10301bd 0x9243db425184a2))) (q (q (w 0xaee1e682ba8703 0x9a1e6c5ed09d5 0x9243de40278496 0x71614481c48493) (w 0x1e42125c44d09dd 0x2143934289809e 0x10d639582f4885b 0xf9416e8301084a)) (q (w 0x1cc115853d083a 0x4ba235c04b01ea 0xe841f7819902b2 0x13e41f2804b028e) (w 0xfbc09744738a7a 0x12c1f286e302b2 0x13cc0a383a30742 0x1ecc13384730826)))) (q (q (q (w 0xbd413282dd0c1e 0x10940b283250c3e 0x3141a0807b0a7a 0x1c6c1144473821a) (w 0x314158834108e6 0x7ac086842b08d6 0xc94101812c88d7 0xd0403d853d084a)) (q (w 0x17e2096c2b1021a 0x4b4239c0c50d2a 0x10b4239412d88d6 0x1eaa235c12d018a) (w 0x7ac215822b0462 0x11ce235810d0682 0x12ee0f584130ead 0xbac1a382610e2d))) (q (q (w 0x8042ee853d07ca 0x109423982250642 0x59408683410602 0x16d4097434788d6) (w 0x8a411f823d0096 0x12ec2374347868e 0xd0405181eb0642 0xd1c39d84bd021a)) (q (w 0x872096c46b025a 0x4b43f041eb8182 0xb74190816e825b 0x8f4097416f8102) (w 0x13c3f6421d847e 0x9e42a781b702b2 0xd1e10084cc836f 0x80424f446b821a))))))) (q (q (q (q (q (q (w 0x1094235852c88df 0x11ce29e83e507d2 0x11ca25dc32105e9 0x12b408684cd02de) (w 0x1a3c277412d825a 0x11ce29e812d02df 0x11ca269c2e90ccd 0x13bc21282e9078a)) (q (w 0x1f1c235853d025a 0x12642098494878b 0x68c019818c88d7 0x63616a86cc8067) (w 0x1c52239c0310de1 0x58c24982750fee 0x4340df84d4892b 0xde01b8474821b))) (q (q (w 0x4ea24cc3f90f15 0x1c2a26cc70302b2 0x53c317416782ce 0x13e603b848089d7) (w 0x35e07b80d71005 0x4dc2b781550d45 0x139401e84ac826f 0x32e06580d48a5b)) (q (w 0xd4208dc11b0c05 0x1e2a1a8c34f0a0a 0x5429344038806 0xc8e19184e48a0b) (w 0x14ce26480810951 0xbd4264807b0909 0x47405043038606 0x1bc29944858032)))) (q (q (q (w 0x197417a862d0bca 0xc840b7406f8c5a 0x51c0cd416f8636 0x2940ea80a08993) (w 0x11d4082802683ab 0xc9423c41058b7a 0x14f40de83c4864b 0x9bc384874a88f3)) (q (w 0x44423b4533871e 0x11de00a84828223 0x11122a2c0510336 0x114c131444588a6) (w 0xf4c1a244538a2a 0x121e16e8486868b 0x1f6228ac6e9077d 0x14aa2a5c0f70c86))) (q (q (w 0xb40f8452b809e 0xe5436a854f8a7a 0x156e15984b30a56 0x12f41ca86d5098d) (w 0x12cc29e802d0ab6 0x31425b44c78566 0x5840198474896f 0xce25e8393077e)) (q (w 0x17d42cf86610eb5 0x176c0a482790dae 0xa6c019456f8536 0xf3c24e84708067) (w 0xacc01684bd0066 0xd4406180890152 0x142416d40338536 0xf3c28a80310113))))) (q (q (q (q (w 0xcc23284a90346 0x176c2b783930c12 0x156c25e84c70536 0x12dc15984b3005a) (w 0x4c2cd83be8067 0x167c1a88393002a 0xacc259829b0ade 0x15dc2a741a38086)) (q (w 0x12cc0d183950daa 0x13c401941a38566 0xce15984b30346 0x68e15984b309e1) (w 0x8b40c180d10391 0xeac10e825f0ed2 0xedc0fc815b0eca 0x16542ed800b0eb6))) (q (q (w 0xe5436b81490b06 0x34615984b30daa 0xb6c0ad875b02e1 0x9e40a485f50e42) (w 0xec406841838dae 0x14ac0d581830bb6 0xacc25986d5072a 0xa1c16240d18066)) (q (w 0xb42e7418384ba 0xacc25981a30b4a 0xcc0b882a10a56 0x3443ad83430596) (w 0x120c0dc86328393 0x13c0a1852b101e 0xb6e0c285ce858b 0xb1425e82b3005a)))) (q (q (q (w 0xacc25985a50392 0x34606881a30066 0x1e2c086c10d0b49 0x42425641a38a76) (w 0x12342d285ce8393 0xacc01680330a72 0xb342a5878e858b 0x160c06882c50e62)) (q (w 0xb160688043058a 0x68a0c1c1830755 0x1ec40c186d70a72 0x10c16281430a6e) (w 0xacc016803301a2 0x346005843c8067 0x142c16a84570e21 0x3dc00c804304ee))) (q (q (w 0x1aa0c1c08b0aba 0xbec02a406b8412 0x16c16a806d0142 0xa635c802902f6) (w 0x5c036826d0665 0x4bc09e85230d66 0x190c401806b0052 0xa9402180190306)) (q (w 0x57a00cc08b01ee 0x60421140298356 0x1f82021c24301b6 0x15629e83c5037e) (w 0xbcc02dc0970ba9 0xaba036c517066a 0xb3418d806d0032 0x11ec00c854a80db)))))) (q (q (q (q (q (w 0x66166806d06f2 0x15400c86c91019 0x15bc1c984448033 0x17542ae84b305de) (w 0x640198379012e 0x44200cc0550566 0x1b608a87c30e76 0x10ca050c12b0ba5)) (q (w 0x51c3ca41118022 0x56c3ac41818926 0x5741d5415b873e 0x168c07a415d851a) (w 0x194a0c1c04b0286 0x5c413141a38116 0x90e0ee85428413 0x5d2104c2750411))) (q (q (w 0x1d740fc84eb0396 0x904298428d8326 0x14f42dd85a4854b 0xd54168825a858b) (w 0xb3c1938785055e 0x1964033830484b7 0x2c2934067816a 0x72c2b042cf8022)) (q (w 0x5640a783a085e7 0x8a40bd878082b3 0xbee0a281950ef2 0x1e2a0c1c0950305) (w 0x1ccc280430587fe 0xd541ab844e864f 0xcd639485008667 0xd623480350985)))) (q (q (q (w 0xd56244807b0999 0x66a1abc67701e9 0xdc272439f8b92 0xba61748500806f) (w 0x14020ddc1bb0a01 0xfbc28041bd837a 0xf8e1f18500879f 0x14021f2c3e50a01)) (q (w 0xf4c1f8438f871e 0xe561e9839487df 0x14021edc3db0a01 0xf4c0e143df87be) (w 0xbbe1e982ee8387 0x14021f6c3ed0a01 0xb94280426b84d6 0xb9e173850085cb))) (q (q (w 0x1402178c3d305e1 0x6fc28043dd87ba 0xfc62e28500837f 0x14021c9c3d30725) (w 0xf4c33f44338bc2 0x11163448500887b 0x1ab2227c51b0a01 0x1464280445787a6)) (q (w 0x11a637c850088cb 0x1402246c58d0a01 0xf4c35541d183a2 0x12de2b68500893b) (w 0x140219bc3370a01 0x1a3c28044c38d6a 0xf861f08500898f 0x1402275c6bd0a01))))) (q (q (q (q (w 0x1a8c28045158a62 0x146e34685008a33 0x1402291c7230a01 0x9fc280452b8bce) (w 0x14c62ec850084ff 0x140229bc69d0a01 0x1bbc280453d8c26 0x153e3cb85008a97)) (q (w 0x15da278c3d309e1 0xf4c27e455b87a6 0xbde1e982f689fb 0x7d22b6c6fb0a01) (w 0xf4c0e241f587a6 0x12861e984a0838b 0x18da1dcc3d30771 0xf4c07d456f87a6))) (q (q (w 0x26004850081f7 0x14022bbc7e90a01 0xda428045218a42 0x160e3a1850086d3) (w 0xbb22c3c5e30a01 0x1cd428042ed87a6 0x12ce25985008b1b 0x1a620bbc1770a01)) (q (w 0xf4c36c459b87a6 0x12c625885008b43 0x12d2183c3070a01 0xf4c1a844b587a6) (w 0x138e271850086a3 0x14020b7c16f0a01 0xa942804137826e 0x14ce2998500854b)))) (q (q (q (w 0x194a269c4d30a01 0xf4c0d145a387a6 0xb161e982c48347 0x14021e9c6170a01) (w 0x106426d45018ff2 0xc2c14580168b4b 0x4ba185c7f50672 0x1c2c1c881650a6e)) (q (w 0x87411443398b56 0xc6c07b87848b57 0x1c54025809301e6 0x5fc21145b1802a) (w 0x88c0de8449025e 0xd4c19c81930b56 0x1c542e485a10b62 0x3140a380150272))) (q (q (w 0x183a0c9c04b0cfa 0x1db43c5422384ee 0x64c29387c70446 0x31426683f9048e) (w 0x60e0c1804b0cfa 0x1e2a0c9c2e9053d 0x9743f3422381f6 0x38401287528673)) (q (w 0x9f4199843b0172 0x1b6c03f82af0f0a 0x148413f82d8804b 0xb661bd84ee84ff) (w 0x3aa224c1170e19 0xecc1f140eb8502 0x11c32c4281844e 0x9a616f8268808f)))))))) (q (q (q (q (q (q (q (w 0x70a290c74d025d 0x35611580d5039e 0x73e26d836f0935 0x5ac1b7c04b0991) (w 0x13241ca81808993 0x17409244c9897a 0x16c604b85a280bb 0xc920fac09703e9)) (q (w 0x15a417a43258116 0x129416e8073064a 0xc96186837885eb 0x10d427742f585ea) (w 0xb74039853906f3 0xde221ac08b064a 0xb9c13144a585ba 0x3440b883950bea))) (q (q (w 0x34600583a30b3e 0x129408985b90acd 0x10d4019808b01a2 0x4419282f500e6) (w 0x44c04587d88227 0x1cc25d408b8026 0x131427782dd0227 0x4c00880d10116)) (q (w 0xc962dc84f685eb 0x4419384c50225 0xb2c17582610542 0x22c277800b0026) (w 0x44e17a82f105ba 0xbd608982e50319 0x136a21ac08d0225 0x12b40838325864a)))) (q (q (q (w 0x57c281812e894b 0x129429b81ab041e 0x83c0af85aa8977 0x12941db83df0356) (w 0x1417a80730976 0x98c14382cb0022 0xb94188800b02e2 0xc3404584350a3e)) (q (w 0xc9425640058226 0x10d40838005059e 0x147a002c07305ea 0xc44002843d0b02) (w 0xaba002c113061a 0x10d436682cd0a26 0x1f62002c0050226 0x167a002c005086a))) (q (q (w 0x44c18880050016 0xe540b181f0800b 0xfec159802d081a 0x141ca801102c6) (w 0x57e08982e90116 0x22c24f84030951 0x141e3815f0f8e 0x822045c2b3005a)) (q (w 0x147c008851d0bea 0x44c04582e5061a 0x58c1ca836a82c7 0x44c188830d0116) (w 0xa84283408b800a 0xc34188843d04c2 0x58e002811302be 0x120a0b8c08d020d))))) (q (q (q (q (w 0xacc01680e30062 0x57c188807302e2 0x16089808b000a 0x1416a83110591) (w 0x2c089816305ca 0x12016c093000b 0x1cc1bc408b8122 0x344383411385ba)) (q (w 0x134008808b098a 0xb40898013000a 0xc9c262811281a3 0x4c068829b05e2) (w 0x214045802d0022 0x1704002402d800a 0x14a2002c013005a 0x22016c30f065e))) (q (q (w 0x22e130836505de 0x34632880050fe5 0xc9a089c3a5080d 0xba431241418282) (w 0x14242b1415f8536 0x344234849482c7 0x9dc2944171871e 0x13c37841ab809e)) (q (w 0x4ba104c2cf03e3 0x5ac29b850309b2 0x2e40704261871e 0x8ec1b4403b8076) (w 0x1caa11dc74d0a42 0xa1e18d83070d3e 0x99c30f80730a69 0xe241c783cd09de)))) (q (q (q (w 0x1094213871f07a6 0x103c259810d037e 0x75c14084228543 0x25c0fc813d025e) (w 0x6414382a10012 0x103c2758225037e 0x13ac1b6810d02d2 0xa06207810d02d2)) (q (w 0x942143c1d309b5 0x5a43b842a18202 0xd8414c82628593 0x15fc0a480eb05c6) (w 0x40427c40eb8d5e 0x109c215819085ab 0xbc606286e485cb 0x24c17ac03f01e9))) (q (q (w 0x12ba187c0c5061b 0xc46018840f0ad6 0x14b2192c3490b35 0xc44206840f0536) (w 0x50c19285c88693 0xd2425e816b0a4e 0x12bc018840d081e 0x119c0a38392864b)) (q (w 0x162429643498a4e 0xc941a484bd0622 0xc462068031095e 0x142c28b812100c1) (w 0x4860ae801680c3 0x167c167852d0979 0xc4404980310026 0x1e72188c40f081a)))))) (q (q (q (q (q (w 0xc96206840f0782 0x4ba188c311095d 0x5ac0cb85b30342 0xd86164877c8693) (w 0x25c1a1842f0779 0x103c20684b50786 0x98a1a1c40d02d2 0xd961e083b3088a)) (q (w 0x103c04b828102ed 0xdae29681908503 0x12b424482a109c9 0x1429486208543) (w 0x24c00584cd0542 0x5ac25e8073012e 0xde6138840104be 0x40c15084730b95))) (q (q (w 0x100424484ad00ee 0x5ac25e84cd06f2 0xe9602686f08543 0xcf6213842b0679) (w 0xbc0a780210249 0xc2c07984910296 0x58417f82a1067a 0x97c0b584bd02d2)) (q (w 0xde418b84010a66 0x8612e8271081e 0x28c079802f00b9 0x6fc14084b10352) (w 0xc5c145802106c2 0x100413883790aa6 0x103c0b4816b04ba 0x108c1e7812e8043)))) (q (q (q (w 0x10cc004822502a2 0x103c00c836102ee 0x1cbc23a405d82d2 0x28c39d80b105ae) (w 0x109c215836b09ca 0x93c1ab852c8147 0x28c0b083dd044e 0x13340b084270846)) (q (w 0x12f417f8009041e 0x28e207805d02d6 0x12b429688030e1d 0x49624d816b097a) (w 0x3d401f858f08e9 0x90411281250126 0x13940b584bd02c2 0xa0c0518028829f))) (q (q (w 0x1a9c242801b002a 0x102418d85130d52 0xfa40b5842500e2 0x108c1e7812f07da) (w 0x24c02e834702d2 0x2421584f7029e 0x6e010840f06ca 0x10e424883390a39)) (q (w 0x108c1f682630036 0x2421584f7029e 0x6e010840f06ca 0xa621584f7024a) (w 0x47c18b800f00b1 0xc6c289808d003a 0x6742de802b0812 0x7608484250b26))))) (q (q (q (q (w 0x740fd84eb068d 0x4bc00d84ad0052 0xfa41f683cf04c6 0x5a4004814f0846) (w 0x13dc215816b097a 0x26010840f06ca 0x19ec00dc26b0845 0x234368401d8482)) (q (w 0x2c43c2831b0a26 0xd9400e801b06a6 0x6342de401b875a 0x8842b680b10f96) (w 0x2400e801b0462 0x103c1d6802106ca 0x88a004c16b097a 0x45c3d4401b881e))) (q (q (w 0xf8a00ec4cd08ea 0xf141c7858d0226 0x7840f181b10262 0x134c3e3402187f2) (w 0x98c19b86868053 0x97413d846480b3 0xa41c7844500b2 0x9ec29984648053)) (q (w 0x1e141ac84f680b3 0xe741ef831880bb 0x107a038c68504f6 0x28e0c2850d0a86) (w 0x44e277807301d1 0xb0a092c18b04b1 0x9d418d8525070e 0x20424484ef0fe6)))) (q (q (q (w 0x38c266807300ee 0x61420f857d024a 0x1152092c2db068e 0xad418f8023016a) (w 0xff436d80e30cb2 0x20436d414f85be 0x91414387fe82a3 0x1e2c0c5c247099a)) (q (w 0x1612112c3c9041f 0x2a41a442458e8e 0x91e1bd844d0062 0x3620f0c18b03c1) (w 0x16a206cc12f0eca 0x7141d0424f876a 0x16413d81490d0a 0x242c180d884bb))) (q (q (w 0x10cc09e85c905d2 0x108a135c055012e 0xbf424483b103de 0xa64131852508d2) (w 0x14ac2e8835f0ac6 0x25c135880d09da 0x12b20f7c18b00aa 0x15ac2b182650582)) (q (w 0x139433b85d10632 0xbc187806284d7 0x6a415e81cd0e8e 0xbdc2eb828b049e) (w 0x98c2a984ab0802 0x139421382910532 0xc4420780970032 0x12bc0dc805503a6))))))) (q (q (q (q (q (q (w 0x89c1df41a983de 0xb8c1c981a9069e 0x25c257831104d6 0x103c213801900aa) (w 0x100425141a983de 0xd4c1b3835f0162 0x93c12e81a8849f 0x154207809703ee)) (q (w 0xd0c15341a983de 0x4f40f3812f0592 0x12bc02a81b90352 0xc9403041a983de) (w 0xdcc0c8847502c2 0xb8c18b856b095a 0x1c2e48015001a 0x74c25e8311084e))) (q (q (w 0x7e4098840f07ce 0x12bc0d481f303f6 0x1e0c5809703de 0x31c07980f70f55) (w 0x8bc11482310482 0x1c26682e90012 0x62c008800d0b92 0x2a407e80e080c3)) (q (w 0x3f60c584ad0622 0x166c25e816105c9 0xf9c24d80fd0dd6 0x18420783110ad6) (w 0x4c40038011001a 0xcd41db83f080c3 0xc9a07ec22f0012 0x1384063419184f6)))) (q (q (q (w 0x126c08584888353 0x2c41c0410b8316 0x12f4118810b0e76 0x6a40c180bf0452) (w 0x42e07e8007099a 0x13ec21284270735 0xc6403980e48353 0x149c25e82ff0352)) (q (w 0x17ec2808389095a 0x64400382e9066a 0x3f405484e500c2 0x2408540618316) (w 0x118432b406180c2 0xa5c2df850b0912 0x15b41048277031a 0x1222072c007099a))) (q (q (w 0xbfc14b850b09ba 0x82413b84bd02e2 0x3940c581b1099a 0x24003840f084a) (w 0x1c0be40e58f8e 0xe7a003c0610362 0x1c21b83df0d86 0x103c00480e500c2)) (q (w 0x1f1c20780590f8e 0x2638385c6800f 0x1552030c7db0f15 0x12b424484cd0a5a) (w 0x8ec05484e681cb 0xe8407284bd0f5e 0x3fc05784750936 0x12242bb84cd04f6))))) (q (q (q (q (w 0x240c584e5095a 0x2c04680930022 0x16413d84f700e6 0x13dc3ed853e8023) (w 0x16427f85770316 0x1860c58060815f 0x1394074804f0af6 0x15dc27f8011015e)) (q (w 0x1fea008c00700b2 0xaba057c50d0412 0x38c39582530572 0x424277848900f2) (w 0x14ec10740798316 0x3f60c5860c81cb 0x1dd207fc51b0425 0x62c3d5410b8316))) (q (q (w 0x136c0da81e082e3 0x1efc266417d87fe 0x1e003880c8323 0x9620c7c18b031d) (w 0x62c12b41a98316 0x38e0c580e28373 0x78a070c18b01c1 0x62c12a41e38316)) (q (w 0x77e0c581de83cf 0x11620f2c18b03c9 0x62c2ff41ef8316 0x8ee0c586708413) (w 0x1d22127c18b0a1d 0x62c1bf42538316 0x37e0c580de84ab 0x16b2073c18b01cd)))) (q (q (q (w 0x62c06942578316 0x9660c5849881a7 0x151a033c18b00cd 0x62c111425d8316) (w 0x960c580248447 0xc1201dc18b0075 0x62c303426b8316 0x6e0c5801a8503)) (q (w 0xb6a010c18b0041 0x62c09242838316 0x53e0c5814e824b 0x83a0c5c7c7041d) (w 0xbfc0f142918a86 0xa862a184cd097a 0x83a15ac7fb0521 0x1cc02342bd800e))) (q (q (w 0xb0e0d881e08583 0xc6c17485110699 0x7e2164c109098e 0x4ba16dc1bf012e) (w 0x12f40d281a703a2 0xa64296805f0722 0x158c23a834b0556 0x7bc3fd836304fe)) (q (w 0xc64272826504f6 0x100404685250baa 0x30c24d80f90912 0x140406e82c90152) (w 0x172416d84cd098e 0xbc4256405f85d2 0xad202fc50100be 0x17c003830704ee)))))) (q (q (q (q (q (w 0x42421c84ac81f3 0x3e20e8c0b10fae 0x3e602f83170022 0x2d403382b701c1) (w 0x534256803b0876 0x1d1c168849b0666 0x1c157805d0f0a 0x17c27b80f90636)) (q (w 0x12f201dc4e503a2 0x442ae82830356 0xec15984b30fb6 0x1e02f800701f2) (w 0x7fc15082cf0905 0x4c00580110912 0x1c039805f011a 0xee15984b3099a))) (q (q (w 0x1763fd82610ed9 0x150a033c05f0579 0x17c03380118022 0x19a05ac03b00ba) (w 0x139405a84bd07a2 0x4602f80110076 0x12b4296810101c5 0x23c04a84bd0912)) (q (w 0x1cc01d801103a6 0xfd40854007800e 0x17e3d6806e8023 0xea033c7ad0605) (w 0x8643aa403b83ea 0x83a037c0e10372 0x103410740b589fa 0x187a080c78301f3)))) (q (q (q (w 0xd32085c0e30572 0xf44107414d85d2 0xe441ef857e8357 0x74605480e08373) (w 0x38210cc6c50979 0x14e410742618062 0x9fe207820e84ef 0x122214cc0970de1)) (q (w 0x10ec25680750232 0x1694119843f00fa 0x15d4107407589b6 0x1dc0be411987fe) (w 0x113408941ff83fe 0x13ea089c1e902fa 0x1db410741198232 0xffc08c86c10467))) (q (q (w 0x113427784af072a 0x1b6c277411983d2 0x40c24084e50076 0x12f419d81e9065a) (w 0xee25680bb050e 0x1c27784e901bd 0xcec25681e90076 0xee2568103008e)) (q (w 0x37e31d80f70d89 0x18ec081c0f70c89 0x37c25e83d108da 0x37e08b81150912) (w 0x37c08a873b0911 0xa1e1c7852281bf 0x83a155c0df0391 0xc407842b78032))))) (q (q (q (q (w 0x1224191845e8573 0x34419c8452857b 0xb4624584cc8593 0x87a16dc2f30b2d) (w 0x20a10fc3d90b4e 0x97425e40018002 0xb961ff84de8107 0x72e0eb81cb07c9)) (q (w 0x83a178c1b70979 0x1cc0f142f38f6a 0x3a401680d085ef 0x9be1378262805b) (w 0x26c09783dd0085 0x26e1e882588087 0x1ac0fc804303ed 0x3dc04d84cd0bfa))) (q (q (w 0x1f0c400800d0006 0x7ac21c8449068a 0x142c36187c30116 0x1b1425e80930d52) (w 0x134007803f01ee 0xc5c2d08318801b 0x1ae08b84708087 0x24c07b800d01e5)) (q (w 0x15c401f8460801b 0x3e2006c093001a 0x340e4408b87f6 0x66c0aa8174801b) (w 0x12425e409b8332 0xc5c214831882eb 0x205c39d881285fb 0x140794303902a)))) (q (q (q (w 0x2a42f8430580a2 0xc3e16183c48617 0x12f2135c40d04d5 0x16cc25e416582ca) (w 0x65e0cb84bc863f 0x12f2191c4f1041d 0x60425e4247848e 0xc9633782128303)) (q (w 0x12f2196c1910959 0x42c15740d381a6 0xc3e187820e8217 0xc3a19cc3490979) (w 0x8410742038406 0x9601283768043 0x9f413484470665 0x9a63c282af06ee))) (q (q (w 0x1dfa13ec03103a1 0x18ac18e430f8ade 0x53e134814f0546 0x59a134c09b0b2d) (w 0x33404f4167834a 0x204266409f819e 0x51416d8268819b 0x11c07080730062)) (q (w 0x9a6154854a819f 0x11c040805909dd 0x25c30242a38176 0xc761c786d48553) (w 0x2ec04180bb019d 0xcce03985608107 0x139219dc0cf0979 0x97419d40838106)))))))))) (q (q (q (q (q (w 0x136c04184f68677 0xbbc17c80ca8107 0xfba065c11f062a 0xac21180db03b6) (w 0x32c292832f0782 0xd4c0f78475023e 0x1cc277820f0526 0x113424482310832)) (q (w 0x7fc108811902fa 0x3ec06e84cd068e 0x136c272840f0176 0x13ba015c4f70106) (w 0xc401c80e9029e 0x13d2041c4bd00e6 0x25c07440cb876e 0x16e4067808281b7))) (q (q (w 0x2ec1598397049a 0xfcc26d802b081e 0x1e4c089408389ee 0xac26684db068e) (w 0xae08484f70106 0xb2041c79f07ad 0xb6c192402d84c2 0x1643d384bd0b2e)) (q (w 0x374244803b00e6 0x1f6c27b84db0056 0x6e40ad403b89d2 0x12f40a285970ac2) (w 0xec04780590f4e 0x136c27287db09d2 0x1db201dc02b09ee 0xcec266820f0546)))) (q (q (q (w 0x203426d84e50076 0xee01581e909ee 0xbf2047c38f0aad 0x934023803100e6) (w 0x136c0f484e904ea 0x12f2074c4f70076 0xc7427f85910796 0xec015801909b6)) (q (w 0x124004411381d2 0x44c15184cc8013 0x15e2015c4db0056 0x34413a8009009e) (w 0x13ba004c125097a 0x44c01d80090322 0x2ec01584d501d2 0x2608484f709b6))) (q (q (w 0xf425e80cb061d 0x1ed4037402b8062 0x3ac03c81a3097a 0x18441b3834f0056) (w 0x2406e84db0152 0x514160849c8057 0xae015825d097a 0x12f409383eb07a9)) (q (w 0x1e422d81a3071a 0xb7407586f30882 0x2dc0598611100e 0x10441d683970152) (w 0x127201dc3f301ba 0x97425e81450c62 0x24015819d0076 0x1bcc041402b89b6))))) (q (q (q (q (w 0x2a4308880705ba 0xee20883ad01ba 0x1bb40f7861508e9 0x51c13d86850742) (w 0x78425e84ef00e6 0x67401d825d089a 0xb4426683470352 0xac1cb80fb0012)) (q (w 0x6aa015c4e509b6 0xc84085403b87ee 0x2a434984b68093 0x24070838f0c12) (w 0xac04784bd007a 0x1504066804880df 0x24037848d09de 0xae272802b071e))) (q (q (w 0x12619083870d91 0x9f4156406f89de 0x34413a80db0662 0x9f41dc40798592) (w 0x6dc03c829b06a2 0x12f203cc0090056 0xa6c32f84af024a 0x24015807901f6)) (q (w 0xe3c30c87de80f3 0xae004802b00f2 0xcc415680a90059 0xa1a016c0d104ea) (w 0x804010407985ce 0xae084802a8043 0x83c1ca868309e1 0x1034111802b081a)))) (q (q (q (w 0xac3b680838056 0x2ce3608322811f 0xe5404186190af9 0x15fa041c08f0056) (w 0xba4154408f85d2 0xd4c054814c816f 0x18140398785008e 0x32e06882e90636)) (q (w 0xd342f883df0665 0x1e1406783530152 0x23c27783f70642 0xec27240cf8aae) (w 0x12f404784ef00aa 0x20c0158009019e 0x1cc0f0403b8212 0x9641e280290362))) (q (w 0x860408020811f 0x13341fc8201011d 0x150401084cc811f 0xec041808f09de) (w 0x10c02b0eda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173083188253604069386),(2,14161666199),(3,14429937778),(4,127008224264223),(6,1761313),(8,463918594066341913),(12,13893034107),(13,119858982183022),(14,12214992944),(16,127007418957855),(18,36876480659259093466480671),(19,4058499894838886129678),(20,1040449721489907826),(21,129208119935007),(22,581901642010853766051817324575),(25,117661637238967),(26,7600878292668978028559),(27,113259361722383),(33,981902929555538035),(35,17594266632214),(36,1058466322847555616),(42,15704973435),(44,129208120172658),(45,118211594543287),(46,927844339320504431),(47,69520835506141545387188306),(48,12214812782),(49,515036254908655010448426500232),(51,69519949927279535533473871),(52,4206118886174890352650),(53,126453501706273),(54,10671587361),(55,1058466323318300704),(56,1040449723436286066),(58,460566587369520101452878635018),(60,71032915284526946693070962),(62,1751930493697449994),(65,127006076198943),(68,71032472517629884062892174),(69,1053968768856645742),(77,833264898855452814),(79,66800678634038988901654678),(80,12148154512),(81,126456052006959),(83,534854176828936409132123234440),(87,1058472370699198575),(88,1277985),(89,8523413689377240277102),(90,126452025417838),(91,8523382168583600005234),(101,69823546725036846611693599),(102,100061396852759),(105,1058448720527736864),(106,544750443698991235197847158899),(107,8117414156033902870561),(108,842273747176341672),(109,1040449725315604622),(111,10671218721),(112,17594266632206),(113,17594266599438),(114,128658296488054),(115,8188182631),(118,720663361889706129),(124,128650780237934),(125,12214788211),(126,126457662619766),(127,8338761585115591278706),(128,1053968764561678383),(129,113810125037601),(130,648578822635249678),(131,86871620321313),(134,128657491681403),(136,15503999127),(141,100615985537169),(144,1049447575969775758),(146,62568626329403918947450911),(147,222104838873135),(150,128654806835287),(155,8670811988390866919538),(157,1040428282691272873),(160,1058472919314014322),(166,990912328974418034),(168,4243161012903638130719),(172,127006882013353),(174,1908873),(175,1058466323385409650),(177,8670956118424497504398),(178,102815948431406),(179,129204361732241),(182,8707921672960638042284),(183,14697775193),(184,4026982432),(185,4538254852894545412127),(186,113809185431598),(187,842273745968218226),(188,130307833036971),(192,15503999022),(193,118210050777247),(196,34760712756848120325087279),(197,128657491148910),(198,118211728760977),(199,495422350444249102),(201,8634062633025789968498),(203,1058448728111824942),(207,63229301415995),(208,102816485294234),(212,3758489632),(213,67078128787503),(214,932356186829086879),(221,100617462112370),(222,102816485367922),(223,102816619585650),(225,100067639189619),(226,70428452365695938834120819),(228,1294369),(229,115461137539186),(230,120409073991837),(231,102265051111506),(232,85214298890254),(233,12550856879),(234,7969808679346279465096),(239,531455546046693414),(240,531455546046693398),(241,531455546046595094),(242,531454995955236886),(243,4026990624),(244,119859249930267),(245,986375740105891990),(246,6899906540717217112215),(248,118211392954518),(250,981902930159788147),(257,8633607711728930594838),(259,12215058489),(260,491545),(263,8188248174),(268,87971601784878),(270,12685107368),(271,52895744032928553729671194),(274,1053968770467315830),(281,128656685875318),(283,32439351377949),(285,391830761847857166),(289,15436013623),(290,113259362050080),(291,71031291376486438624559135),(292,55313890766013748052492302),(293,963800558974787610),(294,409860003831472142),(295,47832447107097),(296,2914833287466285522966),(297,355810761995796494),(298,15089828483056261111822),(299,100065759068192),(300,8188182583),(301,1837518681048088601),(302,355810211233259546),(304,78617229123610),(308,71032915316054894205812850),(309,128650578870327),(311,1040449725651321031),(313,127008761258150),(315,126458199490670),(319,119854687215726),(320,8188223598),(321,126452025442351),(323,8671010161618616500338),(324,113811266068649),(326,6752305564330484818070),(328,126456052007022),(330,120410416455834),(331,129206509478058),(332,118211393020046),(334,121510666289355),(335,1053962723422486682),(336,1035927981530742806),(338,842273747042017394),(339,102815948423322),(341,909345),(343,5906235424),(344,1053962169773678616),(346,126457663111290),(347,113811735363694),(348,87971601793039),(349,282281462117732077247570509903),(350,1035941174194135095),(351,463918595744325646),(352,83015275634714),(353,806209208243904534),(354,945869731537051763),(355,1058466322848104590),(356,8671010166568365187224),(359,129205167054999),(362,355814610286403609),(363,14631010397),(364,963800558974787598),(368,130305953980587),(370,63229301055543),(372,120410953375858),(374,8634062632476034154611),(376,15503843374),(377,113257885909039),(378,87421510402193),(379,680108418677530662),(381,8523238035801391882410),(383,126456051392551),(385,15704342561),(386,950373332574011551),(387,109413957820530),(388,963870386419859479),(389,66193042451866940881461270),(390,118208171557009),(392,118205755318287),(393,950324398467506246),(398,1058472919918108786),(399,842268248410013742),(401,117655932395630),(403,1058472919313989746),(404,5302198304),(405,549502383840256055),(406,100066162040858),(410,1017933926738837618),(411,1058472920589369458),(412,1058448727105191982),(415,15704383567),(416,1053962171786944566),(419,1491001),(426,100065759387671),(430,224306613780509),(436,6936818041063652671602),(438,101717107900569),(439,127005338452127),(440,47834259185689),(442,120410080534685),(445,391843406298734606),(446,517946396499173398),(449,8633859946850014077069),(450,14026506272),(453,6174728224),(455,129208120270962),(457,15436898419),(458,15705333875),(466,118211392823446),(467,60148413452881787332517935),(471,481939042305957930),(477,1062978719843836079),(482,15704932475),(484,128658297176175),(489,8338910223695779127410),(492,3691397158),(493,134705409581170),(494,134704335839346),(495,124808731189362),(496,1099002568590942322),(497,134155586650226),(498,134154512908402),(499,120409074057373),(509,126456051982451),(512,14430052505),(517,6980034615),(518,15704481907),(519,14630740083),(524,10469482555),(527,67078129041455),(534,96217939001497),(536,102816619552927),(537,842273746773524594),(539,8670987648019868377263),(544,27179237386),(545,27447672842),(549,30239724142609),(550,391843406298734618),(551,1058473471284658290),(552,15571149026),(555,1040433780786192499),(558,396364600662482975),(559,47833453879321),(560,10201727009),(561,127558852731055),(565,1053962170042114076),(567,100066161795102),(571,1053962173465026702),(572,128655411290235),(573,14361952288),(574,102264782405665),(576,355810211233259542),(579,7785057471694914379807),(582,8338914727845095194738),(583,100066027577372),(585,15503999119),(587,8486340030308973068315),(592,837756400364838942),(595,119857371365409),(597,118761685852343),(600,102816619290738),(601,102816619053134),(603,986400482003206258),(604,14831771680),(607,120410953392282),(608,1053944579600900150),(609,129208187412594),(610,126458199982199),(612,1040434328931033134),(615,120410080764061),(616,67623992090656),(619,126456320417850),(623,64878904459323),(625,8523287577596651708530),(628,1753207),(629,102816686727282),(632,14362271859),(638,15436013683),(640,120410952818802),(641,129207784399021),(642,1058455326389821582),(644,1058466322848489614),(646,15436464239),(650,846779546565165170),(652,842274297670320242),(658,119311441690777),(659,1058448728514674830),(660,977397681265098894),(661,986407080079573106),(662,113260301246479),(663,101167352111254),(664,986406526230118514),(667,124257364779122),(668,15436791927),(669,15705358447),(670,1017933376915914866),(672,14362787959),(673,15436529783),(674,8634058125026035843231),(676,1053874751619325966),(678,981902377316769872),(679,9039972078437486870642),(680,968374535870169230),(683,127008761110703),(684,932341340871843994),(685,126458199466099),(687,113261912449102),(689,120410617757896),(690,932341891634380959),(692,117658348347422),(693,986391133402873998),(697,932341340804694166),(699,1040449723973427314),(701,11677851755),(702,15704899695),(705,1058448729051603058),(707,842273747041992818),(708,118211393175694),(709,102816753819802),(712,1053956124741918895),(714,127007553347743),(716,118211392954527),(717,842273197286178931),(718,113810192195734),(719,1058466322848465038),(721,837770147750133875),(727,981870490338172944),(728,968376186748395635),(730,96218677321870),(731,7785332210516859183202),(734,9664077871),(737,113810661957786),(740,14430126247),(742,936862535503962271),(744,118211594494102),(756,129207314784410),(757,67623992098848),(759,118211660963899),(760,66194370752548790237134870),(763,463919145969926223),(769,100616052662417),(770,1040449725517127830),(772,129207784661197),(773,129207784562893),(775,8634058125027579388063),(778,96768768680081),(780,127008761307311),(792,11812593815),(797,10604380193),(798,1058466323049849032),(799,10738720922),(800,102815075917981),(802,113810192195737),(803,113810125070489),(825,698105774689484831),(832,824258249557745814),(837,972895730301067417),(851,127008090284191),(855,127008090284215),(863,788217356501598353),(867,1062970472500002995),(871,113810125045910),(873,14564376781),(874,127008761307319),(875,127558852665527),(877,517963990832963606),(879,824246703410585742),(880,15638143153),(881,8375664079363223412878),(885,1058448728716075162),(888,118211392749710),(890,213308745850927),(891,8670992143371077992590),(894,1058449279075868826),(896,109413152407694),(898,936862535235526815),(901,11812593834),(912,15638077608),(917,14362542169),(918,12416606375),(925,10671562897),(926,101717040857255),(927,121510666354899),(930,129207784300717),(931,13825605713),(935,7600878300365559554063),(936,118209782366383),(940,127008760987814),(941,12349530255),(942,101167352111263),(946,842273747646120104),(947,113811266068646),(950,15705161839),(953,113811198918822),(955,127558852731046),(957,1058472920723611790),(960,842274846889312426),(961,128658296397871),(963,842274297670369430),(972,113811735838895),(976,128655075237994),(977,129206173704365),(978,680093575471693855),(980,3691380768),(985,1053962173397557326),(986,13825335343),(988,126457662595150),(992,3758489631),(993,10470162465),(994,128658095661223),(995,15705260155),(996,113261912113209),(998,126454441369630),(1000,119858982215770),(1002,1053968771272630374),(1003,1245217),(1004,10604445729),(1005,1491063),(1007,8670987648569691291822),(1008,15704998011),(1010,1040455773166624918),(1015,1753177),(1021,15436726383),(1024,113259361976353),(1025,10604478497),(1026,113260301500449),(1027,120410617389210),(1028,126454441230369),(1030,14631256187),(1034,128653464518689),(1039,1884279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2dc27783f7056d 0x23e18580468077 0x15f201dc03b0011 0x84015803b0b22) (w 0x2de266803b8106 0x204047c321011d 0x8406584ef016e 0x24041803b0fb6)) (q (w 0x13c415b40098212 0xee2d184bc8043 0x20e20780090169 0xc8436d80730b45) (w 0x87a05bc5b109de 0x13340da824d0062 0x2ec286840f016e 0x2426d808309ee))) (q (q (w 0x13bc3f783128107 0x167c2c4856304ca 0x2de14d804f0a12 0x13f4065c4df09b5) (w 0x13f405b40cf8012 0x20c06787fb0a1a 0x14ec07c40838012 0x2427e8083016f)) (q (w 0x2426b820e8107 0x2ec07384f2819f 0x125a067c009019e 0x14e41fa82e9100e) (w 0x374067820f0152 0x14c2067c0830012 0x17dc27d40d1812e 0x126c40382dd09ca)))) (q (q (q (w 0x2a4068816f09de 0x20c0048019015a 0x34626d81e9019e 0x17a073c48f0bd5) (w 0x5c4265405f8642 0xb74277805f0536 0xd9c403834f029a 0x2b410d80d101ce)) (q (w 0x33c0f484db082a 0x20c00480dd0152 0x7dc0dd809a80bf 0x98404b81430ea2) (w 0x2b63dc803d097a 0x33e29781430135 0x50c06781bb03f1 0x3460dd8680819f))) (q (q (w 0x39e004881f041d 0x39a074c1f10979 0x2b407040e7901a 0x14e4174805b0a72) (w 0x17c0418009041e 0x16e004829101ce 0xf425e82c1019d 0x6407084e50062)) (q (w 0x2b6041805b00be 0x1bda075c63d0a49 0x174418c8563002a 0xf425e804700e6) (w 0xba424680e10062 0x13bc066804681f3 0x2b402f80f9019b 0x11fa07cc08301ce))))) (q (q (q (q (w 0x1dc29585d101d6 0x13340af804700e6 0x17c07c80cd05d2 0x33604180e7015a) (w 0xe44260848d0495 0x39c02d80ad019a 0x16e041800900be 0x12f2020c0410979)) (q (w 0x1e94067405f8f32 0x1fec28684f7009e 0x11c03981f0815b 0x33605d850d0ff6) (w 0x374066832d09dd 0x136c05d805b0012 0x16c26d80ad09ee 0x1ba056c0090106))) (q (q (w 0x1fec29d80bb82be 0x20c056800900b6 0x5243bb40098212 0xc5c171826e80b7) (w 0xcda041c525062a 0x186425e40ad8da6 0x33e1b38802819b 0xb2a06ec57b0605)) (q (w 0x71c03440e78e02 0x8c09a81e503c6 0x3f2011c04701c6 0x1440b140698486) (w 0x1732075c29b060a 0x22614d80510112 0x11fa07cc5cd0979 0xf8a033c37100ce)))) (q (q (q (w 0x4424440fd8382 0x4260c2814a8023 0x12f2085c16b0979 0x13c25e41138286) (w 0x4660a384bc809f 0x12f208fc1390979 0x65425e404b8096 0x50e0cc84bc8273)) (q (w 0x12f20a3c19b0979 0x6142864145828a 0x11602284bc8297 0x12f2028c0510979) (w 0x69425e414f834e 0x57e0c2857c82b7 0x12f20b1c1ad0979 0x1b8c25e416b8b6a))) (q (q (w 0x6462cc84bc82fb 0x12f20cac60f0979 0x1c2c25e413b8276 0x66e21b84bc8333) (w 0x12f20d1c5270979 0x15cc25e41a58ea2 0x6b63ae84bc834f 0x12f20dbc6310979)) (q (w 0x1e0425e41b98e0a 0x76e2ab84bc838f 0x12f20b6c18502d9 0x6143ef41e58ee6) (w 0x7be1b484bc83d3 0x12f20f8c1850705 0x1bf425e41ff88c6 0x86e37584bc8423)))))) (q (q (q (q (q (w 0x12f2111c5650979 0x74c25e424b8ab2 0x9361dd84bc83a7 0x12f2130c7450979) (w 0x10b425e41ed83da 0x9be14484bc84cb 0x12f213ac6150979 0x4dc25e427d8a0a)) (q (w 0xa262a284bc826f 0x12f2146c28d0979 0x1d9c25e42938862 0xaa616784bc8547) (w 0x12f2156c2fb0979 0x60c25e42b786de 0xb0635f84bc8307 0x12f2150c1850541))) (q (q (w 0x26c25e405d80ba 0x1d603a84bc8137 0x372075c0eb0979 0x39c25e40dd830a) (w 0x59e0b384bc81cf 0x12f2044c0890979 0x342774185843e 0xb3e00484ac843f)) (q (w 0x3ac02b80150545 0x7a404480f902c6 0x561c9860b0536 0xdf405e813300e9) (w 0x5c411a818507b2 0x52c02881b50402 0x13dc27d8243041e 0x1d620782cf09b6)))) (q (q (q (w 0x1d407b86450fad 0x32a00ac2cf002a 0x5600a87fb0486 0x644277804909ed) (w 0x136c121820f082e 0x3241324075859e 0xe6422f84890c8e 0x64427780490816)) (q (w 0x126167807509f6 0x1d607b82190fad 0xa0a024c2cf0092 0x2ec40640898486) (w 0x22602480150112 0x2034058829b06e9 0x12404482430506 0xedc2b14049859e))) (q (q (w 0x24c2e485d1028e 0x12c26d85ef091a 0x1cec15e4089901a 0x22427782af0e8e) (w 0x90c107880d02de 0x77402487fb002a 0x2261678075059e 0x24c18c8389074d)) (q (w 0x136c0ee85ef091a 0x4427d40bb901a 0x13bc15787470e76 0x1fec121816f0176) (w 0x28c167880d09f6 0x7740448049002a 0x11d406080ec8023 0x122403480b1101a))))) (q (q (q (q (w 0x3dc1678117022a 0x612008c0490022 0x8dc24d40158152 0x3dc10c847c8093) (w 0x22602580f080d3 0x42051c67309dd 0xac25640b185e2 0x1b840a140bb8022)) (q (w 0x1a9c08c804b03fe 0x91205dc0110176 0x2c425680c10582 0x12205ec0110056) (w 0x136c27780bd0402 0x11400a82c08093 0x13bc25681b5048a 0xac05884db0822))) (q (q (w 0x13dc16f81cf0022 0x5605d84ef0092 0x541fc82ab041d 0x116008802b0942) (w 0x11403480df05c9 0x16f400e4015802a 0x6a40c4832a803b 0x136c00a82010822)) (q (w 0x136c06f84de802b 0x4401584ad07f2 0xe3c0c04015802a 0x12600a8011008b) (w 0x83c1ec821703cd 0x182413182730262 0x541c783f900f2 0x80426d81dd0022)))) (q (q (q (w 0x1e6406820e80d3 0x130a034c3f900d2 0x70412f812b0756 0x7a4143853d05d6) (w 0x1a402c838f0f6a 0x77400880150092 0xe3c0ae845080d3 0x2940ea873c8163)) (q (w 0x3dc1fc813105ee 0x4400a80b100d2 0x153c07e40bb83ba 0x1d64095812902da) (w 0x54024838f0176 0x292024c1dd0022 0x122402481fb010a 0xac25680ad022a))) (q (q (w 0x2c4034800d01ee 0x83a008c011002a 0x44072401582be 0xae00887e107f2) (w 0x4412c82f10ed9 0xac1fc8011002a 0x5420a84fe802b 0x1182008c4db0022)) (q (w 0x95a00ac0f70432 0x24401d402b833a 0xee00882cf099a 0x44c02f828d03c9) (w 0x4416784cd0122 0x17e00884cc8093 0xb3c04883a504ed 0x17c00c80490296))))))) (q (q (q (q (q (q (w 0xb3a034c31d0093 0x1a4024805f08ae 0x134090406980be 0x2443e286d704f2) (w 0xb3c034805f0daa 0x24c37840498092 0x16f41244069809a 0xfe04a8031007e)) (q (w 0x1cec20c82090911 0x67c27d40858236 0x12426d803b0f6a 0x24e01b82488077) (w 0x17c16784570075 0x7e40dd809a8077 0x44c048804b035a 0xee01d805f059e))) (q (q (w 0x136c04285bd0125 0x133404880490f6a 0xee167803b0022 0x12b402fc0f70c05) (w 0x4401d84cd0012 0x126c0f58078810b 0x118423a8087021e 0x13a402487fb010a)) (q (w 0x133400484ad001a 0x152203cc0110076 0x115c0a4800f064e 0x118401b85bd0dbe) (w 0x12b403c805f002a 0x3dc024800909b6 0x26008803b099a 0xc440704011842a)))) (q (q (q (w 0x91c05484ef002b 0x42c26684ad0b36 0x200c2a1820f0012 0xee004810b039a) (w 0x42c14d804f01cd 0x91c27740498012 0x242668007095a 0x42c0e6880300bf)) (q (w 0x1e1a01dc0090076 0x98406982a903f6 0x73440180090726 0x1e6004803b0216) (w 0x1e428a81370439 0x1fec004810b0076 0x14ec045403b8092 0x201c17086c68093))) (q (q (w 0x90426783e706ce 0x2203cc0090186 0x6f400440858b36 0x24e11e80088117) (w 0x22056c1690011 0x30c00440b18216 0x2f606280088177 0x22060c2270011)) (q (w 0x8a400440bf817e 0x31611680088187 0x22064c22b0011 0x8bc00440cb8482) (w 0x39e0df800881bf 0x22075c1650011 0x8fc00440ed8442 0x3e6219800881e3))))) (q (q (q (q (w 0x2207ec17d0011 0x68c004410b8336 0x44e18f8008821f 0x2208ac1cd0011) (w 0x1d9400441178b16 0x48628c80088237 0x22094c5370011 0x15dc0044131838e)) (q (w 0x4de0f780088267 0x220a1c6410011 0x84400441638b0e 0x5a610d800882cb) (w 0x220b6c1d30011 0x65c004416f849a 0x34e069800882fb 0x220c2c1ed0011))) (q (q (w 0xf9c00441898966 0x65e10e80088323 0x220cdc5030011 0x12c4004417782ee) (w 0x68e1838008833f 0x220d6c4e30011 0x13ac00441b588f2 0x6f613e80088377)) (q (w 0x220dfc2930011 0xcc00441c187a6 0x71e15480088067 0x220e6c2ad0011) (w 0x160c00441a18342 0x35606a8008839f 0x220c1c1830011 0xa9400441d38992)))) (q (q (q (w 0x7ae2b5800883d3 0x220f6c3390011 0x91c00441ef854e 0x36606c80088413) (w 0x22057c0af0011 0x1740044007800e 0x4600880228013 0x44c011c16b025d)) (q (w 0xec024405d8342 0x5e41ee84228093 0x6441b38295100e 0x532089c0bb0196) (w 0x3920a6c3e10836 0x5e601d816b8a86 0x5c29480a70131 0x12dc091825f04da))) (q (q (w 0x5340a7815502ae 0x13c137811f052a 0x6d41e2812f0182 0xec1c8811302f2) (w 0x64a04cc0eb0092 0x9d2053c3350182 0x4bc1228123829e 0x3ac29d8291036a)) (q (w 0x12404c80a709de 0x51a04cc03b0722 0x12417485010b92 0x8c426840a78132) (w 0x12b422680a9018a 0x5e405384ef099a 0x44c08a40998132 0xec02480991006)))))) (q (q (q (q (q (w 0x99c243829e8093 0x202440280bb095a 0xec266821f1006 0x12404c800d098a) (w 0xcc02782988077 0xee0b6803a8093 0xe4c0b2842102dd 0x14ec2a1827e8133)) (q (w 0x5aa04cc03b0132 0x29e01d80b10f8e 0x794078811f025d 0x3c605381a1018a) (w 0x2c401d87c7056a 0x17c0b883408227 0x8c407887fb0522 0x31401d80cb1006))) (q (q (w 0x83a02fc0990226 0x2bc2774099878a 0xa4425684cd0412 0x7940278476815f) (w 0x150c05780e4809f 0x108c04f8308815f 0x66c1e183db01d2 0x30c045872d025e)) (q (w 0x43c0be80c70196 0x384023803100e6 0x8a04fc2970152 0x11bc06940238116) (w 0x103c053809f01a7 0x13c01d805f015e 0x12b204fc0a70076 0x133410f84a702a2)))) (q (q (q (w 0x30a057c21f0642 0x32c0ba81670046 0x13a011c8030c76 0x27c05780230076) (w 0x9fa011c03b014e 0x8c3fd85430076 0x65c1ef80c2809f 0x13bc087817d0b92)) (q (w 0x2c407082090062 0x30a04fc10b0152 0x59c0cb812f0116 0x2c4018803502fa) (w 0x34c054809f01c2 0x13c011805f0076 0x1fec2a1803b0316 0x117425640358046))) (q (q (w 0x2024402832104ce 0x8c01a84cd043e 0xd61c9810a8047 0x42c024c0490045) (w 0x31a027c03b0726 0x2c4027816303d2 0x92027c0230076 0x12411240258642)) (q (w 0xec027810d09fa 0x6940e040498046 0x13c1c8804901ce 0x212011c0230076) (w 0xd3201dc0bd0162 0x13bc0d380050972 0x8940118183017a 0x60c01d840d0a72))))) (q (q (q (q (w 0x92c17640498046 0x2f401d804901ee 0x3ca01dc0230306 0x6e40e381af00ae) (w 0x1440bf81bd02fa 0x2c40b780350446 0x14e405b40358726 0x8c0c1803b006a)) (q (w 0xee02581ec806b 0x69c0db82650055 0x1caa015c023017a 0x12605e818304ca) (w 0xa7c16e826500cd 0x2f401d818309de 0x8c024802b099a 0xac07b80888057))) (q (q (w 0x1532015c023017a 0x71c2ce802b0306 0x1440de81b9059a 0xa74211403b8046) (w 0xf6c09783c30f46 0x5f40cb80c30116 0x66401d810b0096 0xac01a80230162)) (q (w 0xe44060853c8077 0x6540c18013034e 0xd4015803b0512 0x60c13b40498046) (w 0x8c01d80490792 0xd6c16982ba809f 0x1cec1c585af06b2 0xac413280bf08d6)))) (q (q (q (w 0x1f54133832108be 0x13bc02783410f66 0x12401580350306 0x8c03a80230076) (w 0xac0df80228057 0x3ac091812e8047 0x53c0ad811a8057 0xee07d8098806b)) (q (w 0xea024c2f10045 0xee0b480490eda 0x1240b4876d0131 0x64c1d787d0809f) (w 0x13c2a087a10abe 0x5a420e83e30712 0x584024803b0192 0x13e0b884cc8077))) (q (q (w 0x8a01dc03b01bd 0x8cc0588395019a 0x2c4206805181f6 0x9ec0ac81b680af) (w 0x1d1c23d405f80e2 0xbc4015805f0c76 0x3b402b808b026e 0x214015c03b0046)) (q (w 0x5ec08c813880af 0x17e011802b018a 0x17409d800f02b1 0xec045805f025e) (w 0xae015802300ae 0xac06083c500a1 0xc400b403b8162 0x12b4023807301c2)))))))) (q (q (q (q (q (q (w 0x4640ff827b02ba 0x146011802b0152 0x13bc266844d0959 0x14601580a900a2) (w 0x83a02bc0bb1005 0xf14024805d8012 0xac00685410182 0x36058803b00a2)) (q (w 0xe8410686e10149 0xc08380a102b2 0x51c020800b001e 0x14407b81990232) (w 0x1d6a001c00d0046 0x4e4062817b0262 0x76c1ca810f0162 0x2e0118003028a))) (q (q (w 0x7dc0fd863b0351 0x67401a800b030a 0xe540588139039a 0x8c00181db028a) (w 0x45c0cf809a8017 0x15a2006c1450242 0xbac02b820f008e 0xe840e583ab04be)) (q (w 0x67c0d1809b035a 0x1cc0d2800d0152 0x3e40908055067e 0x2c1c7818901ce) (w 0x8c001814503b6 0x3f400981588007 0x4bc025818101ea 0xadc001802301d6)))) (q (q (q (w 0x69a005c0030046 0x7641f2805d000a 0x1140458137036a 0x8c005812b03a6) (w 0x2e00181830a82 0xbc406080090131 0x2c0e98045056e 0xc0c180230a82)) (q (w 0xa0c001c003037e 0x32c401804e8013 0x70c064400b8462 0xfec004400b8016) (w 0x6cc0fe81de8013 0x1bd403e81e2801b 0xf43e4800d0f52 0x109c0c7400d8072))) (q (q (w 0x1f02007c003026a 0xc401e82c70f92 0xc206840f001e 0x3e00484fb095a) (w 0x9c400b8053051d 0x1cc198801f03aa 0x139416a82510912 0x13bc25f8263031a)) (q (w 0x4ac08483a906f6 0x4e00185bd0bd2 0xc401e82c709c9 0x24207840d0026) (w 0x12b400780030016 0x354401400f899a 0x24c004840f019e 0x2e00780f70016))))) (q (q (q (q (w 0x2405480150146 0x1d3a007c4ad0016 0x103c070831100de 0xc007849f0012) (w 0xc080800b0152 0x61c3d4400987f6 0x9aa005c3ff001a 0x36266800302be)) (q (w 0x17a2007c2f30005 0x103c244808303a2 0x3c071807300ee 0x2400684ad07fe) (w 0x12b400584ad05b2 0xb4164400b8006 0x4e2078124801f 0x3400183ff001e))) (q (q (w 0x5600584ad0012 0x54277837b0959 0xc43bd8012802b 0x240068003002a) (w 0x2600584ad07fe 0x1332005c4810005 0x71402d40098012 0x360a480970d5e)) (q (w 0x1e408a401389de 0xca412a835c802b 0x4c29684e50716 0x2400a849b0006) (w 0x3600680088027 0x34277802509ed 0x4ba006c013081e 0x37c08b813f015a)))) (q (q (q (w 0x12b2009c1f303f2 0x1004031400d801a 0xbc25582850516 0x5425f85e904c6) (w 0x110c12d8000802f 0x7ba000c0650172 0x427b8017015a 0x974082819d0152)) (q (w 0x14b427280e3004e 0xc3da800903ba 0x8e40f340018602 0x49c0b94017840a) (w 0x1fc0558441002e 0x13bc24d848101c2 0x103c00a852d09ca 0x1ed410780010006))) (q (q (w 0x34000855b0006 0x1ed41404001895a 0x6000840d0006 0x4c30283890b6d) (w 0x2a401980190fca 0x24071807301c2 0x82006c3f30002 0x24006803101b6)) (q (w 0xe54059400d8002 0x24000800d0032 0x240008019016a 0x400781f4801b) (w 0xc0a5800902be 0x240008033001a 0x10a000c1c9095a 0xfc2a8400984f6)))))) (q (q (q (q (q (w 0xe541db8084801b 0x170c02682cb0746 0x1b2007c00104f2 0xc3400e4013817e) (w 0x17c200ac0010006 0x94a00bc0fb06aa 0x5c39d85bd006e 0x139400a84ef0fde)) (q (w 0x4001808502c2 0x107a00ac0fb04fe 0x543678005058a 0x1607d80010006) (w 0x400280bd0035 0xabc00687ee800b 0x24436782f50e8e 0x3600280010006))) (q (q (w 0x2f420780090169 0x1420783230122 0x16000800d017a 0x400780690065) (w 0xb5c1c285948013 0x52c00480bd017e 0x400180050f6a 0x4009863e800b)) (q (w 0x1c000c00501ee 0x122411d84ee800b 0x1f6400384ad0a5a 0x5da004c0010006) (w 0x120407080730152 0xf400081890006 0x3600081890006 0x2e256800b09c9)))) (q (q (q (w 0x5da007c00100b1 0x4e00080bd0122 0x7cc09e87c501fd 0x9a200ac09501f2) (w 0x7ac07a853d0182 0x41c784930222 0x5c15e84cc802f 0x6600284ef0012)) (q (w 0xd540c580bd0be1 0x13bc2a087d70e56 0xc3da8019000a 0xd5415040198012) (w 0x6400980088037 0xecc39f84228027 0x3640cb81d70396 0x3e40f9813d0426))) (q (q (w 0x73c00281c10122 0x400c80e70012 0x5400440138026 0x26000801901ce) (w 0x241e884e9041d 0x624001801300aa 0x93a004c0010032 0x13bc266848905fe)) (q (w 0x4bc13c81408027 0x41c781290336 0x6240098002802b 0x2400a80010566) (w 0xb0c0964013800a 0x66001815f083e 0x4c18484ef099a 0x6240028541040e))))) (q (q (q (q (w 0x4e00080090566 0x113c19381530e41 0x76000859504f2 0x14277807b0405) (w 0x4c26683f9003a 0x400482b30312 0xc00e815f0912 0x13ba009c0130012)) (q (w 0x81c001801b000e 0x2415981890026 0x4400140098002 0x2a008c0810002) (w 0x3c27784cd0102 0x13ba005c4ad002a 0x1c26684fb0022 0x2c2a18001095a))) (q (q (w 0x41b681ba800f 0x400381cf0012 0x23401440078392 0x62005c0090002) (w 0x2c27780810402 0xc0af8061084a 0x23a005c4cd000e 0x1427780810a86)) (q (w 0x107a002c4cd0016 0x1c00187830f8e 0x12b4002800b0a86 0x622005c00d000b) (w 0x402a80030356 0x1f340998568801b 0x4002800b001a 0x7c408a4005800e)))) (q (q (q (w 0x129c05d836701ae 0x200c00184130196 0x1431d8007102a 0x1c00180dd041e) (w 0x1410f84cd080a 0x141fb821e8017 0x3740058055041e 0x160038003000a)) (q (w 0x1400e800f002d 0x4742de81a8800f 0xd1c0f0807301de 0x10940048003099a) (w 0x2f400383c50362 0x2e00387c7000a 0x182006c73b0011 0xc003815f0016))) (q (q (w 0x50c39d87c2800f 0x14004800701ee 0x2e0068004800f 0x2c266844b08e9) (w 0x2fc15c40038006 0x1f0c4008747057e 0x87c081800b00d6 0x14004800301ee)) (q (w 0x73c1c84003800e 0x1b7c04e868b0382 0x4bc0cf81a30292 0x7cc06880bd0416) (w 0x39c04380f902ee 0x2400080050006 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h56 h67 h69 h95 h126 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u60 (R u32 Z1401 32) 60),(R u63 Z3035 63),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z531,(R u98 Z1827 98),Z3929,Z531⟩,⟨(R u32 Z783 32),Z2170,(R (R Z4162 u56 56) u120 120),(R u32 Z783 32)⟩,⟨(R u82 Z1121 82),(R u63 Z2402 63),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z186,Z1478,(R u128 (R u126 Z3218 126) 128),Z186⟩,⟨Z613,(R (R Z1903 u69 69) u97 97),Z3965,Z613⟩,⟨(R (R Z826 u96 96) u112 112),(R u60 (R u48 Z2229 48) 60),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R u32 Z1187 32),(R (R Z2645 u119 119) u123 123),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u67 Z332 67),(R u126 Z1536 126),Z3325,(R u67 Z332 67)⟩,⟨Z648,(R Z1984 u167 167),Z4034,Z648⟩,⟨(R u67 Z953 67),(R Z2299 u173 173),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u126 Z2787 126),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z404,(R u98 Z1739 98),Z3895,Z404⟩,⟨(R Z748 u143 143),(R Z2089 u33 33),Z4108,(R Z748 u143 143)⟩,⟨Z1023,Z2362,Z1023,Z1023⟩,⟨(R Z1364 u155 155),(R (R Z2959 u123 123) u125 125),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1423,(R (R (R u60 Z3094 60) u64 64) u188 188),(R u67 (R u65 Z118 65) 67)⟩,⟨Z545,(R u98 Z1839 98),(R (R Z3936 u56 56) u120 120),Z545⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2196 u171 171),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1136,Z2488,Z1136,Z1136⟩⟩,⟨⟨Z287,(R (R Z1495 u95 95) u125 125),(R u63 Z3239 63),Z287⟩,⟨Z618,(R u98 Z1937 98),Z3975,Z618⟩,⟨(R u82 Z906 82),(R u60 (R u48 Z2240 48) 60),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z336,(R u63 (R u32 Z1562 32) 63),Z3495,Z336⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2009 u111 111) u119 119),Z4044,(R (R Z669 u69 69) u73 73)⟩,⟨(R u67 Z963 67),Z2320,(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u18 Z1299 18),(R u63 Z2820 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1769 u3 3) u33 33),Z3901,(R u1 Z423 1)⟩,⟨Z752,Z2102,Z4114,Z752⟩,⟨Z1058,(R u126 Z2374 126),Z1058,Z1058⟩,⟨Z1370,Z2965,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1445 u96 96) u124 124),(R u63 Z3137 63),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u67 Z555 67),Z1852,Z3949,(R u67 Z555 67)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2211,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1155 u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨Z300,Z1500,(R u63 Z3243 63),Z300⟩,⟨Z628,(R u98 Z1949 98),Z4017,Z628⟩,⟨Z917,Z2258,Z917,Z917⟩,⟨Z1235,Z2732,Z1235,Z1235⟩⟩,⟨⟨Z346,(R u63 Z1572 63),Z3641,Z346⟩,⟨Z706,(R u48 Z2016 48),Z4053,Z706⟩,⟨(R u82 Z998 82),(R (R Z2328 u111 111) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2826 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u67 Z1781 67),Z3912,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2116 u73 73) u97 97),Z4121,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u63 (R u48 Z2388 48) 63),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3015 u114 114) u124 124),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1455,(R u128 (R u126 Z3214 126) 128),(R u67 Z172 67)⟩,⟨(R Z561 u73 73),Z1886,Z3956,(R Z561 u73 73)⟩,⟨Z804,(R (R Z2222 u111 111) u123 123),Z804,Z804⟩,⟨(R (R Z1180 u95 95) u119 119),Z2600,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z314,(R u32 Z1512 32),(R (R (R u63 Z3247 63) u64 64) u191 191),Z314⟩,⟨Z633,Z1965,Z4024,Z633⟩,⟨(R u67 Z949 67),(R (R Z2275 u112 112) u124 124),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1262,(R (R Z2747 u119 119) u125 125),Z1262,Z1262⟩⟩,⟨⟨Z400,(R (R (R u32 Z1631 32) u64 64) u160 160),Z3756,Z400⟩,⟨Z722,(R (R Z2058 u112 112) u120 120),Z4060,Z722⟩,⟨(R u82 Z1009 82),(R u48 Z2333 48),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z2946,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z519,(R u67 Z1791 67),Z3919,Z519⟩,⟨Z778,(R u98 Z2152 98),Z4153,Z778⟩,⟨(R u82 Z1109 82),(R u63 Z2396 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u60 Z3025 60) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u60 Z1404 60),(R u63 Z3036 63),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z536 u3 3),(R u98 Z1828 98),Z3930,(R Z536 u3 3)⟩,⟨(R u48 Z784 48),(R Z2191 u171 171),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1126,(R (R (R u48 Z2458 48) u64 64) u176 176),Z1126,Z1126⟩⟩,⟨⟨(R u1 Z205 1),Z1479,(R u126 (R Z3228 u125 125) 126),(R u1 Z205 1)⟩,⟨Z614,(R u34 Z1906 34),Z3969,Z614⟩,⟨(R (R Z827 u96 96) u112 112),(R u48 Z2230 48),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R u32 Z1190 32),(R (R Z2646 u119 119) u123 123),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u67 Z333 67),(R u126 Z1546 126),Z3327,(R u67 Z333 67)⟩,⟨Z654,(R (R Z2005 u111 111) u119 119),Z4038,Z654⟩,⟨(R u67 Z960 67),(R Z2300 u173 173),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u126 Z2788 126),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z405,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3896,Z405⟩,⟨(R Z749 u143 143),Z2091,Z4109,(R Z749 u143 143)⟩,⟨Z1038,(R u126 Z2363 126),Z1038,Z1038⟩,⟨(R Z1366 u155 155),(R (R Z2960 u123 123) u125 125),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1428,(R (R (R u60 Z3096 60) u64 64) u188 188),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u67 Z546 67),(R u98 Z1840 98),Z3940,(R u67 Z546 67)⟩,⟨(R u32 Z789 32),Z2198,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1139,Z2499,Z1139,Z1139⟩⟩,⟨⟨Z288,(R (R Z1496 u95 95) u125 125),(R u63 Z3240 63),Z288⟩,⟨Z620,(R u98 Z1938 98),Z3976,Z620⟩,⟨(R u82 Z907 82),(R u48 Z2241 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z343 67),(R u63 (R u32 Z1563 32) 63),Z3560,(R u67 Z343 67)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2010 u111 111) u119 119),Z4045,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z965 u81 81),(R (R Z2323 u111 111) u125 125),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u82 Z1316 82),(R u63 Z2821 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z497,Z1777,Z3902,Z497⟩,⟨Z761,(R (R Z2112 u73 73) u97 97),Z4118,Z761⟩,⟨Z1064,(R u126 Z2375 126),Z1064,Z1064⟩,⟨Z1375,(R u60 Z2969 60),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1446 u96 96) u124 124),(R u63 Z3138 63),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u67 Z556 67),Z1866,Z3950,(R u67 Z556 67)⟩,⟨(R u48 Z795 48),(R (R Z2217 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1156,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1156,Z1156⟩⟩,⟨⟨Z308,(R u32 Z1501 32),(R u63 Z3244 63),Z308⟩,⟨Z630,Z1958,Z4018,Z630⟩,⟨Z926,(R (R Z2270 u112 112) u124 124),Z926,Z926⟩,⟨Z1239,Z2733,Z1239,Z1239⟩⟩,⟨⟨Z388,(R u63 Z1573 63),Z3642,Z388⟩,⟨Z715,(R u48 Z2020 48),Z4054,Z715⟩,⟨(R u82 Z1000 82),Z2329,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2912,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z512,(R u67 Z1782 67),Z3913,Z512⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2145 98),Z4127,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u63 (R u48 Z2390 48) 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u60 Z3019 60) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1457,(R u128 (R u126 Z3215 126) 128),(R u67 Z175 67)⟩,⟨Z607,Z1892,(R (R Z3957 u56 56) u120 120),Z607⟩,⟨Z805,Z2223,Z805,Z805⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2620 u179 179),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z315,Z1532,Z3317,Z315⟩,⟨Z634,(R Z1979 u167 167),Z4029,Z634⟩,⟨Z950,Z2276,Z950,Z950⟩,⟨Z1265,(R (R Z2748 u119 119) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z401,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3774,Z401⟩,⟨Z723,(R (R Z2063 u112 112) u120 120),(R (R Z4061 u56 56) u120 120),Z723⟩,⟨(R u82 Z1011 82),(R u48 Z2342 48),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),Z2947,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z522,(R u67 Z1792 67),Z3923,Z522⟩,⟨(R u32 Z780 32),(R u98 Z2154 98),(R (R Z4154 u56 56) u120 120),(R u32 Z780 32)⟩,⟨(R u82 Z1113 82),(R u63 Z2398 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1394,(R u63 Z3029 63),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u60 (R u32 Z1407 32) 60),(R u63 Z3037 63),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u67 Z543 67),(R u98 Z1836 98),Z3934,(R u67 Z543 67)⟩,⟨(R u32 Z785 32),(R Z2193 u171 171),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1129,(R (R (R u48 Z2459 48) u64 64) u176 176),Z1129,Z1129⟩⟩,⟨⟨(R u1 Z207 1),Z1481,(R u63 Z3237 63),(R u1 Z207 1)⟩,⟨Z616,(R u98 Z1932 98),Z3970,Z616⟩,⟨(R (R Z829 u96 96) u112 112),(R u60 Z2233 60),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨Z1211,Z2647,Z1211,Z1211⟩⟩,⟨⟨Z334,(R u63 (R u32 Z1557 32) 63),Z3424,Z334⟩,⟨Z660,(R Z2006 u111 111),Z4039,Z660⟩,⟨Z961,(R Z2302 u173 173),Z961,Z961⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2802 u114 114) u120 120),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z417 1),Z1746,Z3897,(R u1 Z417 1)⟩,⟨(R Z750 u143 143),Z2093,(R (R Z4110 u56 56) u120 120),(R Z750 u143 143)⟩,⟨Z1051,Z2364,Z1051,Z1051⟩,⟨(R Z1367 u155 155),(R (R Z2961 u123 123) u125 125),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1442 u96 96) u124 124),(R u63 Z3135 63),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u67 Z547 67),(R u98 Z1841 98),Z3943,(R u67 Z547 67)⟩,⟨(R u48 Z790 48),Z2200,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1153 u151 151),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z1153 u151 151),(R Z1153 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1497 u95 95) u125 125),(R u63 Z3241 63),(R (R Z296 u66 66) u69 69)⟩,⟨Z621,(R u98 Z1942 98),(R (R Z3977 u56 56) u120 120),Z621⟩,⟨(R u82 Z910 82),(R u60 (R u48 Z2242 48) 60),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2700,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z344 67),(R u63 Z1569 63),Z3613,(R u67 Z344 67)⟩,⟨Z701,Z2011,(R (R Z4046 u56 56) u120 120),Z701⟩,⟨(R u18 Z972 18),(R (R Z2325 u111 111) u125 125),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),(R u63 Z2823 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z498,(R u67 Z1779 67),Z3906,Z498⟩,⟨(R Z771 u95 95),(R (R Z2114 u73 73) u97 97),Z4119,(R Z771 u95 95)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2377 u112 112),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1381,(R u126 Z2997 126),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1447,(R u63 Z3139 63),(R u67 (R u65 Z130 65) 67)⟩,⟨Z557,Z1880,Z3951,Z557⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2219 u111 111) u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R u32 Z1502 32),(R u63 Z3245 63),Z309⟩,⟨Z631,Z1961,Z4022,Z631⟩,⟨Z935,(R (R Z2272 u112 112) u124 124),Z935,Z935⟩,⟨Z1248,Z2736,Z1248,Z1248⟩⟩,⟨⟨Z395,(R (R (R u32 Z1629 32) u64 64) u160 160),Z3651,Z395⟩,⟨Z720,Z2041,Z4055,Z720⟩,⟨(R u82 Z1007 82),(R u48 Z2330 48),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),(R Z2933 u185 185),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z515,Z1789,(R (R Z3914 u56 56) u120 120),Z515⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2148 98),Z4128,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u63 (R u48 Z2392 48) 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1391 u123 123),(R u63 (R u60 Z3023 60) 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨Z184,(R Z1470 u157 157),(R u128 (R u126 Z3216 126) 128),Z184⟩,⟨Z610,(R (R Z1900 u69 69) u97 97),Z3963,Z610⟩,⟨Z808,(R u48 Z2224 48),Z808,Z808⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z1182,Z1182⟩⟩,⟨⟨Z320,(R u126 Z1533 126),Z3318,Z320⟩,⟨Z638,(R Z1982 u167 167),(R (R Z4030 u56 56) u120 120),Z638⟩,⟨(R u67 Z951 67),Z2283,(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),Z1268,Z1268⟩⟩,⟨⟨Z402,(R u98 Z1735 98),Z3866,Z402⟩,⟨Z724,Z2064,Z4103,Z724⟩,⟨(R u82 Z1012 82),(R u48 Z2344 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,Z2948,Z1341,Z1341⟩⟩,⟨⟨Z524,(R u34 Z1800 34),Z3924,Z524⟩,⟨(R u48 Z781 48),(R u98 Z2157 98),Z4155,(R u48 Z781 48)⟩,⟨(R u82 Z1114 82),(R u63 Z2399 63),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u32 Z1395 32),(R u63 Z3030 63),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u60 (R u32 Z1413 32) 60),(R (R (R u60 Z3093 60) u64 64) u188 188),(R u67 (R u65 Z117 65) 67)⟩,⟨Z544,(R u98 Z1837 98),Z3935,Z544⟩,⟨(R u48 Z786 48),(R Z2195 u171 171),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨Z1135,(R (R (R u48 Z2460 48) u64 64) u176 176),Z1135,Z1135⟩⟩,⟨⟨(R u1 Z211 1),Z1490,(R u63 Z3238 63),(R u1 Z211 1)⟩,⟨Z617,(R u98 Z1936 98),Z3971,Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2236 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1214,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1214,Z1214⟩⟩,⟨⟨Z335,(R u63 (R u32 Z1560 32) 63),Z3488,Z335⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z2008 u111 111) u119 119),Z4040,(R (R Z666 u69 69) u73 73)⟩,⟨(R u67 Z962 67),Z2309,(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u18 Z1290 18),(R u63 Z2817 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1763,Z3900,(R u1 Z421 1)⟩,⟨Z751,Z2096,Z4111,Z751⟩,⟨Z1053,(R u126 Z2365 126),Z1053,Z1053⟩,⟨Z1369,(R (R Z2964 u123 123) u125 125),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1443 u96 96) u124 124),(R u63 Z3136 63),(R u67 (R u65 Z127 65) 67)⟩,⟨Z548,Z1850,Z3944,Z548⟩,⟨(R u32 Z791 32),Z2205,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R Z1154 u151 151),Z2525,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1499 u95 95) u125 125),(R u63 Z3242 63),(R (R Z298 u66 66) u69 69)⟩,⟨Z622,(R u98 Z1948 98),Z3978,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2253,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2726 u181 181),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z345 67),(R u63 Z1571 63),Z3632,(R u67 Z345 67)⟩,⟨Z704,(R u48 Z2013 48),Z4047,Z704⟩,⟨(R u82 Z997 82),(R (R Z2326 u111 111) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R u63 Z2824 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1780,Z3908,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2115 u73 73) u97 97),(R (R Z4120 u56 56) u120 120),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 (R u48 Z2385 48) 63),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1388 u95 95),(R u126 Z2998 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1454,(R u63 Z3140 63),(R u67 Z139 67)⟩,⟨(R u67 Z558 67),Z1881,Z3955,(R u67 Z558 67)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2221 u111 111) u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2594,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R u32 Z1503 32),(R u63 Z3246 63),Z310⟩,⟨Z632,Z1962,Z4023,Z632⟩,⟨Z948,(R (R Z2274 u112 112) u124 124),Z948,Z948⟩,⟨(R Z1260 u17 17),Z2745,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z399,(R (R (R u32 Z1630 32) u64 64) u160 160),Z3706,Z399⟩,⟨Z721,Z2044,Z4059,Z721⟩,⟨(R u82 Z1008 82),(R u48 Z2331 48),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),(R Z2938 u185 185),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z518,(R u67 Z1790 67),Z3918,Z518⟩,⟨Z777,(R u98 Z2151 98),(R (R Z4129 u56 56) u120 120),Z777⟩,⟨(R u82 Z1107 82),(R u63 Z2394 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u60 Z3024 60) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z185,(R Z1473 u157 157),(R u128 (R u126 Z3217 126) 128),Z185⟩,⟨Z612,(R (R Z1901 u69 69) u97 97),Z3964,Z612⟩,⟨Z814,(R u48 Z2228 48),Z814,Z814⟩,⟨(R u32 Z1184 32),(R (R Z2642 u119 119) u123 123),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u67 Z331 67),(R u126 Z1535 126),Z3319,(R u67 Z331 67)⟩,⟨Z647,(R Z1983 u167 167),Z4031,Z647⟩,⟨Z952,(R Z2297 u173 173),Z952,Z952⟩,⟨Z1274,(R (R Z2752 u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z403,(R u98 Z1736 98),Z3868,Z403⟩,⟨(R Z747 u143 143),Z2076,Z4104,(R Z747 u143 143)⟩,⟨Z1021,(R u126 Z2361 126),Z1021,Z1021⟩,⟨(R Z1363 u155 155),Z2958,(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z525,(R u98 Z1826 98),Z3928,Z525⟩,⟨Z782,(R u98 Z2160 98),(R (R Z4158 u56 56) u120 120),Z782⟩,⟨(R u82 Z1115 82),(R u63 Z2401 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R u63 Z3031 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
