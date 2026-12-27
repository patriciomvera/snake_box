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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 1433647) (lf 14832836821) (lf 3228003)) (node (lf 7674638256168252833928) (lf 101717107957927) (lf 6241869853) (lf 10603749406)) (node (lf 88521223397525) (lf 4228341807) (lf 4501501009324950700106) (lf 15435874368)) (node (lf 10773348927599370633250) (lf 1679437) (lf 8255332443) (lf 10773348927599370633250))) (node (node (lf 11342651529) (lf 3288719405) (lf 119311441748119) (lf 102264245534736)) (node (lf 47830836371475) (lf 66524279136297) (lf 6376087639) (lf 14362001443)) (node (lf 18144022421519) (lf 1876169) (lf 909415) (lf 15369617486)) (node (lf 11745435815) (lf 4058707078566841499718) (lf 1007711) (lf 11745435815))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 8120901705) (lf 102264782405656)) (node (lf 48930482233367) (lf 4501284810151336230954) (lf 106994141370980030466244642) (lf 128654538260526)) (node (lf 1318945) (lf 15503794375) (lf 134706483716307) (lf 133055537627226)) (node (lf 12416589993) (lf 663629) (lf 3326211) (lf 12416589993))) (node (node (lf 927837191354318991) (lf 12685058227) (lf 4501428942933745877066) (lf 10469507100)) (node (lf 50031738724379) (lf 35738221977629) (lf 4353927054535982596134) (lf 12482797626)) (node (lf 35736342700049) (lf 15638143177) (lf 8121147479) (lf 35736342700049)) (node (lf 128654538801323) (lf 133605092925651) (lf 3244349) (lf 128654538801323)))) (node (node (node (lf 1368201) (lf 4058562945784431820814) (lf 9003002018649834406036) (lf 3342709)) (node (lf 5570224147) (lf 828762948696850582) (lf 14832853205) (lf 10604027934)) (node (lf 103914386186389) (lf 4228243487) (lf 130307900137643) (lf 13825065027)) (node (lf 1482925) (lf 7315628109) (lf 8255135803) (lf 1482925))) (node (node (lf 1812062219) (lf 3288719377) (lf 972895731106496662) (lf 117657408552976)) (node (lf 100615985504407) (lf 66524816023577) (lf 6376054815) (lf 16241279011)) (node (lf 3468267126628559273998) (lf 125358554317000) (lf 7449960527) (lf 13825409102)) (node (lf 15503532199) (lf 114912858300615) (lf 974911) (lf 15503532199))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 119311374647496) (lf 117657945423896)) (node (lf 119309428072601) (lf 103916399648939) (lf 133056612303075) (lf 12214337590)) (node (lf 2214846493) (lf 15503909063) (lf 134156727894226) (lf 15705350250)) (node (lf 15637749897) (lf 114912858284177) (lf 3195173) (lf 15637749897))) (node (node (lf 114910844559503) (lf 12416622741) (lf 4501428942383386017818) (lf 119857237147676)) (node (lf 50029859659787) (lf 12685107381) (lf 127558852821190) (lf 12483076154)) (node (lf 88521357631641) (lf 1663051) (lf 7986896951) (lf 88521357631641)) (node (lf 4094009387) (lf 133055269994707) (lf 3227973) (lf 4094009387)))) (node (node (node (lf 1630351) (lf 97318524477583) (lf 65426915254295) (lf 3187075)) (node (lf 117110136348821) (lf 101167352037526) (lf 14832853149) (lf 133051511095326)) (node (lf 121506572181645) (lf 292768064398032928) (lf 129758144315562) (lf 1876035)) (node (lf 1368103) (lf 13758980237) (lf 2007229) (lf 1368103))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 118211594469526) (lf 126453501706256)) (node (lf 118209782161559) (lf 101717040857240) (lf 51683221241888) (lf 11677466670)) (node (lf 88521357582479) (lf 12027664488512367419458) (lf 7449731119) (lf 126458199326806)) (node (lf 15503646887) (lf 114363102445710) (lf 549504033107984446) (lf 15503646887))) (node (node (lf 13892722831) (lf 102266796671155) (lf 1794139) (lf 128653061865496)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 958565) (lf 119858981978166)) (node (lf 35736342749201) (lf 5973352521) (lf 2007157) (lf 1876088)) (node (lf 58827831877675) (lf 114912656949392) (lf 3162407) (lf 58827831877675))) (node (node (lf 114909770817677) (lf 9002857885867424759956) (lf 120410684874907) (lf 128653330300956)) (node (lf 120409073885339) (lf 12685058205) (lf 1908841) (lf 133053390143546)) (node (lf 88521290514584) (lf 99740291233316286277107722) (lf 113038991888536552793096246) (lf 88521290514584)) (node (lf 11611234445) (lf 5973385299) (lf 3211591) (lf 11611234445)))) (node (node (node (lf 891803995751956616) (lf 96768768655502) (lf 4353854988144777773078) (lf 85771570872336)) (node (lf 30238650343447) (lf 66524279136309) (lf 778331) (lf 12482723875)) (node (lf 8117414155484147122316) (lf 811075) (lf 15906726093) (lf 983107)) (node (lf 10846928735012546469922) (lf 15906611405) (lf 16443482301) (lf 10846928735012546469922))) (node (node (lf 112161730035853) (lf 97318457376912) (lf 8120901719) (lf 85772107743256)) (node (lf 14429905047) (lf 67624059232307) (lf 1859683) (lf 119858445107246)) (node (lf 87971601793174) (lf 127007486189767) (lf 67627817787475) (lf 14630559834)) (node (lf 3825606697) (lf 44535523123217) (lf 3227907) (lf 3825606697))) (node (node (lf 11745353871) (lf 4094107701) (lf 51133398212635) (lf 10469269532)) (node (lf 17044376608787) (lf 1548349) (lf 2007269) (lf 128655075131446)) (node (lf 2214830105) (lf 15638012103) (lf 16443416757) (lf 133056611369066)) (node (lf 129204361732267) (lf 50033618214931) (lf 3309867) (lf 129204361732267))) (node (node (lf 7674566190327676371080) (lf 4353710855362368127014) (lf 120410617757850) (lf 95668115193886)) (node (lf 119859250954395) (lf 4362592311) (lf 128108541542600) (lf 14362001472)) (node (lf 352291) (lf 129207314800843) (lf 545000433883217976) (lf 352291)) (node (lf 15906250925) (lf 14564368595) (lf 3342675) (lf 15906250925))))) (node (node (node (node (lf 1161964990027153418) (lf 26941189316623) (lf 16443449557) (lf 3309923)) (node (lf 1812111379) (lf 101717107957911) (lf 6241820701) (lf 113260301500446)) (node (lf 103914654638235) (lf 4228341791) (lf 4501501009324950700074) (lf 15704342592)) (node (lf 1417385) (lf 5436448843) (lf 8255332411) (lf 1417385))) (node (node (lf 13490135177) (lf 35737416622121) (lf 119311441649815) (lf 9664200720)) (node (lf 47832446984211) (lf 66524279136281) (lf 6376087631) (lf 14630469667)) (node (lf 34636696870935) (lf 1745101) (lf 909391) (lf 126457662455886)) (node (lf 127005338443943) (lf 4058707078566841499662) (lf 1007679) (lf 127005338443943))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 8120901657) (lf 10201071640)) (node (lf 3246879176145877778452) (lf 4501284810151336230938) (lf 133606435250403) (lf 133052584837166)) (node (lf 18144022470681) (lf 127008023109831) (lf 134706483716275) (lf 14630715482)) (node (lf 11879653513) (lf 663625) (lf 3350935) (lf 11879653513))) (node (node (lf 1187857) (lf 12148170901) (lf 3468402267056396386330) (lf 10469531676)) (node (lf 32437673615379) (lf 35738221912093) (lf 4353927054535982366758) (lf 113262180548666)) (node (lf 2214797329) (lf 14564270217) (lf 8121147447) (lf 2214797329)) (node (lf 128655344107691) (lf 133605361361107) (lf 3350935) (lf 128655344107691)))) (node (node (node (lf 1630345) (lf 4058562945234340462606) (lf 1761367) (lf 3252619)) (node (lf 3422773267) (lf 101167352135846) (lf 121510733455517) (lf 15369224222)) (node (lf 121506572230805) (lf 292768064666533936) (lf 129207851638955) (lf 14362001475)) (node (lf 1876141) (lf 14027432139) (lf 13946292525157864652858) (lf 1876141))) (node (node (lf 2885804043) (lf 4362477613) (lf 118761685926038) (lf 119856431841296)) (node (lf 118208171548823) (lf 101717107974297) (lf 6375989279) (lf 983075)) (node (lf 3468267126078467915790) (lf 1630279) (lf 7449960495) (lf 119861129461846)) (node (lf 12282355879) (lf 114363102478534) (lf 909407) (lf 12282355879))) (node (node (lf 43433863667727) (lf 133602945179827) (lf 119311374647448) (lf 119856968712216)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 1876069) (lf 12214362166)) (node (lf 18144022437905) (lf 1646665) (lf 134156727894194) (lf 16241279077)) (node (lf 8560118009301034123400) (lf 114912791199944) (lf 3260709) (lf 8560118009301034123400))) (node (node (lf 97316510998665) (lf 16443187381) (lf 121510733439179) (lf 10469810204)) (node (lf 50031738740763) (lf 103916399599773) (lf 127558852821158) (lf 15369453626)) (node (lf 88521357631633) (lf 50033081294923) (lf 7986798679) (lf 88521357631633)) (node (lf 4094009357) (lf 133055538430163) (lf 3293509) (lf 4094009357)))) (node (node (node (lf 1368215) (lf 792729753094504590) (lf 47834326425623) (lf 3219847)) (node (lf 116560313385109) (lf 100617260679318) (lf 14832803997) (lf 10604183582)) (node (lf 8117288054694580748428) (lf 581699) (lf 129207784521898) (lf 15435874371)) (node (lf 30239724216359) (lf 14832771277) (lf 1941725) (lf 30239724216359))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 1777753) (lf 128652524994576)) (node (lf 12282224791) (lf 101717040758936) (lf 51683221176352) (lf 11677491246)) (node (lf 87421577519247) (lf 12027736546106405347394) (lf 7449944145) (lf 128657222615126)) (node (lf 1035927981531660455) (lf 113813011087502) (lf 3162371) (lf 1035927981531660455))) (node (node (lf 96217938927759) (lf 133053122248883) (lf 67626206978131) (lf 133051108442136)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 1876195) (lf 12214640694)) (node (lf 2214846481) (lf 5436416009) (lf 13724904574675183108148) (lf 128658296356966)) (node (lf 58827831894059) (lf 1728595) (lf 3211559) (lf 58827831894059))) (node (node (lf 114910844559501) (lf 1499191) (lf 120960977617098) (lf 133051376877596)) (node (lf 120409073901723) (lf 12684992669) (lf 8121032807) (lf 12483231802)) (node (lf 88521290514576) (lf 120410416455883) (lf 66528440164409) (lf 88521290514576)) (node (lf 15906218155) (lf 7852433491) (lf 3342663) (lf 15906218155)))) (node (node (node (lf 1188989886728962057) (lf 96218677297294) (lf 4353854988144777674774) (lf 86871082516496)) (node (lf 47830836387863) (lf 35737953558569) (lf 778327) (lf 524323)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 15906726061) (lf 117661569302606)) (node (lf 10847144907794660253730) (lf 8707854109071898132620) (lf 134156258083004) (lf 10847144907794660253730))) (node (node (lf 1171471) (lf 97318323159184) (lf 5973401625) (lf 86871619387416)) (node (lf 963870386419859607) (lf 67624059232299) (lf 63229100089443) (lf 11677769774)) (node (lf 87971601793166) (lf 13893181639) (lf 4501537042520553046098) (lf 15369715802)) (node (lf 11879653543) (lf 663631) (lf 3252619) (lf 11879653543))) (node (node (lf 13892837519) (lf 7852204085) (lf 67626206978075) (lf 95667980976156)) (node (lf 17044376608779) (lf 35738222026805) (lf 1892455) (lf 133053121708086)) (node (lf 35736342732817) (lf 13490512009) (lf 1103514964915290292) (lf 15704457322)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 3326251) (lf 129205167038635))) (node (node (lf 7674638247921714299016) (lf 4353710855362368126998) (lf 1810525) (lf 100066161770526)) (node (lf 119859250970779) (lf 4362592303) (lf 128108541542568) (lf 14630469696)) (node (lf 417827) (lf 119860593524939) (lf 545000433077911608) (lf 417827)) (node (lf 15906349229) (lf 14832804051) (lf 3244381) (lf 15906349229))))) (node (node (node (node (lf 1171593) (lf 4058562945784431853606) (lf 14564368533) (lf 3342691)) (node (lf 1812127763) (lf 101717107859607) (lf 6241755165) (lf 117658348077086)) (node (lf 121506840682651) (lf 4228309039) (lf 4501501008774590709802) (lf 16241279040)) (node (lf 1482921) (lf 6241755211) (lf 8255266907) (lf 1482921))) (node (node (lf 92919001391241) (lf 35737416622097) (lf 118211661586583) (lf 9664225296)) (node (lf 47832447049751) (lf 66524816023605) (lf 6376087583) (lf 1876003)) (node (lf 3468267126628559306774) (lf 1876173) (lf 909359) (lf 128656685744206)) (node (lf 12282306727) (lf 4058707078566841466894) (lf 974959) (lf 12282306727))) (node (node (lf 25840603750411) (lf 92487031301390908245950482) (lf 119311441764505) (lf 10201096216)) (node (lf 3246879176145877778440) (lf 4501284810151336165402) (lf 128658297356515) (lf 11677925422)) (node (lf 18144022470673) (lf 14430101703) (lf 134706483585203) (lf 15436914790)) (node (lf 15637815465) (lf 663569) (lf 3211529) (lf 15637815465))) (node (node (lf 2951695242168969035784) (lf 16443154611) (lf 4501428942933745877018) (lf 113260167282716)) (node (lf 50029859659795) (lf 11658617006051033448476) (lf 4353927053985891008550) (lf 117660227125306)) (node (lf 4362346521) (lf 15638012041) (lf 7986896999) (lf 4362346521)) (node (lf 1417261) (lf 133605361377491) (lf 3178821) (lf 1417261)))) (node (node (node (lf 1237135) (lf 97318524510375) (lf 48934106587159) (lf 3342711)) (node (lf 99516339658901) (lf 101167352135830) (lf 14832853197) (lf 126454441230366)) (node (lf 103914386186381) (lf 292768064666533920) (lf 129758144512202) (lf 14630469699)) (node (lf 1876149) (lf 14832738507) (lf 2007277) (lf 1876149))) (node (node (lf 5033287691) (lf 4362477609) (lf 972895731106496662) (lf 9664503824)) (node (lf 12282175639) (lf 101717107875993) (lf 6241853521) (lf 100067235512366)) (node (lf 88521357615255) (lf 56630687899719) (lf 7449927759) (lf 14362124374)) (node (lf 127005875364007) (lf 936862535504150670) (lf 909375) (lf 127005875364007))) (node (node (lf 10671497359) (lf 133603213615283) (lf 119311374549144) (lf 15369175064)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 827491) (lf 113261912113206)) (node (lf 35736342749209) (lf 5436416071) (lf 134156727763122) (lf 16242221170)) (node (lf 1400875) (lf 114912791199888) (lf 3309861) (lf 1400875))) (node (node (lf 114908697043081) (lf 16443220149) (lf 121510733439131) (lf 15369207836)) (node (lf 102815008792731) (lf 12685107373) (lf 127558852591782) (lf 126456320278586)) (node (lf 88521357598865) (lf 58829979639883) (lf 7986798647) (lf 88521357598865)) (node (lf 11879686315) (lf 133055538446547) (lf 3342661) (lf 11879686315)))) (node (node (node (lf 1630359) (lf 96768768688294) (lf 65426780905495) (lf 3244411)) (node (lf 116560313417877) (lf 1515577) (lf 14832738461) (lf 11677319203)) (node (lf 8117414157133615939732) (lf 614467) (lf 1941613) (lf 15704342595)) (node (lf 56628003282983) (lf 15906513101) (lf 1941693) (lf 56628003282983))) (node (node (lf 112160656195725) (lf 97318457409704) (lf 5973401685) (lf 133050571571216)) (node (lf 14429708439) (lf 101716906541208) (lf 51682952740896) (lf 113261375242286)) (node (lf 720663361889681550) (lf 12027736550504451858498) (lf 7449747505) (lf 133055269191766)) (node (lf 1384489) (lf 1712209) (lf 3187075) (lf 1384489))) (node (node (lf 113810124972175) (lf 133053390684339) (lf 51133398278171) (lf 10201530392)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 1908965) (lf 15369420854)) (node (lf 4362346527) (lf 14027399367) (lf 16443662549) (lf 133056342933606)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 3326247) (lf 90068884532266470469812234))) (node (node (lf 114910844690577) (lf 65424767508519) (lf 120960977617050) (lf 10469965852)) (node (lf 102265185861787) (lf 851282596235411612) (lf 8121032777) (lf 548928)) (node (lf 88521156264080) (lf 129206509478091) (lf 545000433883349080) (lf 88521156264080)) (node (lf 12685025453) (lf 7852499029) (lf 3342667) (lf 12685025453)))) (node (node (node (lf 10268844169) (lf 1450033) (lf 4353854987594686316566) (lf 95667175669776)) (node (lf 47832447000599) (lf 35737953558553) (lf 778319) (lf 548899)) (node (lf 1302559) (lf 1679561) (lf 1067481769849749676) (lf 119860592590926)) (node (lf 10847144912192706764834) (lf 1695823) (lf 1007735) (lf 10847144912192706764834))) (node (node (lf 17043571204107) (lf 1466419) (lf 66526426882073) (lf 95667712540696)) (node (lf 1253401) (lf 67624059232283) (lf 106993846205060452603936802) (lf 15369355310)) (node (lf 87971601760398) (lf 127008023060679) (lf 4501537042520553046066) (lf 126458467762266)) (node (lf 12416524455) (lf 5436465169) (lf 3285391) (lf 12416524455))) (node (node (lf 13892968591) (lf 7852236853) (lf 67626072694811) (lf 100066027552796)) (node (lf 32437673631771) (lf 35738222026797) (lf 65427854647335) (lf 12214796342)) (node (lf 2214830097) (lf 14564335817) (lf 8121147507) (lf 16241328242)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3277107) (lf 129205167055019))) (node (node (lf 7674638256168252850316) (lf 4353710855362368028694) (lf 6241869909) (lf 102265185058846)) (node (lf 1286173) (lf 4362592287) (lf 128108407095464) (lf 827456)) (node (lf 811043) (lf 128656686547147) (lf 544999333566283832) (lf 811043)) (node (lf 15906218125) (lf 16443416787) (lf 3318163) (lf 15906218125))))) (node (node (node (node (lf 1237129) (lf 4058562945784431853582) (lf 16443482325) (lf 3309941)) (node (lf 3422740499) (lf 100617327796375) (lf 12839352759550854397980) (lf 119857371365406)) (node (lf 86322065875085) (lf 4228309023) (lf 130307900334283) (lf 983104)) (node (lf 1876137) (lf 6241787981) (lf 8255266875) (lf 1876137))) (node (node (lf 110511187435657) (lf 4362477615) (lf 118761685926086) (lf 113259361976336)) (node (lf 10671562903) (lf 66524816023593) (lf 6376054863) (lf 15704342563)) (node (lf 3468267126628559306766) (lf 1876181) (lf 7449960551) (lf 133054732320846)) (node (lf 127005875314855) (lf 4058707078016750108686) (lf 974943) (lf 127005875314855))) (node (node (lf 43432789794827) (lf 92487031319405306755432466) (lf 119311441666201) (lf 113259898847256)) (node (lf 119309428007061) (lf 4501284809600976371738) (lf 133056343867619) (lf 102266795671606)) (node (lf 35736342749213) (lf 15503843527) (lf 133605898215603) (lf 15704342629)) (node (lf 15637881001) (lf 114912858316945) (lf 3178789) (lf 15637881001))) (node (node (lf 88520417992845) (lf 12685090997) (lf 4501428942933745811482) (lf 117658213859356)) (node (lf 32437673615371) (lf 103916399665309) (lf 128108608643271) (lf 119859250413626)) (node (lf 4362346513) (lf 8560262142083443769480) (lf 7986896983) (lf 4362346513)) (node (lf 3288703019) (lf 119861130461395) (lf 3195205) (lf 3288703019)))) (node (node (node (lf 1368207) (lf 97318524510351) (lf 48934106488855) (lf 3162491)) (node (lf 117108525703317) (lf 828762948696850582) (lf 121510733389981) (lf 128653464518686)) (node (lf 121506572230797) (lf 292768064666468384) (lf 129758144512170) (lf 827459)) (node (lf 125356406571176) (lf 15906480331) (lf 2007261) (lf 125356406571176))) (node (node (lf 2885902347) (lf 4362477585) (lf 118761685827734) (lf 15369109520)) (node (lf 14429659287) (lf 101717040857256) (lf 51683221241936) (lf 102266258800686)) (node (lf 88521357615247) (lf 56630687948871) (lf 7449927727) (lf 15369683030)) (node (lf 15503581351) (lf 114363102478478) (lf 778303) (lf 15503581351))) (node (node (lf 11745239183) (lf 133603213631667) (lf 119311240331416) (lf 126454038577176)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 860261) (lf 117659958689846)) (node (lf 2214846489) (lf 5973286983) (lf 133605831098546) (lf 983141)) (node (lf 32438747504683) (lf 114912791167120) (lf 3326245) (lf 32438747504683))) (node (node (lf 97317584773261) (lf 16443154581) (lf 121510733373595) (lf 126454307012636)) (node (lf 120407194837147) (lf 12685107357) (lf 127008761233574) (lf 128655343566906)) (node (lf 88521223381137) (lf 50033081278475) (lf 7986667575) (lf 88521223381137)) (node (lf 12684992683) (lf 1744981) (lf 3162439) (lf 12684992683)))) (node (node (node (lf 1630375) (lf 96768768688270) (lf 4353854988144777773126) (lf 83572547584016)) (node (lf 1237015) (lf 35737953558581) (lf 995415378645057692) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 680003) (lf 7315742765) (lf 16241279043)) (node (lf 56628540203047) (lf 14027432077) (lf 1810621) (lf 56628540203047))) (node (node (lf 112161729937549) (lf 97318457409680) (lf 5973401673) (lf 9664659472)) (node (lf 118209782210711) (lf 1531963) (lf 50583441113120) (lf 117659421818926)) (node (lf 720663361889681550) (lf 118211393167559) (lf 1990771) (lf 14362280022)) (node (lf 3825541159) (lf 5436465229) (lf 3219847) (lf 3825541159))) (node (node (lf 113811198713999) (lf 3825639475) (lf 67626206978123) (lf 86871887822876)) (node (lf 1269787) (lf 102816283967642) (lf 1941733) (lf 126456051843126)) (node (lf 35736342732825) (lf 14564270279) (lf 16443662517) (lf 15436021862)) (node (lf 102816082665643) (lf 63228026216531) (lf 3162411) (lf 102816082665643))) (node (node (lf 6493974569610265067656) (lf 65424767508503) (lf 120960977551514) (lf 10603487262)) (node (lf 119857371906203) (lf 4362592315) (lf 128108608430249) (lf 13825065024)) (node (lf 319523) (lf 129207314784459) (lf 545000433883349048) (lf 319523)) (node (lf 11879686285) (lf 6241820693) (lf 3162451) (lf 11879686285)))) (node (node (node (lf 13490069641) (lf 35737416622125) (lf 119311441748167) (lf 100065222246416)) (node (lf 30238650327059) (lf 66524816023607) (lf 778271) (lf 13825064995)) (node (lf 18144022454295) (lf 1745097) (lf 909419) (lf 13825253454)) (node (lf 100617059377319) (lf 44535523106831) (lf 1007727) (lf 100617059377319))) (node (node (lf 25840603766799) (lf 63225610018867) (lf 8120901717) (lf 100065759117336)) (node (lf 31338296188951) (lf 67623924883483) (lf 106994141352965631956762658) (lf 126455514972206)) (node (lf 87421510402190) (lf 14430052551) (lf 4501537041969656250418) (lf 128657491050586)) (node (lf 15637749927) (lf 5436465169) (lf 3293443) (lf 15637749927))) (node (node (lf 113811198828687) (lf 12416622771) (lf 67626072629275) (lf 102265050841116)) (node (lf 50029859676187) (lf 35738222026781) (lf 4353927054535982596166) (lf 12482773050)) (node (lf 4362346525) (lf 15638077641) (lf 8121147495) (lf 4362346525)) (node (lf 102266259734699) (lf 120410953392339) (lf 3309875) (lf 102266259734699))) (node (node (lf 7674638256168252850312) (lf 4353710854812276670486) (lf 6241869901) (lf 10603724830)) (node (lf 51131384569883) (lf 4228341815) (lf 1925227) (lf 1876032)) (node (lf 368681) (lf 128657491853515) (lf 8255332459) (lf 368681)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3162467) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac23afc3e5084d 0x188a3b0c229045e 0x1d863b0861d044e 0xe823b1c5230741) (w 0xeec2918765893a 0x148429187228ecf 0x1dae1ae83288ed3 0x1db61d983b106ea)) (q (w 0x1dbe1d98355075d 0xcdc3b8c0af085d 0x109a3b9c3750652 0x12e42a084df0656) (w 0x190c37c87730a1a 0x15542c684d90e06 0x1dde2af84de8eeb 0x1de629085250d7d))) (q (q (w 0x13923bdc2250621 0x1b142b6877d832e 0x193a3bfc7570dba 0x3ac09247818886) (w 0x12640aa82fd0f07 0x1e163a186930de6 0x15c3c3c3c7075d 0x1e063c087568f13)) (q (w 0xc423c5c0d705a5 0x55414e878d845e 0x1a4c32a863705f2 0xa7c3c6478f8dba) (w 0x18fc30b815505fa 0x1e463c784430c76 0x1e4e2af829f0aed 0x2d41d883c90f21)))) (q (q (q (w 0x1dcc19480b9001a 0x10bc2a0850d06ea 0x13642198345084e 0x113a3c8c5550b1a) (w 0x1504213879586ba 0x15542c6850d0756 0x1e6626184e88f2f 0xec43cdc00d085d)) (q (w 0x1e7e1af83610f3b 0x10c22bec2a90af9 0x111c19447a1815e 0x14341ba87730f47) (w 0x163426c87a10a82 0x157c2ba47738aaa 0x1e9e32787a589e6 0x1ea617d82f90d59))) (q (q (w 0x5943d5c2a90621 0x1ea43b0878f0f4e 0x1eb614f85788f4f 0x16c00782930f4d) (w 0x1db4210805d00a2 0x12d23d3c55109b2 0x15f23d7c155093e 0x1ebc346863b09e6)) (q (w 0xd9c1da83c90f1e 0x10bc00380b9016a 0x1e442a885450f4e 0xdd4194879f09d2) (w 0x1dcc3cb84d90aaa 0x10c4006876c8afb 0x13642be876d884e 0x16242d8457d8aaa))))) (q (q (q (q (w 0x1e4617e81288f1f 0x13642be85410ed9 0xf14318457d8aaa 0x1e5e1e2861a8edb) (w 0x15f23bfc7790efd 0x77435b457d868a 0x1e9e3678251032e 0xd7c3d8c00f0761)) (q (w 0x1ece19c84ef09d2 0xf9a3dac5210b61 0x15f428683790aaa 0xa7c13c47b78b1a) (w 0x1b3c3d387b985f2 0x1e3a3d3c55f047a 0x93c37287bb85ee 0x1cc42af85210f4e))) (q (q (w 0x12643db854f0f66 0xde41ba872b0652 0x155426c850d0a1e 0x16342be87370aae) (w 0x1ede0c884e08f4f 0x157c2bb82950516 0xeca3dec52109e6 0x1f0628587bf801a)) (q (w 0x11ca3dec4b90f79 0x1ef436747c386f2 0x150c39884f30f26 0x15f439b87a70986) (w 0x10cc3d2457d8aa2 0x644271832b085e 0x1484279855f0526 0xec0b287908f27)))) (q (q (q (w 0x2dc1d986510d1e 0x1e4c04b84250162 0x69c1af84fc8f27 0xd0c27784e90756) (w 0x154426c87930ea6 0x6fc27e47938eb6 0x13a41d5835f0f4f 0x15da3dec34309de)) (q (w 0x1e4c36c829f0ac6 0x1d6c27985510a9e 0x136439987bd0ea6 0x1b623c9c57d0932) (w 0xa7c21586510162 0x1e942bb84330886 0x15143e2c55f09e6 0x1d4c3ad85510f26))) (q (q (w 0x15f426c87330f7a 0x1ef61f284728f27 0x1ccc2c787930e7e 0xe2c3b547938afa) (w 0x343e4c3b10f8f 0x1d4a3e5c4270862 0x13643e583430f8a 0x1ccc3ad85550aa2)) (q (w 0x1d4a3e2c7930afa 0x10bc27784330f4a 0xe2c1d8800d001e 0x1f141f2834506fe) (w 0x1ccc3ad85510f26 0x1ebc34747938afa 0xd7422780ab0f8b 0x10cc3e583ab076a)))))) (q (q (q (q (q (w 0x15041a184270862 0x15f43998793098a 0x12d22bec55509b2 0xf24194479382ce) (w 0x18cc3e6c3c70f97 0x13641d583b50f26 0x1f463c986328f9f 0xed41aa8329078e)) (q (w 0x1f4e24d843909b2 0x49c20b845d0b61 0x18cc02a87c488bb 0x1f1624d84390f26) (w 0x149417d815508b9 0x15c02a86c10d1e 0xec3e283c50c66 0x1f3c19587d3075e))) (q (q (w 0x15542c784730e7e 0x126c3ad84390ac2 0xd1c3a9445d8afa 0x1d6c21c85510f4a) (w 0xf143c947c58afa 0x1f4e02886330f27 0xe2c19483c90fa1 0x13643e983b1076a)) (q (w 0x155422e87c50fa3 0x15f424d875b0872 0x1f163e887ce88bb 0x1f143e7c32b082d) (w 0xf4c24d84390ac2 0x15f42aa875b08ba 0x1e943d686d688bb 0x1bca3e2c5610872)))) (q (q (q (w 0x15b417c81dd0f1e 0x1d0c36e877f0a42 0xa4c24d87c50eae 0x12e42a085430f86) (w 0xca41ba85110a1a 0xd1c19d8017002a 0x163c2a884d90656 0x1f2a3bfc58d0aaa)) (q (w 0x1441d983b106ea 0x1eee29087ba8f1f 0x5fc0f5801b00c9 0xc44187825905ca) (w 0x16ec2e285e1045e 0xc6c2f385e90b6e 0x10ec21a847f0902 0x1eec38c84b50966))) (q (q (w 0x15ac24d8167078a 0x77410d401b8e9e 0x1b740bfc1ab00cb 0x7ae17d82f90d8a) (w 0x6a172c1970409 0x126c3dd86f303d6 0x73416a401b8ad6 0xbf4093820701ae)) (q (w 0x16c02e86930d8a 0x1eec379801b0076 0xdd43a183290696 0x126c2b5852106f2) (w 0x81a00dc22f02ce 0x3c14986c50f52 0x1f042a1803b00ba 0x144428683b3039a))))) (q (q (q (q (w 0x148431b822f0036 0x1dfc3c785910eae 0x155422e858d0afa 0x6ac148401b89b2) (w 0x12d22dbc0ad03d7 0x15443d245bb876a 0x12d22f0c4390b8b 0x10e424d85e10eda)) (q (w 0x150428645e182ce 0x1e3c2f047bb88e6 0x178626c85550efe 0x15d23e0c24f05a1) (w 0x1784318843909e6 0x1e3c2a8801b0ac2 0x155422e857d0efe 0x1ecc27e401b89b2))) (q (q (w 0x130c27484ef037e 0x117426c877f0036 0x89c188401b8afa 0x15f619583b088bb) (w 0x19f22f0c4390af1 0xec23bfc67903ba 0x10e43d2478f8792 0x1f1604b828c8f67)) (q (w 0x10e42a887a50e01 0x15d23e5c01b0e0e 0xce427487d189e2 0x15442b084390f96) (w 0x14341ba83290e0e 0x155400d87030b1a 0x58c25a47cb89b2 0x110c3d247d3878a)))) (q (q (q (w 0x1dcc27486430e02 0x1f2c37c83370f3e 0x136428683750652 0x1c1c2aa858d0aa2) (w 0x1ac23b9c01b0e06 0x110c3ba479f8602 0x157c2e284330872 0x130c380852109e6)) (q (w 0x6c38187070ee6 0x1b24183867e8037 0x10ac05880ab0ee7 0x10e422186f90c86) (w 0x1dc432147758866 0x10cc21c84430df2 0x16142c386e68f97 0xbdc17c86c68fab))) (q (q (w 0x157c2b087308faf 0x126424d872a8fb3 0x1d5c2b587368fb7 0x3ac09347dd8fb2) (w 0x1ada3f0c1550fbf 0x1b723f1c6c50ac2 0x1b3a3f2c5610ade 0x1f9e3f287370ac6)) (q (w 0x1b5a3e4c7c90765 0x1d5a3f4c55f0ac6 0x1fa63f486dd0ada 0x69c27681c70515) (w 0x126424f86868fd7 0x1fbe0e982068fdb 0x1aba3f8c6790cfa 0x12d23f9c2fb05ee))))))) (q (q (q (q (q (q (w 0x1fd637286f30872 0x192424081690ccd 0x12cc21c84430e56 0x13b23fbc141096a) (w 0x2dc09f47f9835e 0x1ff611382048ff7 0x1ffe1aa835d085d 0x157c400c4f30af5)) (q (w 0x53c04c81289007 0x97c1284805860e 0x20261fc87c6900f 0x1b7a405c1ad09d5) (w 0x2ac09e480d85de 0x1adc0558138901f 0x17c09d48118cf2 0x1ab402f86cc9027))) (q (q (w 0x205e15680ca902b 0x19f240cc2f7061d 0xd0c1d5481b85fe 0x12341b98476903b) (w 0x1e8e22287a2903f 0x1ada410c49b0df1 0x126439d48238936 0x1ca42b186cc904b)) (q (w 0xbdc181867e904f 0x1be42b786c89053 0x1b3c14f87369057 0x6b4149482d8df2) (w 0x20c62468328905f 0x20ce36784390db9 0x85a41ac5250411 0x16f42ee483780be)))) (q (q (q (w 0x63a2dec5cb048e 0x179418d45cb8e5e 0x1b942b086f28bbb 0x1a142b086929073) (w 0x19ec2b186929077 0x20fe2918682907b 0x170e0c085c30b9d 0x152a2e7c2f90cf5)) (q (w 0x210e269884189b2 0x1b92422c0f3027d 0x77410a48478936 0x212e18286b09093) (w 0x213637b86c900be 0x213417d82f91029 0x21360ee8510902b 0x1c12427c05f027d))) (q (q (w 0x1c1a428c7070aba 0x1c12429c6c90ac6 0x143a42ac6f90ace 0xd0c1d848578986) (w 0x216e19b83b090b3 0x1f5437785890e7d 0x19e418186ae90bb 0xc24180867c90bf)) (q (w 0x12ac33c485f90be 0x147c34748618d6a 0x21960d684ec90c7 0x1cf2433c1ad0435) (w 0x19ba434c75507ae 0x1bc2435c6ed05be 0x1bda436c67305be 0x19e2437c6b10a62))))) (q (q (q (q (w 0x1ac2438c67f05f6 0x21c643882fd0612 0x21ce24d849f0d09 0x1a3a43ac49f0d19) (w 0x127c43bc6910976 0x21ee131809490f3 0x152243ec49f0d15 0x82243fc4d309b2)) (q (w 0x159439a48818612 0x37433748838ad6 0xf42442c6ed0d1a 0xec41d9835d0716) (w 0x149428f86c0910f 0x1adc21c86c49113 0x7bc0fd85109117 0xc7c19183d083f7))) (q (q (w 0x223e1a383b0911b 0xac615981850561 0xb0a159c43d0af1 0x5a409c48918486) (w 0xaba44ac0ab1127 0x1cf244bc1830312 0x15e244cc6d1032e 0x8f4168489b8886)) (q (w 0x227e1a283b2913b 0xec2450c1c706cd 0x99c16948a3876a 0x18442d948a584be) (w 0x60400185c7114f 0x3cc026862a9153 0x22b611282069157 0x16ce2da85b30005)))) (q (q (q (w 0xec22dac2a31135 0xa8c13e489b802a 0x22c60f681e2915f 0xc32459c21d061d) (w 0x87418848b585b2 0x195245cc219116f 0x141245dc29d053e 0x74c36248bd8976)) (q (w 0xa7c35848bf8de6 0x127439348c18d5a 0x231624e86cc9187 0x11d2463c49d0e51) (w 0x127438e48c981e6 0x90c16348cb8932 0x82a466c5af0b42 0xa7432448cf832e))) (q (q (w 0x134c26348d19042 0x234e02d813c898f 0x1c6a46ac3790765 0x1f6c1bc88d78936) (w 0x65c10448d9893a 0x237614f831091b7 0x237e24e849f0d05 0x86a470c7ed06f2)) (q (w 0x862471c191039a 0xb7c18648e5802e 0x23a60ee821691cf 0x18ea475c1cd1199) (w 0x8a410248ed893e 0x23c614f867e91df 0x14fa479c49f0cf5 0x8a410348f58486)))))) (q (q (q (q (q (w 0x20c6244883091ef 0x127446b48f988e6 0x23ee201855a91af 0x23f6151809904f5) (w 0x1a3a47fc49f0cf1 0x7d410b4901893e 0x6ec10b490383de 0x145628a8500920b)) (q (w 0xfa2483c3d30a7d 0xf240ba490987fa 0x12de1e284b69217 0x24362d785ab040d) (w 0x5d2487c2d9061d 0x16c462491180aa 0x245602d88ca9227 0xa7c48bc49d0ded))) (q (q (w 0x18442fb4919918e 0xde423c45f78bca 0x2476278857a9237 0x15ea48fc5af0f19) (w 0x15442bb4921887a 0x249602d83b29247 0x4fa493c2a30e0d 0x10ba494c05b0026)) (q (w 0x11c409f492b866e 0x24be1a183b2925b 0x10c2498c4f30aed 0x24d60098933802e) (w 0x10ac49bc4010651 0xeba49cc3930ffe 0x5c1d6493b80be 0x16c37b493d801e)))) (q (q (q (w 0x250600b842e927f 0x10aa4a1c0170765 0x62411d494586ae 0x2026404842e928f) (w 0xa5415182910d91 0x252e1a284309293 0x20824a6c4990df5 0x245c4a684711296)) (q (w 0x253e2778700929b 0x253424f813f0cfd 0x254645e8700929b 0xe7424f893f0cfd) (w 0x60c15a494d929a 0x245e4a6891692a7 0xeca4a6c38d08e9 0x127c37b867f127e))) (q (q (w 0xca248bc917093a 0x441d7495587f6 0x8e40c1823692af 0x12741a286f6846f) (w 0x19fa11cc821122e 0x8e611c849f016a 0x138a48bc19709c1 0x20824acc5ab0b4e)) (q (w 0x17c1d942398472 0x256e2a885789043 0x229c2f2495d8a9a 0x245a453c31b0006) (w 0x12e42a5491789e6 0x2586127829292bf 0x258e0c882950515 0xb5a4b2c2290411))))) (q (q (q (q (w 0x128435c4967849e 0x134c26249698d6e 0x25ae24e8724898b 0x12d24b6c49d0d69) (w 0xf94215496f878a 0x12341bb847692e3 0x25d63d1877092e7 0xf8c23a84070a91)) (q (w 0x25e616f881892ef 0xeaa4bdc5a30619 0x2514218497d86f2 0x25fe01f861e928b) (w 0x16f40c049818d5a 0x260e2d081248b7b 0x16d24a6c94d08f1 0x26c09245b58ac6))) (q (q (w 0x93c2a749858952 0x26262ae85b0930f 0x262e1af835509d9 0x156a4c6c37d08e5) (w 0xb4a4c7c2650a8a 0x15442ba499181e6 0x148c1dd83a29327 0x3ac1818124932b)) (q (w 0x26660758466932f 0xf561ec83d5114d 0x49a1ecc36d0a09 0x374092499b8082) (w 0x110c2bd499d8606 0xdea4d0c4f3133f 0x10c24d1c32907be 0x241410d49a58686)))) (q (q (q (w 0x255e4ab83aa920b 0x18f44d3c2a90af5 0x26ae2af85b09353 0xdd44d6c5190a19) (w 0x157c4d386b0935f 0x5b409e49b189e6 0x18724dac0551367 0x26d23c9c6b10f26)) (q (w 0xdcc3c349b5814e 0x26e6127854a936f 0x106a4ddc0ef0275 0x10409449bd813a) (w 0x2706052841a937f 0x4924e1c4810961 0x12c24e2c307014a 0xef425a49c78886))) (q (q (w 0x272e23d84b09393 0x106a4e6c14f0c79 0xbbc32d49cf865e 0xa424e9c48113a3) (w 0xc6a4eac1a5055a 0x33c31e45ed8bda 0x13aa05fc0bf0282 0x15224ebc4e9002e)) (q (w 0x276e26189d98aaa 0x1de44eec4f30eed 0xa8c2bd49df8d7e 0x278e0a0813893c3) (w 0x14b426fc4f309bd 0x15542a484b913cb 0x1b124f3c56b065e 0x5421549e98abe)))))))) (q (q (q (q (q (q (q (w 0x59425849eb884e 0x27be1da84ae93db 0x27c64a583450f7d 0xcac35680b90861) (w 0x1b1440189e50546 0x10cc22286b50c7a 0x27a64f489eb13e2 0xecc4f9c32b0eed)) (q (w 0x13cc4ab83d100a2 0x27d44f386b493eb 0x1adc3bc83230d8a 0x15542a484b913d2) (w 0x141c4ec49e78d7e 0x57c25849e793ce 0x180c26089de93d3 0x17ac1d885fd0656))) (q (q (w 0xf0430e831b00a2 0x1acc1da83c3078a 0x279a301c6bb0d2a 0x4c146469593b6) (w 0x1ab24f3c28b13b7 0x27d642f8307049e 0xca24fbc3bb095d 0x1af434a89f98a32)) (q (w 0x27ee07584648d2b 0x27f621780170521 0x2fa4ffc32f082d 0x106425a8295012e) (w 0x255c1da80bf8af6 0x1adc44589ff0d6a 0xca41f083ff07f2 0x1b142af84f30a32)))) (q (q (q (w 0x1afc34a83d30d7a 0x27fc35a4a018932 0x180c05f4a0392ae 0x222c27989ff0d6a) (w 0xf4c27f85370d8a 0xfe41ff83ef0932 0xca41f086b70ad6 0x1afc34a86bd071e)) (q (w 0x126c20b40bf9402 0xe544458a028c07 0xca42b5849b071e 0x1ae41f283e30d6e) (w 0x1a541e986bd017e 0x18442f240bf8d7e 0x105a2f2c31b0bfe 0x7041484a01887a))) (q (q (w 0x281644584b09407 0x4f2503c0150525 0x18740558a09809a 0x5940b386790c7a) (w 0x13aa505c14102aa 0x17a418d4a0d834e 0x283e35e89f88bd3 0x1f3e0df87cf09dd)) (q (w 0x13f2508c34709dd 0x1f8c44589d70f9e 0x1af450783e10d6e 0x2fc261869507a6) (w 0x1e9c27747cf8932 0x222c30147a789d2 0x1ae41f286b70fc6 0xcac34a83d30f9e))))) (q (q (q (q (w 0x1af405f84c30f4e 0x1a563d884ee817f 0x19e23e7c1250cf1 0x3ac16349cd939a) (w 0x284e00e8078941f 0x113a50ac7790b61 0x285e21384310162 0x11ca2f5c5eb0635)) (q (w 0x264c2a44a1986ee 0x1afc279855f0972 0x277c19587a09327 0x27ac219844f1326) (w 0x55c1864a1b8d8a 0x287e1bb88f8943b 0xdd44ab83c70f25 0x264e4c989de9443))) (q (q (w 0x222c51086b5065e 0x25a435b86c50d7e 0xca450d86bd143e 0x2d450449698d7a) (w 0x287e02083a29437 0x3ac06f89d10d5d 0x17de2fb831a93a3 0x2662510c32f0ecd)) (q (w 0xcbc4ef49998b12 0x27962af89e49447 0x10224fac9f50cf1 0x16241614a25811e) (w 0x1fcc12787a88587 0x4e4006813a944f 0x4f2515c0ed1453 0x12c2516c05b0166)))) (q (q (q (w 0x29c4694a2f82aa 0x28ce51186be9463 0x2682517ca2f0d61 0x19e44da863d0552) (w 0x1e4c358855f145e 0x26c431e4a2f8d7e 0x1204204865b011e 0x28cc35a8a2f08f6)) (q (w 0x1afc2a484b91116 0x26c635b86c512d2 0x26c251ac37b0a19 0xb0a4d8c9690aaa) (w 0x274c33c86af13a2 0x289c35a8a2f136a 0x1ac416c87931466 0x12e411e859b089a))) (q (q (w 0x100c20085490a9a 0x2fc35b89b10866 0x27aa161c6c512d2 0xcac4ef47938806) (w 0x12e436282c3084e 0x26c64b485550a92 0x26c421987a31351 0x1af416186b109e6)) (q (w 0x1b142af89690646 0x57c25a42c38d7e 0x1ad408483bb0cb6 0x11d43e1859b0d62) (w 0x222c05f84890812 0x26a64b482c30d72 0x26c643880f30fe5 0x26a64b485551351)))))) (q (q (q (q (q (w 0x1f0c25c8a230d69 0x26a420184010a92 0x1b144b486bf0d6e 0x4924d4c2c30d72) (w 0x2d433c89f5029e 0x277c1958431012e 0x1e8c23a863d01ae 0xc8c35e89eb0802)) (q (w 0xb0c35c89a90d8a 0x152425c854d12d2 0x27461bc89f08587 0xb0a4e9c40113d5) (w 0xb0e4b489a90f26 0x208c24c89d10d71 0xeca161c2c312da 0x222c3e847938a16))) (q (q (w 0x27ac36287e313ae 0x1f462a484030aa2 0x1f424b4c343084d 0x1d9a3e8c2c30986) (w 0x1af43d389a98656 0x1f4419483750d6a 0x130c28683690d7a 0xc3205fc0bf0586)) (q (w 0xcac1d242c38552 0x274614e83108fa3 0x14722adc4d90ab5 0x135427d451d89ae) (w 0x13e626a84f889f7 0x1fb227ec4d509f9 0x136447d4915922a 0x263e26c898e91f7)))) (q (q (q (w 0xcd22a9c4d10aa5 0xc541b843358626 0x7560bc81d486e3 0x912123c17b048d) (w 0x5dc0cc424582f6 0xf7618b83dc8333 0x6721edc31707b5 0x5dc0cd419d82ee)) (q (w 0xcce18983328337 0x12fa198c3130661 0x5f425e44bf82fa 0x13060be84c0897b) (w 0x23ca402c49f1009 0x12944cb49139226 0x275605689d4932f 0x25223f0c49f0fc1))) (q (q (w 0x217c3f849498552 0x1fde3ed87f68fe3 0x9ea47ec30711f9 0x126c20d49f5860e) (w 0x289e24e84b49447 0xf524cdc4ab1335 0x127c09243d5862e 0x28ce24c8464945f)) (q (w 0x26f24e0c56f1381 0x15bc2d849bd8876 0x16fe2df8002946f 0xa2e0c5c10005) (w 0x171c0c040038b72 0x171e2e481808b73 0xc6a0c0c5cd0301 0x18342b8431b8bce))))) (q (q (q (q (w 0x172630a858a8ae3 0x17fa2c5c60f0b15 0x18442f745cd8c22 0x174630885d08bcf) (w 0x162a2ebc6110bad 0x184c2e3458b8c22 0xc6e309831a8b8f 0xa2f7c60b0c01)) (q (w 0x182c2f440038c16 0x16fe2fe85be8bd3 0x17522f5c5fd0bd5 0x178c2ed45d58bc6) (w 0x17062f185c08bb7 0x12f225fc319097d 0xc6426044bd8632 0x12fe26684be8983))) (q (q (w 0x130225ec4cd0979 0x134c26444c1899a 0x178e1fe898e8993 0x1ee22fec3950a39) (w 0x12a44e245ff8ac6 0x182e18187e08c03 0x2662306c49d1329 0x54c4cd460f894a)) (q (w 0x184e25489c08c23 0x26f230ac55f1341 0x211c3fa47b98ade 0x1fd613180928fc3) (w 0x16c24c7c32b0755 0x3c14949958a4e 0x268615488e69333 0x11824dec5850b61)))) (q (q (q (w 0x3dc16949c186da 0xb4c0f781e0938b 0xdb42344a3985ae 0x28f62df85de9477) (w 0x255a51fc09d0831 0x37c3004a4186e6 0x152c1fe854e9487 0x291e05289f4948b)) (q (w 0x16c2524c5291379 0x49c33c4a4b9112 0x293e19583a0949b 0x294644489bd0d81) (w 0xeca529c0ed05a5 0xefc50f4a55868e 0x295e0d88290943f 0xa4452cc1c709f9))) (q (q (w 0x29762b185b094b7 0x26124afc23d12bd 0x2940944a5f829a 0x298e2c385b094c3) (w 0x10c2532c0b10855 0x29a605a8a678692 0x1192535c2a30aed 0x16042d84a6d81c2)) (q (w 0x29c629185b094df 0x10ba539c7a70d7d 0x5841884a75812e 0x29e6154880094ef) (w 0x105a4ffc3d713fd 0xf4c20c4a7b87a6 0x29fe2bf85b094fb 0x1af4195832f14e5))))))) (q (q (q (q (q (q (w 0x2a0614a831094e7 0x29c2541c3df13d5 0x255a542c6c50aba 0x160c2d84a8788e2) (w 0x52e0a589849513 0xe82545c0b50279 0x14ea546c52906da 0x17cc199453b87ae)) (q (w 0x35c23a4a8f8b82 0x2a4e06b84769523 0x10aa54ac0d70c01 0xb7c1874a9787a6) (w 0x2a6e00884309533 0x63a54ec7af0cf1 0x17dc1ed4a9f8d7a 0x130c1a487a68bef))) (q (q (w 0x2ac2154aa18d7a 0x124c24a83289547 0x2a9e25c853e954b 0x28962aa83e11449) (w 0xc6c1d085f10669 0x109a18dc441095a 0x12e429e433587d6 0x1b041b6831a895b)) (q (w 0x14f650586b08637 0x222c1dd85f18966 0x2aa6055842e9417 0x13ba555c2ab0519) (w 0x130c556c3490362 0x1dc61a48770955f 0x1432505ca0b13ed 0xcf42174ab18986)))) (q (q (q (w 0x1ab4557831a9567 0x16942af85630d7e 0x1aec445843914e2 0x2a1436186c50d66) (w 0xc6e505847d08fe 0x96e2bd825b0aa5 0x282e2aa83e10a91 0x10ba12dc25b0ae9)) (q (w 0x155c2a54a858162 0x12d255ac24b155f 0x1f8c18d8ab78a7a 0x2ada18dc3bb14e2) (w 0x150450b4ab78776 0xe8401685c09573 0xf742fc83a1874a 0x22620b841b0112))) (q (q (w 0x12d255dc38f06f9 0x17ec2434abd9116 0x1f8c53844878bd2 0xddc3d189ea8bd3) (w 0xd243d045fb88e6 0x2b061c88078957f 0x273605a80af1399 0xf94561c0b914cd)) (q (w 0x157435f86ad0d86 0x1b14538855f0ac6 0xc6e18d86b90bd2 0x1f3a2f4c6bd12e9) (w 0x10ba562c0970156 0xe142804ac78656 0xf944f543898712 0x2b2619e84268a03))))) (q (q (q (q (w 0x12d2565c0af0851 0x3cc32d86790292 0x12bc23d847501e2 0x2b361dd85830d5e) (w 0x50433c80f30271 0x106425a87af012e 0xeec2ce8acd07a6 0x1abc35886b71116)) (q (w 0x2b3618d86c30b06 0x13ba567c2650ab5 0x2b4e0d88ad18682 0x13ac148834114b1) (w 0x6c40598ad589de 0x130c4458a9d15af 0x15ec27889d6953b 0xeec3588a9d1182))) (q (q (w 0x222c18d859d0d8a 0x12d254ecacd0986 0xbb40f04ad98776 0x24742764adb85ae) (w 0xa2c00a829515bb 0x167412781b112c2 0x11dc1c0837c95bf 0x57c1fa80f3090e)) (q (w 0x12d425784f50cf2 0x23042bd85790f5e 0x1aec35883bb15be 0x1674362839d0d66) (w 0x161c35784511116 0x2b3418d8a9d0d82 0xfd623d89f68703 0x1d9a1c0c88b0702)))) (q (q (q (w 0x1afc197847306d2 0xb4a27ac6b70702 0xfd427a48c181e2 0x1afc1978a7b1116) (w 0x1adc18d859d0702 0x163451a43819116 0x2fc18e84c30a92 0x105c22984ae89eb)) (q (w 0xeec27a86bf065e 0x1604361859d073a 0x13d635c85850d82 0xf9a54ec59d082d) (w 0x1b0c2618a73063e 0x2a742c286c10b02 0xe0435c84f507a6 0x29ce18d86b71116))) (q (q (w 0x2a74539832f0d7d 0x1adc18d84f507a6 0x28d21c0c3811116 0x13d62618ab1071a) (w 0x10a2539cab70701 0x11cc1b480af149e 0xd2421744298776 0x2a761308252949f)) (q (w 0x10ba55bc2d705aa 0x14641948acd867e 0x15fc36084330d7a 0xcfc1944adf8d86) (w 0x2b7c286837712ea 0xf7c0578a4f098e 0x10cc221863d0852 0x1b0c2bf86c114e6)))))) (q (q (q (q (q (w 0xc6c2cf86c50d7a 0x28bc33c44298702 0x25c4e68a73816a 0x1b0405f83570862) (w 0x289a56fc0d70b0e 0x19e40a48ae18776 0x1abc07880f30cb6 0x140423a843315be)) (q (w 0xe0418d842907ca 0x18f419f8aca8853 0x2b2e4fb84330886 0x12cc0a081491021) (w 0x11b41fa84430c7a 0x124432d83bb1596 0x11ec20586bd1062 0xfd636283810852))) (q (q (w 0x96a214c2a30c29 0x11f412dc5eb0c0e 0x181e27984af08fe 0x1d8c260836b0bc9) (w 0x179619583bb13ca 0x1d8e1dd853d144d 0x18f405785e5085d 0x10cc220843f0886)) (q (w 0x1aec55086bf0ec6 0x1b0436283810d66 0x1ae42c086c30b0a 0x152a3b1c31b07ea) (w 0x2a7c408c557049a 0x1e6451a84f70a36 0x2a8618e84c3067a 0x179422185e90c79)))) (q (q (q (w 0x2a8435f8607087e 0xeec3b1831d0696 0x1b141ce86b30d76 0x162435783810b3a) (w 0x161436085810d86 0xc6e18d83f50d72 0xd2e18f83550669 0xe0618f833d0669)) (q (w 0x1b04444857f1311 0x17961be847687eb 0xa2a2f4c3e91319 0x25406a4607849e) (w 0x26261768a9e8ec7 0xca2550c36d0745 0x28a2245c48f0916 0x2d45274acb81de))) (q (q (w 0x2b8e05a842e95bf 0x952572c3bb0965 0x2b9e149829104be 0x2bae0598ae98362) (w 0x1f42576c4330969 0x2bbe09f842f0076 0x1802578c0b9149d 0x2bce1e98a919522)) (q (w 0x1dae20083930ed5 0x26b257ac3e908e5 0x94c16849ad86ee 0x2be604d8a2295ef) (w 0x12ca57dc3d31545 0x940694afd82ce 0xbc41798a9e95ff 0x27fe2b289fe9603))))) (q (q (q (q (w 0x295a581c4c313ad 0xe4c1944b05815a 0x2a4e23d8a92960f 0x1da584c24f05a5) (w 0x57c2594b0b8062 0x26261338988961b 0x279a587c3e70a91 0x17342dc4b11849e)) (q (w 0xda44c74b138982 0x2c560b5813a931f 0x263c2304b1780aa 0xd0c274498f882e) (w 0x1544e6813c9633 0x53c0b186790c3a 0xf5c20b49cd8282 0x2c761fc87c29637))) (q (q (w 0x273631e89cd0961 0x293601d805b1499 0x77a58fc37315e9 0xd143ce4b2183e6) (w 0x101c1fe87c28f3b 0x28fe21d8a3e9647 0x2c7a592c051075d 0x15fc4ca4b1f8646)) (q (w 0x2c9430e49958d82 0x1de45374b25878a 0x5400580d094df 0x293606b8a4c964f) (w 0x11da57ecafd0c39 0x1e8c4e64b298916 0x1ad435e881d06ea 0x105a4e6c4330636)))) (q (q (q (w 0xf5c4c74b2b8666 0x2c762008b1c931f 0xc6c35a89cd0f39 0x2cb62f1859a939b) (w 0x110c21780af0c79 0xed42578b2f8866 0xc6c35a8343139a 0x1b142ae8a150d8a)) (q (w 0x273636186b90b02 0x2cc61bc8a4d08ed 0x17c2599c37912ad 0x1ad44e68b33076a) (w 0x16044c745f18636 0x263e18d86b50aba 0xc6c35a8b25095d 0x1f0c5438476939b))) (q (q (w 0xde44e64a8786f2 0x1ad4361898f0d72 0x222c4f786b70636 0x1ec22f8c6c50be2) (w 0xea4239498f8686 0x1a561a18694939b 0x1a5634a835f0f4d 0x1b0c2f883f50d89)) (q (w 0x17c61e9843087eb 0x170a4f7c31f092d 0xeba592c22b045a 0xcdc05f4b3586d2) (w 0x2cde02883b0817f 0x16c09f4b39868e 0x2cf61a2842e9677 0x1ab259fc38d126d))))))))) (q (q (q (q (q (q (q (q (w 0x14430e4a5d94ba 0x130c34a87989683 0x12c234ac3430d7a 0xd1c3d3453d8a7a) (w 0x2d0e26186bd063e 0x130c5a1801b161d 0x2ce430e4b4389fe 0x1ad425783b5078a)) (q (w 0x29ec4c94b458636 0x187402883b10656 0x1ad425783b5078a 0x1adc35f855f0636) (w 0xfd43628b450a7a 0x264e54b84648a7b 0x109a53dc3b50f39 0xcec1d840bf817e))) (q (q (w 0x1445a2c3c9152f 0x1ab41a18a84968f 0x2d262af85630d7e 0x1d7c35c869514a1) (w 0x110c31e8b490686 0xc6c35a84331116 0x1e1e1ba87869697 0x1af45a380510652)) (q (w 0xf8453d86b115fa 0x2fe18d86b5017e 0x1ad453dcb490b61 0x110c31e87790636) (w 0x16145a584331116 0x2fc36085010d72 0x14f421986c51116 0x150458c40bf87ea)))) (q (q (q (w 0xdfc40e43f592d2 0xc7419184488a7b 0x2d26052899695fb 0x19e25a5c26104a1) (w 0x15442a649b5936a 0x2d3e11e853e969b 0x2fc23d85bb150d 0x28425a8c31b0d6a)) (q (w 0xd1c2764b538362 0x15743624b558362 0xfe41f54b578d86 0xec400689a516b3) (w 0x12d41da83430f3a 0x29bc18d86b50d6e 0x29be35c8b570d86 0x28541a18b2f0d89))) (q (q (w 0x1ae45ab86c30b02 0x1adc537831b0d6a 0x13a41b087a694df 0x17742f38b2a96af) (w 0x159c18d86b30d76 0xf0c25a4b5b87ae 0x136c23e847f16b6 0x2fc36186b914de)) (q (w 0x29bc2b38581142a 0x102c44586b90d86 0x2cc41d94a1594de 0xd0c05f847b06f2) (w 0xeca537c31b0d6a 0xca41b9881f149a 0xd0c35e893507be 0x2c64277898f06be))))) (q (q (q (q (w 0x28541a18a6f0992 0x2d424c7c31b0d6a 0x29364c78a151116 0x263c35b85671495) (w 0x1b0c52686c10afe 0x26545a88a14931f 0x1b0c4c786bf0aca 0x292e1ca8328932b)) (q (w 0xca406b8ac50ffd 0x2a1c1bc89ad08ee 0xc6c35a847b0d7a 0x277c1958b2e949b) (w 0x18f452686c10976 0x1b1444584431506 0x131c35f8a150d86 0x2fc4ca8433131e))) (q (q (w 0x26562dd853c931f 0x10e426083310eed 0x1dde4de84f30882 0x166c1ca838f1039) (w 0x285c2a387eb1602 0x1af418e83230f4e 0x196c23d89950686 0x1a5405f86b90902)) (q (w 0x265618d86b5131e 0xfd24decab90f4d 0xc7429e835d06be 0x1af44ca8555137a) (w 0x1ad44c786950686 0x22243628a5d0636 0x263c34a86c10b0a 0xfd635c831b0d6a)))) (q (q (q (w 0x10cc2218a7b0c79 0x1b04444858507ea 0x263c18d86b50d2a 0x29421fac6c50d72) (w 0x1ad41fa87e31686 0xfd635c898f0636 0x14f625a83c304b5 0x17742e685e70eed)) (q (w 0x157c23e847f0882 0x1de42af84f30a7a 0x11f436283f50d7e 0x1acc35d86b908fe) (w 0x263c29b80bf0636 0x269404b8a7287eb 0x25c3e7453d81ae 0x113c19b8431016a))) (q (q (w 0x1e8c29e84c51416 0x11d43e1837301ae 0x1af428083e508e6 0xfd44c780bf08f6) (w 0x2d0229ec31b0d6a 0x18722e6c3b112de 0xd1c2e6469592de 0x222c2dd831b0d6a)) (q (w 0x2d1419445bb8a7a 0x1af41f18051136e 0x15545a383288b9b 0x1734239854906e6) (w 0x1af45a884c50d2a 0xfd44c780bf08f6 0x222c2dd831b0d6a 0xf5c20c40bf8a7a)))))) (q (q (q (q (q (w 0x14f63d18aa887eb 0x16ee30e81670d61 0x5940aa89b50c79 0xc6c35a80bf0d62) (w 0x16c205fc0bf0b76 0x8f4145431b8fba 0x173624084668b77 0x4f234ac09704f5)) (q (w 0x12e427046bb8152 0x1f3e2d4857a8eef 0x1f8e1b081c509f9 0x252445c391006d) (w 0x130c3d3498f87fe 0x8640d784c4932b 0x2d436749b583ba 0x26de479849b027e))) (q (q (w 0x1ab24dec49b0961 0x277e10e82270432 0x1b3c24d88330969 0x285e2c286d8942b) (w 0x11da526c96f0c3d 0xd0c3f449cb9396 0x2bec2324a518fce 0x134053813c94bb)) (q (w 0x59430f867b0c7e 0x29be0a0816702aa 0x2852539c1cd040d 0x187c1de86c914de) (w 0x102c02d804d0d9a 0x2a0e4bc86c694f7 0x2a1e1de8a6f0969 0x1b22554c2a90db9)))) (q (q (q (w 0x1b3430f8433150e 0x16c0268011085e 0x29ec3678913001a 0x29ee24084b29227) (w 0x2ae624e8aed0855 0x27aa562c1dd05ad 0x5045764afb95da 0x7044c780d095db)) (q (w 0x8640f6823b030a 0x10bc00b800b0436 0x4f40a08afb15da 0x1f44217498f9226) (w 0x1ab40218a870866 0x4f43648175131e 0x12d2031c0631226 0x18fc3e8c6dd0886))) (q (q (w 0x4f40a0806302d2 0x4c10c40639226 0x2a1e2618512931f 0x18fc0b287ab0db9) (w 0xecc3664aed814e 0x2bb657686c895f7 0x2bee1b4836d15f5 0xec41d983c706fd)) (q (w 0x1b6457d85cc9603 0x3cc0ee865d0da2 0x1ea43eb821b01da 0x2bb42d185af0d92) (w 0x35c4898013002a 0x1b2400989de95db 0xc32576caed1226 0x5b431f81411552))))) (q (q (q (q (w 0x197436382df0fae 0x2bb409e86c902d6 0x1b7257dc61f1226 0x3cc57d4b2f8886) (w 0xd1423883b295f7 0xfe43e44b319296 0x2d064a58345085e 0x2c0411388e90d59)) (q (w 0x5c4ef4b01843a 0x277e48986c91602 0x277c36683bb0fa1 0x5b431f814101f2) (w 0x2bec368849902d6 0x187c4898aed027a 0x5b4597863e8fa3 0x187c4898aed027a))) (q (q (w 0x5ac32e84810962 0x2bb409e81410c3e 0x3cc54149df9226 0x5ac32e89df0da2) (w 0x50430f86c90fa2 0x1f464898aed027a 0x231424d8b410d9d 0x1b5457687d113bf)) (q (w 0x1b544ef47d19226 0x14b403149df9226 0x2d0452786cd0dae 0x20cc3e889130daa) (w 0x277c3e88433078a 0x4b44ef84b1025a 0x1b74221896e80c7 0x120432e81690c7e)))) (q (q (q (w 0x4b44ef87d100c6 0xb7c117830e80c7 0x3bc36387d70cba 0x1f4403186d101e6) (w 0x26f621d89bc80c7 0x10ec24d896f0fa1 0x29c31f80b50d9e 0x1b244898063027a)) (q (w 0x5860b086c880c7 0x4f40b080a70c7d 0x244c3e880630282 0x10ec24d84b480c7) (w 0x1f461dd86cc82c3 0x4fc00a83b50762 0x10ec25a891300c6 0x4ec0a080a70c7e))) (q (q (w 0x4fc05a86cf0936 0xc3a489c91300c6 0x39c2e049df844e 0x88c2dc4a8381c6) (w 0x15c4744223843e 0x2bee285821a95db 0x16fa580c1af09de 0x27a2597c0e501d2)) (q (w 0x15945444b438902 0x1e261ba8788968b 0x98616a826105ad 0xb525a3c2a70b85) (w 0x1fe43564b5181e2 0xd8429685310dae 0x54c4b74b5b86ae 0x15c5378a4c96bb))))))) (q (q (q (q (q (q (w 0x149435687c90d92 0xc7c2d584330daa 0x29365ad86cd06ae 0x28ca537c00f09d9) (w 0xfe42a44b5b8902 0x10cc4b74b5f8806 0x244c33d81530b56 0x15c29286ac96c3)) (q (w 0x2d861d88b610c3e 0x2d845b1c5230d99 0x2d96027821896c3 0xb525b3c7af0d91) (w 0x130c5af4b6983ba 0xed42198b6696d7 0x2d86489867b16c2 0x86a5b3cb1b0db5))) (q (q (w 0x2dac2244b6d802e 0x1b3c2198a4d16ce 0xcac29086d70686 0x2d9e2d585a516c2) (w 0x11225b7c3470dad 0x2d9c3688b1d068a 0x86a526cb61149a 0x2dba458c2191162)) (q (w 0x2d8452686d90a4e 0x2d860d184ea949b 0x2d8a5b3c9130cf5 0x17c1d84a4d949a) (w 0x2dc61c5837e96df 0x2dce287838f06f5 0xc7c2264b758a26 0x1b540c7444b8896)))) (q (q (q (w 0x275c1b08328889b 0x10ba5bbc4c316d6 0x8525bcc13d0022 0x3c10a4b7b8346) (w 0x159c1fa4b7d842e 0x2dfe1b6846687eb 0x2e0606f84a5024d 0x2e0e439834511bd)) (q (w 0x16bc12186951295 0x1a4c15184710b4e 0x237c1b987a311da 0x127c43e88730fda) (w 0xb3410d88fe8d2b 0x8e4201859b08ba 0x237c43e85af0f92 0xd144a5800d0a2a))) (q (q (w 0x3c432b8159126a 0x16ac25d86950cfa 0x11c423783690b42 0x1a4c15188e11202) (w 0x237c1b987a311da 0x127c43e88730fda 0x15242a885b488df 0x136c262846f0d22)) (q (w 0x23b4349847111c2 0x1fb446f83730f46 0x11be24f887d10e6 0x1a341a1893515b9) (w 0x1a4c47682a308de 0x169c1b984710f46 0x1fb446f887310fa 0x23da237c433093e))))) (q (q (q (q (w 0x13241ca8511039a 0x13bc30d88ff0652 0x1741f283df0ffe 0x27c4006800f00a2) (w 0x20741a183b30076 0x21cc43e85ab0b5e 0x145624f87ed11be 0x25f428687ff1495)) (q (w 0xa5422e82388b6b 0x195c479815d0522 0x1fc410480f1032e 0x17430d88ff0452) (w 0xecc01d800f00a2 0x240443a85ab0b5e 0x14541f284c70b6a 0x127c1a2894b07be))) (q (q (w 0x21f443988df0fda 0x10bc4ab876b08ee 0x237c439887d068a 0x24e44e646958fda) (w 0x274c23947f18862 0x21cc3f6832907be 0x2e4479487590fa 0x109c3b5847508de)) (q (w 0x237c3f888750752 0x21cc43e832907be 0x237c1e383c90fda 0x140e0e985028fe3) (w 0x21d61a280510759 0x11d247bc345166d 0x1fc447b49399062 0x21ca3f8c8df10e6)))) (q (q (q (w 0x10c423788f30172 0x11d41a28873084e 0xecc006869488df 0x1dac213469591be) (w 0x23e24e6c7c312fa 0x16d24e6c9cd066e 0xf7c2638b830f7e 0x21f447089cd07ca)) (q (w 0x16d63f688df10e6 0x1a524e6c26504a5 0x1a5643988df068a 0x2b7610d81cd0a09) (w 0x1741d887ff0026 0x21e448085a10b56 0xda426d85b507ca 0x21f41ef8329066e))) (q (q (w 0x1fb446f869506e6 0xaa422e45b590e6 0x16bc349823910f3 0x23b40b185b511fe) (w 0xdcc194833712ea 0x21cc43e83df0d2a 0x1fb43f8861b11be 0x21cc23784728b6b)) (q (w 0x2562237c7ed11be 0xa4421881910656 0xa7c47688f30162 0x59c48f82950552) (w 0x21cc349823909e6 0x16d62da87f10c36 0x11bc244800d0f91 0xd0c43e89a512d2)))))) (q (q (q (q (q (w 0x21cc46f85b50d1a 0x13245ab446f8fda 0x1a341a1887d11c2 0x21cc1f288df0b6a) (w 0x16d434685150fda 0x4c568451588de 0x23841b984c90652 0xf7c28a842f0d2a)) (q (w 0x1fb443e846f07ca 0x237c2da868d0686 0x4c217446f90e6 0x11be24f846e8a2b) (w 0x141224fc51d0b35 0x1741d945b583a6 0x8744bc82388d2b 0x1fc60a082190fdb))) (q (q (w 0x85a3f6c1410fd9 0xc32439c7ed11d6 0xa7413d487d853a 0x23865ac842e91bf) (w 0x2c1a475c0b508dd 0x23b623c847707f6 0x236445848f386aa 0x2d400a80131042)) (q (w 0x99412848d988de 0x85a47fc54f0a92 0x2dc41d847ed8fda 0xec24acc8211203) (w 0x252c41088099012 0x2a2c2374b07868a 0x2cde237805911ae 0x153a5b8c3e50a9d)))) (q (q (q (w 0x9961f2854904ca 0x153a5c1c1e91151 0x9961f2826504a2 0x24d41f288731185) (w 0x1b8c06b8b370fe2 0x4fc077866501e6 0x16424d871b016a 0x21ce24e846f1196)) (q (w 0x237e2d385af11bd 0x1b8c33281ab0fe1 0x11bc07980ef025e 0x231459b88cb093a) (w 0x1643fd4b3790e6 0x11bc43988c5166e 0x21ce24d849d0e36 0x4fa59bc1ad0521))) (q (q (w 0x21cc02f8b858166 0x234448f4b8788de 0x86403a86290472 0x4c05389b70762) (w 0x5045c380b5002a 0x17c24d813b027e 0x1cd248fc87308de 0x624128854f119a)) (q (w 0x1fb436781cd03c6 0x20841bc8471098a 0x1fc40d58017035e 0x35c24d88470cce) (w 0x3cc46c813d01de 0x11bc439805f123e 0x252c23888208fdb 0x3cc46c87ed068a))))) (q (q (q (q (w 0x11bc439805f123e 0x17c05a8b068fdb 0x233606481748fe3 0x1fb439d87f10e55) (w 0x11bc24d849910e6 0x2d448a813c8fdb 0x192a439c7db08de 0x56c4bc48d982ca)) (q (w 0x252c1fc842e922b 0xa4c462491f868a 0x14324dbc23d0486 0x144a583c5131642) (w 0x7340e9896b154e 0x1fb435a85a10b4e 0x8e22d0c8c3093a 0x26dc2d0890d044a))) (q (q (w 0xf4c23883e51186 0x3c00886270862 0x3cc09986e3009a 0x1c6c01d887308de) (w 0x12743f686b50936 0x230e1b084ec8b43 0x342d0813908dd 0x24361a184ee8b43)) (q (w 0x1cca4b5c82d0621 0x16824dbc3790fde 0x13922d0c46f00b6 0x4f42374aa78656) (w 0x239c4234b218b42 0x4ec23785af01e6 0x8e4439815908de 0x126c4684b878b42)))) (q (q (q (w 0x2e1c4dd866691a3 0x11bc053864911a2 0x168624d85a110e6 0x21ce1d988f3075d) (w 0x11bc05985a10d9d 0x2c8405a8b210936 0x65445445a188de 0x4b44128b40832b)) (q (w 0x2062412c5a108de 0x8a431048d1844e 0x4b4598882491e7 0x16e2412c5a108de) (w 0x89c4e84b218bae 0x2e1e1c983d09663 0x4fa5c4c5af1661 0x2096412846f11d6))) (q (q (w 0x134c26a8b190e89 0x24bc40489a491d7 0x107c3e448098686 0x65c2714b8b87f2) (w 0x2e3e25d84e0971b 0x10ba5c8c49d0e41 0x2a621acc36106b2 0x2a662d081410b5e)) (q (w 0x50411c82df11a1 0x1b8c3f6896d0b42 0x127433280f3093a 0x2094465813f01de) (w 0x131c583482588de 0x2e4e24e864691a3 0x209623780b51049 0x32448c82911189)))))))) (q (q (q (q (q (q (q (w 0x44217844f08ba 0x16bc18e8239001e 0xf7c3f6896d0282 0x168423781311536) (w 0x2e4a098c8cb104a 0x8e4008853d10f2 0x1fb44b681410b5e 0x20942d0846f1722)) (q (w 0x13ba098c131118e 0x81a43cc00f0022 0xa8c13c48c5844e 0x209402d8130918f) (w 0x1fb4411413188de 0x16bc4db47ed8262 0x124423b45ab8b56 0x2454333482381de))) (q (q (w 0x211c11c85ab1046 0x4c43ed88d708de 0x16ae3f682290936 0x16bc11c80b312d5) (w 0x1fb411485a10282 0x1f6c23780f3027e 0x5427748258262 0x126c41285aa9197)) (q (w 0x4c446b846f00b6 0x1fb41138a988b57 0x2e2405986ce904b 0x209437280f3027e) (w 0x5ac11c86490cce 0x16ac314805502da 0x235c2d0814108de 0x126c3f681310fb6)))) (q (q (q (w 0x20960798b848b57 0x8f446f80a70c91 0x2094367890f05a6 0x4fc04b81410b5e) (w 0x126c2d0823901e6 0x1f6c23785ab0076 0x89c11c48258262 0x3bc4bc866691af)) (q (w 0x209442387db0282 0x16843f6849b11ae 0x1f6e11c813108de 0x8e42d081411031) (w 0x2e1459886ce91bf 0xb7c33381690c92 0x211c11c87db11be 0x16ac01d88d7104a))) (q (q (w 0x50423785af0936 0x4c63f681310b42 0x16ea11cc1910409 0xb0610282c10322) (w 0xfa2237c0b30521 0xa0c59d45a187f6 0xca41f189388507 0x16ee04e88ae8b57)) (q (w 0xa4a3edc05b111d 0x209610d87ed859e 0x211e287838f0a25 0x22be021804b0c35) (w 0x22bc341803f0c4d 0x218643080be915f 0x1ea63d4884b0d91 0x1062425c04b0251))))) (q (q (q (q (w 0x188a46bc0a50ade 0x28fa46fc67f02a6 0x55446f490f8ade 0x1bda48cc1410102) (w 0x12c33f496d844e 0x168c2e649b78dee 0x1d340c74a3f8b5e 0x2e26375818e9533)) (q (w 0x29c5c8c0590279 0x206e40d867a9727 0x2e562d785a308cd 0x1b1a5cbc3d71465) (w 0x28fa5ccc3070606 0x2e6440d4b9b86da 0x63c0eb8b7c9733 0xbf42e74b9d8d16))) (q (q (w 0x10ac34245cf8ee6 0x21c23b9c4330872 0x19f415682ab173a 0x2b625cfc5cf1052) (w 0x1a0c2d7877302ce 0xfec1f5477380ba 0x178c2cd8ad988da 0x186c127821b0ee6)) (q (w 0x8c416881ab015a 0x19fc34981ed03f2 0x173c414867d173e 0x1a2c0c7477390e2) (w 0x7d43b982d49743 0xaac5cf8ba103da 0x20a433e85cf055a 0x2e7e0eb818e8ee7)))) (q (q (q (w 0x16a44984ba38dfe 0x86c2568878974b 0x16a42d18ba50e02 0xa0411e8707052a) (w 0x2e8c168824f0e0a 0x1b7c43882ab055a 0x1dcc17e85cf1052 0x237c3ba84b6895b)) (q (w 0x166c311847b15b2 0x85443881f90462 0xa040c784ad0aa2 0x1bfc16882d5049e) (w 0xaac1568ba30e0e 0xbf436f88710b9e 0x63a256c8290ee6 0xbb425647758dfe))) (q (q (w 0xbf43ba88290dbe 0x173c15582ad0ee6 0x6ac0568292895b 0x2b660fa8b7c8ee7) (w 0x240a5d2c0590431 0x16410d4ba780b2 0x16409f4ba99746 0x2eb6064813c9757)) (q (w 0x2e6c37b4aa39546 0x3cc33086fb12b2 0x2e4c09f816901ae 0x2ebe053805909fe) (w 0x6f412f8281055d 0x6c40d787a89763 0x2ed61de84b29767 0x16bc2d683bd1541)))))) (q (q (q (q (q (w 0x2ee63cf86de976f 0x1ea25ddc3470031 0x130c2774bbd80b2 0x1c0419786f8977f) (w 0x2f0e26184ea9783 0x1dd417f82ab0d91 0x7640e08bc58dbe 0x2f1e10d821903ba)) (q (w 0x7e428784f30eed 0x7740ec8bc49793 0x2f2e13382d0978b 0xbfc36f8bb1055e) (w 0x2f1c0de8bc50d92 0x1c1c5e48700979b 0x2f3415581ad0eea 0x6440de8bc5042e))) (q (q (w 0x2f162d685a9178e 0x2f1e0e081bd0429 0x2f1625680591789 0x198428883690b99) (w 0x35c07980ed0df6 0x76c28d82ed05aa 0xaac15686df0eea 0x2f1435887a90602)) (q (w 0x173625685af0b46 0xe345e2c55b0b35 0x28225e4c37f0646 0xe5c4ab4bcd82da) (w 0x7fc5cd80350dee 0x19845e48bcd046e 0x35c07980ed0df6 0x2f26176870305aa)))) (q (q (q (w 0x5041dd87cb0969 0x4fc09c893f0022 0x2a42d78bc9059e 0xab43ba8707095a) (w 0x2ea42e6824f0556 0xab415584ad0502 0x12040a084b69753 0x198409e87cb0c46)) (q (w 0x3c00b8bcd0df6 0xa4c16980f301da 0x1c1c25680a91752 0xaac156877505da) (w 0xf140ae8a7a896f 0x1bec3308bcd0c46 0x7cc16a80f301da 0x2a42d782ed096e))) (q (q (w 0xaac1568775095a 0x16b42d48b8e896f 0x248c2a547cb89e6 0x131427987cb0e0a) (w 0xa4c0c881ad0e02 0x173438182950b52 0x1ac438384ad0152 0x16445847cb8602)) (q (w 0x12b42e687cb0502 0x12dc36f83010d62 0x1f2e2d18b96896f 0x86c10c81c11745) (w 0x2e5e1768af6971f 0x2e3c5d1c1bd055d 0x2ea600b8bae971f 0x8ea5d7c3fb07cd))))) (q (q (q (q (w 0x29c5d48219179a 0x2ef45c781850312 0x1ea42e68703095a 0x12dc36482ff0dbe) (w 0x173612f8252896f 0x2e3e10d81d91161 0x7645d4c51b0a1d 0x75c48182d49793)) (q (w 0x2f465d584ac979f 0x16b457785af1579 0x1ad41de81410b5e 0x4e40b6861d00b6) (w 0xbec25681390192 0x12b409f8bd1096e 0x2f2a55ec4ad014e 0xf4c5194aef84be))) (q (q (w 0x2af403184ac9797 0x86a031c4b705f2 0x1640318bd18356 0x2f2c54d4bd3895a) (w 0x1b0c24087cb0d6e 0x35c2d1800f12c2 0x26c435c80630152 0x12b43f980ed0cb6)) (q (w 0x2f4c25b82fb157a 0x2a8e0548aa297ab 0x12042d783d3140a 0x18c0af89b10d72) (w 0x12b43f980ed0cb6 0x28cc25b82fb157a 0x196c5ea8a058902 0x26c43f986b901da)))) (q (q (q (w 0x12dc17d85a317a6 0x26c62568abd01ae 0x1d343e5c4810f95 0x63c4b0866d0e76) (w 0xbec54f80a90356 0x172c5c480f301da 0x2812519c0d705ee 0x3cc35c80d70b46)) (q (w 0x75c17d80ed0cb6 0xaac15689b11466 0x12b425b8abd00c6 0x16c5cd86b4940b) (w 0x1ae432d86c1140a 0x3cc07681db03ae 0x26c451980d705f6 0x2af403182ab055a))) (q (q (w 0x2e92502c4ad096e 0x28143f98b9b8356 0xaac1568a3303da 0x12b425b8abd00c6) (w 0x2eb428a4a059362 0xb3c1498017001e 0xf9407c4a338152 0x16412a81691546)) (q (w 0x1fcc15587731726 0x18c4d88a051466 0x18e25684b7157a 0x196c256c5a316b5) (w 0x110c31c44b78d72 0x110c32549b18cea 0x1fcc5dc4a058e86 0x6ac12f82929547))))))) (q (q (q (q (q (q (w 0x2af60318aa3056a 0x7040de8ba51545 0x1b2255ec0b7157a 0x1f5e3eb86df05fe) (w 0x1f4a5d6c48108c9 0x14c54547d38886 0x1f5e55e87d69517 0x2af649a801711c1)) (q (w 0x20925dcc0630561 0x4fc5dc8bd38356 0x2ee63eb8059016a 0xdf25eac5af1385) (w 0x2eaa5ebc479129a 0x2f6e0798bd9816a 0x2f7638182f90db1 0x2f625efc1ab0525))) (q (q (w 0xbec54f4be181da 0x2d6c3304a9f8eea 0x2bbc15a4b5b8df6 0x2f8e03187d7037a) (w 0x16bc31189c9127d 0x18744e486b497cb 0x10bc2198be505f6 0x5042d7805b0022)) (q (w 0xb2c09f804d0272 0x1ea43eb80b70526 0x238454d461d9772 0x270c33048e18022) (w 0x270c32d49c98df6 0x27224e1c5af0d72 0x10ac21989c305f6 0x2eb433049c38b5e)))) (q (q (q (w 0x27262d785a30df6 0xbec35c8bad0cb5 0x3b44e183d31392 0x1fec0a080d701e6) (w 0x1f5c2d785a3027a 0x270e5dc87a9016e 0x23844e4c0f305a9 0x2f8c4b0861d1386)) (q (w 0x2ee43d480b70fae 0xb3c49a82929387 0x2dc21880110ff6 0x2f8e03182b4975b) (w 0x46423d85af0961 0x504227831d006e 0x2f8c0c181750866 0xa4c30e825f0126))) (q (q (w 0x44217800f07f2 0x2dc09c813f009a 0x2ee43d489c3175a 0x12da049c0630fae) (w 0x3b42d18b5b05f6 0xf4c04980d701e6 0x1f5c3d489c3175a 0xcbc36640939772)) (q (w 0xdbc1b583d4896f 0xdbe17482d086d7 0x18763d480590275 0x7745ba47d781da) (w 0x1c0417c86d69387 0x1dd417c844c96b7 0x197417c866096eb 0xdb406b8b94975b))))) (q (q (q (q (w 0x256437b8b958902 0x1bec27f813d002a 0x1ea448982f901e6 0x194009813c9773) (w 0x1645d68bb917ba 0x187630e87d70f52 0x173a3ebc1dd0a25 0x11b45d7461d8c3a)) (q (w 0x2ebe0d7821888db 0x6845b24bb990f2 0x2f8e0eb8ba117bb 0x2f8e5f1804f042d) (w 0x8cc0d0804f0425 0x263e006898e97cb 0x7e40c181891739 0x93c56c82d0973b))) (q (q (w 0xf3418e83ce95b3 0x60c0f18bc6879b 0x2d461778b50879f 0x2f9e34885810d0d) (w 0x29b2550c4a31541 0x4c44f64a6d8b12 0x14fa5f5c43b17d3 0x3c423a4bed87ae)) (q (w 0x2fc61b084fc97df 0xd5c3cc4bf3838e 0x296c1284bf586c2 0xdec1918b0f0aae) (w 0xd244eb8015002e 0x296e26183470682 0xca4587c3e313b1 0xd0452d837717ef)))) (q (q (q (w 0xca252dc4c30d16 0x130c345837712ee 0xf1421c8a2692ef 0x1ec30d867f02ce) (w 0x25dc1bd838b0722 0x2e8434289d7038a 0xd241a088790016 0x296c12682cf03b6)) (q (w 0x1a4c1a386830986 0xca41bb83e692ef 0x153c52283490682 0x25de261868b12ee) (w 0x25dc423834117ed 0x211c1bd84c30d16 0x211e1a384c312ee 0xffc0688a010c75))) (q (q (w 0x13f42a481c707a6 0x544fc8b6b0aaa 0x1a1441d89d70016 0x1a2c34384a30692) (w 0xd1c341832b0986 0x25de4238ab10d26 0x2ac43458b0f13f1 0xd044bb84c3108e)) (q (w 0x9340d781de8683 0xc7427e48478a96 0x19ec41e8a6a92ef 0x18ea4fcc6930362) (w 0x245ab89f901a2 0x9bc2a8879909e2 0x211c135868b0026 0x130c1a084ef0312)))))) (q (q (q (q (q (w 0x1ec477861a908f 0x14941af836510f2 0x76c33c885f09fa 0x2e840f681f103b2) (w 0x6fc0c881cd108e 0xd043cc84c309de 0x344463863a8cf3 0x19ec27781910026)) (q (w 0x97c131883d1036 0x152c11e824b049a 0x2d5c5d083650aae 0x1a2c28d869309fa) (w 0xd043cc84ef037e 0xd0626186790a1e 0x190233cc379075d 0x13f240dc6f3087a))) (q (q (w 0x244c5cc484786be 0x6242fc2ff056e 0x231e02c80b30356 0x23be21c843b0ca9) (w 0x18ea4fcc4430c91 0x27e439b4a018886 0x120453649f991de 0x296e21d8652944f)) (q (w 0xbdc32184430e0d 0x4f4007829094d7 0x244c05481ea9563 0xbfc5358aa300c6) (w 0xbdc181867f056e 0x29ae058868485ff 0x2c3e01080af01a5 0x1a345b5c3410d21)))) (q (q (q (w 0x8625ccc55f0aba 0x1be25fbc1c5037e 0x186a5fcc6cf05f2 0x1b325fdc15502ce) (w 0x1ab40258981078e 0x2ff604680d49303 0x1fba5ffc04b0d99 0x7e42fe47ef8a56)) (q (w 0x205640a85ce8bfb 0x235a46fcbfb11bd 0x12841fa48d78952 0x2f360538bcc87eb) (w 0x28925fdc0b917bd 0xd741a54a25888a 0x129625287de8697 0x2c6a3efc4a313fd))) (q (q (w 0x12a453049ff8ace 0x140e2c385028953 0x1ee24c1c5a31305 0xc5c2fb47b98936) (w 0x298621d8af88bef 0x2cc248cc11d1231 0xbec4624af985f2 0x2a6e0068a9a9637)) (q (w 0x11a250fc4ab143d 0xbec1034b318942 0x274617c89d09803 0x2a820cac1770329) (w 0x129c20b4c038a52 0x301e17d845c980b 0x12c2160c3010581 0x2ef42e743018932))))) (q (q (q (w 0x28962498a24977b 0x129224dc49b121d 0x12844ff43038606 0x12a618384a8894b) (w 0x140a487c49d15c9 0x12645a145038a56 0x2b962928b1a93ff 0x29c21ecc52907b1)) (q (w 0x128c524449d893a 0x287e2918a1e9493 0x2562538c1650585 0x157c53c495980be) (w 0x29fe2b38a7e94f3 0x2b9a5a1c1f30a39 0x14844ee4c098356 0x302e23d847493bb))) (q (q (w 0x1992606c37910e5 0x78a607c619077a 0x862608c21503e6 0x129437d4c138356) (w 0x20a45cd8aa2982b 0x28d2551c85f056e 0xcbc6024b9b89ae 0x30660ac8660982f)) (q (w 0x306e2758ad109f9 0x200260ec00d0521 0x16a44e74c1f8b52 0xbfc3e749cf8b5e) (w 0xe461c8803885ff 0x4e23e7c547098d 0x77c2874c218152 0x1847)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652362),(13,134706483552362),(49,12416393279),(50,1058448728514674830),(68,10779845867531586967069407935416130267112863711266),(73,118209916428351),(95,95663820357678),(152,95),(165,3210012709046534217745),(176,47834124779545),(191,1058448729051619470),(192,14905419600110310195234),(202,2089335797133173826439968242941962),(204,1324087980348211239),(205,1324114368627277863),(206,1324114369164148775),(234,10994736881380184383498),(245,101167352111254),(253,129206173802669),(273,117269494144196338226946082),(283,11879694480),(284,6161707950666083065898),(290,11289920813158069854226),(291,11289920815357093109778),(301,20106967042861848192901968291642802242),(304,102816485294234),(306,8966135553749580988598),(321,7637785313064145641626),(344,12416630936),(345,4464643554371254550553),(352,3732416490002581859377729702846506),(353,4464404833902377828377),(370,33249260347934903160397866),(383,544992733744816184),(384,50583642505248),(385,409860003831472142),(397,8486466111304243068990),(408,1468220762757857351),(409,1468229558850879559),(410,8929206035155875692742),(416,1094503917570736158),(421,1089990971021205705),(428,128107534688406),(437,247615514129579598823826194466),(439,102816485359786),(440,12175328519691929477130),(448,8929264583050610270409),(452,4501501008774590865485),(456,111611974221965),(464,8295777903114884582873340615868434),(486,14027440272),(487,1053944579802652841),(490,247615514129579597174357114890),(492,4501487493027436552234),(493,12470512451469814947858),(494,12470512453668838203410),(506,517963990832963606),(532,66527366144025),(549,14564376728),(550,819754099772031030),(558,292768064398024736),(566,121510397894811),(567,101167352037535),(579,247616118703174372530829410332),(581,1026942225773822109),(589,47834259185689),(590,67078128787518),(591,9003065071243036688556),(594,517963990832963654),(596,391843406298734606),(598,409872650295549978),(603,7600878270131204579382),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(623,4464643551073793753158),(634,73450951463264434129682638),(636,15638249672),(637,15638249640),(638,15638003880),(640,133605361385687),(641,486447590205251631),(650,118761685827751),(654,130307833036972),(669,36876591452328370553708631),(670,8412683683694915084441),(681,1675403390463148084),(685,134706416484532),(696,123314861355260900778098742),(702,114363101986887),(709,14352120894779474788410),(720,133055739773139),(725,8966144560948097646746),(729,1751936541212688394),(730,36876296263881447094837295),(731,101167352111257),(732,14315123789751604543522),(733,36574359866791184122036249),(734,2312442300355490579888528234397714),(735,1823994135250616330),(736,1842008533760098314),(737,15089887040847405711394),(738,134698295418968),(739,14499591230488700059682),(740,14610375311811408511034),(741,963869287847886934),(742,133053323591859),(743,12215107647),(744,3186983),(746,3350823),(747,3186987),(749,3350827),(750,14315123807345938333762),(752,545000433883209784),(753,16443400371),(754,8634067138824441004186),(755,3187015),(756,599233709292125307270466224332),(757,14942313105852063088706),(758,15052993570294320398402),(759,3252579),(760,118210788769875),(763,282280555275775397087943393298),(765,71032804608569404544401561),(766,130307833077937),(767,544971292731129894),(768,391843406298734618),(769,531473140380483654),(771,1094477526137757862),(773,409863304178294798),(774,5302206478),(775,414381198463688735),(776,355818457503318033),(777,396364600662482975),(778,66527366152217),(782,102816552321087),(828,1058466322915647630),(842,113813011087535),(861,824246703410585742),(943,1094495120471548102),(944,11678122033),(945,534854176828936409132123234440),(946,495439944778072134),(947,5302206534),(948,15436726383),(949,125359158403281),(950,126453501706321),(951,113813011112078),(952,127008090284185),(953,100617260753049),(954,98967590600768),(955,8375353294700285845542),(956,15436464239),(957,2398355983548618637329),(958,35667370426252419142180911),(959,8670739917045080899614),(960,126454038577241),(961,28413114347620815381717014),(962,8043618172537527607318),(963,1058459725644046478),(964,1058459725644292241),(965,103366643826715),(966,292768064397901841),(967,932355637073027214),(968,3468280637427441385486),(969,8670992145571644792974),(970,119311240405144),(971,86871082934302),(972,1094503917638443206),(973,118761685827727),(974,118761685909711),(975,95661807099963),(976,118211594469529),(977,1026940026482163865),(978,66528238952536),(979,1040456873416392902),(980,12215238719),(981,4464404833901572522009),(982,4464643554371321733175),(983,48383880863775),(984,114363102445735),(985,66528238952535),(986,549504032638222398),(987,6161744005855139651682),(988,47833453879321),(989,74055672631994579234283722),(990,1094495670428688586),(991,113813011087511),(992,1094478076094898346),(993,1058466873409683663),(994,101167352135703),(995,1026940026280878283),(996,8412692695292820635790),(997,4243161012352271491098),(998,1026937277300465809),(999,126459072635059),(1000,113261912137782),(1001,66526761918481),(1002,119859250684011),(1003,1058470170803527855),(1004,126458199482487),(1005,127007553347743),(1006,15436791927),(1007,4243215057748501389391),(1008,963872580207853600),(1009,15638143153),(1010,12214788183),(1011,14362787959),(1012,15436529783),(1013,1040440377856114857),(1014,6899906536318566621334),(1015,3947882487389555646478),(1016,1026938926433427615),(1017,102266258858047),(1018,116560246276245),(1019,8043744274978979127376),(1020,127558852591791),(1021,968374535870169230),(1022,4058576464279895359526),(1023,118211527385238),(1024,545000433010802744),(1025,66527366414392),(1026,30238650343438),(1027,102266998014131),(1028,8523422700980246069390),(1029,1044962122311065775),(1030,103914385440826),(1031,968361891486441614),(1032,133605830910133),(1033,932341340871843994),(1034,100065155334207),(1035,55314591967526261657600136),(1036,292766965087731744),(1037,837753099548024890),(1038,1040449725382910154),(1039,120410416455834),(1040,932356186829086879),(1041,120410080534685),(1042,56524034363536096271450254),(1043,113261912449102),(1044,10603716667),(1045,117659958960192),(1046,117659958689849),(1047,1040432131183337622),(1048,125359158419656),(1049,117659958714422),(1050,279249568330465294),(1051,932341891634380959),(1052,117660227395642),(1053,117658348347422),(1054,100066162303006),(1055,113260301770782),(1056,133606032556210),(1057,16309330098),(1058,986391133402873998),(1059,15638077608),(1060,1058448728581857446),(1061,28412671625756449282711574),(1062,1062978718233223343),(1063,932341340804694166),(1064,16241320000),(1065,12214788160),(1066,133055269232704),(1067,1094504467595583658),(1068,1040449725382910094),(1069,968388282987126926),(1070,128657491705979),(1071,12214329403),(1072,927837191353647150),(1073,128653464559646),(1074,1044962120432017583),(1075,1040432130981970062),(1076,8929260079443331440723),(1077,8486340029205837258813),(1078,8929061886975671803965),(1079,113261375512640),(1080,11678236735),(1081,8412701699742960402574),(1082,968388282987135121),(1083,8929278060856559296542),(1084,15503999119),(1085,116560246309013),(1086,2398355985748178763801),(1087,16309330130),(1088,4058499894839288782862),(1089,133055269232743),(1090,8486340030308973068315),(1091,977394931881607310),(1092,15704899695),(1093,111611974123661),(1094,14295900304),(1095,127007553347726),(1096,36876480528639309231087642),(1097,716158662750707862),(1098,968361341596418201),(1099,12416630957),(1100,8486484158686758821927),(1101,114363102060686),(1102,103366643761203),(1103,118211393175694),(1104,65289669010057027776749704),(1105,113812742193233),(1106,102816753819802),(1107,247613398103517356855681761290),(1108,247607957051759260403119570954),(1109,6899798441129872670736),(1110,33247858395380902785064974),(1111,927828394320977935),(1112,1053944579131490446),(1113,797172872333721632),(1114,851216067862134816),(1115,797172872333688864),(1116,52896629566719383340253216),(1117,83567246254135),(1118,36876480744837932821069866),(1119,837765196256469035),(1120,986391685037965469),(1121,1040450824424702118),(1122,4058576464279895359502),(1123,891813343278653576),(1124,990912328639144095),(1125,127008760971415),(1126,977382834770772112),(1127,33249260347934903093248014),(1128,8929282604045249757358),(1129,113810192195734),(1130,1058466322848465038),(1131,396364601467789343),(1132,981868287690809377),(1133,33249260347934903160397838),(1134,4464404833902042415136),(1135,10604380193),(1136,1089990971020722319),(1137,96216797241383),(1138,109413219557518),(1139,2398355985198490058781),(1140,1058448728581857422),(1141,125908511481958),(1142,8412701700842472407194),(1143,10201276503),(1144,711635265403674654),(1145,837748699420827695),(1146,36876591447815424003498039),(1147,118211460325521),(1148,1026941125658230984),(1149,134706416525492),(1150,4464643520833666670617),(1151,1094498968359354550),(1152,8634058125027915120782),(1153,103915594293390),(1154,96218677321870),(1155,7785075503138874343474),(1156,134706416500947),(1157,7711671378445182664856),(1158,1040455773166624934),(1159,6174662688),(1160,7637677213477405655183),(1161,12215115830),(1162,292766414593564689),(1163,36574359970396518425747503),(1164,7674638245172531699743),(1165,1058466323049865370),(1166,1049405241550372920),(1167,118211795869846),(1168,4464643547774184783897),(1169,1103448437078949944),(1170,113813011087519),(1171,35188197744665),(1172,113810661957786),(1173,972895730905194646),(1174,8080624275417260540046),(1175,1040449725315760270),(1176,545000433883340856),(1177,118211594215574),(1178,14430126247),(1179,1026942225639637192),(1180,1026941125658214554),(1181,936862535503962271),(1182,114363102478503),(1183,87420771614784),(1184,118761685573782),(1185,113813010833550),(1186,118211594494102),(1187,99517681959056),(1188,747680009636225049),(1189,118211594543254),(1190,120410617782426),(1191,1017922378577788992),(1192,569489294552019764384471973930),(1193,101716906582168),(1194,1026942225236984008),(1195,13960339658),(1196,8634058125027579388063),(1197,1103448437078818872),(1198,73449991975806942420074552),(1199,134156726853683),(1200,1094477526070509718),(1201,100617259786279),(1202,4058562945234071855118),(1203,1094477526070542490),(1204,1040450275608510671),(1205,64684246351570797366476832),(1206,113254932553775),(1207,51682952347665),(1208,1094495120471548054),(1209,129207314784410),(1210,1026938926232289433),(1211,15638044840),(1212,292766414593589277),(1213,553978492321464352),(1214,1058466322915647686),(1215,6715263390866586460175),(1216,63173938059685388611739663),(1217,553960348433203222),(1218,3210012709596625584153),(1219,1094498968359362743),(1220,6973711534709032681518),(1221,127007620407462),(1222,8634067138824709456076),(1223,11812593815),(1224,986391685037965471),(1225,534855082268661278025188073498),(1226,8966176092744169619654),(1227,409860003831472150),(1228,100617260548239),(1229,2914864804417272758289),(1230,3468253615829677219862),(1231,545000433077649433),(1232,36572404399327729414283289),(1233,68916704768358342830153928),(1234,1040449725517127830),(1235,4464643547774251966489),(1236,13355311178),(1237,4501550550020094935102),(1238,129207784661197),(1239,129207784562893),(1240,85772108242972),(1241,716156463458951310),(1242,8375664079363223412878),(1243,927828388952268815),(1244,1099011914909311159),(1245,986376289995956366),(1246,50583373611033),(1247,28412671625748202878320657),(1248,36876185524866912287866959),(1249,8670987648019868377263),(1250,8043627195683594027164),(1251,544987238132613145),(1252,986391685037899935),(1253,8080583716078216740896),(1254,134706416238771),(1255,3800425643785434161174),(1256,292764215570333721),(1257,121510465020114),(1258,12282306713),(1259,15571149026),(1260,133605831123154),(1261,101167352135847),(1262,66527366496326),(1263,292768064666460192),(1264,4464643547774251884569),(1265,87421510402081),(1266,544992186337976390),(1267,12349530290),(1268,423388948413816861),(1269,14497276114),(1270,423388948413816857),(1271,995415378108162204),(1272,118211594543306),(1273,7342349137371433066594),(1274,4353683833214512390166),(1275,51683221241935),(1276,14362542169),(1277,36875705900513246224801823),(1278,972895729361543318),(1279,50033685176349),(1280,711652312129151006),(1281,824256049930616982),(1282,119856968712281),(1283,109413689344166),(1284,87971601760401),(1285,133605831139541),(1286,1044962122311065769),(1287,36875595084923220812709919),(1288,127008761307302),(1289,7674566194725924225164),(1290,963870381184565280),(1291,1053942376617959478),(1292,1058466873409683661),(1293,118208238706833),(1294,2398355985748245848089),(1295,43435675607057),(1296,56630687948874),(1297,531473140380385302),(1298,1094492921246490777),(1299,423388398255300637),(1300,10738720922),(1301,102815075917981),(1302,113811735707807),(1303,279240771163602966),(1304,113810192195737),(1305,532370741000900062143799582873),(1306,8707921672962785788108),(1307,4501501001627026833463),(1308,1053945129088696474),(1309,36876185524866361928048666),(1310,1382641371768307722),(1311,409868252249038874),(1312,120410483581133),(1313,3357699264821437128733),(1314,133605831123122),(1315,4353823445353052389407),(1316,531483586009358398),(1317,1067478470241165512),(1318,119309226336310),(1319,127008090284182),(1320,113812809629815),(1321,846779546229530781),(1322,127007486197902),(1323,127005942538390),(1324,15638003897),(1325,1089954680358510679),(1326,4381532836666100107949715479027738),(1327,3210026236888182112281),(1328,531472589483401241),(1329,4353927056184645763131),(1330,972895731106373785),(1331,127008023134358),(1332,127008023134367),(1333,6752219983841594097694),(1334,3468402267056396263453),(1335,127558852591759),(1336,544971293200973849),(1337,6309281903255759478798),(1338,118761685827607),(1339,2398355983548685688849),(1340,544992185666773017),(1341,423388398120861725),(1342,7785057475544413298710),(1343,4243246591742388658238),(1344,833201669352587296),(1345,15089733922307694649371),(1346,972895730301067417),(1347,1094503917571096746),(1348,4353949575832050057275),(1349,968370137890807953),(1350,3948026620171965292614),(1351,252563344724350999822212415498),(1352,66499000698512643587309599),(1353,120410079993883),(1354,698105774689484831),(1355,114363102470286),(1356,1089970077414260850),(1357,14430126223),(1358,133053592027315),(1359,810743601982406719),(1360,4058765631409378418702),(1361,11811676219),(1362,125359158263965),(1363,7342335626572483805222),(1364,819690870134980633),(1365,824258249557745814),(1366,127008761372855),(1367,133605830860978),(1368,828762947488833686),(1369,1040450275608436886),(1370,133605830877365),(1371,1089973926376063130),(1372,7933045790085596438560),(1373,130307833053387),(1374,1089990971020861590),(1375,127008023134361),(1376,62871706699349633019265160),(1377,127008023134391),(1378,1058448728716075162),(1379,118761685434439),(1380,1040450275608510665),(1381,120407261962397),(1382,118761685852310),(1383,134706416484531),(1384,127008761258150),(1385,127008761258167),(1386,1040455771018805398),(1387,127008761110687),(1388,8965959893570219778218),(1389,8633927509641927180442),(1390,433329189410821919893816623178),(1391,127008090284191),(1392,5906227232),(1393,118761685827743),(1394,35737282363406),(1395,1089973376687325334),(1396,1089998115900416150),(1397,1089998115900416159),(1398,8670902062582504743057),(1399,102816753819818),(1400,127008090284215),(1401,66499000144567690397483039),(1402,8929215044004330766538),(1403,8929070911221921120426),(1404,292764215503224857),(1405,8670992143371077992590),(1406,14564376781),(1407,65288783422205408773849233),(1408,8671010157771131052174),(1409,133606435258599),(1410,127005942538393),(1411,1058470170803519662),(1412,1094478076094898330),(1413,53199119357155448965939336),(1414,423388947876945949),(1415,7969961814928823419033),(1416,133603213639863),(1417,282282369181081190045405478946),(1418,716158662750642318),(1419,932332544577454225),(1420,1044962122311327951),(1421,495431696293117966),(1422,1058466323519676623),(1423,8929215044004330725581),(1424,11031603344631304355874),(1425,1103511116020621519),(1426,15089887047994768236578),(1427,972886933268275348),(1428,8412701696994047139994),(1429,6612357715470792692375182931247176),(1430,1062970472500002995),(1431,14942272563556993196059),(1432,4501415429385480650778),(1433,129207314809039),(1434,114363101986891),(1435,1040432681274695830),(1436,127007553347729),(1437,113810125045910),(1438,118761685901462),(1439,1026942225639629000),(1440,1026938926433222798),(1441,130307833036971),(1442,4243246589543365197883),(1443,1012671525831125987457279295522),(1444,3357699267022003896351),(1445,103916332564659),(1446,133604757094517),(1447,6604483882421463040082),(1448,120409073991837),(1449,127008761307319),(1450,127558852665527),(1451,1040456873416532166),(1452,133055538471123),(1453,126456051843135),(1454,51682952339473),(1455,133605831155925),(1456,1044962122311000233),(1457,113261912383542),(1458,96768768655505),(1459,12214255646),(1460,1058449279075868826),(1461,1058472916629209118),(1462,109413152407694),(1463,936862535235526815),(1464,1094498968963571890),(1465,8670987648019868508330),(1466,819754099772031039),(1467,8966176092744169758924),(1468,972895727750733974),(1469,1040428282691272873),(1470,11812593834),(1471,36876185524866912287842330),(1472,3357586662186302021646),(1473,2028404386888390116774549011972106),(1474,100615985512590),(1475,121510062260368),(1476,837768498281513018),(1477,8412692696942356586638),(1478,35667370430758767548620847),(1479,837765749569536142),(1480,96218006151318),(1481,96218006151321),(1482,5718972598043170824221),(1483,8929066404873380405418),(1484,1058432781971808286),(1485,8671001163217602461900),(1486,8744598960287524306974),(1487,8412557569709665771688),(1488,810742502202261534),(1489,101717040857255),(1490,96768768655519),(1491,103915594293407),(1492,129207784284330),(1493,96217939001494),(1494,100066027626524),(1495,127005405601934),(1496,12416606375),(1497,15503515711),(1498,423388947809566737),(1499,3948013102774872055822),(1500,127008761053359),(1501,8523328098446211137672),(1502,12214984767),(1503,1094503917571063974),(1504,1035945567341568064),(1505,1094503917638443174),(1506,8929287102147990094004),(1507,101716571013289),(1508,129207784300717),(1509,950326597759229978),(1510,10671562897),(1511,842269349196808334),(1512,100617059385486),(1513,6899906538516851638414),(1514,409875948830457885),(1515,1053962723422486682),(1516,118209245339802),(1517,986406528444915871),(1518,96768768680081),(1519,100617260753046),(1520,968376735967207581),(1521,56523923687580201645121566),(1522,96218677321873),(1523,1089990967195295774),(1524,50583440990233),(1525,50583373881369),(1526,36876591447815424607707186),(1527,990912328639144093),(1528,15638143144),(1529,15638143161),(1530,1094503917571219657),(1531,128104850071694),(1532,117659958689855),(1533,118209782366383),(1534,65288783476248604570755208),(1535,7600878243190485016591),(1536,4058576456583313965070),(1537,481935193277063182),(1538,4353827965996922167366),(1539,35737886384160),(1540,1089973376687399062),(1541,120410617364573),(1542,8670996655768945770638),(1543,927827294809628700),(1544,8744810635517526139046),(1545,100617126535310),(1546,8043298378478862778432),(1547,4353895520541424107599),(1548,85766202204185),(1549,127008760987814),(1550,101167352037519),(1551,544992185666756664),(1552,824246703410593945),(1553,8707921672960638042284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf52612c5d30331 0xbdc3cf432d865a 0x309e0d5846e8f3f 0x226a598c3d71661) (w 0x21943464c2980ba 0x1d72615c32b065e 0xa22616c75509e6 0x63a617c1ab0166)) (q (w 0x131c2874c318ea2 0x30d617b87069867 0x30de3cf81eb10bd 0x13cc14981ad0e01) (w 0x70415a82ff04be 0xbdc61b829500c6 0x30d43cf8aa310be 0xbde42f88290166))) (q (q (w 0x309a17fc91d10c9 0x24c146479f8126 0x217e1fe842a9053 0x18ea551c0b10519) (w 0x134c0c74a6b94d6 0x30de124818e986b 0x86261cc4bb0a7d 0x3dc16a4c3b80ba)) (q (w 0x16bc2d4841c987b 0x295602e8a54987f 0x1522620c1dd16f9 0x3642e04c4387ca) (w 0x3c423b4c4581b6 0x29961e98a64988f 0x30da624c867098d 0x312e16b82d505d6)))) (q (q (q (w 0x279a626c04f0435 0x541484c4f986e 0x276e4ed860698a3 0x4c0d28c370519) (w 0x2cdc006886698a7 0x143c56c84c718ab 0xbdc33e81dd173a 0x2e7659285ec95b3)) (q (w 0x258262bc05d0435 0x19f443885cf131e 0x263c1494c5985ee 0x173c0eb868b186e) (w 0x316e43882f70cfa 0x105c34383d317ad 0x16bc2d48c2b0fbe 0x19f443881dd0b9e))) (q (q (w 0x14fa20bc68305ee 0x86411e80110be2 0x168c4c781ab17f6 0x17c62e788710b52) (w 0x1a4c615c295183d 0x3174405868c98bb 0x77429b84c90b9e 0x317e43882f70cfa)) (q (w 0x1a4c14a85a91239 0x1314135854a98c3 0x31640cf81ad1742 0x75c0ee85cf049e) (w 0x316617b867d10e2 0x10ba62fcc6118bd 0x21dc62f8433154e 0x6440d682850d1a))))) (q (q (q (q (w 0x19f40ee85ad0b52 0x173c29b887105ee 0x1a3443b85f0954f 0x2a9c264821910f2) (w 0x21c417b867d03ba 0xb3c20b45f18a6e 0x71c02e898f0526 0x1a343498c5b087a)) (q (w 0x18ec2e7821910f2 0x77429b84c900c6 0x1a1443882f70cfa 0x10f462e44178be2) (w 0x105c0d6868d0d26 0x18c31d88710b9e 0x24da20bc5f10d0a 0x17c6215843106ae))) (q (q (w 0x105e62c84170d21 0x21c41688293041a 0x2e82553c2f70cfa 0xad262cc26705da) (w 0xbdc33e80630492 0x13bc62e868c98b7 0x18ec349843d0992 0x29f42a64c5d80c6)) (q (w 0x1a4c342843d18ba 0x2e841358bfb002a 0x75c0ee8097050a 0x316462d82d1154e) (w 0x19f42d785a910e2 0x16be031863b05ee 0x7040de84170429 0x13b220bc5af10e2)))) (q (q (q (w 0x105c2e745af8692 0x29f60078c1c882f 0x173a1d6c33b0759 0x18ea553c41713ce) (w 0x29f44824c1d8162 0x30dc2e7841718b3 0x2a9c2e7868b05da 0x29f2553c2f70cfa)) (q (w 0x21c262dc5cf082e 0x316461b4aa7954e 0x173c20b868b15b2 0x2b6643882f70cfa) (w 0x3152612c5c71849 0x86a62ac5cf082e 0x2b6443b8c5b0f6e 0x21c462a868d09e6))) (q (q (w 0xb4434985ad0b52 0x19f42e78aa70f82 0x2fdc61b487785ee 0x1a2c0d58a7d0516) (w 0x21c40eb85cf082e 0x2a9e43b82f70cfa 0x1a4c56cc2a90c29 0x18ec553880b0d1a)) (q (w 0x19fc2e784170b6e 0x19f443881dd0992 0xa2a43bc87705ee 0x2c4443b4aa7835a) (w 0x173c20b82f70cfa 0x21de1e98c0a882f 0x30da605c1b11835 0x31561468291034e)))))) (q (q (q (q (q (w 0x1a0a62dc5210d19 0xcbc0444c5d865e 0x317e05b8b368113 0x31865778bc71869) (w 0x13bc0e3801518a9 0xb4a631c1a709d6 0x18743204c6585d2 0x10540944c6785ee)) (q (w 0x1d240c744158b52 0x31ae390818e98d3 0x31b639181970d99 0x1d4a637c2f70589) (w 0x1aba638c52f0a56 0x19a2639c0bf05ee 0xbdc3f74c7581ba 0x31e609884b098ef))) (q (q (w 0x2242162c5870589 0x3ac63a48918b06 0x31ee1b6860e98eb 0x1c9a4aac95513d5) (w 0x15fc3774c7d8086 0x2643244c7f8b06 0x15b42714c81814a 0x15a413d44e3832e)) (q (w 0x3ac32b4c838486 0x26c3724c8581c2 0x1b3a643c6410cfa 0x3206640863f0136) (w 0x2202644c745031d 0x1bb433e803f032e 0x65c3ab4c8b8c42 0x271c3284c8d8dba)))) (q (q (q (w 0x25342f88474938f 0xd743af4c8f87ca 0x12ac1d3435586aa 0x324e05682909923) (w 0x17fc270855112bd 0x8f42ff495f8aee 0xaa40a68c06992b 0x2ea60ed8ba8992f)) (q (w 0x16ea64cc1db0f81 0x13042704c9b832e 0x5341864c9d8c0a 0x314c1484c9f853a) (w 0x906120827e9943 0x328e298804b1101 0x105a652c2fd082d 0xbdc2d84ca78612))) (q (q (w 0x32ae09885b09953 0x32b6298852b0e49 0x8d2657c1c10469 0x32c603e80790386) (w 0xe92659c24f0a99 0x254a65ac32f0a5a 0x162423349538312 0xb6c152830a996f)) (q (w 0x64460d4cb98b52 0x7340ef82050306 0x16942d484c310ae 0x27e425a4cbb8402) (w 0x68410c4cbd8262 0x330601d8302997f 0x309a661cc410dc9 0x2e4c3424cc580c6))))) (q (q (q (q (w 0x2c4a663c14102aa 0x1922589c58305ba 0x18a2663c165198e 0x5540b38685179a) (w 0xc3c1548cc98c92 0x32aa665c7370616 0x333629084db0fba 0xc44664c1651991)) (q (w 0x33464ea8c4e999f 0x334e397850f03b6 0x1b94669851b19a1 0xaa415286491626) (w 0x333c14a82a7105a 0x1cbc3968ccd1996 0x1ccc39b84b90d42 0x333e16d830c9627))) (q (q (w 0x130430285c3054a 0x331c62086e50b06 0x8ac11686b7199a 0x1cb4589821d044e) (w 0x2c4e39987370d42 0x1be218dc4db0635 0x7046134b139626 0x7e42ca82d1186e)) (q (w 0x1adc0ee8c410a1e 0x1be45fc82fb194a 0x1ccc58982f70dca 0x1822589c4b90e5e) (w 0x10fc12e8553164a 0x154e186857b0aee 0x4c458985270635 0x1a1451586668637)))) (q (q (q (w 0x18260a0815502be 0x2c444164ccd8622 0x331c2a94cd5852a 0x335466682270d6e) (w 0x1be418d85870dca 0x1f74350872d09e6 0x12ec39a873709b6 0x3334372431b9626)) (q (w 0xb4c07983e699af 0x261c522859119b3 0x32945fc89b9049e 0xc6c37c82f70dca) (w 0x12e458984bb0e6a 0x2c4e01581d48637 0x315266dc0ad0c91 0x8220f2c1e5015a))) (q (q (w 0x644589c2051626 0x33762e181b51836 0x284266fc1cf0409 0x60c6314a11835e) (w 0x2cda670c1ad1836 0x6741024ce3931e 0x7140e38ce2833b 0x339640581ad1836)) (q (w 0x339e18d87310972 0x33a64168cc70621 0x333c5924ceb99ce 0x1cb425e860519d6) (w 0x20b4663831b0d42 0x147c5314ccf99ce 0x333e3728131199e 0xa9c0ce81cf0b85))))))) (q (q (q (q (q (q (w 0x1cb418582a5053e 0x89c37287370d42 0x175466786b70a4a 0x33ae18d84bd0c0a) (w 0x32ac0c882bb0409 0xb6c2e181b51836 0x12f43028ceb05ba 0x1cc425c86a10e5a)) (q (w 0x149411386e50636 0x14945318ccf0d6e 0x4c43728ccf0d6e 0x1cbc670896a94c7) (w 0x182418d87310972 0x176e2ed8cdc999f 0x176a66ecccd14c5 0xaa4152864903ca))) (q (q (w 0x1cb466e8295105a 0x1cc425c86a10e5e 0x12f430282b70e6e 0x333c35b85250636) (w 0x310435b41e594c6 0x1ccc0f2821d044e 0x335466641e594c6 0x4c42d8857f0e6a)) (q (w 0x12f60f2851f14c6 0x12e427881af09d5 0x15fc2a9831b0e62 0x4c4350872d0b62) (w 0x79428f86090e6e 0x89c35b8ce1105a 0xc6c3988a63097a 0x2d1a0f2c72f0972)))) (q (q (q (w 0xc3c22e82dd05b6 0x1cb437284bd844e 0x1f9c67386b70d42 0xc6c2ae84bf0c0a) (w 0x12fe39b81e51992 0x332425f8cd50621 0x339c39a86b7044e 0x1cdc0f287e70aba)) (q (w 0x13ac5fb8c1a83cb 0xa8414c85c2897f 0xa8602586848533 0x302a0f2c1e50df1) (w 0x338435b45db8306 0x1cbc37c8bf905f6 0x1b9418d87310972 0x2c5a0f2c1e505ee))) (q (q (w 0x336c148431b81da 0x138414a82a90322 0x13cc3ee81e50622 0x1cc42908cc70e6e) (w 0x1be467486f919ca 0xaa4669864894c7 0x306c3984b47852a 0x8140c18191032e)) (q (w 0x1adc28781cd03be 0x302e66586f897ef 0x25c05481250d09 0xa5415482910c92) (w 0xaec102819108ba 0x1cdc0988525057a 0x2d1c6664ccb9992 0x33443244b478e6e))))) (q (q (q (q (w 0x146c66682950552 0x1cbc66586e5168e 0xca25a3c7370d6e 0xf8c3988ccb95a2) (w 0x17fc2a48191032e 0x14642c6872b0e6a 0x2fdc2c485830572 0x1cdc35b872f0dca)) (q (w 0x2d1c367882d199a 0x149437c85b11816 0x2d1e0988a630d6e 0x265c32480a90d09) (w 0xc4404b872b0552 0x71c194829107c6 0x172c0d384eb15a2 0x16342a585490496))) (q (q (w 0x1b9465d85190a36 0x33243ee87e70e5e 0x163639b855d0e6a 0x164464c8c630b95) (w 0x163439788111372 0x1f9c3ee855d0e6a 0x1adc37c8733168e 0x25822c6c73714c6)) (q (w 0x8140928191012e 0x336406b81cd0d0a 0xf8c2c882d305a2 0x1cac4dc8987049e) (w 0x15fc2c286e50e6a 0x6725a3c1310b0e 0x306c0da85b90ba2 0x32e410285170322)))) (q (q (q (w 0x157c29281d30a06 0xb442ed81e08a07 0x1b944dc824f0b22 0x1f742ae87350a06) (w 0x9cc6648b470b62 0x14940f286a10e5a 0x13fc39b81310d6e 0x145e2c38cd68a07)) (q (w 0x16c22edc9170e61 0x140c41687e70a2e 0x298c35b85250df2 0x192281c58d0262) (w 0x2b459b451780ba 0xeba2c6c311052a 0x18a402b88670a16 0x32f2531c3b5078a))) (q (q (w 0x1c6c6638a630b1a 0x1ccc29085230e62 0xeec4be871a8b1b 0xb746124a63876a) (w 0xc4418782a5054e 0x130c39884f309c2 0x1a8439685830e6a 0x2d1e35b8cc703ca)) (q (w 0x146c0e28c3705a1 0xcac42688650b2a 0xeec30683a506d2 0x145c10a803b0e36) (w 0x4c439781ad10ce 0x3184303451783ba 0x1f0427082ed0322 0x145c39884c709e6)))))) (q (q (q (q (q (w 0x16c45a386e503ba 0x9cc2c681310e6e 0x145e35b873303ca 0x140c28b8ce90d6d) (w 0x14433c45178df2 0xeec1e2871b0c52 0xa54588458d876a 0x176e26185da968f)) (q (w 0xc445fbc2951609 0x1cac2c68cbd1817 0x1ccc39a84c70b02 0x2a4150458d9992) (w 0x110410382910662 0x12d415d82950be6 0x32f41878311097a 0x1cb42c4872b14c6))) (q (q (w 0x1cdc09885250d42 0x301a150c32b1992 0x1b943038331852a 0x137c27081910542) (w 0x1634261873109e6 0x1cdc39981e51992 0xa8629281310b62 0x176c39a858319ad)) (q (w 0x16c415086cf105a 0x145c29281310e6e 0x1ccc28186f903ca 0x157426187348543) (w 0xa8425ec7370fba 0x3332150c5030e66 0x161c37284df968e 0x16c428184ff0992)))) (q (q (q (w 0x1be4150851f0262 0x161c372860912d6 0x147c37c81310b62 0x15cc25a45178542) (w 0x169c39b8cc90622 0x6b402b88b08b1b 0xf1431483bb0e36 0x141401d8b348bb7)) (q (w 0x176c35b81d30fde 0xed43f383bb0e36 0x13fc0f286e50b1a 0x1f9a2c6c59d0a3e) (w 0x131428b858d09be 0x1be415084ff0992 0x15c5d742a18a06 0x148429187310e36))) (q (q (w 0x1adc1178629043a 0x137e37c82a1044e 0x1382281c0530275 0x16e42e884f30332) (w 0x2ee435b4199854a 0xa8410e86f9044e 0x4c426f8b4489c3 0x66427985528a2f)) (q (w 0x66611682270456 0x145c0cc829f0aa5 0x13840ccc73109e6 0x1cdc0f286a10e5a) (w 0x89c35b8cc709be 0x1cd228bc6f90542 0x145c0cc84c31512 0x1ccc0f286a10e5a))))) (q (q (q (q (w 0x331c09884df0e6e 0x1be415082270d6e 0x89c35b821d1986 0x66639986f90542) (w 0x1f9c3ee84bd19c9 0x89c35b87330332 0x2d920ccc6f90542 0x138439884f30f6e)) (q (w 0x89c35b821d03ca 0x1be4150822f0c52 0x79639b81990a3e 0x131425ec1af16c9) (w 0x1adc10e81e509bf 0xa841178629044e 0x7960cc84ff0df2 0x137c3f38ce50fb9))) (q (q (w 0x18a40cc84ff03ca 0x874113822f0d6e 0xeca0ccc6f90542 0x4427641e59602) (w 0x137e02e88b08543 0x2582270c05d1825 0x16443345178356 0x163600789608aa7)) (q (w 0x32945fc80b317bd 0x66437c82fb0d6e 0x176e02c8b848ba3 0xbec35b8ca5059e) (w 0x1b945fc85d10df2 0x309a304c19905ee 0x18c4a946a1978e 0x1a8461b8c270fdf)))) (q (q (q (w 0x329435b85d10c12 0x1cbc37c8bf905f6 0x6660cc82f70dca 0xc322e8c0e70b65) (w 0xdd4288460985ee 0x153c52283e68d43 0x17de2fb8464905b 0x22424b5c3c11739)) (q (w 0x161c399489185ee 0x1dbc5c383ae948b 0x2a262c1873494c7 0x16ca2e8c0e30ba1) (w 0x12c1054b35813e 0xa6614c8c9c968f 0x332a5b2c0450b7d 0x1a125c3c4c30aaa))) (q (q (w 0x7e42884b9d9902 0x25c4cb4bf983da 0x2d1617b8b44984b 0x32a2631c55d0e69) (w 0x71c5064c9d8b0e 0x2e1e28c8b86941b 0x243a65dc43315c1 0x12c1814cc388f6)) (q (w 0x33260218c00998f 0x332e28f85210ea5 0x1972666c29f0619 0x159c3ae4ccf853e) (w 0x28f41234cd18ac2 0x28f611288dc848f 0x1072669c6010db5 0x91a66ac313062e)))))))) (q (q (q (q (q (q (q (w 0x2eba045c17b0116 0xd0462d424780ba 0xcbc3be4baf90c6 0x336601280d099af) (w 0x291a626c1dd1899 0x6440324cdb8ade 0x2fc4db812899bb 0xec2544ce18cfe)) (q (w 0xf141dd862699cf 0x15bc2b586d699d3 0x33b6118821699d7 0x2ffc33d4cef83ae) (w 0x33c657086f697ff 0x2aa645d8aa90c7d 0x249e45d89270c85 0x102c640809d0c75))) (q (q (w 0x190c17d863c99e7 0x8cc0cf821899eb 0x33e630086c899ef 0x22b2350c5190d41) (w 0x103423248ad839a 0x16042c2875899f7 0x236e29788da99fb 0x602523c29f148d)) (q (w 0xc3c15382a505c6 0xc0267fc22708ba 0x340633883018902 0x492681c29f08b9) (w 0x106267dc4b119f6 0x1156258812508aa 0x1c9a682c87f0e99 0x1b22683c7250afe)))) (q (q (q (w 0x1c92684c9b70952 0x3322685c71d0b0a 0xa7c30f4cc9844a 0x342433f4d0d8c6e) (w 0x2aee2848aba9a13 0x343e37b80430c45 0x1dd2688c57f0e91 0x29243474d13861a)) (q (w 0x121424185ec9a2b 0x19ec66686929a2f 0x3ac2c48cfa9a33 0x2e361978b8c99f7) (w 0x199268dc2df1999 0x384332497992f2 0x133c2ba40e18e3a 0xa5414844cf89a2))) (q (q (w 0x82418881910aeb 0x19742b186749a3b 0x1cac05286d09a3f 0x30060e68c009a43) (w 0x348e0aa82fd0621 0x11fc259838308cd 0x1cfc2bf87408707 0x6c45dd446799fa)) (q (w 0x2eee00e80ad00a2 0x1b1a67ec031022d 0xbcc67e4d2581d6 0x349e04680ca99fb) (w 0x34a604682f10229 0x328a45fc8bf0eb5 0x3234651427584ea 0x34b62ae87269a57))))) (q (q (q (q (w 0x2bfa64cc2ed1931 0x92c5514aff855a 0x15845234d2f8556 0x34c654a82d2948f) (w 0x1a42699c4330811 0x59c30c4d358afe 0x318c39b4d3782be 0x6c42624c6399a2)) (q (w 0xa7c21c857a9a73 0x335e2b78cd69a77 0x4d6053804d0269 0x34f617582e71741) (w 0x1ca2667cccf0ce9 0x30c269fc6cd053e 0x1b3a6a0c44d053e 0x1b3e67587310ada))) (q (q (w 0x243a6a1c481121d 0xbc45c44d4582be 0x159c3aa4d4785e6 0xc3a441c8830e62) (w 0x157c3464d4985f6 0x57c3324d4b8d26 0x353e1218bec9a9b 0x30e26a8c2af01a5)) (q (w 0x20343304c398ace 0x355642985b09aa7 0x15ac20c832d0835 0x106e0a48660865b) (w 0x1982507c1d3141d 0x160c36f4d578902 0x356e0f6818e9ab3 0x357634885690cf5)))) (q (q (q (w 0x357e2b485650dad 0x35865c4858718d1 0x31fc37885870eb1 0x1cd42bf87329ac7) (w 0x359e3f485b09acb 0x35a637185870e49 0x29419784391445 0x1bcc0e9875a9ad7)) (q (w 0x1d0c2b186d09adb 0x1bcc2c3875a9adf 0x1a3c2c3867c9ae3 0x1d6c2c287429ae7) (w 0x35de2c2873c9aeb 0x161c36c4d798ea6 0x12c33e4d7b8d8e 0x160c3484d7d8dc6))) (q (q (w 0x19f42c486869aff 0x1b1c2b186f29b03 0x36162b087289b07 0x361e2c085890de1) (w 0x36260aa814f0c85 0x361c37385830e81 0x5540b2863a9b0f 0x192c2c486409b17)) (q (w 0x192c2c086529b1b 0x1b442c486c69b1f 0x10ec04d84549b23 0x53c0a4863888ab) (w 0x18ec0ac86569b27 0x110c39441599b26 0x34d43474d938c8e 0x2dfe2c28b7e9a6b)))))) (q (q (q (q (q (w 0x1bca6cac73b031d 0x18bc0c74d978886 0x36663e587048c5f 0xeb26cbcd970c81) (w 0xeec6c943ad86fe 0x18ea6cdc4b10966 0x185a0a9c15302c6 0x54e0a9861b029e)) (q (w 0x1caa6c2cd850e35 0x199a6cec7430ac2 0x18aa6cfc6750ac2 0x18ac4b2871d0086) (w 0x3b416a49658a4a 0x368e1bc8b069b43 0x1d4a6d2c00d12c1 0xa426d3c6ed0b0e))) (q (q (w 0x2d5c21749339266 0xd0c47585471b53 0x1bca6d5c4db134a 0x2d026d6c6ed0abe) (w 0xc8c2274daf80a2 0x2e40d889609b63 0x1d526dac4c51b67 0x1d726dbc55d0abe)) (q (w 0x23ac6d44db98aca 0x211c1d84da98686 0x36f60098c1a9b77 0x1d5a6d4c4db1b51) (w 0x13a26dbcdb71b72 0x34b439444e989aa 0x36e61a1842e9a5b 0x1c72522ca450dc9)))) (q (q (q (w 0x113a6dfc6e30b12 0x3706215843106ae 0x29d26e1c3430f91 0x217c2ad4dc5867a) (w 0x265c334485f91f6 0x2a2437248fb933a 0x69c0e284ea933b 0x37262af87449b8f)) (q (w 0x11ba6e5c3c50c31 0x2cc5044dcd8362 0x13405b813c9413 0x37462af875a9b9f) (w 0x1ca26e9c3e51535 0x18d26eac6370086 0x2dc4144c7d98fa 0x375e10087609053))) (q (q (w 0x351a679c27319e5 0xbdc1634d4785de 0xb1617b82c4858f 0x2a3265ac4a71969) (w 0x12645134a8d8946 0xf662c283d88933 0x327a513c5610565 0x169c20a4c9f85f2)) (q (w 0x169e17d877a882b 0x335a3bdc5631a75 0x158c2dd4cd78a5a 0x2e1e26c8b868b77) (w 0x236a51ec2fb1479 0x14b45c648db860a 0x340e1828d02971b 0x283a69dc5811a9d))))) (q (q (q (q (w 0x14c41034a0f8b0a 0x376617c88dc9a9f 0x30e2255c4ab1095 0x149c45e484b8afe) (w 0x30e620b8d18917b 0x96a196c4a10659 0x129c044425b899e 0x128626185488113)) (q (w 0x2dfa253c2f71905 0x15ac5c644a38946 0x2e362b78d3a96ff 0x12aa507c2f7141d) (w 0x5245c04c838612 0x22f62bf88bc9703 0x22267fc2fb19fd 0xc8c2f240898ad6))) (q (q (w 0x17965eb83e907f6 0x28a268cc1ed03c1 0x29f43fd4d3b81e6 0x2dc0798abc9bb7) (w 0x376e1488ddb157b 0x377631584810c31 0x1d4a6efc1f3031d 0x12ba6f0c6510c2a)) (q (w 0x2dc5584de399d2 0x317662e868c9563 0x18aa6f2c0d71305 0x18826f3c6350b02) (w 0x37ae31a8de98b06 0x194c6f6c5830c81 0x19442c386409bdf 0x18842c4862a9be3)))) (q (q (q (w 0x1a142b386909be7 0xfc11488809beb 0x37de616857a8453 0x32d240dc81b0dc9) (w 0x37ee0218df9877e 0x194266accd50e15 0x21226fec733087a 0x10e43724849833e)) (q (w 0x37fe21c83f48dcb 0x1b8a53ac32b14e9 0x157c6544e0195c2 0x36a40df8dbc9c07) (w 0xca258ccb19121a 0x14a43914ac99592 0x1bb42c4873c9b7b 0x381e29086ec9c0b))) (q (q (w 0x30c2704c1e30429 0x19f2705c5cb0872 0x160c54c4d7f9afe 0x160c3764e0d9712) (w 0x38462c186f29c1f 0x2a243724e138eba 0x1bca544ce130872 0x161c6fe46e58dca)) (q (w 0x241a6fec81b1ae2 0x24c5584907847a 0x385619589dc9563 0x13b247dc09711f5) (w 0x14843ab4e1797e6 0x386e1548c069c33 0x38766c48d8b0cfd 0x19020b1c1630c45))))))) (q (q (q (q (q (q (w 0x26ca70fc6df02ca 0x388667489b380a6 0x3362711c5850df5 0x2d0c2cd4cd9855a) (w 0x207c1944e2585aa 0x300416b4e27866e 0x1c9c2c0871c9803 0x38ae2ba8c069c53)) (q (w 0x301a688cd110e99 0x190a2b9c5b10ae6 0x10ac0cc416382c6 0x1192716c4330872) (w 0x106c33f4a6594ca 0x25e64bc86e28837 0x29ae04b812514d5 0xc42717c3e10a99))) (q (q (w 0x1c1229ac4b50a6a 0x1bea718c7030afe 0x1b8a719c6df0b12 0x355c37d4e358b06) (w 0x14d629a85b09aaf 0x106c0af81550cad 0x1bdc0aa86828837 0x38e624884749c6f)) (q (w 0x38ee38081550d19 0x1c0c37d8a3b0ded 0x38f60aa8e329477 0x38fe4828bf90475) (w 0x170a720c2630231 0x124433a45c385ba 0x39160b48c209c87 0x391e0bd817d0a7d)))) (q (q (q (w 0x392638085270e05 0x392e36f87830cfd 0xad24c9c0eb1325 0x39364528063037a) (w 0xd6e1ab835b01a1 0x1bda637c2df18dd 0x36f43a94bc19782 0x19442bf86529b7b)) (q (w 0x1d542bf87529c9f 0x149c29687249ca3 0x149c3474dbd9b7a 0x59430b4e538d1a) (w 0x38f46c0461782ce 0x19840ae86229c7b 0x55437f4e559a6e 0x23b44be4e578d16))) (q (q (w 0x2a5c1944e5986f2 0x2c1c1a384c6952f 0x1faa72dc37911aa 0x6ac26f4e5d849e) (w 0x398670d863a9cbf 0x86410d81c1173d 0x399607987fa9cc7 0x2e40d5805915ce)) (q (w 0xa3c62a82549ccf 0x13f45f981850306 0xfac4a5428f89aa 0x15547174e69923e) (w 0x39ae0a08c069c5f 0x2bd2736c3ff0199 0x2d5a737c323071e 0x145456844e989d2))))) (q (q (q (q (w 0x2e766798b9c96af 0x26ca679c0971349 0xf8c4c64e718156 0x1f6c2624e738646) (w 0x1fc0fb80389ceb 0x2aa418841f780f2 0x39e61a28ae29cef 0x188243ec2d910f9)) (q (w 0x2d459d4e7b845e 0x39fe1a388d49cfb 0x3a0626984d70a19 0x33406982690129) (w 0x3a162b186d89d07 0x1bca743c9270d91 0x443cd4e899bb2 0x23ee47d842a8f37))) (q (q (w 0x3a2e0a881470c31 0x34563438d150d05 0x34524fdc13113f5 0x157c3914e8d9a96) (w 0x28145f44e8f8e52 0x1fea748c6fb0c96 0x4c46aa4e938f36 0x3a560aa87029aab)) (q (w 0x189a74bc1550df5 0x1bea74cc6f702ce 0x18ca74dc62b02ce 0x3a5c3434e9d82ce) (w 0x3a7e74a868e9d2f 0x194246cc8d90df5 0x1d6a750c70302ca 0x2f343104e859d0a)))) (q (q (q (w 0x1b7c70f81671d47 0x3a9e0aa890e9d4b 0x2e6a536ca6d0ce1 0x4c45da4b9b89a6) (w 0x3aa60a08a28976b 0x3aae37b85290e05 0x3ab637b852d0e01 0x3a4a564c87f1591)) (q (w 0x157c3804eaf81f2 0x148c3924eb18e0e 0x4145bc4eb38a3e 0x3ad64fd8d1496f3) (w 0x2de275bc1311951 0x2c525bcce93016e 0x4c42594b1580b2 0x284e3cd8a129d27))) (q (q (w 0x27b637b89ed0c8d 0x4f275cc9c10d1d 0x3aee05b87fb020a 0x29b275ec3bb0e39) (w 0x29b609882f71492 0x3afe21580b711fd 0x3b0638e89970d05 0x1ca433289a10c8d)) (q (w 0x1a3a4d0c2f70dee 0x29b425183d311f6 0x1d4a47dc131190a 0xcfc4ba4dd19ba2) (w 0x214c0af8d1e9d87 0x29244e3875a9d8b 0x13544eb49c78262 0x27046e84ec789a6)))))) (q (q (q (q (q (w 0x2706098847b138e 0x1fa47588dcf0c2d 0x27040a08ea11492 0x2a924e0c47b1d22) (w 0x271e5248749067e 0x1992764cd431a3d 0x19a224cc71d0932 0x126453686fb1a8a)) (q (w 0x3afc1e98eaf0fd2 0xadc23d8adf098a 0x4c470187288933 0x2de43f44a6d8e46) (w 0x2704055842f138e 0x3acc42e82f714da 0x131475f83d30932 0x14f24e0c2b715be))) (q (q (w 0x1cec7488aa5067e 0x11ec24c84951382 0x23ee20d88fa8933 0x209c32380b11325) (w 0x1a0c16f8ca914e2 0xbdc37b87290cca 0x4c46cd49938262 0x2174764813114ca)) (q (w 0x264c47d8c85056e 0x106c75982b710ba 0x264e487871c91f7 0x126423d841b11f6) (w 0x352c63d8dd091f7 0x10ac05888fe9383 0xbdc75a49c787a6 0x23fa532c2b710ba)))) (q (q (q (w 0x10ac56480b1098a 0xadc6cd8a6507a6 0x37145524a6d8262 0x3ae263dc7211d82) (w 0x31ec4fdc13113f6 0xadc42e8ac907a6 0x31ee23d84950926 0x29b463d89c11d1d)) (q (w 0x2706249849508f6 0x11ec56483d313f5 0x3872249c493092a 0x271e15b8a65138e) (w 0x271c6a581551d61 0x270471b8493098a 0x126415b885d08f6 0x3a5c487449391f6))) (q (q (w 0x11ec24c84930e3a 0x12662c984f48927 0x16240708a5d1341 0x309421740e18262) (w 0x29aa1a0c341067a 0xb7c61c830d0552 0x392c3c186570d26 0x11941e9842b012e)) (q (w 0x162415b82f70816 0xca2232c131190a 0x135c1cc8a0b0682 0x125a1a0c4f50986) (w 0x13d426183991416 0x182616f86088f07 0x38623d890f01c1 0x1b4247dc31d13dd))))) (q (q (q (q (w 0x1d0c37d86691a36 0xadc17b8eaf01c2 0x384232899281c3 0x9442a540e188f6) (w 0x2a940c684d309b2 0x32bc040446596f2 0x4460698111112e 0x1fa4655890f1b7d)) (q (w 0x11ec24c876916f2 0x38424982b705ee 0x11ec1a08992912f 0x26862c48eb68683) (w 0x264a4e0c3bb0d05 0xd0423d87691342 0x1d424c9c493112e 0x2e456649c79b92))) (q (q (w 0x1fa44e38aa513df 0x38444b83411326 0x57c33440e18926 0x1fa44d083418df6) (w 0x106c24c87691d5e 0x225e15b849301c2 0x119655284651cad 0x1da42c48b791acd)) (q (w 0x124c17b88970932 0x352c2d849938262 0x4c43b482f702aa 0xbdc75885b093f7) (w 0x264c4fd81310b12 0x38424c87690b12 0x44406644938926 0x9c5458b790ffe)))) (q (q (q (w 0x236474d8e970156 0xadc44b84650926 0x58a070c0e10282 0x201c5fe41118c2e) (w 0x264517416384a2 0x124e6a686f688cb 0x12660988ec50961 0x191a2d8c41b0961)) (q (w 0x1d22403c6f717d2 0x3a4244bc7211492 0x124a4c9c73b0f46 0x27ee09884b1093a) (w 0x297609884930961 0x27fe38189ff0ce1 0x50461080d7196d 0x16c4098836d18f2))) (q (q (w 0x27ec24c8a5d13fe 0x113c21982f708f6 0x1624070840111f6 0x27dc74744998262) (w 0x12643c189fb0b63 0x10cc17b847b0b12 0x19a224cc13101c2 0x11ec24c86fb13d2)) (q (w 0x126609880e10866 0x1e8c4f4c49d13d9 0x27b60988433112e 0x27de09889f7104d) (w 0xdb4463860f1a95 0x378a4fdc8651ba2 0x4c423d8ebb009a 0x27fc6c584b093ff))))))))) (q (q (q (q (q (q (q (q (w 0x26da4ffc13108f6 0xdb4306803b1d76 0x27ec63989ff0e06 0xd8c1ab89f7100e) (w 0xadc23d844f06c2 0x27de09884010866 0x21fc4e3841f09d1 0x27b44fb87a309a6)) (q (w 0x125407082f708f6 0x27a243fc5890932 0x1c824f4c1310866 0x27a64f487a3093a) (w 0x11ec2278bf50b61 0x16c609884010866 0x1e8c26b84f5138d 0x162443f89e90b62))) (q (q (w 0x125407082f708f6 0x126424a89930932 0x1c0a070c0e108f6 0x25044b044999492) (w 0x21fe2c6813c8b63 0x25064578dd7040d 0x359a4c9c2fb13bd 0x9345cf49df8262)) (q (w 0x27b64c78a4e93d3 0xb4a403cd93100d 0x2fea4f4c2d513d2 0x4c409349f7849e) (w 0x27ee5da8622824f 0x19f24ffc03103c1 0x297636f81551d4a 0x2252230c13108c1)))) (q (q (q (w 0x7346a7489581da 0x29ae1a487f894cb 0x29b61a481af09dd 0x16c2545c0d7024d) (w 0x8745be45b18172 0xe641c6884c9593 0x274e1fd89d28733 0x19ea4afc29f12bd)) (q (w 0x32ca566c6cd1d4e 0x243a1fdc3fb080e 0x2974487440782ca 0x2de6227879a94bb) (w 0x29725cfc9d3092d 0x38607086e308f6 0x18aa44bc8970e75 0x12c0934a5d947a))) (q (q (w 0x1d442b18896976b 0x126624c86fa97d3 0xd4421f809f0bed 0x12cc25881250706) (w 0x199434180df0262 0x342c38f871d0e52 0x2ac71086b4824b 0x201c2498d030966)) (q (w 0xd4609886f70e52 0x330c524815f0ce1 0x19a41dd8b0c8963 0x1264098847b0962) (w 0x1264762890e8933 0x243a1a8c47b06a2 0xd4420d81250836 0x49629b847b0816))))) (q (q (q (q (w 0x1b3432e8d450d91 0x1c0a092c47b024a 0x1bda1a8c67102be 0x11ec48982f9121e) (w 0x49430e81410b9e 0x56c30d412581c2 0x34fc60344998cae 0x12c2259ccc30963)) (q (w 0x2b2418845f7921e 0x34dc5e68638900f 0x106c249840702be 0xe6405f847b0966) (w 0x38409289d3092e 0x245c36444078262 0x12e420387010e0e 0xe341cc850d017e))) (q (q (w 0x164c4e98769092e 0x4943c187e901c2 0xe645cf44078262 0x38409284070f52) (w 0xe6604b84aa824b 0x3b0c098847b1b35 0x158c0aa8d14880f 0x12ce0aa86928927)) (q (w 0x8ea3c1c1550cf5 0x7b4082810f00f2 0x1e6c4f689e90436 0x262c1b084f706ca) (w 0x1ca248bc1af14d6 0x245c05f8d03121e 0xbbc23d8be9154a 0x245e098859309ea)))) (q (q (q (w 0x11ec48b89131599 0x2a9248bc12501c2 0x245c3f48897080e 0x2fa203c125092a) (w 0x101c1bd884d0bee 0x494070849508f6 0x124a203c1310b26 0x1e0c259859309ea)) (q (w 0x101c07081411456 0x5547464493824a 0x17de7618e1c89eb 0x124c27a8b9b154a) (w 0x125420381411456 0x2132203c12501c2 0x124e24a859306f6 0x13d62038cc30ded))) (q (q (w 0x13d40a08a2b0bed 0x125420386ff154a 0x173a203c12501c2 0x49420387a917c2) (w 0x1614325412581c2 0x285c36844078ca2 0x163c6da89b8892b 0x2b8227ac12501c2)) (q (w 0x113c2d845f79b2e 0x2a8c156818e8b63 0x125c19285b11a5e 0x32641fd824f11f6) (w 0xfee09280e109ea 0x2400780771281 0x21c44308961195e 0x43c05c8b11039a)))))) (q (q (q (q (q (w 0x1f043b480ed020a 0xbbc2498db31612 0x13d40708c9907f6 0x3a2c24c40e1824a) (w 0x158c2b4875c824b 0x1b6c2ae86dc87f7 0x14a43ad449387f6 0x4c409444978e52)) (q (w 0x126609884b48253 0x118a095c1310255 0x4c425744638262 0x1076098841c895f) (w 0x11a220cc1310831 0x4c41d144698262 0xe9609883a48747 0x1e421d3c131074d))) (q (q (w 0x4c44b744b58262 0x16c60988a3689eb 0x2d121d0c1310741 0x4c405f47918262) (w 0x21860988b2a817f 0x29fa3e9c1310fa5 0x4c464e48978262 0x25060988c72922f)) (q (w 0x33ea4b7c13114f5 0x4c467049d38262 0xe0e0988382942f 0x11524dfc131137d) (w 0x4c44d544558262 0x1ed609887b49357 0x28ea51bc13119a9 0x4c429a4a3b8262)))) (q (q (q (w 0x15ce09885728a6b 0x2d724e5c1311395 0x3410d41318262 0x345e84287850e) (w 0x29ee06b84689493 0x29fe6408b9d0cf5 0x288a564cc8b0d8d 0x5c6284acd813a)) (q (w 0x2cae1958a22961b 0x1a1a5a2c32f074d 0x86405f4a8d951a 0x2e6e197841c96bb) (w 0x288a5cec3690745 0x344704b9f865e 0x2f4628a890c91c3 0x301a5f0c32b0749))) (q (q (w 0x10ba13ac22704ea 0x29d41d24be997c2 0x2ff623d8e9294eb 0xc4261cc04b0969) (w 0x35c5174c518b52 0x87467180be98e7 0xec0944c7b852a 0x264c63d830c9903)) (q (w 0xec25a4c7b861e 0x32760a0830e9917 0x70450688490991 0x2cdc1498953186e) (w 0x266c3934ca9835a 0x12c42c87269967 0x89c38248598076 0x33565708726996f))))) (q (q (q (q (w 0x1d7259ec0b91679 0x16742d285a90ae6 0x3386348870502aa 0x3a4a671c04b0749) (w 0xe2c1e54cfb876a 0x346e552811a9a2b 0x12d2625c0f11895 0x34be05886911c3a)) (q (w 0x1c1459b8c5f012e 0x36dc433803b18c6 0x34ba62fc3fb0db6 0xfec36d8097016e) (w 0x59c1884d2f8e0a 0x97c54c82310c6a 0xa5469782930382 0x85401d821d18be))) (q (q (w 0x318c38285a910ce 0xfec36d8db7035a 0xab46548ae698bf 0x36dc0d682910e9a) (w 0x2b9a697c3fb0db6 0x317c6978a9903ae 0x6b4148829304be 0x2e41fd86db1b6e)) (q (w 0x317e1fd86db18c6 0x1262670cce10931 0x2a43294d2f876a 0x1b6c0aa81650d22) (w 0x1a4269bc70507f6 0x35161fd86db0166 0x3382668ccd10e69 0x1b0c08e8d37076a)))) (q (q (q (w 0x229a670cd4518be 0x36da041c3f70106 0x317c3618ce110b2 0x16a40948cd11a8a) (w 0xfde6a28d37012e 0x21401781b71705 0x4a40938209040e 0xbe188830f04b2)) (q (w 0x1262042c0510c69 0x16742d285a90ae6 0x1b6c1fb8a5684b3 0x16a4188829507f6) (w 0x317c3618cb70e0a 0xfee2198ade87ef 0xba1fbc3f71b6d 0x10cc24c45738096))) (q (q (w 0x194c5e6863490b3 0x5540b281670d22 0xfde38283f7114f 0x32aa52bc5251955) (w 0x14c46554b8387ee 0x32de21c84ae98bf 0x194a668c2f714ad 0x229c3824ce1814e)) (q (w 0x1ce039811a914f 0x358c69bc37919a9 0x1d3447c8bef1a8b 0xfe418f8433114e) (w 0x32841558a989a9b 0x180404b86db13aa 0x112c6a7c74d145e 0x2d0466a4d678816))))))) (q (q (q (q (q (q (w 0xec04b8d670e6a 0x1d3406b8127145e 0x359e2d18433114e 0xeec25580971571) (w 0x1b0c1d7844b0e4e 0x19c0ee850902de 0x45416a803700e2 0x168c4538d670232)) (q (w 0x166c28d84050646 0x35346c382ef08ce 0xda033c3f90806 0x28ac08c807182d6) (w 0x146c033869101da 0x361c23382ef0b36 0xc8c20284031a9a 0x101645384f480cf))) (q (q (w 0x18d2567cacf0b35 0x10cc515816b080a 0x62428d8bc4880b 0x46403881149a9b) (w 0x194c538875c80e3 0x359e2d1874d0f46 0x361c6b18d371045 0x101621988a7080a)) (q (w 0x10cc4538d451b0d 0xb542848ace9a6f 0xec5458d4585a6 0x229c233837b0762) (w 0x34dc17787c70b46 0xca41ab84050d22 0x2fba6cdc74d00ce 0x2bf46cd4db587d2)))) (q (q (q (w 0x34de0338d371b6a 0x361c6b183771acd 0x13a26b3c2d905de 0x15443aa859b0a0e) (w 0xfdc6b185790c2a 0x2b3a6cdc75d0866 0x2d446a282d31686 0x344a54d4581e2)) (q (w 0x35141bd83b107d6 0xd5c32982a91b36 0x1d343e383290f46 0x1c146b3875d00ce) (w 0x1eb436d4d459a6e 0x15442ad826b1546 0xe3c227859b159e 0x1d746b38d45063a))) (q (q (w 0x19c21983f70e0a 0x386c32947ad9a6e 0x34de3a687a31547 0x351628c8acf05a5) (w 0x1d2c1d585730e4d 0x167c2d186a90e2e 0x229c194835706ba 0x2da43618705044e)) (q (w 0x30e26a2c74d1a8a 0x168c5da4c39814a 0x270c3fc84c69acf 0x255c3938d67017e) (w 0xca41ae835706c2 0x35c2d188a70e9a 0x113a6a2c4671a8a 0x131c57e8d9b957e))))) (q (q (q (q (w 0x351418e85190a1a 0x1a44177846707d6 0x19c3d68c47080a 0x34de69b875c880b) (w 0x14426a2c2f31a99 0x1b0c0ef8d370a32 0x29ac3aa4d379ac6 0x194c3ae82a90c2a)) (q (w 0x1d3419487a306c2 0x156c0c284fc9b8b 0x372628c831d0b36 0x71c0e480cb0f29) (w 0x4240868a990736 0x13b46e482f10206 0x14644d684c7035e 0x1c146a28d371b8a))) (q (q (w 0x2bd423b8421083e 0x10146c38d6308e6 0x19e45380670f5a 0x194a086c2fb1955) (w 0x10e422187351ce2 0x4f40b68aa28737 0x338202ac055114e 0x1b0c45380551c36)) (q (w 0x1563ae88a719aa 0x5b46818a090db5 0x229c02a84430ca6 0xca202ac6c30eba) (w 0x11cc1ef8405935a 0x1a423d6c74d1062 0x2a8e06b80ed1ace 0x167c11388a70ae5)))) (q (q (q (w 0x1d2c38b86a90b46 0x10e43ce873499c3 0x14940864d378866 0xd741ab897c9b8b) (w 0x329e65384549b93 0x31e26e8c4331a5d 0x2141d84de38866 0x229c74983b5078a)) (q (w 0x1d34552847b0676 0x380e0b780cc810b 0xdba62cc1dd18b1 0xdbe3a68a99186e) (w 0x244609f89110271 0xe742d181231475 0x30fa091c5a9083a 0x35c51d4c3f865e))) (q (q (w 0x25c22885a3027e 0xec1d34a3b8cfe 0x48c1ce85ad1476 0xcbc27f836d08a2) (w 0x3cc23b4123987e 0x30fe21e87069477 0xa3403189bd0c85 0x93c6cc49bd8902)) (q (w 0x198406b80b3137a 0x26f607986fb01da 0x5040ae8a090c45 0x11bc5888abc9b33) (w 0x26f437c80931c43 0x26f607686611b32 0x3cc37d843b17a9 0x5c417b86df0282)))))) (q (q (q (q (q (w 0x173a5eac0fd017a 0x190c031816d1622 0x2f5617b86df17aa 0x5460f82ff0e01) (w 0x1c1c37c843d0526 0x33bc67b8c3717f6 0x21c42e785a90dfe 0x1b7c0318643052a)) (q (w 0x30ac38342ff85ee 0x18c3218c3f0e02 0x2ede5db8622983f 0xeca61fc43d1445) (w 0xb3c2f24d999202 0x21c452485ce9c97 0x3a361df83a49d17 0x21c2748c3d70245))) (q (q (w 0x253a752c5cf0356 0x1c0c4a7c4c91d22 0x1b7c006801500ca 0x1be4382887105ee) (w 0x1b7c5888ea50172 0xa42748c5cf05ee 0x173c7488ea59d4a 0x37e66fc86229d23)) (q (w 0x2922752cea50b9d 0x6ac00680651c96 0x1b7c43885cf073a 0x2e40d5828b05ee) (w 0x3a4437d8ea51622 0x173c43882f70dbe 0x13bc1b489509d23 0x17400a81cd0766)))) (q (q (q (w 0x16b42d181ab18ae 0x1c0c3828e910dee 0x21c42e78b110992 0x29224a8c2f70dbe) (w 0xbdc36f895103ba 0x21c40f585cf10e2 0x2f7c43849518b9e 0x307c4a84e918b9e)) (q (w 0x18c748824f1952 0x1b7c43885cf12a2 0x254260fc6ff05ee 0x398a615c7071856) (w 0x254474882490502 0xbdc36f88710b9e 0x10cc61542818dfe 0x307c37c82810f36))) (q (q (w 0x3a441278ca90e02 0x21c417b86df0dfe 0xa064a880630b9e 0x341404c1f9d16) (w 0x70417f823a9857 0x307c0eb8c2b0432 0xa1443882f70dbe 0xa064a885cf0502)) (q (w 0x15443838e870565 0x29c32185a90a92 0x253c38242b38502 0xf4c09142ff8e06) (w 0x1c0c27782b30e02 0x1ea44ac86f705fe 0xa0437d8013002a 0x48c25c8adc8247))))) (q (q (q (q (w 0x544ac86f706da 0x1ea42d685a30026 0x1bec3818281177a 0x30a41da81608247) (w 0x1b7c30e81410f52 0xa04053864305ee 0x190c24d86c88567 0x2f5c1e98281014e)) (q (w 0x18741598123025a 0x48e14082f70dbe 0x48c096c01300c9 0xbdc36f87a9177a) (w 0xe8a091c2810166 0x10ec57042b3877e 0x69c0e382a085ff 0x1bfc62a88a50eea))) (q (q (w 0x48c14080f3027e 0x29f2150c2f70dbe 0x3cc09f82a10fde 0xa0409182f70dbe) (w 0x1346fc893e8543 0x3cc091813f0076 0x1c0414082f70dbe 0xda41d342a18542)) (q (w 0x4fc1508bbc8b9f 0xbdc36f86fb01e6 0x4e2150c1230502 0xbdc36f861d137a) (w 0x102c14087f70502 0xefc15084510246 0x21c650482808fdf 0x19824a7c1ad09dd)))) (q (q (q (w 0x5040b584390602 0x1872180c2a10502 0xbdc36f830110e2 0xc043f786228603) (w 0xd1c03289588603 0x11a23f7c05f035e 0x12b4330487186d2 0x16c09f80d701da)) (q (w 0xa8409182f70dbe 0xf5c18086f70502 0x1ea2180c7070542 0x12b617b86df0b1a) (w 0x19842408bd513f5 0xa0417b86df01da 0x187409f81410542 0x1b7c14081230a2e))) (q (q (w 0x21fc30e451785ee 0x163614082f70dbe 0x145e3d48bbd0a2d 0x258414689bd1c99) (w 0xbdc36f8281049e 0x2eda28bc1230a2e 0x1c1243fc03b00a6 0x20b228bc3010a2e)) (q (w 0x131400b8c57059e 0x1634097840b1b32 0x1ea43f783010e0a 0xa8422885170dee) (w 0xbdc36f82810246 0x20841b48a3e8fdf 0x1fbc032801712a3 0x4bc06b82a10f52)))))))) (q (q (q (q (q (q (q (w 0x1c1428b86f70b1a 0x3b433081230602 0x26f414082f70dbe 0xa8614082f70dbe) (w 0xa8442784ad027d 0xc0438285170dee 0x1872091c1230502 0x2ef409f42a19562)) (q (w 0x1be405a82808603 0x2f2c49a44ad8246 0x16365fe84768a2f 0x24c12784ad1bb5) (w 0x48c37c82f70dbe 0x12b418047ef8502 0x1982180c7ef0502 0x3cc37d80ed172a))) (q (q (w 0xbdc36f82810602 0x2ecc3e78934937b 0x26f438189c300ca 0x3cc3f787a9073a) (w 0x1be41508301025e 0xa0417b86df0246 0x1bdc1a289508f9f 0x3cc33086fb0f9e)) (q (w 0x1ea418080d701da 0xa0409186f90fde 0x1bea180c2f70dbe 0x3cc1a2866112a2) (w 0xbdc36f80d701da 0x1be418088290f52 0x4fa3e7c2810246 0x20543e784ad895a)))) (q (q (q (w 0x1be418088290dee 0x21fc3e7c2810246 0x2f6c37d8ac50e06 0x1be418088290f52) (w 0xbdc36f82810246 0x1f3a256c281095a 0x198424080d70946 0x12b407986fb01da)) (q (w 0x128e17b86df0502 0x128c381851700c9 0x4bc33086fb0902 0x12b406b80ed01e6) (w 0xa8418088290f52 0x1b7c14081230df2 0x32aa091c2f70b46 0x37c6a942818b02))) (q (q (w 0xdb423442a181d6 0xe361c6837a8603 0x1b22251caef15ed 0x3a1a256c643013a) (w 0xacc31145179552 0x1f3e40580be8567 0x49a3f7ca8b05a9 0x31c46554815807e)) (q (w 0x2546652812290ff 0x28d23d4c7a9017d 0x32aa4dec50d0716 0x28ba4fdc2f70b06) (w 0x28d60a38045166a 0x1bda51fc1dd100d 0x7646764ab19a7e 0x4ac20983a695bb))))) (q (q (q (q (w 0x2e563f38caa8827 0x205a5d9c47b18f1 0x49a40bc021015a 0x9dc6284bb78076) (w 0x6140c4823484ef 0x2ef61e28e92846b 0x13b2403c1d7100d 0x86c0e2803b17c2)) (q (w 0x25ea0d1c1a316f6 0xddc4264bcb85b2 0x147c6554bd58a32 0x49c01d806497c3) (w 0x30ae0d78c56983f 0x32aa628cc4d0475 0x11b42a64ca58a56 0x32a60c2824d13d2))) (q (q (w 0xb42676cc45024d 0x14bc1724d5383c2 0xbdc30e86c685cb 0x1c142c086fa8c3b) (w 0xac0e888a89bb7 0xae17b8127058a 0x74621a84370bd9 0x346a162c22f1229)) (q (w 0x180a013c02700d6 0x544188406b87aa 0x22a60a8830e87ab 0x32aa48ac87910cd) (w 0xa7c36f4d1b9996 0x218c6554df98de6 0x51c33a4e4d92a2 0x15846554e878e0e)))) (q (q (q (w 0x1c14681875c9d17 0x15a475b4e918db6 0x2b3621e8acc9d4b 0x11a2757c35d07a1) (w 0xfc41ee4eb587a6 0x31e21eeca23083a 0xed469b43f18872 0x34de4538e9318f2)) (q (w 0x3ae618782bb05c9 0x3ada75dca57017d 0x29420e4ebf8a56 0x3b162cf82069d83) (w 0x12c76282bb1031 0x3b2e18384169d93 0x9601280390101 0x3b2617b82271d91))) (q (q (w 0x2b02766c5210ea9 0x148c1d14ac18716 0x2c0658087549d9f 0x311a768c43915c1) (w 0x25c4c14ed38922 0x3b5645381b115ce 0x3b5e39a80a51305 0x1c9c10d8ec90d85)) (q (w 0x1e6c1a4892f0a2a 0x131c76a86db1dae 0x1bc445385130e0a 0x358c6c3847701ae) (w 0x3b6e76b86da9db3 0x208c34880671db1 0x3b6a76ccd870922 0x3b5606b88a71daa)))))) (q (q (q (q (q (w 0x260c36d80971811 0x3b542638b071dae 0x208c34888a71ac6 0x361c248847701ae) (w 0x194c28b899e9dab 0x27bc761875d185a 0x26b43d6874d0b3a 0x124476a8067098e)) (q (w 0x22da3d6cd631b0e 0x2bc382899f8a2e 0x1eb45278af113da 0x3b541ef8d4503be) (w 0x358c2d184731db2 0x361c2488067114e 0x19c23889ea8f5b 0x2c0436149ed8922))) (q (q (w 0x145c3ae8ec90c2a 0x2d432986910e0a 0x1e6c4f7842f12ea 0x27b471c89a3067e) (w 0x19c37888a70e9a 0xde439383770922 0x27b66c38d630f5a 0xeec580ca890931)) (q (w 0x1eb41bc8727114e 0x1eb66c389ed1ac6 0x34ca4f6cd67017d 0x38343d785590122) (w 0x37ac05f82330dbe 0xeec1d180410096 0x23e43e183690dc6 0x361c248859f0b46)))) (q (q (q (w 0x2466b1851b0dd6 0x321c0b7801d0199 0x13d44c18deb012e 0xffc54486df02aa) (w 0x35fc04883f907be 0x2466c380d701de 0x46408a806f006d 0x146c0488e3907fe)) (q (w 0x160c6c384911ac6 0x1eba01bc3230f5a 0xeec4f58d7f1512 0x1b7c23a86e301de) (w 0x166c1fe8b230806 0x12446b1803700df 0xde3d685831b0e 0x61426384fd14d5))) (q (q (w 0x14442ad81df135a 0x14641bb859b15ea 0x1bac2488d450652 0x12440378d628123) (w 0x2df44f6406f9b0e 0x168c1bc85090dc6 0x6c4468411981ae 0x2943638ae70356)) (q (w 0xf7c4ce8983012e 0x35fc0aa811908e6 0x361c6b180d701de 0x1b8c0a08ae08233) (w 0xffc1bc8a89022a 0x46471c847707be 0x24401b806f0dbe 0x160c6c384911ac6))))) (q (q (q (q (w 0x8406640378f5a 0x26144c18def012e 0xfe41ef899d02aa 0x3802037cd870b46) (w 0x358c6c380918f86 0x27ac544411982aa 0x35fc03781190866 0x35c07781090206)) (q (w 0x361c2488d47101a 0x1b1c278877a80df 0x1bb40d487eb09da 0x1b8c602832b065e) (w 0xde44ce8a8904aa 0x38e423b83d307be 0x358c2ce8e1300de 0x20341788d870922))) (q (q (w 0x1eb42c180371a8e 0x71c05780ca80df 0xd242768def0392 0x26b436384c7193e) (w 0x9540ef8bfb0342 0x40c57a85111afe 0x25cc1bb80ef0212 0x351c03783290a32)) (q (w 0xb6417882f3101a 0x361c2488d63006e 0xde3d685830dd6 0xc743758ec307d1) (w 0xde43b7406f863e 0xfa454480908233 0x1bac36f81551d86 0x124401b831f063a)))) (q (q (q (w 0x1eb42c18d631b0e 0x9562c185f68123 0x2bd44ab800d0ffd 0x95437183790ede) (w 0x124404886df02aa 0x358c01b831f1b0e 0x2b82048c7ad0b06 0x37bc6cb825582ca)) (q (w 0x38e401b806f0dbe 0x208c1bc86e301de 0x361c6b180911afe 0x379a01bc7ad0b06) (w 0xec021813b02d6 0x2fc4118227040e 0x167c2d18b690a12 0x3b417782d5039a))) (q (q (w 0x376c2848ed280df 0x1bc23340919c62 0x2441ce8abb1046 0xdc07682ef05aa) (w 0x28a40b48a0480df 0x3b43158e9b09ea 0x296c73e87348123 0x18d451484f502d2)) (q (w 0x2c5c0488581114e 0x1bc01b80ed1c52 0x5a41ff87f480df 0x2fbc1c78a2900e2) (w 0x7cc0378491188e 0xbbc07682d305aa 0xff42cd406f806e 0xbbc2488bef159e))))))) (q (q (q (q (q (q (w 0x2462d18e7680e3 0x2cc09f803b1a39 0x5a46ed87610122 0x2fc514814102d6) (w 0x1bc038846716d2 0x167c2d180ed05a6 0x3652037c03705de 0xb52038ca990b02)) (q (w 0x38a40258aa314ca 0x168c22a87351cd2 0x160411382ef0b3a 0x243c7144091812e) (w 0xff657c8d8e85e3 0x100e2cf85a30ae5 0x229c3a587170d52 0x85c0dd80648ae7))) (q (q (w 0x3104233421783ba 0x316457b47ad9b0e 0x2f1c5c0867305de 0x7743a085a31532) (w 0xdea3facd8708ce 0x2b3c433832300ba 0x7e45fc82d1098e 0x1fd41768bc9172e)) (q (w 0x361c23381dd0f5a 0x1eb417487ee8f5b 0x361c23381dd0b46 0x325436d47ad82aa) (w 0xba41b782d10eba 0x6440ee82170312 0x119c3d6803b00ca 0x31245cb47ef9b0e)))) (q (q (q (w 0x85c3f7818f1792 0x7743a687ad0076 0x131a3d6cd8708ce 0x7745e48b970aa6) (w 0x119c02c82168aa7 0x154c03847ef9b0e 0x37da2a9c4671b0e 0xa7c1cd8c4d035e)) (q (w 0x31043ae86db0476 0x1fbc2a9818906de 0x16740ee87ad0d22 0x2ef21b7c4671b0e) (w 0x1bc339839b8902 0x154e348863502ce 0x1d042a9836f00a9 0xbbc6d045538d22))) (q (q (w 0x5542d1830e8f5b 0x1fbc16c8c3c8fdf 0x2fc1138d8701fa 0x154c08e85a306de) (w 0xec41a287348fdf 0x28bc231803b081a 0x168c4ab8369024e 0x31e43a0815505e2)) (q (w 0x361c17782d501ae 0x154c1da867302aa 0x154c0aa8e930fde 0x3340478d4c881b) (w 0x1cd400e816f1a9e 0x24431a8e690ca6 0x49c517803f012e 0x19c16a8aa31c52))))) (q (q (q (q (w 0xdbc05f874108ce 0xbbc2a981550b46 0x116c6c387ef0ce6 0x194a033c40d0e82) (w 0xc4474882a913aa 0x258a048c75d0b46 0xc447488205186e 0x89c3a6859f0122)) (q (w 0x5542d1836f017e 0x19c0ed81cd0aa6 0x19e6ed84671b0e 0x376c1138aed0d85) (w 0xf141dd86351c52 0x3a4c10e84671b0e 0x5c2048c06708f6 0x32c41b7c07b003a))) (q (q (w 0x81c01d87870072 0x18d47148055010a 0x167c1da83c50776 0x19c62080bf0122) (w 0x361c0ed81cd0b46 0x19c23d8e9308ce 0x34dc1c640859bb6 0x11ec2c985110eba)) (q (w 0x216042846700ce 0x21342638c2b0719 0x131a206c1dd0a1e 0x63a231c50f1776) (w 0xbc423181db13aa 0x194c2068235046e 0xc4414f82a90db6 0x2142c98ddb0eba)))) (q (q (q (w 0x119c6c385a30122 0x229c033847b0e9a 0x1a1c3d6866880cf 0x3142042c15102b6) (w 0x131c62081a30422 0xda442685130a36 0x7742cf83bb0c1a 0x24601d8d8708ce)) (q (w 0x246048805d1c51 0x361c17482ed00e1 0x1b4414381ea8347 0xb4411e8bb10bfe) (w 0x85c03281910346 0x119c6ed81dd0122 0x19c2c087431b0e 0x84674b8c068123))) (q (q (w 0xe341bd8323159d 0x76c28d851100b6 0x97c23381a300e2 0x29dc31540719b0e) (w 0x89c0338581009a 0x168c04880bf1bb6 0xa5403882ad1b1e 0x160414a82110b9a)) (q (w 0x168c04880bf00ce 0x68e53e80719bb6 0x1404280cb07f9 0x1ce42cf802e810b) (w 0xec178c6a30e1a 0x89c5f380670b02 0x168c04880bf1bb6 0x33c1b1893686f7)))))) (q (q (q (w 0x3a5c1bd40cf8196 0x2121b1c0670b02 0x98c09788ab0266 0xd8c54e825305aa) (w 0x168c04880bf1b0e 0x68c36880711bb6 0x2312038c0670b02 0xec2d180bf0b3e)) (q (w 0x24403881cd1bb6 0x168c5458c0080e3 0x1d0a042c2270b3e 0x19c2c08ddb053e) (w 0x4cc14486d08267 0x8940078311052a 0x2fc053804d0c56 0x376c03885a30122))) (q (w 0x4ce033858106c6 0x278c0ad80ed0cd1 0x29c026862b0266 0xd8c6ed80670b02) (w 0x1339b0e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652362),(13,134706483552362),(18,4219246330294658387534535309074577),(19,4624854908588223342843527471177865),(21,1193225992035504769351963476334033625973735442),(23,149740858133960220158534775420191645097998),(27,133053390495867),(42,8929007845431491575873),(49,12416393279),(50,1058448728514674830),(51,133055537700978),(53,19608141404119561020420062722006466570),(55,133051578556539),(56,1089990968604745851),(57,544756790596415182150296567953),(65,2028471240184721324206693776793610),(66,463043376429896875759546654734),(68,155187038290201026915322813789035655872546),(69,34456821090472030252523530),(72,133055538126971),(73,118209916428351),(95,11677450286),(103,564567458592767445992035500180),(112,1094496220117393614),(134,549504033107746863),(136,10201727009),(140,1058466322848489614),(145,524351),(146,711654512695713825),(147,279240771163602958),(148,279240771163570190),(149,279240221072211982),(150,1058448728514551950),(152,5905834001),(153,1089990966859915387),(154,720663361889706129),(165,3210012709046534217745),(169,86871620321313),(172,86871888822305),(176,47834124779545),(177,534846318737317434148089176200),(191,1058448729051619470),(192,14905419600110310195234),(202,2089335797133173826439968242941962),(204,1753174),(205,1324114368627277863),(206,5963300801112129927959924936359976),(232,15052993573043837698114),(234,10994736881380184383498),(242,8671010159970154307726),(245,101167352111254),(251,62871669612204502599975048),(253,129206173802669),(264,8043492034360874827823),(267,1058448728514699406),(273,117269494144196338226946082),(276,495421800084398097),(282,12148154542),(283,11879694480),(284,6161707950666083065898),(288,35665599340639317773172755),(290,11289920813158069854226),(291,127007485984943),(298,48383813754905),(300,4464648038178196152352),(301,2454463750349346649189708462620738),(304,102816485294234),(306,8966135553749580988598),(314,35968458011863079559888927),(315,4390617853758443618327),(320,531487985331036222),(321,7637785313064145641626),(323,824257149844930711),(327,599233407466489758337000063126),(332,11053922031468704976763639736124109587891098009634),(336,851230361647308827),(344,12416630936),(345,5313157732623037497358),(352,3732416490002581859377729702846506),(353,4464404833902377828377),(354,35738087563281),(355,549471593488007194),(370,3800308532600855978026),(376,36223957844369061095640538873248079886),(379,516155),(383,47834057670681),(384,4501487489178541875226),(385,409860003831472142),(397,932347937874485393),(406,2089335804690288544766284617924618),(408,101709188030496),(409,1468229558850879559),(410,8929206035155875692742),(416,119857237147681),(421,1089990971021205705),(424,128653330300961),(426,1094495120404390089),(428,128107534688406),(429,7416487435122425118868),(433,1089990967195459707),(437,247615514129579598823826194466),(439,515036255019344484288961822860),(440,12175328519691929477130),(448,8929264583050610270409),(449,549489187485909018),(452,4501501008774590865485),(454,121510666289355),(456,111611974221965),(460,5571272528718861697055),(461,50029926785041),(464,1012668200547315341821214998546),(465,495439944778072078),(466,495439944778039310),(467,495439394686681102),(470,70730204164734479723208846),(486,14027440272),(487,1053944579802652841),(490,2398355983548685738001),(492,481939042305957930),(493,12470512451469814947858),(494,836883134074858717998156529682),(504,66526628208672),(506,517963990832963606),(507,16241320050),(509,127008022716505),(513,20438908871767922594345081297543888927),(514,8670996659618042249416),(515,1053962169773678616),(521,2231280483056645078669690939850766),(522,4390716941745265041422),(523,10603716638),(524,531473140380483606),(525,10604478497),(526,531472590289027094),(532,66527366144025),(549,14564376728),(550,819754099772031030),(554,35666669377900230381658137),(558,292768064398024736),(560,549489738181656650),(562,2287643980713756409881),(563,133056612221051),(564,549489187821797402),(566,121510397894811),(567,101167352037535),(579,247616118703174372530829410332),(581,1026942225773822109),(585,16241836151),(586,1053962171786944566),(587,128656685858927),(588,5906235424),(589,47834259185689),(590,67078128787518),(591,9003065071243036688556),(592,1099011915513651410),(593,8929070911222122463402),(594,517963990832963654),(595,517946396499173398),(596,391843406298734606),(597,2914864812663677116438),(598,819738700904136727),(599,6174736464),(600,7600878256385832640544),(601,86869472190497),(602,292751570045681678),(603,7600878270131204579382),(606,127005405601937),(607,1040455770481934478),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(615,66528373153880),(623,1053956124741853350),(624,113811735838895),(625,4058752127206894788655),(628,127008761389254),(634,5905842193),(636,15638249672),(637,15638249640),(638,15638003880),(640,133605361385687),(641,788217906391629969),(650,118761685827751),(651,12215058489),(654,130307833036972),(666,36876591326200090780434464),(669,36876591452328370553708631),(670,8412683683694915084441),(685,134706416484532),(696,123314861355260900778098742),(697,599200157689290671811987890207),(698,100616455241785),(702,114363101986887),(709,14352120894779474788410),(710,986399379403964448),(720,133055739773139),(723,292764765259038737),(725,8966144560948097646746),(727,127558852731046),(728,549499633517707319),(729,1751936541212688394),(730,36876296263881447094837295),(731,101167352111257),(732,14315123789751604543522),(733,4464503913093844484121),(734,2312442300355490579888528234397714),(735,1823994135250616330),(736,1842008533760098314),(737,1012665177679282912195445588002),(738,134698295418968),(739,14499591230488700059682),(740,14610375311811408511034),(741,963869287847886934),(743,914291202797912078),(744,14351864159359312584731),(746,3350823),(747,3186987),(749,100617059295386),(750,14315123807345938333762),(752,545000433883209784),(753,16443400371),(754,8929278094399113904282),(755,3187015),(756,599233709292125307270466224332),(757,14942313105852063088706),(758,15052993570294320398402),(759,3252579),(760,8412710711340798935190),(763,837753098876698656),(765,71032804608569404544401561),(766,130307833077937),(767,544971292731129894),(768,391843406298734618),(769,531473140380483654),(771,1094477526137757862),(772,292766415130460189),(773,409863304178294798),(774,5302206478),(775,414381198463688735),(776,355818457503318033),(777,396364600662482975),(778,66527366152217),(779,83572547919905),(782,100066296062006),(791,810742502202146832),(828,1058466322915647630),(842,113813011087535),(848,129206509478058),(861,824246703410585742),(871,126458199982199),(882,117660227149882),(943,1094495120471548102),(944,11678122033),(945,534854176828936409132123234440),(946,495439944778072134),(947,5302206534),(948,15436726383),(949,125359158403281),(950,126453501706321),(951,113813011112078),(952,127008090284185),(953,100617260753049),(954,98967590600768),(955,8375353294700285845542),(956,15436464239),(957,544992735355478071),(958,35667370426252419142180911),(959,8670739917045080899614),(960,126454038577241),(961,819741997962543137),(962,8043618172537527607318),(963,1058459725644046478),(964,1058459725644292241),(965,103366643826715),(966,292768064397901841),(967,932355637073027214),(968,63229301415995),(969,8670992145571644792974),(970,119311240405144),(971,86871082934302),(972,1094503917638443206),(973,14497276047),(974,118761685909711),(975,968374536943951935),(976,118211594469529),(977,1026940026482163865),(978,66528238952536),(979,1040456873416392902),(980,12215238702),(981,4464404833901572522009),(983,48383880863775),(984,114363102445735),(985,66528238952535),(986,67078128984126),(987,6161744005855139651682),(988,47833453879321),(989,74055672631994579234283722),(990,1094495670428688586),(991,113813011087511),(992,1094478076094898346),(993,1058466873409683663),(994,101167352135703),(995,1026940026280878283),(996,8412692695292820635790),(997,4243161012352271491098),(998,1026937277300465809),(999,8560329705972249903150),(1000,113261912137782),(1001,8120377361),(1002,119859250684011),(1003,1058470170803527855),(1004,126458199482487),(1005,127007553347743),(1006,15436791927),(1007,4243215057748501389391),(1008,963872580207853600),(1009,15638143153),(1010,12214788183),(1011,14362787959),(1012,15436529783),(1013,1040440377856114857),(1014,6899906536318566621334),(1016,1026938926433427615),(1017,102266258858047),(1019,8043744274978979127376),(1020,127558852591791),(1021,968374535870169230),(1022,4058576464279895359526),(1023,118211527385238),(1024,545000433010802744),(1025,66527366414392),(1026,30238650343438),(1027,56523739206568186084786208),(1028,8523422700980246069390),(1029,1044962122311065775),(1030,103914385440826),(1031,968361891486441614),(1032,133605830910133),(1033,932341340871843994),(1034,2287607951916737445905),(1035,824251651280019604),(1036,292766965087731744),(1037,963872585039945786),(1038,1040449725382910154),(1039,120410416455834),(1040,932356186829086879),(1041,120410080534685),(1042,56524034363536096271450254),(1043,113261912449102),(1044,968374537145278527),(1045,117659958960192),(1046,1094498968896454834),(1047,1040432131183337622),(1048,125359158419656),(1049,117659958714422),(1050,279249568330465294),(1051,932341891634380959),(1052,117660227395642),(1053,117658348347422),(1054,100066162303006),(1055,113260301770782),(1056,133606032556210),(1057,16309330098),(1058,986391133402873998),(1059,15638077608),(1060,8670811988390934077609),(1061,4243233078744013488178),(1063,932341340804694166),(1064,16241320000),(1065,12214788160),(1066,133055269232704),(1067,1094504467595583658),(1068,14563278880),(1069,968388282987126926),(1070,128657491705979),(1071,1103514964042612886),(1072,807172572689278726433099333704),(1073,128653464559646),(1074,1044962120432017583),(1075,1040432130981970062),(1076,8929260079443331440723),(1077,8486340029205837258813),(1078,8929061886975671803965),(1079,113261375512640),(1080,914297800673083418),(1081,8412701699742960402574),(1082,968388282987135121),(1083,120406858768467),(1084,15503999119),(1085,116560246309013),(1086,6973162027926541303833),(1087,8634112121488494018607),(1088,4058499894839288782862),(1089,133056343752823),(1090,8486340030308973068315),(1091,977394931881607310),(1092,15704899695),(1093,111611974123661),(1094,14295900304),(1095,127007553347726),(1096,517946946456313882),(1097,716158662750707862),(1098,968376734893449369),(1099,517974437468495934),(1100,8486484158686758821927),(1101,114363102060686),(1102,103366643761203),(1103,118211393175694),(1104,65289669010057027776749704),(1105,113812742193233),(1106,102816753819802),(1107,16241279009),(1108,2398355985747708993553),(1109,6899798441129872670736),(1110,51685637364989677113843726),(1111,927828394320977935),(1112,1053944579131490446),(1113,797172872333721632),(1114,851216067862134816),(1115,797172872333688864),(1116,52896629566719383340253216),(1117,83567246254135),(1118,517972787932512298),(1119,1053944579064004651),(1120,986391685037965469),(1121,1040450824424702118),(1123,891813343278653576),(1124,990912328639144095),(1125,127008760971415),(1126,977382834770772112),(1127,33249260347934903093248014),(1129,113810192195734),(1130,1058466322848465038),(1131,396364601467789343),(1132,119856968712225),(1133,463901001410535438),(1134,4464404833902042415136),(1135,10604380193),(1136,133055538454671),(1137,96216797241383),(1138,109413219557518),(1139,2398355985198490058781),(1140,1058448728581857422),(1141,125908511481958),(1142,8412701700842472407194),(1143,10201276503),(1144,711635265403674654),(1145,837748699420827695),(1146,36876591447815424003498039),(1147,118211460325521),(1148,1026941125658230984),(1149,121510666248348),(1150,4464643520833666670617),(1151,1094498968359354550),(1152,8634058125027915120782),(1153,103915594293390),(1154,96218677321870),(1155,7785332210516859183202),(1156,134706416500947),(1157,7711671378445182664856),(1158,1040455773166624934),(1159,6174662688),(1160,7637668204628749254806),(1161,12215115830),(1162,1040455771018879146),(1163,64878568890427),(1164,7674638245172531699743),(1165,1058466323049865370),(1166,1049405241550372920),(1167,118211795869846),(1168,4464643547774184783897),(1169,1103448437078949944),(1170,113813011087519),(1171,10201014327),(1172,113810661957786),(1173,972895730905194646),(1174,8080624275417260540046),(1175,1040449725315760270),(1176,545000433883340856),(1177,968389380955103382),(1178,14430126247),(1180,1026941125658214554),(1181,936862535503962271),(1182,114363102478503),(1183,87420771614784),(1184,12483674158),(1185,113813010833550),(1186,118211594494102),(1187,99517681959056),(1188,747680009636225049),(1189,118211594543254),(1190,120410617782426),(1191,1040455772025577647),(1192,1294399),(1193,12416557208),(1194,8412710711890890293448),(1195,13960339658),(1196,8634058125027579388063),(1197,1103448437078818872),(1198,73449991975806942420074552),(1199,4928925150844233405804474863640614),(1200,1094477526070509718),(1202,65894057876123486882488358),(1203,1094477526070542490),(1204,1040450275608510671),(1205,2028448958775171461897076169121826),(1206,113254932553775),(1207,50033148035101),(1208,1094495120471548054),(1209,129207314784410),(1210,1026938926232289433),(1211,15638044840),(1212,62266542601553249636319264),(1213,553978492321464352),(1214,1058466322915647686),(1215,6715263390866586460175),(1216,63173938059685388611739663),(1217,553960348433203222),(1218,3210012709596625584153),(1219,1094498968359362743),(1220,6973711534709032681518),(1221,127007620407462),(1222,8634067138824709456076),(1223,11812593815),(1224,986391685037965471),(1225,35738154819616),(1226,8966176092744169619654),(1227,409860003831472150),(1228,100617260548239),(1229,2914864804417272758289),(1231,6715412063531567661088),(1232,64878568759355),(1233,68916704768358342830153928),(1234,1040449725517127830),(1235,4464643547774251966489),(1236,13355311178),(1237,549505682375499838),(1238,129207784661197),(1239,129207784562893),(1240,85772108242972),(1241,788217356233130129),(1242,8375664079363223412878),(1243,927828388952268815),(1244,1099011914909311159),(1245,986376289995956366),(1246,8707921672962785812686),(1247,2914864804417272725521),(1248,113260301525022),(1249,8670987648019868377263),(1250,8043627195683594027164),(1251,15436914807),(1252,986391685037899935),(1253,986399379404029984),(1254,134706416238771),(1255,3800425643785434161174),(1256,292764215570333721),(1257,27808651550405142558015519),(1258,12282306713),(1259,15571149026),(1260,133605831123154),(1261,1094477526137757874),(1262,66527366496326),(1263,1035927978041524286),(1264,4464643547774251884569),(1266,544992186337976390),(1267,12349530290),(1268,73450656103665879947215002),(1269,14497276114),(1271,118761685852343),(1272,118211594543306),(1273,7342349137371433066594),(1274,4353683833214512390166),(1275,1094492919501873327),(1276,14362542169),(1277,64878904459323),(1278,972895729361543318),(1279,8633859946850014077069),(1280,711652312129151006),(1281,824256049930616982),(1282,119856968712281),(1283,109413689344166),(1284,100616052662417),(1285,133605831139541),(1286,1040455771153162409),(1287,3948013091778883608607),(1288,127008761307311),(1289,65289927295978364233457804),(1290,963870381184565280),(1291,62266099888694983078969366),(1292,1058466873409683661),(1293,118208238706833),(1294,2398355985748245848089),(1295,43435675607057),(1296,56630687948874),(1297,531473140380385302),(1298,1094492921246490777),(1299,544999332425170969),(1300,10738720922),(1301,102815075917981),(1302,113811735707807),(1303,279240771163602966),(1304,113810192195737),(1305,532370741000900062143799582873),(1306,529490330378455620131656477066249032122383),(1307,117655663566870),(1308,1053945129088696474),(1309,990912328102273183),(1310,4464404830053214715921),(1311,71031291772808704465240096),(1312,120410483581133),(1313,3357699264821437128733),(1314,1053959973032124502),(1315,4464503914743112024095),(1316,100617059385495),(1317,1067478470241165512),(1318,119309226336310),(1319,127008090284182),(1320,113812809629815),(1321,846779546229530781),(1322,127007486197935),(1323,67078128648239),(1324,15638003897),(1326,539785382922449352048301695008),(1327,3210026236888182112281),(1328,531472589483401241),(1329,995409330659524750),(1330,6309142291667310993422),(1331,127008023134358),(1332,127008023134367),(1333,127558852731055),(1334,127008761372847),(1335,127558852591759),(1336,544971293200973849),(1337,6309281903255759478798),(1338,65289926854581615318982670),(1340,544992185666773017),(1341,698125018559299658),(1342,12349530255),(1343,963870386419859479),(1344,833201669352587296),(1345,15089733922307694649371),(1346,972895730301067417),(1347,1094503917571096746),(1348,1089988770051088473),(1349,698092029250625550),(1350,65892286822053728135725086),(1351,252563344724350999822212415498),(1352,66499000698512643587309599),(1353,120410079993883),(1354,698105774689484831),(1355,8412670175095660576910),(1356,1089970077414260850),(1357,14430126223),(1358,133053592027315),(1359,810743601982406719),(1360,4058765631409378418702),(1362,125359158263965),(1363,1040432681274720431),(1364,100065759207481),(1365,824258249557745814),(1366,127008761372855),(1367,133605830860978),(1368,113261912113209),(1369,1040450275608436886),(1370,133605830877365),(1371,1089973926376063130),(1372,7933045790085596438560),(1373,130305953980587),(1374,73147945028910507017625755),(1375,127008023134361),(1376,7564079388915934544008),(1377,127008023134391),(1378,1058448728716075162),(1379,118761685434439),(1380,4665414777546452971141873311023151),(1381,120407261962397),(1382,4464643538427195088921),(1383,8929287102147990094003),(1384,127008761258150),(1385,127008761258167),(1386,1040455771018805398),(1387,127008761110687),(1388,66527366225945),(1389,8633927509641927180442),(1390,1058442131310518414),(1391,127008090284191),(1392,5906227232),(1393,118761685827743),(1394,35737282363406),(1395,1089973376687325334),(1396,1089998115900416150),(1397,1089998115900416159),(1399,102816753819818),(1400,127008090284215),(1401,66499000144567690397483039),(1402,8929215044004330766538),(1403,8929070911221921120426),(1404,292764215503224857),(1405,8670992143371077992590),(1406,14564376781),(1407,65288746528717261354746001),(1408,8929188004258516697120),(1409,133606435258599),(1410,127005942538393),(1411,1058470170803519662),(1412,1094478076094898330),(1413,53199119357155448965939336),(1414,13356171447),(1415,7969961814928823419033),(1416,133603213639863),(1417,6044430440735662447284741625708582),(1418,788217356501598353),(1419,932332544577454225),(1420,127008761372879),(1421,495431696293117966),(1422,1058466323519676623),(1423,8929215044004330725581),(1424,11031603344631304355874),(1426,15089887047994768236578),(1427,972886933268275348),(1428,8412701696994047139994),(1429,896281202939060246),(1430,1062970472500002995),(1431,14942272563556993196059),(1432,4501523517975896342554),(1433,129207314809039),(1434,117570471175457090184601610),(1435,1040432681274695830),(1436,127007553347729),(1437,113810125045910),(1438,118761685901495),(1439,1026942225639629000),(1440,1026938926433222798),(1441,130307833036971),(1442,4058747614811778531342),(1443,33248374904214966652682271),(1444,3357699267022003896351),(1445,103916332564659),(1446,133604757094517),(1447,6604483882421463040082),(1448,120409073991837),(1449,127008761307319),(1450,127558852665527),(1451,8523413694331284431046),(1452,133055538471123),(1453,126456051843135),(1454,792724803412279342),(1455,133605831155925),(1456,1044962122311000233),(1457,113261912383542),(1458,122406174417886809864421391),(1459,12214255646),(1460,1058449279075868826),(1461,1058472916629209118),(1462,109413152407694),(1463,936862535235526815),(1464,1094498968963571890),(1465,8670987648019868508330),(1466,819754099772031039),(1467,8966176092744169758924),(1468,968390481540219023),(1469,1040428282691272873),(1470,11812593834),(1471,3837386685927263756335),(1473,1089938187684266046),(1474,100615985512590),(1475,9039999101135031689382),(1476,837768498281513018),(1477,8412692696942356586638),(1478,4243192539750297198647),(1479,837765749569536142),(1480,96218006151318),(1481,96218006151321),(1482,963870384003596350),(1483,8929066404873380405418),(1484,1058432781971808286),(1485,4353895519991332724758),(1486,914291202865094670),(1487,4353895520541424082966),(1488,810742502202261534),(1489,101717040857255),(1490,96768768655519),(1491,103915594293407),(1492,129207784399021),(1493,96217939001494),(1494,100066027626524),(1495,133601266884638),(1496,12416606375),(1497,14831779872),(1498,2914864812663677116442),(1499,644048833722179610),(1500,127008761053359),(1501,1040445325658235025),(1502,6174277649),(1503,1094503917571063974),(1504,1035945575864393792),(1505,1094503917638443174),(1506,8929287102147990094004),(1508,129207784300717),(1509,851247953900666912),(1510,10671562897),(1511,842269349196808334),(1512,8523413694331284480198),(1513,6899906538516851638414),(1514,1058466322714157231),(1515,1053962723422486682),(1516,118209245339802),(1517,986406528444915871),(1518,96768768680081),(1519,100617260753046),(1520,67078129016894),(1521,56523923687580201645121566),(1522,96218677321873),(1523,1089990967195295774),(1524,65289927034742093155786766),(1525,50583373881369),(1526,36876591447815424607707186),(1527,990912328639144093),(1528,15638143144),(1529,15638143161),(1530,1094503917571219657),(1531,127005875183673),(1532,129206173704365),(1533,118209782366383),(1534,14831714336),(1535,7600878300365559554063),(1537,481935193277063182),(1538,4353827965996922167366),(1539,35737886384160),(1540,1089973376687399062),(1541,69822218280162293811904544),(1542,8670996655768945770638),(1543,927827294809628700),(1544,8744810635517526139046),(1545,100617126535310),(1546,8043298378478862778432),(1547,4353895520541424107599),(1548,85766202204185),(1549,127008760987814),(1550,7932924197298468274200),(1551,581888342203303770540000665626),(1552,824246703410593945),(1553,8707921672960638042284),(1554,680093575471693855),(1555,101167352111263),(1556,114363102257303),(1557,127007485976746),(1558,133056342933609),(1559,828762948696924319),(1560,98967590600824),(1561,1090000867968204970),(1562,124806650757288),(1563,8412557571359201657000),(1564,26297051454946046162239519),(1565,113811266068646),(1566,8043627195683057156252),(1567,4464643538427194843158),(1568,129205167063215),(1569,1099011914909573335),(1570,15089733908563597959195),(1573,68916852234211894783967389),(1574,1058448728514674833),(1575,8412557571909225906344),(1577,8412557571909225906343),(1578,69823878640316744065187990),(1579,113811198918822),(1581,126454441304094),(1582,8486430102296889712670),(1583,549504031027347503),(1584,8375664084311025746090),(1585,16242098295),(1586,102816485359770),(1587,819743103312715800),(1588,1053941280395296874),(1589,927840490828922958),(1590,8486430115490425069607),(1591,4501298320399321505818),(1592,128658296397871),(1593,698092029250625558),(1594,981870484633411611),(1595,481917598943272974),(1596,6174736416),(1597,8523219956523910791200),(1598,8929151952371149299727),(1599,128655343706227),(1600,644048833722179606),(1601,355810211233259542),(1602,711654509138894875),(1604,1035926881885814886),(1605,644050482989621270),(1606,1035927977906790439),(1607,8966144560948835467414),(1608,4058639521273291726862),(1609,101167352037529),(1610,806210858115325990),(1611,544971292194103321),(1612,1094503914618151085),(1613,299617156619161784526542594073),(1614,725115278295793712),(1616,8412557571909225906326),(1617,355810761995763743),(1618,549504032906395695),(1619,391224719083558058852167704601),(1620,4949509651067026421044859769364655),(1621,67078129041470),(1622,128656685785135),(1623,101716705263788),(1624,62870562861605474578579596),(1625,599225242899971096030614863889),(1626,463918595744325646),(1627,66526628208720),(1628,4464648029931456340016),(1629,14563270688),(1630,117657945374752),(1631,96768768680078),(1632,644064778452729887),(1633,14831706144),(1634,824254949747793983),(1635,3357663238224448061471),(1636,4058639516323945988113),(1637,15705358447),(1638,4464404833902378016800),(1639,819740898450939932),(1640,67078128623663),(1641,73146727214986083770294298),(1642,1089984367172452384),(1643,3800470679781707800623),(1644,65288746528713412862705809),(1645,391843957598208031),(1646,1058448728514478119),(1647,33247747701406211737231398),(1648,73144550499180990211416095),(1649,4058644027621698297887),(1650,127008761110703),(1651,644062579161038879),(1652,13825605713),(1653,126456051982423),(1654,1012654901699014111370447921166),(1655,842269349196734606),(1656,113255603765280),(1657,1040449725517127703),(1658,95667712679960),(1659,824254950418817166),(1660,6715006691184377847834),(1661,14026506272),(1662,8117346603139205382289),(1663,1000292125438272179209521856541),(1664,8633778846318163853344),(1665,544971292731105312),(1666,15369650290),(1667,1089999766509543502),(1668,62266395036612806949855264),(1669,1053962173397557326),(1670,819734301381173264),(1671,927820692370874383),(1672,133056612311163),(1673,54408008319258495233228832),(1674,114912791191752),(1675,15052993575241854238749),(1676,128654740144299),(1677,1053968764830138430),(1678,3712052372727899697046269599154190),(1679,100066028085276),(1680,8043744286519219970071),(1681,35737886392351),(1682,6863008500583537827867),(1683,55617266144289887205113992),(1684,8117382631936224346265),(1685,69519949783159397037760543),(1686,133054732361806),(1687,14026473504),(1688,56826413405859704702500895),(1690,1089999763288317982),(1692,128658095661223),(1693,120409073909919),(1694,6973711525362110013470),(1695,927841584031473721),(1696,6715425585332478287929),(1697,50033080926237),(1700,292766964349526048),(1701,126454441369630),(1704,534845109737661303627906728072),(1705,8633923006042299809964),(1706,819722209773223998),(1707,119857237172288),(1708,102262836715584),(1709,1026919682966642856),(1710,1089971175985963038),(1711,126456051982451),(1712,8633913994994351669371),(1713,133056611958907),(1714,1089999767046414422),(1715,4538254852343782957082),(1716,1053955574985613390),(1717,36574359938862523666063391),(1718,1053944575439527979),(1719,119858982215770),(1720,128655343706232),(1721,1053944577990287390),(1722,128657491189880),(1723,1035947769317908582),(1724,1053968771272630374),(1725,1053944579600900150),(1726,7600896314764337471503),(1727,1089973375009251358),(1728,981886983952359454),(1729,102266796171322),(1730,117661569572942),(1731,133055538217083),(1732,10200817695),(1733,86871619674145),(1734,981886983549706264),(1735,1089990966792642584),(1736,981886985562972214),(1737,113259898937422),(1738,981883686357368922),(1739,102264782659642),(1740,1053962173465280654),(1741,8523373161384681029832),(1742,119861129699418),(1743,117658214129692),(1745,8670987648569691291822),(1746,1094477526070509711),(1747,1053968769125146726),(1748,1040455773166624918),(1749,8966158069548157657238),(1750,126456320417850),(1751,1026938926433222801),(1752,119310770569368),(1753,1094501717473976503),(1754,73148129640483477639356573),(1755,16242229367),(1756,1040450275608486038),(1757,1049452525919731854),(1758,128658297176175),(1759,981897980947685454),(1760,968390482211307670),(1761,69823878775441777262977166),(1762,67078128672815),(1763,1040455771018895529),(1764,1058466323519627465),(1765,85771571306524),(1766,127005942538399),(1767,968374535937319057),(1768,14564335648),(1769,133605361377423),(1770,927820696128970767),(1771,9664077871),(1772,544971292731113504),(1773,133055537700928),(1774,981870490338172944),(1775,1067478468093370536),(1776,8634112137981370122296),(1777,14563377184),(1778,698125564355272726),(1780,837748703783444496),(1782,837753101829955608),(1784,1053944577587634200),(1785,981886983012835344),(1786,1089988768172007454),(1788,102258474164279),(1789,463918595676954641),(1790,8634040099081110380633),(1791,544998782938046486),(1792,927843783725760544),(1793,65287787225962336526409864),(1794,1035947773545898086),(1795,126456320352314),(1796,8633913992795529773222),(1797,963869287847886937),(1798,8929061900173704495227),(1799,1035930177131929702),(1800,102262836756595),(1802,109409527980130),(1803,1040450824223269030),(1804,15436021871),(1805,544971292194111513),(1806,10604445729),(1807,102264782405665),(1808,7932942225992777457819),(1809,119855022694464),(1810,73753109063622956552773786),(1811,68916852360328629752225946),(1812,1089990970416521294),(1813,6752256010983573938208),(1814,115458788237401),(1815,133605092925618),(1816,133056611442752),(1817,119859250683968),(1818,927843786075037774),(1819,113260301500449),(1820,120410617389210),(1821,126454441230369),(1822,981886983952359457),(1823,71031845184198595394535566),(1824,66497856869826268782346380),(1825,121510732693532),(1826,824246153520562329),(1827,549504033443430435),(1828,128658296397888),(1829,599233709255209296725185814699),(1830,1053929182411538462),(1831,1089999762885664792),(1832,1089999768120156262),(1833,1053968767246000158),(1834,10470162465),(1835,15369224225),(1836,71032804604059206840533146),(1837,73148683042801838890270862),(1838,8966158060200966676649),(1839,1053956124741918895),(1840,47758178229947552298696734),(1841,68915671633582329186009230),(1842,8080642281021287686286),(1843,8929210538203599462559),(1844,1089990971021189270),(1845,88515048570927),(1846,65289853522512868277403784),(1847,8929291605748087439565),(1848,968370137823649937),(1849,8966171583096624423118),(1850,1053967121334788255),(1851,6715299425711926149152),(1852,118761685901471),(1853,837748699890663473),(1855,1058472920723611790),(1856,15772459210),(1857,65289816399338940839149704),(1858,128655075237994),(1859,85769960300575),(1860,6862481561285260869664),(1861,549505682375368766),(1862,495439394417811470),(1863,126457662595150),(1864,1089971173032583200),(1865,6174670880),(1866,128649974259743),(1867,119857371365409),(1868,113259361976353),(1870,1053921484755968033),(1871,128653464518689),(1872,128653061865505),(1873,837756952133451792),(1874,549502383840256055),(1875,50582837010463),(1876,10671570977),(1877,128656685785152),(1878,126457662529600),(1879,119311039037584),(1880,15436013632),(1881,15705161839),(1882,950326597691981850),(1883,67078129041467),(1884,2494991416544580481227623007379488),(1885,95665699864638),(1886,119860592590929),(1887,549504032906371119),(1888,4353823459647710224415),(1889,1026938926232314009),(1890,4538178291700880195598),(1891,1892581),(1892,37177383831479907757850655),(1893,10603716663),(1894,133056342933615),(1895,43985767317518),(1896,66526292598816),(1897,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22aa0adc2ef14a5 0x168c16982d1115a 0x264a0d1c03b0b3e 0x4cc46c81a305b2) (w 0x361c6ed807106c6 0x24405f80670b02 0x236418740718b46 0x2fc6ed822705b2)) (q (w 0x19c2c085a30122 0x29c64e813c8267 0x24405f82270266 0x376c16c80710b46) (w 0x68e053813e8267 0x167c2d180431a39 0x146c0ff4363844a 0xd44ea8237031e))) (q (q (w 0x1cec1b18e290d42 0x376c0a081a301da 0x168c05f80a7027a 0x1c42338bcd0c56) (w 0x92403385810122 0xd66c3813305a2 0x2c21c842f0e55 0x13d421980d10e86)) (q (w 0xd412984a304c6 0x29c09e814105a2 0x1c40998bcd0c56 0xd603385811b0e) (w 0x5043158a3d0e85 0x2fc053813d1bb6 0x2440388bcd0b46 0x36521b1c0670b02)))) (q (q (q (w 0xa221bdc2ad0556 0xd8c368837b0472 0xd40e681db059e 0x2f343158ddb044a) (w 0x16042cf81a3014e 0x168c04880bf00ce 0xd66c3846700e2 0x361c23381db189d)) (q (w 0x68e03385810e76 0x4fa11cc1a50511 0x2cc0d18239059e 0x3282038cd8700e2) (w 0x1604059873b0306 0x30ca0d1cd8700ce 0x365428d846f0362 0x1c416882490346))) (q (q (w 0x119c09980670b02 0x236457c40719b0e 0x168c04880bf1bb6 0x1c436880351b1e) (w 0x4f2038c0670b02 0x160446c41338282 0x376c603803500ce 0xa542d18091017e)) (q (w 0x13cc271403580e2 0x1ce03a807280e3 0x2fc3a1829f0421 0x376c01a85a30122) (w 0x68e03385810da2 0x4a2108c4390931 0x168c3d542398b46 0x2f9a1b1c227029a))))) (q (q (q (q (w 0x2fc6ed822705e2 0xd474b85a30122 0x68a178c0670b02 0x160401f862b1776) (w 0x2fc0258e2900ce 0xd45f385a30122 0x2ea41bd8ca087fb 0x119c6c383fd098e)) (q (w 0x19c2c081a30e76 0x68e17881a3015a 0x2fc0d183631b1d 0xd45f385a30122) (w 0x19c2c087431bb6 0x19e164859a806b 0x3472048c3691525 0x166a0d1c2270096))) (q (q (w 0x275461b82ed0a36 0x167c2d18d1c85e3 0xd8e11381990162 0xff62468ec31061) (w 0x26b400c81b1098d 0x103605887a3083e 0x293c19484c71359 0x2c41ef840d13de)) (q (w 0x22bc00e85fb081b 0x168c0d18d0706c6 0x6641fe80b10b3e 0x377c5be4363806a) (w 0x63c481859b03f2 0x7ac15682ab10be 0x178c17844638162 0x1b7c20680090526)))) (q (q (q (w 0x1c141dd85831572 0x2c401a8e310dee 0xaac650440d8332 0xbb416844a38312) (w 0x217c0c782f103b6 0x34d46bf89d50946 0x118c05f840d06c6 0x2c401a85a307fa)) (q (w 0x77405f43638332 0x1a2c2878e0d0346 0x135c68886ff0e42 0x63426981870316) (w 0x2662206c59f0b46 0xbc60cc80b105e2 0xa541568807031d 0x341c0d180bf03d6))) (q (q (w 0x168c42f82f11c62 0x6641fe80b10b3e 0x9241464463806a 0xbc469a44a38556) (w 0xff4251885f08c6 0x2c42068363006a 0x2ba426342f18332 0x146c2cd81ef0a1e)) (q (w 0x664058885f1c1a 0x29f415682ab1ac6 0x10341fe836305e2 0xbc60cc80350162) (w 0xd8e24685190b35 0x1444166803701e9 0x14644b9837706c6 0x1e8c3cd4363806a)))))) (q (q (q (q (q (w 0x29ba1b1c85f06c6 0x13f423984c7083e 0x111c2468377135a 0xd8c0c2879b0f46) (w 0x32ec5f44363806a 0xd8c68383bb07fb 0x1b621b1c59f0076 0xa7c4ee86db0976)) (q (w 0x2d72206c5a30622 0x1034231c21d044e 0x168c52780171ca2 0x341c65d842f0656) (w 0x15e2206c3631c62 0x167421c88d70a72 0x136426b859a8947 0x14e63bc8caa89c7))) (q (q (w 0x154e63c88770831 0x7822c0c5c103a1 0x19fa2e6c07b03e2 0xbec09145fb844e) (w 0x34523a0ccab0e57 0x1dc46f47ab86be 0x1f2c32d47ad8282 0x1fbe0ee850e8f97)) (q (w 0x1ed23fac55d1955 0x1da465548078abe 0x21de2c48caa909b 0x63a455c24f1059) (w 0x4aa456c1bd114a 0x48a462c11d1d96 0x3b43e548d185f2 0x236617b86af01ae)))) (q (q (q (w 0x1ae2141c28305a5 0x1adc14180f311b2 0xa0e17b86af0126 0x388446cc8d90d6d) (w 0xbdc35780f30d72 0x258e02d8b84926f 0x1ad43618283126e 0x244605989108507)) (q (w 0xbbc48880a91675 0x2362488c2f70d5e 0x3cc16586b91052 0xbdc35782831222) (w 0x1ad2141c6c30d6a 0x1e4c3e048d992c6 0x5c0d284c51312 0x16c4b0828d0362))) (q (q (w 0x2364079882d0166 0x1abc141824f1052 0x105c35686b505ee 0x1abe395828391a2) (w 0x1ad64688913082d 0x1e4e35a80b3082d 0xa4c0e0825f031d 0x309c0d58219171e)) (q (w 0x20a617b86eb00be 0x315c03182cf185d 0x20a407681750356 0x1ad43c9884f027a) (w 0x1e4e357841700be 0x20a60f1837901f1 0x86c41482cf17bd 0x24ec02f884f0356))))) (q (q (q (q (w 0x4f40b5823100ea 0x1e4c60980b300be 0x1ad4357841700be 0xbdc5e986e28f27) (w 0x4fc3c986af0d6a 0x1abc20b8059082e 0x1abe20b86b50166 0x1abc35ac11d12a1)) (q (w 0x63c0cf8e088d5f 0xecc1c583b08f27 0x1ec600b87b08717 0x237a414c6af1955) (w 0x258246cc141145a 0xec2488c017002a 0x8440cc49379a5e 0x13b44c584fc9313))) (q (q (w 0x164458449998fd6 0x13144c3854b08e2 0x3da4c3c24f06fe 0x142c3e082d705de) (w 0x26644c388d5105a 0x341d8838b0766 0x93c00980b90166 0x326461a49999222)) (q (w 0x694588850b15de 0x152a4cec24f0526 0x261c27f899d0036 0x3c0d8838b0766) (w 0x244412789990526 0x26660078da4930f 0x16444a98e631aa5 0x2676127854b0aae)))) (q (q (q (w 0xad44528de51955 0x267426287eb1b0a 0x1c8412786af1d66 0x1bdc0a68961012e) (w 0x301c05f47eb8c8e 0x1a0c0a687eb00ca 0x2b405c80b30c8e 0xa5448886af12c2)) (q (w 0x1fae37b89991622 0x267657781cd0ff9 0x1abc4ce8c9918d5 0x6940c88b110dee) (w 0x6c43b481ab017e 0x267635789870fd6 0x15443948e8f1261 0x1c8c4ce84c50a96))) (q (q (w 0xa544c387eb0362 0x1ff23f5c24f1622 0x19fa4cec5250d5e 0x21024f1c30d145e) (w 0x7bc4568841986a 0x99c0de824f12ce 0x93c14682931612 0x27b670d8728915b)) (q (w 0x19424f7c3691179 0x51c0ab868f1842 0x6245cb41578282 0x296e23d83f094a7) (w 0x2943298ec30331 0x8e2537c31d0132 0x8e66888a6f114e 0x18d419d87cd0761))))))) (q (q (q (q (q (q (w 0xec025803f1a0e 0x8e618f8d110472 0x393c3ae89270c29 0x249e18e8d111d86) (w 0x29be5a18a530a39 0x3942493c9270331 0x13240cc892714da 0x249e2d18239017e)) (q (w 0x1dea53bc1af15a1 0x29dc718875d185a 0x168c11c80bf0992 0x229c52d4239924e) (w 0x194a493c75d1aca 0x1d7414a82a91926 0x49c0508b649527 0x1aa42d18cff145e))) (q (q (w 0x2a8e3ae874b0e2e 0x6ac02e8a931171 0x19cc06b8aa3017e 0x249c2f48db508ea) (w 0x168c6b283e91c62 0xc7c18e88a708ce 0x8e66b182390db6 0x132453686151ca1)) (q (w 0x249c70d80be924f 0x393c3ae8e310552 0x34442d182391d86 0x5d211cc31d114e) (w 0xdf42f288230a7a 0x4fc02d804d0022 0x249e07980b30272 0x28e40f0818904a5)))) (q (q (q (w 0x30a471c890a9527 0x4ec1f485e5014e 0x2a4c02c8bdb027e 0x1a440798927156e) (w 0x119c18e831f0472 0x166a11ccd631a22 0x168c49c8909116a 0x20c4718829f114e)) (q (w 0x1d742338d110472 0x242e3008d349213 0x29bc48480d701e6 0x359436d8467114e) (w 0x2f9454c49099ac6 0x242a493c2ed059a 0xfa42f288c901ae 0x358c4848323163e))) (q (q (w 0x344411c8831114e 0x24266b286db08ce 0x242e0798a93156d 0x168c05f88a71d21) (w 0x27342c882d29527 0x8644c78362939b 0xc4430a821d0ca6 0x1d740d08e51053e)) (q (w 0x166c1748a9914da 0x75c5ed8e31139a 0x11dc55b881f071e 0x20c445384c90b46) (w 0x1b6c2338d110472 0xd8e6b18a931212 0x1032493c9271789 0x394430a8653015e))))) (q (q (q (q (w 0x1b6c14f8d1114d6 0x29b427c49cd9c62 0x229c264875d139a 0x3cc54989090472) (w 0xd8e1b184671ac6 0x1741a283730765 0x2424233836309f3 0x36bc31a43639526)) (q (w 0xc4410e822f131e 0x1d744c68e31053e 0x2a4c1b1832907be 0x229c2d186db1212) (w 0x119c68882391062 0x2e41ef894a86c7 0xba42ac859a9213 0x13d431a8cf71ab6))) (q (q (w 0x1d744848d650872 0x344441883290a3a 0x86462b81d708ce 0x15666b1805d0356) (w 0x229c2ac84f9163d 0x119c68882391062 0xbc45bc455986c6 0x92420581ab1cc6)) (q (w 0x399c19188a717f6 0x344411c80b903d6 0x15646b1836308ce 0x166c135828a85e3) (w 0x18d449382e90492 0x3cc1b48d35143e 0xbc42f28e6f15ea 0x344411c88310646)))) (q (q (q (w 0xd8c0d58d6308ce 0x3592178c5591a0e 0x26343ae83df1da2 0x8e441888a70652) (w 0x156468384671a22 0x37444ab42f185e2 0x229c58f8373167a 0x1e6c4668a7c8ab3)) (q (w 0x28a403780550bca 0x1a4407980b3027e 0x89c2ac8d070ae6 0x344411c88311c62) (w 0x2fc6b1836308ce 0x34d202ac5a305e2 0x341c1be8a3b19c2 0x168c17880bf1ac6))) (q (q (w 0x8e441880551c62 0x38aa037cd1108ce 0x1441d88015002e 0xed41e286350ab3) (w 0x168c17880bf114e 0x12641b1806f1c62 0x1bc4848d650872 0xd8c02a83290eba)) (q (w 0x229c68884670472 0x65c60d8e5080ab 0x94c2ff81850322 0x341a037c4c9047a) (w 0xb0c7274239921e 0x51c0798d348587 0x19c4718846702ae 0x358c02a857f05de)))))) (q (q (q (q (q (w 0xc7c1ef893882af 0xbb44ea8c6885e3 0x358c17480550afe 0xb642d181570586) (w 0x1542bf875b1c62 0xa7c0af830c82af 0x38c416c85a30eb6 0x1b646b182ef0ce2)) (q (w 0x55e02a857f02ae 0x301a161c5a31999 0x242c14f8d351d2a 0x1d6c6b184670db2) (w 0x15fc71885a3017e 0xe640d1436380aa 0xba0d1c59f0b46 0x168c05c8b410076))) (q (q (w 0x1a9c3a38d110b3e 0x3a5471882270e2a 0x15621ccc0550afe 0x13d424c8633076a) (w 0x1c941cc8d650872 0x38c43ad8e950346 0x166a0d1c0550afe 0xb4c2f181e103e6)) (q (w 0x34d407989c91192 0x168c05f83630346 0xd8e0ab8d6308ce 0x14721ccc0f30bb5) (w 0x75c2f1859b071e 0xb54169847508ee 0xa4c0e0898e8ab3 0x75c1678c690516)))) (q (q (q (w 0x2a0453e428b8356 0xa2c5be821b043a 0x6ac1cc8d351d2a 0x1542bf8e310b46) (w 0x358c0ab83630ab2 0x10346f0428b88ce 0x217c2cd8a6f09f2 0x128c0cc8a6d1a22)) (q (w 0x106c36c8d35053e 0x38c43ad80f301e2 0xd8c2ac84c90516 0x15fc2338d6302ae) (w 0x2bc6f0457380aa 0x128c0cc8a6d0ae6 0x3cc36c8d35053e 0x13241b185590516))) (q (q (w 0x38c40ab8d6308ce 0xa2e02a857f0eb6 0x393c169809918e5 0x358c2d18ec304a6) (w 0x3444418848d02ae 0x1b6414f84a30332 0xa2c248867102be 0x15fc718875b08ce)) (q (w 0x94c169436380aa 0x119c1b18d3501e6 0x8e21b1c1571ac6 0x19c40af847b00ba) (w 0x1542bf84670922 0x27e427a42399c62 0x7ac4ea86330172 0x398c10d8d5b0466))))) (q (q (q (q (w 0xd8c0d582390432 0x19c40af8d631a22 0x15fc233828b0922 0xad211cce3100aa) (w 0x29f40088e4b0a7a 0x78409f8b3b0306 0x272416980f30166 0x34440d18d3501e6)) (q (w 0xa2c24681571ac6 0x168c11c80bf08ce 0x68c68186d88347 0x19c40af8239017e) (w 0x119c2d1828b0922 0x1542bf875b1c62 0x55469d8d348347 0x38c46b184670282))) (q (q (w 0x8040378d528473 0x6243ad81571ac6 0x1be02a857f0db2 0xa2e3ad88dd0db1) (w 0x168c71880550afe 0x103404c8e4e86c7 0x128c0cc8b41145e 0x3cc69a898f009e)) (q (w 0xa7c688846701ae 0x8bc319875b0db2 0x1542bf8363043a 0x8e403780bf1ac6) (w 0x10362d18e310346 0x1dc3b580d102e1 0xe400f813f00f6 0x20c4248898f009e)))) (q (q (q (w 0x15644528263091a 0x8bc319840d05a6 0x1bc05f8363043a 0x358c68884670b46) (w 0x1542bf8e3102ae 0x15611c81a30312 0x1dcc6b289851c9d 0x35c0798d3517f6)) (q (w 0x15412482d31aa6 0x168c0d181890472 0x1560ab8d6308ce 0x2b40d282ad0511) (w 0x1f61b7807c80df 0x1a3a0abc5a31335 0x68e0cc80b314be 0x26e42628db3105e))) (q (q (w 0xaac13587030ca2 0x2c246a980d713b6 0x8e60c480550b46 0x15411c82671621) (w 0xab450e86508473 0x152a1b1c5a3052a 0x181c0d384c50b22 0x1c0c634867106c6)) (q (w 0x8e402a82ed05de 0x2c4402a436385b2 0x2fec0d1865086df 0x67c156870312c2) (w 0x168c0eb89db18d2 0x2c2406b87c10472 0x1c0a0d1c05506c6 0x194406b85a314be)))))))) (q (q (q (q (q (q (q (w 0x1a3c05c80ad0e66 0x103602a8b090166 0x7342cf8b470fd5 0x1f0420689610322) (w 0xd8c2d181a3017e 0x28cc15a446780aa 0x3cc0d884c5105a 0x10344b084670d1e)) (q (w 0x354c0c18b090472 0x1541b187c10346 0x278a0d1c0551622 0x168c16c829502b2) (w 0x2b405982ef06de 0x1543e0896701ae 0x25dc28e4239812e 0x131465488650b36))) (q (q (w 0x6342ab8aaf03c2 0x15448881850312 0x7044208e6286c7 0xa140f0840d8432) (w 0xd8c02a899906de 0x254c11c80b9059a 0x377a1b1c0ad06de 0x7bc206446789ae)) (q (w 0xd8c58488a51472 0xdbc14280551332 0x21040c742398472 0xd8e40882b4850b) (w 0x10362cf85a3168d 0x1eb460385e10e0d 0x1f0468c81f10332 0x240c780bf05da)))) (q (q (q (w 0x154426c89990356 0x34e42a5881116e2 0x6f414a859d0b46 0xdbc02a823912c2) (w 0x2bbc1768d9483e3 0x10343f544a38f82 0x1a1c0c885a3017e 0x25840de84a3039a)) (q (w 0x161402a823906de 0x2aba206c1f10346 0x75c0d68285098a 0x15411c8961037a) (w 0x7c4251840d06de 0xdbc11c8961037a 0x7c602a81a30b0a 0x34e44168a3306c5))) (q (q (w 0x6f40f880f30946 0xdbc11c8961115a 0x68e02a81a30b0a 0x7c636f85870e05) (w 0x106411cc3d312b9 0xdbe21c819886c7 0x26c206c59d0831 0x217428080548947)) (q (w 0x10cc4ad451d8346 0xf8c2a6453d8a9a 0x5540f845738aaa 0x18842c386328aff) (w 0x10cc28e836e8ca3 0x15e228ec1a31ae2 0x1cce14a86a78b3a 0x14740d18d7113ce))))) (q (q (q (q (w 0x1eb669c82928e8f 0x16743d680970831 0xf9452283d30a3a 0x21743a385510a9a) (w 0x1f1228ec1a300aa 0x152c1b785510e66 0x217428e8b711ae2 0x1062399c1a300aa)) (q (w 0xf4c6b8859d06de 0x14745b88a450a9e 0x1ccc0d1805510ba 0x21742b980548347) (w 0x37c45e686508a3b 0x15fc0b281671ae6 0x161c338457f83e2 0x2c5c1be47338cbe))) (q (q (w 0xbbc460437d8066 0x1d1c69d841a8e8f 0x51431147ad8282 0x51609286610cfe) (w 0xd423d6c7ad0afd 0x3a7a1a0c3410b0a 0xd040ad8e970b0a 0x2fa1a8c7ad0afe)) (q (w 0x2f46c442838506 0x1eb62988ce28aff 0x3a32172c30505c9 0xc7476147c58a46) (w 0x1ff617d87fc9083 0x1aba178c32705e1 0xc24103485f939e 0x230629788ce8613)))) (q (q (q (w 0x2e7a140c5670501 0xb3c14348cf8ad6 0x237617b89d2850f 0x12aa22ac14f08a9) (w 0x47465344ab860e 0x242e17b8ec49213 0x285a183c30719d9 0xbec75c49278246)) (q (w 0x22629680889273 0xba4bbc2fb1469 0xbec68e402f85fa 0x2106190884085fb) (w 0x23023fec5250ff9 0x14944d548c1860a 0x24260a78908930b 0x35520abc15102ad))) (q (q (w 0xd8414749cd8246 0x257e2b6895e851f 0x49a4e7c6010331 0xd24262497792ee) (w 0x25c1f28b710862 0x168c3008a2f0332 0x289a4e9c35100aa 0x11d24edc3d3169a)) (q (w 0x32fa4f1c2d30b32 0x29c5d549e780ba 0x28764fc8418942f 0x15341e9840b0b3a) (w 0x25c16980550b22 0x388c3814a1f827e 0x287e02c8a1e944f 0x155c10c81c50509)))))) (q (q (q (q (q (w 0x153402c81af09da 0x63a519c0550ea6 0x15344da81c50aae 0x6bc27784ed00b2) (w 0x28cc2c2873b0e7a 0xf4c4ac8d0b065e 0x10f451184190656 0x1542ce81d71aea)) (q (w 0x68c0798495013a 0xb4443e8a269467 0x3cc20384951466 0xd440d185a3143e) (w 0x10f4151836290fb 0x27402a859d1aea 0xd8e20381a3092a 0x287e0798adb1321))) (q (q (w 0x287a1b1c87d06c6 0x21f61b180f3142e 0xb4c16c8ccd144d 0x68c24a83510b46) (w 0x340250fc87d1aea 0x127a519c3510b0a 0x15341f3846d0646 0x10e414f895b00aa)) (q (w 0x167450f82cd144e 0x35d40d184950816 0x3652166c87d03ae 0x1644828c690b0a) (w 0xb3416882ed05d2 0x28cc52e42cd90fa 0x12540ad83510872 0x2f342d180bf0346)))) (q (q (q (w 0x21f46ba8363059a 0x1d4a166c87d144e 0x3bc44943638b0a 0x127e2d188b688db) (w 0x208c08b837d1115 0x60c077849102d2 0x21f651e865086fb 0x60c6b88afd004a)) (q (w 0x962d18b93017e 0x334012835d0891 0x29c0d18d7b06a2 0x68410940258a3a) (w 0x28f405f489380b2 0x940b686511126 0x127c5e5837d012a 0xd442d1818303c6))) (q (q (w 0x35c414f851d10ba 0x21f2012c1a31af6 0x2521becd7102da 0x21741be80cb1596) (w 0x200c6d3437d814e 0x11241ad8019035e 0x11b404a836f01a2 0x29c42e840b00b2)) (q (w 0xdf405f435b9ae2 0x168c01282af06b6 0xa7c28e840b06a2 0x68c1668d7b1ae2) (w 0x743c68650804b 0xa7c1a885a3004a 0xb346b881a31af6 0xd6e5708d68804b))))) (q (q (q (q (w 0x301c10e8837017d 0x6240f1835b0622 0x35c414f836f004a 0x35ec20583510b46) (w 0x1062012c2cd0346 0x27402a859d13b6 0x68c6bd8df1053a 0x941668dfd1ae2)) (q (w 0x10e420640258816 0x1c542c386e086b7 0xb3401281f086df 0xb3630086dc804b) (w 0xd6a1bec43d0945 0x946b980a507a6 0x17821adc1a31af6 0xa7c1ad854d0aa2))) (q (q (w 0x35ec0f880550b3a 0x30d21adcd710346 0x223a206c2ed05d2 0xfc39486370f9a) (w 0x1d44042803b0096 0x71402e8dba893f 0x91e1a387f9048e 0x128e2068a9513d1)) (q (w 0x8cc04a817301a9 0x128c0c280210382 0x102c4fc84330432 0x3a0a251c4c5035e) (w 0x34002804f02e6 0x131424f80bf0946 0x168c2a5874713f2 0x1d441ad840b06a2)))) (q (q (q (w 0x68c36e80250d26 0x10cc6ba83e30e0e 0x164469844a380aa 0x68c34986dd0946) (w 0x128e1ad802506a2 0x68c34988d70db9 0x128e25183d3004a 0x1f2228ec8d70d91)) (q (w 0xd5c18e898d001e 0x1542a784c509da 0xd445d9835706c2 0x1542aa8d750ea2) (w 0x840e543618866 0x1a4c1a88a908bc3 0x20c40d186dd004a 0x21f625187511aea))) (q (q (w 0x1a4c4c6847b1d4d 0x128c6ba8707004a 0x21f61ce887d063a 0x168c123849f017d) (w 0x1542a784c506a2 0x1c1c1ad887d0e52 0x15342aa80250d26 0x2b8224fc0550946)) (q (w 0x128e24f843906a2 0x10622a7c8f10cf5 0xd44579487d8872 0x296a449c1a30d92) (w 0x224c45bc49f06a2 0x224c0d1851c9127 0x127a28ec49f0872 0x2bcc20c48938872))))))) (q (q (q (q (q (q (w 0x68c36680a50b3a 0x128e44984a306a2 0x1542ce823911ad 0x187a11cc893093e) (w 0xed41e288f19672 0x256c2a584c50f5e 0x127c0d1859d0472 0x15425188930a3a)) (q (w 0x29040288a968473 0x126409883b50c3e 0x210c2b98239053e 0x147424f83510346) (w 0x22dc02a84a31126 0xb84014808a8263 0xc34254860119b6 0xf0c5928d168473))) (q (q (w 0x1a0433b83f10932 0xc4417084390d12 0x153c2d1867f061a 0x68c012849f0262) (w 0x4c43a3865706a2 0x1a1a098c35b004a 0x34c2251c68f0b0a 0x290c338851d85de)) (q (w 0x68c24a835b06a2 0x161401281310946 0xa7c38682388ae7 0xd4402a85370b46) (w 0x68c24a835b056e 0x94251849f144e 0x19a211cc1310ae6 0xd6c1a882390a3a)))) (q (q (q (w 0x68c24a80250946 0x2172012c1310ae6 0x136c2628b71138a 0x174c13c82030336) (w 0x16742d185c70b7a 0x15401281990a6e 0x1d4c5b88d768263 0x940cc8055098a)) (q (w 0x27c11681308337 0xb841718a2f024e 0x168c186831105b2 0x133c08e80fd06a2) (w 0x168c47341318b3a 0xf944ae423986a2 0x167411c8131092a 0x1540d180250332))) (q (q (w 0x8e628081988263 0x27121adc055004a 0x217408e80fd05b2 0xd6c1a885a3061a) (w 0x1a5a098c1310866 0x4c40bd81770bfe 0x2afc26241318346 0xa7c24a83e516e2)) (q (w 0x68c01281990a2e 0xf94533417b80aa 0xf9429e835a893f 0x15401281990b3a) (w 0x2b8468544cf82f6 0xe3c1ca89570a3b 0x217416883511686 0x2cfc3b5881c871f))))) (q (q (q (q (w 0xe3c2cd80e111f6 0x15044218adf0866 0x940cc84c514d2 0xd442d188b500aa) (w 0xd24274453d82f6 0x24c40cd457395be 0x15440bd859d0ae6 0x940cc80550a96)) (q (w 0x4c426784a30a7a 0x19a207ec17b01fa 0x56c098c6710b0a 0x2d424f415b90ba) (w 0x56c5b884c50337 0x56e02a80250332 0x14f6112803f0611 0x166c00d8d671a15))) (q (q (w 0x168c05f81e103e6 0x217409882ef00aa 0x2c3c08080d083e7 0x101c73180af0042) (w 0x10cc22181a10f36 0x15442ab8579031e 0x8642e80550b3a 0x110c21780af080d)) (q (w 0x13141c783490866 0x940cc854b0b36 0x664421802100aa 0xb4c0eb8055004a) (w 0xd440f9885d05de 0x128c098858502f6 0x8626780fd02b6 0xb42080c7cd11ed)))) (q (q (q (w 0x4c442e82ef0042 0x101a010c4cf01fa 0x84552884108ca 0x66442183510b46) (w 0x68c24a8055004a 0x133c098815b0946 0xec5a0402181fa 0x2bc02a8843024e)) (q (w 0x56c2518465080e 0x168c1a880fd092a 0x68c0128199099e 0x8cc0468d5a83e7) (w 0xe3e0b780770236 0x41c01987a30199 0x7416882d3071e 0x12c31580bf02de))) (q (q (w 0x2bc093899b0076 0x210c0f98d0b01c2 0xbbc02a80250332 0x8423284070262) (w 0x12540ad84a310ba 0x168c1a880fd0346 0x3f65138021899e 0x2644083c9d30cfd)) (q (w 0x840d180fd0d92 0x1664464810682b7 0x6641f2854d02b6 0x3f43648055004a) (w 0x840f880210346 0x3f63d0844e8043 0xd6c71783611b35 0xf945b884c50a9a)))))) (q (q (q (q (q (w 0x41e02a80250332 0x1452010c0211aea 0x243443c83431b86 0x1dbc52583ae82b7) (w 0x21743c5802083e7 0x35d40bd830c86c3 0x168c1b082d9144e 0x1a9c083417b86a2)) (q (w 0x15342a8835b0866 0x940cc817b07ca 0xa8c6f8435180aa 0x1e8c1a889e31af6) (w 0xd6c083894d0a9a 0x8406b817b07ca 0x68c01281991086 0x93c42e402180aa))) (q (q (w 0x58432141078346 0x190415486f282f7 0xd462b18caa8347 0xd6e5b081c516f5) (w 0x1a0c38e80eb0dc5 0xe3e075830086c3 0xc266eb88af0611 0x280a227c1d916f9)) (q (w 0x26464144658376 0x50408b841a899f 0x12ce25987068af3 0x1b1a2a7c54f0d25) (w 0x185432145999bf2 0x18ea2dec7010e0e 0x1a3433d86930852 0x174e73086928b8f)))) (q (q (q (w 0x19fc4a8854f0621 0x115e22b83a28d4f 0x67c42481c10c0d 0x1e864f686468f17) (w 0x12c353c2270d4d 0x2be432348498f42 0x6bc45848938d9a 0x22de07d8114916b)) (q (w 0x239e394852d0ead 0x24c639d85850e91 0xd8e0cb83631131 0xd040aa8a2b0945) (w 0xd06513885d0282 0x93c24a8d03144d 0x217401083411aea 0xd146cc494d806a))) (q (q (w 0x1e6c45c495d80ba 0x1254513829f0322 0x841a08d75049e 0x253405f803510ba) (w 0x289c6ba85ff0b46 0x841278495047a 0x35d245cc85d006a 0x257405f894d9a06)) (q (w 0x289c12784950b46 0xd442e80210682 0x22e421983410a3a 0x93c1b184948a3b) (w 0xd8e42e80350042 0x168623b85a108f1 0x119e28684670a25 0x17c1d78c291259))))) (q (q (q (q (w 0x5d417785589173 0x22c4410807508d6 0x213c4948015131e 0x22c22acc05f1172) (w 0x156407984711286 0x38e40ba455980be 0x285c614898f00ea 0x32aa494c84f1026)) (q (w 0x1c04724892d8ada 0x22c40d581af0d92 0x3cc02f812303e2 0xed45fe49439252) (w 0x5044a186790f86 0x2354458494380be 0x234c4aec013002a 0x17c49480f31286))) (q (q (w 0x5446a85589253 0x24a402f884f142e 0x25442c8b268ab3 0x223411d81850382) (w 0x2e3c03a8175076a 0x22e41d980170432 0x3cc077892908e2 0x15662ac814100be)) (q (w 0x4ec09e80f312b9 0x20b22acc05f0ab2 0x2cc438282c7047a 0x73428586df1c66) (w 0x2d410d80650df2 0x1bec41083690026 0x4f409d80d70ab2 0x17c09e801500be)))) (q (q (q (w 0x24a629087009173 0x38fa4a1c01700c9 0x119411d495d80be 0x1d44ae81d91337) (w 0x1a324aec05f027a 0x1b6a4e2c6d7014a 0x38324e9c6c70b06 0x276e0c681870316)) (q (w 0x278e36f85830e09 0x27b639d85890dd5 0x106436b809d0c9d 0xeec37b409d982e) (w 0x29c002813c9407 0x5946c64a1f8282 0x12dc4e24a339c66 0x317420c860311ae))) (q (q (w 0x16243a144b78c06 0x17408c49c58de6 0x26ee0b489ba946b 0x28e631d82a90d25) (w 0xb0251ec0b71839 0x73e10f81cf05ba 0x87e21984390471 0x8e611882331741)) (q (w 0x15465542c197c6 0x35745fd8df49483 0x6141604a439956 0x291641e8caa8583) (w 0x290a525c1af0435 0x9c620b82710aae 0x105c13882ab1489 0x2912138c4a310c6))))))))) (q (q (q (q (q (q (q (q (w 0x3c425182710492 0x34f4431808d082e 0x1a4402a87f484e3 0x218c349827113d2) (w 0x9c669e868b082e 0x2bbc06580131899 0x9c415b82010efe 0x23469e868b004e)) (q (w 0x352c4088a40804f 0x2df402784bd136a 0x9c620841710c6 0x13c00e8b0a804f) (w 0x9c11c8ba104e3 0x50470e82c10836 0xb062908744804f 0x1c0a20bc51f0ddd))) (q (q (w 0x24c4a8428b8516 0x34c13480cc8eff 0x37c642865e84d3 0x2732431cc750dce) (w 0xb7c37b4a43944e 0xda42094a458cca 0x296e25c8b8c8827 0x1c0252ec32b0f59)) (q (w 0x1b4252fce33100e 0x26545e04a679a4a 0x10f431d4a698656 0xaa43304a6d8d26) (w 0x1dfc588865e94df 0x59c31b477f85ee 0x19d40b586369503 0x29be53786389523)))) (q (q (q (w 0xa6c1118cdf0b71 0x28c1204a93852e 0x15412680208147 0x2a5e059882e8483) (w 0x6c4277801515a9 0x318c26187e71547 0x11142154abf8fba 0x2fd45ab4adb87c2)) (q (w 0x190a574c4c3067a 0x3662576c63902be 0x17c10d8aef802e 0x10166e4840495e7) (w 0x2c2658e8dc90651 0x129c01d8cdd0dbd 0x264091880504fa 0x2c3e32185170d92))) (q (q (w 0x114041c3530105 0x201451780c50186 0x48c24c8c79070e 0x110c34d86f50dfa) (w 0x2c3c05f80990afe 0x1b2438386430246 0x14dc47043538a2e 0x201609f84510aff)) (q (w 0x300a587c00f0ff5 0x1c0c01d86fb077e 0x2c5e0268623127e 0xbb461b82ad02e9) (w 0x5d615b86ff101a 0x203662588cd0f35 0x13458b81751391 0x1fec58782930522))))) (q (q (q (q (w 0x20320bac0b70272 0x203637f8c3703b6 0xab438387d30c85 0xa441498139101a) (w 0x1fec05b804d0c46 0x2dc45687fb11c2 0x254a406c7fb001e 0x7843cd8a7d0192)) (q (w 0x5d440286fb17b6 0x22b409c8705101a 0x3a4a0bac0b70ff6 0x13431141e182ba) (w 0x280c23d866103c2 0xda41ce8a3b1046 0x13fc0f8836d0df6 0x201643e870683c3))) (q (q (w 0xefc65a8bbf0e01 0x3c008804d0c46 0xec49f8dd30df2 0xec6eb88da901b) (w 0x2fc0078bbf0e02 0x4402680590246 0x238652f8706919b 0x48c46686c912c2)) (q (w 0x3c0088bbf001a 0x14bc75b480d901a 0x233638086f90ad6 0x2fc02e8ead1d6d) (w 0x258436f8e33119a 0x1be42b5800d0246 0x3c0088bbf0e02 0xee41b5841c919b)))) (q (q (q (w 0x3ab45e083a5074e 0x13c02e86230dee 0x1bec34d86fd0076 0xdae38086f90ad6) (w 0x2cbc07585d903a9 0x236c46281e701d2 0x2941b580bf1182 0x13fc01d88cd0d92)) (q (w 0x19fc34d86f50246 0x1c0437c86fb101a 0x79e0078011177e 0x14bc756805d017d) (w 0x2b121b5c7010246 0x3ac36f89c30a8e 0x188c37b861101ae 0x19fc091804f00ba))) (q (q (w 0x79c54d86fb101a 0x37c17786608773 0x145c2de45d98df6 0x1bfc01989751183) (w 0x79c1dc880d00c2 0x23360078011177e 0x233408b816f1181 0x35c06f86610bb2)) (q (w 0x203403086fb0cfe 0x26640f380e10772 0x17660078011177e 0x48c4068bb70cfd) (w 0x24622ecc5d91183 0x15044de8835043a 0x48c17785190b36 0x106c70e87a30066)))))) (q (q (q (q (q (w 0x266436481970bb2 0x1c0400286ff0076 0x2a6c006842f0cfe 0x2fc0078011177e) (w 0xee440680610246 0x32aa030c1e701c2 0x18471981231d62 0x3c0088bbf06d6)) (q (w 0x188c46f84f480c3 0x10bc219806100a2 0x44406800d03ce 0xed41bc858c80c3) (w 0x48c01d8a8b12fa 0x184008880d0cfe 0x15ac0e88c1683cf 0xee41db8cb48773))) (q (q (w 0x1b244b086df1506 0x1a6c37a86fd0952 0xf4c2e78478876f 0xec46080d7076e) (w 0xdac406867f001a 0x2f0437b87010df2 0x445df80611ba6 0x11ca0f3c1e7001e)) (q (w 0x47c60b83d30826 0x15ac09184391446 0xf4c760411f8e0e 0x1c0408f86f8876f) (w 0x237c0288bc10dee 0xdac0308dd30cfe 0xec0078011177e 0x1dd208fc1e7101a)))) (q (q (q (w 0x124408f436b8556 0x203403081e70836 0x65c29784e4823f 0x1d4c06b830083cf) (w 0x5fc09f873d10d2 0x6ac02c839912c2 0x1e7c39886af0b46 0xbdc376872b0d7e)) (q (w 0x144a180cb5b12a2 0x303437d43b994e6 0x16367248caa8827 0x25d22e7c2110e0d) (w 0x12622ecc04f11ca 0x84437c47538886 0x1be42b08706901b 0x190c70e816090d3))) (q (q (w 0x225a0b0c11d015a 0xb4a460c39d0d5e 0x1b7c0b78cfd186e 0xa8423d8d57034a) (w 0x118400c80d701d6 0x1154321801d08d2 0xde437d803507ae 0xe7435788c10e06)) (q (w 0x1c140b083690dfe 0x313457342a180a2 0x24a405f87030362 0x58415085250a3e) (w 0x1abc1d983b1076a 0x380a0b0c051073a 0x37c3218661011e 0x107423484330136))))) (q (q (q (q (w 0x1bec01a83d7094a 0x1444ab867906d2 0x33641b5409b8e0a 0x14341ff851b01a2) (w 0x1bfc1948b0911f2 0xdae21c87068543 0x190c15086fb094a 0xca404d83a914c2)) (q (w 0x1c1437c86ff0f0e 0x2c00a8051098e 0x290419583470676 0x1abc0b083471252) (w 0x26e37c8869073a 0xed40e989ef12ad 0x1b7c6d184990e06 0x1abc2ac80f3017e))) (q (q (w 0x131c60a8705073a 0x1c1419583470e02 0x1be45e686430876 0x504321843b126e) (w 0x2cc5168bcd1676 0x1be4028809b0cfe 0x5045168e1c8137 0x22c475f80be82c3)) (q (w 0x2f340a0817a8543 0x161c5f0417b945a 0xe743f586df0d5e 0x33458488e08753) (w 0x2eec056801d011e 0x1abc0a08e1d0836 0x5ec24c86ff073a 0x5ee1b5839d0fd6)))) (q (q (q (w 0x1c0a1b5c48b0f85 0xf1c3e683a902f6 0x23820bdc6ff076a 0x1abc44787eb1666) (w 0x1be4434817b073a 0xa821d4c09b00a2 0x1abc1d4870303e2 0x5c1ce87eb0dbe)) (q (w 0x21a404d817b0762 0x3d204dc0510df2 0xc7c60683e306d6 0xa86075846882f7) (w 0x1c0c1ce86af1949 0x397c05f436b83e2 0xdae1ce86af06d6 0x35c07589630cfd))) (q (q (w 0x1c1400d859a8753 0x40c082846907ae 0x2cc516884f01f2 0x315c284836909fe) (w 0x1bec1d48e330356 0x356a00dc6df06f2 0x2b403782890556 0x52c1638643047a)) (q (w 0x1be33f81cd0dfe 0x1bec71983a90036 0x188c1ce86af06f2 0x315c02e82190dbe) (w 0x24ea00dc36b0356 0x6ac10c80b312ba 0xe74357806f00ba 0x86462b86df0c46))))))) (q (q (q (q (q (q (w 0x6c1b5805d0356 0x35c1d484128037 0x544cd406f8dfe 0x1bc00d8e3311aa) (w 0x6ac62b821903b2 0x6e1b586df00ba 0x235438084f313e5 0x278c08f84c30e0e)) (q (w 0x368c2928cab0972 0x1be1ce86af017e 0x40e1ce86af14ad 0xe7435780bf1c66) (w 0x6e1b5801b00de 0x2fc3f580350205 0x26c00d839d0d5e 0x5fa037c6f910d2))) (q (q (w 0x205433f410380ba 0x35c07880f3028a 0x1bc1bc87eb0b42 0xe743578103017e) (w 0x21a404d801b0c46 0x1fac520406f8df2 0xe7435780bf0a56 0x1be4434809b0036)) (q (w 0x16320bfc06f0e06 0xe7435784c916a6 0xdae1ce87eb144e 0xa2432182ab1cc5) (w 0x35c16780150296 0x22f41b485a10766 0x1c142648b530e02 0xdac2ac87eb0cfe)))) (q (q (q (w 0x1740d58c57039a 0x6c037870302fe 0x1be4434809b0c46 0x6e1ce86af0dfe) (w 0x26e02a86af1a35 0x1fac08184c916a6 0xfc017414b873a 0x13245a9887e82ff)) (q (w 0x154357814b017e 0x5fa144c39d0fd6 0x3cc4b1417f844a 0xea61ce882886d7) (w 0x1ff451780a10329 0xc3c02282e105c6 0x18643188761010a 0x2fc31686250c52))) (q (q (w 0x144c0e682cf0a7a 0x21606b80bf098e 0x262c46a8a5914f9 0x255c0d8834716aa) (w 0x2141d4419586f2 0x3c4092839d0d5e 0x18c2042c3790b42 0x2fc042852f102a)) (q (w 0x49406b839d0d5e 0x2161bc85a101e2 0xec092c11907a1 0x1a34112852f0772) (w 0x131c4d680850c36 0xa241bc8957032a 0x6c357814b017e 0x2161b5839d0fd6))))) (q (q (q (q (w 0x5c00a87ed0a25 0x65446a85a1098e 0x1441ce87eb06f2 0xa261fc80cc8297) (w 0x26a1b5cd190b99 0x52c2648b531106 0x21204dc39d0fd6 0xe743f5809b18c6)) (q (w 0xe743f58c62810b 0x7fc0878ace8137 0x103418f8c3d05aa 0xa4c0e38c3709fa) (w 0x255c0068a7d0a16 0x13540d8888f0fb6 0x1fac5a984c916aa 0x29f41c5410f873a))) (q (q (w 0x262c42383d1038e 0x52e5aa83470362 0x52c4ab8507021d 0x2d4c2648103046e) (w 0x43e042839d0fd6 0x52e18e835f0759 0x1ce43a5853b0e59 0x7fe01a84d1099a)) (q (w 0x14e21d4c4390c05 0x1fac04d80350d5e 0xe2c1bf8103073a 0x29f458683b3010a) (w 0x92450343ad821e 0x6ac0818e631b32 0x80429c410380ba 0x11561ce86af0827)))) (q (q (q (w 0x8640eb81870475 0x1740d58c570206 0x40c22a80be8207 0x1fac01a86af075a) (w 0x43c04d8085073a 0x1cc410887568137 0x41e08380348207 0x30da087cccb1956)) (q (w 0x13541488293038e 0x19540a68692875b 0x62c1928038829b 0x261c01a853888ab) (w 0xe7435780850fba 0xed40b08cbc899b 0x223c04d84cd1776 0x133604d8051099a))) (q (q (w 0x43a0a5c14b09f9 0x33dc0a58b550fba 0x14426681ab189a 0xe7435780850136) (w 0x43e006889a810b 0x188a0a5c8591679 0x2b0443a44cd89ea 0x1441a289750f9a)) (q (w 0x5045048e57003a 0x349a268c0ad123e 0x100403945078556 0x1e43e6808f019a) (w 0x1006585803103ea 0x64047833b0891 0x63c0d2881715fe 0x106c72b85070802)))))) (q (q (q (q (q (w 0x14400e84d1145a 0x1006056814111b2 0xa2215fc2bf1029 0x7f42cd428987fe) (w 0x1a4a0fec2f30236 0xafe31b86f3057e 0x41a268cec507e2 0x3582284c37506e6)) (q (w 0x276229cc1870316 0x14ee2d5832908e2 0x92c12789d51ac1 0x37f229ec0550042) (w 0x37c22c6c433167a 0x11bc6b9853d192e 0x6946b881f1038e 0x84125824f1ac2))) (q (q (w 0x93c2c6453d80aa 0x15ec2c6c0550042 0x7c42ce8df10552 0x841278d7109e6) (w 0xab42f045cd80aa 0x14f45aa8da70b9a 0xe7435784e1017e 0x92c1278d61034a)) (q (w 0x17320d2c0550042 0x7145aa8da713aa 0x93c1258d61034a 0x2d520d2c0550042) (w 0xaa42e68da7123a 0x7c42ce8df10b1a 0x154010824f1ae2 0x35cc0a88c0a8a7b)))) (q (q (q (w 0x2eec4238e750ca2 0x6940c18b5516a6 0x1abc72f80bf044e 0x8412781f1073a) (w 0xd9a2c6c53d00aa 0x2622011c33b0046 0x142429d4367876a 0x2cf41b3802312ae)) (q (w 0x60c27d84c5020e 0x14f42008d710b1a 0x8412781a50316 0x1443e4402380aa) (w 0xca419d84f50ca2 0x14f420089570a12 0x8412781a50316 0x1540118b5f0866))) (q (q (w 0x10cc697858d098a 0x8e29e84010046 0xfe40d2c0b91295 0x38121b3c7950896) (w 0x112e27884f316aa 0x10cc1b384010931 0x112c4e24367876a 0x58620081608897)) (q (w 0x5840cc82111389 0x14443b981de8803 0xca44d685190a8e 0x242a27dc8f907c6) (w 0x16c05f8761057e 0x46451a83c90076 0x1b9427d839d0d5e 0xde40b089f9043e))))) (q (q (q (q (w 0xed41b38b3d0802 0x5841da84990046 0x13ee3dd859a857f 0xec02d876109a1) (w 0x11ec41881190792 0x146c27080bf09f6 0xde415f8bf903f6 0xe7435781610802)) (q (w 0x2cf40cc83b50046 0x58458041fb86ce 0x396402d80f4857f 0x2e41a28b410ffe) (w 0x7ec01a8037057e 0x10020fdc023076a 0x7ec59981610296 0x38ac05f414b8046))) (q (q (w 0x356a15fc39d0d5e 0x315c67b87730496 0xafe02882bf1876 0x10e415f89a71b19) (w 0x23dc1d88199002e 0x5841e28df300a2 0xd42ce810f0296 0x2ccc2258e33138a)) (q (w 0x10120a5c02303f6 0x1fac1f58195098e 0x2cf405c894b123e 0x8c1ce814b010a) (w 0xd44dc89ec8297 0x13647408379032b 0x8e011814b09a6 0x7aa0a5c1910ff9)))) (q (q (q (w 0x2f3457641fb8162 0xafe20d81651caa 0x19921b3c1dd1855 0xed41dd8dcb1672) (w 0x10165f086708803 0x3712225c185128d 0x96408644d184b2 0x14265da866489f7)) (q (w 0x232a29dc77f1759 0xe64455453d8026 0x2eb43bf865f0cb6 0xe6617b872b12a2) (w 0x275453786150c71 0x19b410c821b1ab6 0x18622c6c1ab0cea 0x13c14a85cd8f1a))) (q (q (w 0x2ad415f858d14fa 0x16361cc8ce50cde 0x178615f804f0b99 0x180e15f8ccf0621) (w 0x180c231819112bd 0x197433a852109e6 0xe642c68ccf0bc2 0x12fe0d784be8c37)) (q (w 0xe642f0861b0cde 0x12fa2c6c58d199e 0xcc458844bf90f2 0xeec10f84988bc3) (w 0x8c2c486650cd2 0x17844d5861b8cbe 0x149433a8603057e 0xe642c680bf044e)))))))) (q (q (q (q (q (w 0x18960d88ad48bc3 0x18a627581c71835 0x6a45d88aaf055d 0x9bc2a5462d8c52) (w 0x18e4068809510f6 0xc7c52786670b76 0x2400b87a709d2 0xe6433a866d0322)) (q (w 0x14f4312862d0cba 0x34a068c5e10cde 0x10cc21e86391cd6 0xd2427886670af6) (w 0x34427784eb0016 0x189468f8ccf0c5a 0x2fc2f0866f0a7a 0x198433a83990b1a))) (q (q (w 0xd940e484fc81a3 0xc442ba86028393 0x1400382bf08c6 0x9be00486610a76) (w 0xa541488ccf0cc1 0x13b433784f30af6 0x240058d9f0392 0x19d43338439000e)) (q (w 0xa541488cce8017 0x2e137800a86cb 0x333a137c4f30ef5 0x19d414a8a6f160a) (w 0xa545888cce8733 0x10e43cd81988a77 0x13cc2bd86750866 0x1342e645758cea)))) (q (q (q (w 0xafc3338cdb0cae 0x151c1278a9b0cba 0x130c0108733047a 0x198406885750cde) (w 0x34426184048b1b 0x15d433744058b1a 0x5c2314405880a 0xafc0578311085e)) (q (w 0x10cc21c89b10332 0x13cc2bd86610cea 0x1982202c4050cea 0x100424c4463857e) (w 0x1dc40cc440188c6 0x100421984391362 0x101433744018cea 0x186c4c244018802))) (q (q (w 0x14ec1b281ab0cb6 0xe64056866f057e 0x19842008a6f199e 0x244446343998cea) (w 0x2eb439589510cb6 0x2e00582f70cbe 0x2bc41a48e170521 0x19bc05c84c31a72)) (q (w 0xe642af8d1f1b3e 0x2e06886750016 0xc445d6879f12a1 0x301c32d8219043a) (w 0x5c057866106ca 0x664057842f0f36 0x10cc33a84391362 0x4fa068c661057e))))) (q (q (q (q (w 0xd9602c81ab104a 0x254432d83998166 0xbdc32f8bad0e56 0xec29882fc8803) (w 0x28a409f86650282 0x101611280b31676 0xa5430c81410b4d 0x28b462f86648a77)) (q (w 0x19d4339855d0a76 0x101407980350802 0xe6432d8bcd0c32 0x1f7c332453b8016) (w 0x373433380850cde 0x3cc334853b1c42 0x196c5e68619080a 0x34400586730732))) (q (q (w 0xafe15f8c06880b 0x19842028a6f0cc2 0xd9432d44058cea 0x3022202c0b3080a) (w 0x14ee00584050166 0x100433a855d14ad 0x2c339865f0b06 0x163660784988aeb)) (q (w 0x101429d85750cb5 0x101466782be880b 0x17c2c642bf8cc2 0x4fa29dc0d100a6) (w 0x160c32f80f3025a 0x2c339803500aa 0x1574231853b0a6a 0x34433a800b0ce6)))) (q (q (q (w 0x19842028ccf0802 0x14d2096c2bf0cb6 0x19cc2ae865f0b06 0x100406886750016) (w 0x19cc2ae8534857f 0x100406886750016 0x101451f8054880b 0x1984200800b057e)) (q (w 0x10160568c08857f 0xa5453785b7199d 0xafe3308675057e 0x16e43d885d10a11) (w 0x14bc24c81cf076a 0x2c140568ae70cde 0x1964335865f0b06 0x34400586730cc6))) (q (q (w 0x196c09686570802 0xa9c1528a6f052a 0x3463308ccf0cea 0x32ac0058ba900a9) (w 0x328433784c70a5e 0x333c0688b05015a 0x1574336829514de 0x100433a800b0ce6)) (q (w 0x2e15f865b0cc2 0x196c005840108b9 0x4b420d8661057e 0xfdc0cd87e88017) (w 0x9cc2b781990ad2 0x1a3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1787965338231652362),(5,1277980),(13,117661637206080),(16,15704932475),(17,13893034107),(18,128654806835287),(19,6899870500373311791134),(21,1193225992035504769351963476334033625973735442),(23,18278913346430690420807794767205490702),(26,16242131067),(27,133053390495867),(42,16242262139),(48,1094503916698198080),(49,12416393279),(50,1058448728514674830),(51,9003074078441150505131),(53,19608141404119561020420062722006466570),(55,1058463574069272640),(56,4464607518426269147183),(57,66498631664601462463430801),(62,62870636585529175610343564),(65,16617236411973846406574652797659201545),(66,117661637238967),(68,18943588250980033960444703679491620898),(69,34456821090472030252523530),(72,120402764980251),(73,118209916428351),(77,963884132261617808),(78,569507429804409063629130448975),(81,35666521691356002297102355),(95,11677450286),(103,564567458592767445992035500180),(104,120407194525751),(112,1094496220117393614),(126,8006855318472157102278),(128,1026938926769234065),(129,1035945568885145632),(131,128657491681403),(134,549504033107746863),(135,13960339607),(136,10201727009),(140,1058466322848489614),(143,133606434529344),(145,524351),(146,71032472517629884062892174),(147,279240771163602958),(148,279240771163570190),(149,279240221072211982),(152,1053962170042114076),(153,87421241901089),(154,720663361889706129),(162,86871888756769),(165,91813583380522),(166,711652312061845537),(169,86871620321313),(171,4538254862239320457233),(172,86871888822305),(173,8523422707028097401039),(176,13893034017),(177,534846318737317434148089176200),(186,7932942225441410990144),(189,4929207434422672393067064959680654),(191,2231312664359215134748017422491665),(192,14905419600110310195234),(202,9003042556544374202491),(204,1753174),(206,5963300801112129927959924936359976),(209,837753097937174585),(210,118211594543287),(228,1908873),(232,15052993573043837698114),(234,10994736881380184383498),(240,48060077652488173967204416),(242,8671010159970154307726),(243,4353895526037841174575),(245,101167352111254),(248,128655343706176),(249,8744783628215493673102),(251,62871669612204502599975048),(253,968375087236767897),(254,9003001995006777204884),(255,1089990970953351269),(264,66526292607008),(267,1058448728514699406),(271,133605360607321),(273,117269494144196338226946082),(276,495421800084398097),(282,12148154542),(283,11879694480),(284,6641625099887354978334),(288,128655411290235),(290,11289920813158069854226),(291,15503843503),(298,48383813754905),(300,4464648038178196152352),(301,2454463750349346649189708462620738),(304,102816485294234),(306,8966135553749580988598),(308,7969808679346279465096),(311,544992185599664183),(312,53199193202680189032800401),(314,35968458011863079559888927),(315,4390617853758443618327),(320,517974436394754110),(321,95662746484766),(322,1094473677444317352),(323,6899906540717217112215),(324,7859263322892843270280),(325,8633895939906529001504),(327,73148609309874236937257110),(332,11053922031468704976763639736124109587891098009634),(336,4501415426636164587551),(344,12416630936),(345,5313157732623037497358),(352,15436914799),(353,4538444013425616412704),(354,35738087563281),(355,549471593488007194),(358,6715155322616464793626),(370,463901001410535466),(376,120410953392282),(379,516155),(382,453131393155261185790444830734),(383,47834057670681),(384,126453904359487),(385,409860003831472142),(387,1012654901440759694338514198542),(388,62265509529859517351018527),(397,932347937874485393),(406,2089335804690288544766284617924618),(408,101709188030496),(409,1468229558850879559),(410,8929206035155875692742),(416,128657491189793),(421,1089990971021205705),(424,549505682375163959),(425,71031107201814316555173919),(426,1094495120404390089),(428,128107534688406),(429,1040455770481967273),(432,8043708259925788049435),(433,8634112174265387573287),(434,842273747377578134),(435,1058472919918141615),(437,70729835076710823032373384),(439,128655343706179),(440,12175328519691929477130),(445,8043613682685285965914),(446,4538444025521720516633),(448,8929264583050610270409),(449,549489187485909018),(452,4501501008774590865485),(453,113813212414094),(454,121510666289355),(455,36876185511350615042121759),(456,111611974221965),(460,102816619552927),(461,50029926785041),(464,1012668200547315341821214998546),(465,495439944778072078),(466,495439944778039310),(467,495439394686681102),(468,545000431937011782),(470,8597025012095827361942),(475,7785057471694914379807),(476,581900130225916991576710963214),(486,14027440272),(487,1053944579802652841),(490,2398355983548685738001),(492,481939042305957930),(493,12470512451469814947858),(494,836883134074858717998156529682),(504,66526628208672),(506,517963990832963606),(507,16241320050),(509,127008022716505),(510,64985297322948375783669774),(513,20438908871767922594345081297543888927),(514,1089973376687399065),(515,1053962169773678616),(518,124807254859944),(521,1035894992423862319),(522,4390716941745265041422),(523,128655343607866),(524,531473140380483606),(525,10604478497),(526,531472590289027094),(532,66527366144025),(549,12148154512),(550,819754099772031030),(551,129204428857517),(554,15369207949),(555,37178527655730861717446670),(560,549489738181656650),(562,100617193595030),(563,1058470170803470504),(564,549489187821797402),(566,986375740105891990),(567,101167352037535),(579,247616118703174372530829410332),(581,1026942225773822109),(585,16241836151),(586,1053962171786944566),(587,128656685858927),(588,5906235424),(589,47834259185689),(590,67078128787518),(591,1094501717742641302),(592,1099011915513651410),(593,1053962170176331806),(594,517963990832963654),(595,517946396499173398),(596,391843406298734606),(597,2914833287466285522966),(598,819738700904136727),(599,6174736464),(600,7600878256385832640544),(601,10604183585),(602,292751570045681678),(603,569514684466311556304588169298),(606,127005405601937),(607,15503999151),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(614,79170743304224),(615,2914833287466285522969),(616,4501550533524869996576),(623,1053956124741853350),(624,113811735838895),(625,15369732284),(628,127008761389254),(634,5905842193),(636,986406529787338927),(637,36876702105751971378356256),(638,15638003880),(640,133605361385687),(641,788217906391629969),(643,55315034689386229911437448),(650,118761685827751),(651,12215058489),(654,128657491943547),(666,36876591326200090780434464),(668,1053968219369799803),(670,15503999127),(679,100066161795102),(681,66194370752548790237134870),(684,986402129592967232),(685,134706416484532),(696,123314861355260900778098742),(697,127008761372831),(700,8117414156033902870561),(702,114363101986887),(703,119861197004915),(704,247614909666638259162269761546),(709,14352120894779474788410),(716,102266795671609),(720,1089991520709853338),(725,8966144560948097646746),(727,127558852731046),(728,549499633517707319),(729,1751936541212688394),(730,36876296263881447094837295),(732,14315123789751604543522),(733,4464503913093844484121),(734,126454038265912),(735,1823994135250616330),(736,1842008533760098314),(737,1012665177679282912195445588002),(738,134698295418968),(739,1035927980457787422),(740,14610375311811408511034),(741,963869287847886934),(743,47834125041696),(745,5829855710172860907550),(746,3350823),(747,3186987),(748,68916704736816650817577105),(749,100617059295386),(750,14315123807345938333762),(753,16443400371),(754,8929278094399113904282),(755,3187015),(756,599233709292125307270466224332),(757,14942313105852063088706),(758,15052993570294320398402),(759,3252579),(760,8412710711340798935190),(763,837753098876698656),(765,86864707313694),(766,130307833077937),(767,544971292731129894),(768,391843406298734618),(771,1094477526137757862),(772,292766415130460189),(773,409863304178294798),(774,5302206478),(775,414381198463688735),(776,355818457503318033),(777,396364600662482975),(778,66527366152217),(779,83572547919905),(782,100066296062006),(786,127008761110678),(788,127008761127078),(791,810742502202146832),(828,1058466322915647630),(842,113813011087535),(848,129206509478058),(851,6715326447308683608094),(855,639039),(858,516127),(861,824246703410585742),(871,126458199982199),(882,117660227149882),(917,516143),(921,1053944577856069660),(928,67078129041455),(931,120409074057373),(937,66525822451737),(943,1094495120471548102),(945,534854176828936409132123234440),(946,495439944778072134),(947,5302206534),(948,15436726383),(949,125359158403281),(950,126453501706321),(951,113813011112078),(953,100617260753049),(954,98967590600768),(955,8375353294700285845542),(956,15436464239),(957,544992735355478071),(958,35667370426252419142180911),(960,126454038577241),(961,819741997962543137),(962,8043618172537527607318),(963,1058459725644046478),(964,1058459725644292241),(965,8966176068551893704873),(967,932355637073027214),(968,63229301415995),(969,579424854020289055635369484460),(970,119311240405144),(971,86871082934302),(972,1094503917638443206),(973,14497276047),(974,118761685909711),(975,968374536943951935),(976,7600743148397011525664),(977,1026940026482163865),(978,66528238952536),(979,1040456873416392902),(980,12215238702),(981,128107132076235),(982,360331405596942367),(983,48383880863775),(985,66528238952535),(986,67078128984126),(987,6161744005855139651682),(988,47833453879321),(989,74055672631994579234283722),(990,1094495670428688586),(991,113813011087511),(992,1094478076094898346),(993,1058466873409683663),(994,43435407056910),(995,1026940026280878283),(996,8412692695292820635790),(997,430850286021438318554980401178),(998,1026937277300465809),(999,8560329705972249903150),(1000,113261912137782),(1001,8120377361),(1002,119859250684011),(1003,1058470170803527855),(1004,126458199482487),(1005,127007553347743),(1006,15436791927),(1008,963872580207853600),(1009,15638143153),(1010,12214788183),(1011,14362787959),(1012,15436529783),(1013,133603213631566),(1015,1062978719843836079),(1016,1026938926433427615),(1017,102266258858047),(1018,549505682711101502),(1019,8043744274978979127376),(1020,127558852591791),(1021,968374535870169230),(1022,35737282363430),(1023,118211527385238),(1024,545000433010802744),(1025,66527366414392),(1026,531472590288977942),(1027,67078330310718),(1028,8523422700980246069390),(1029,1044962122311065775),(1030,963836846080000032),(1031,968361891486441614),(1032,133605830910133),(1033,932341340871843994),(1036,292766965087731744),(1037,963872585039945786),(1038,1040449725382910154),(1039,120410416455834),(1040,932356186829086879),(1041,120410080534685),(1043,113261912449102),(1045,117659958960192),(1046,1094498968896454834),(1047,1040432131183337622),(1048,125359158419656),(1049,117659958714422),(1050,279249568330465294),(1051,932341891634380959),(1052,117660227395642),(1053,117658348347422),(1054,100066162303006),(1055,113260301770782),(1056,14430052505),(1057,16309330098),(1058,986391133402873998),(1059,15638077608),(1060,510086308140224849058749218831),(1061,4243233078744013488178),(1062,1035941172181123134),(1063,932341340804694166),(1064,16241320000),(1065,12214788160),(1066,133055269232704),(1067,1094504467595583658),(1069,968388282987126926),(1070,128657491705979),(1071,463919145969770518),(1072,807172572689278726433099333704),(1073,8043618172539943247899),(1074,1044962120432017583),(1075,1040432130981970062),(1077,8486340029205837258813),(1078,8929061886975671803965),(1079,113261375512640),(1080,914297800673083418),(1081,8412701699742960402574),(1082,968388282987135121),(1083,531485235276660795),(1084,15503999119),(1086,545000431937011734),(1088,4058499894839288782862),(1089,133056343752823),(1090,8486340030308973068315),(1091,977394931881607310),(1092,15704899695),(1093,111611974123661),(1094,14295900304),(1095,127007553347726),(1096,517946946456313882),(1097,62266395009586261450416160),(1098,968376734893449369),(1099,517974437468495934),(1100,8486484158686758821927),(1102,103366643761203),(1103,118211393175694),(1104,65289669010057027776749704),(1105,113812742193233),(1106,102816753819802),(1107,16241279009),(1108,2398355985747708993553),(1109,8966135553199758074039),(1110,1094477526070411414),(1111,927828394320977935),(1112,1053944579131490446),(1113,797172872333721632),(1114,1053969318881386638),(1115,544759510679549847462653173908),(1116,8670902055984361103424),(1117,83567246254135),(1118,517972787932512298),(1119,1053944579064004651),(1121,1040450824424702118),(1122,247715023680618510),(1124,990912328639144095),(1127,463919145969901590),(1128,516151),(1129,113810192195734),(1130,1058466322848465038),(1131,396364601467789343),(1132,113811735576609),(1133,463901001410535438),(1134,3394610784961363705887),(1135,10604380193),(1137,96216797241383),(1139,126457662603375),(1140,1058448728581857422),(1141,125908511481958),(1142,8412701700842472407194),(1143,10201276503),(1144,8523332624587973640208),(1145,837748699420827695),(1146,36876591447815424003498039),(1147,118211460325521),(1148,1026941125658230984),(1149,121510666248348),(1150,4464643520833666670617),(1151,1094498968359354550),(1152,8634058125027915120782),(1153,103915594293390),(1154,96218677321870),(1155,7785332210516859183202),(1156,4353841476793455075353),(1158,1040455773166624934),(1159,6174662688),(1160,133604018970807),(1161,12215115830),(1162,1040455771018879146),(1163,64878568890427),(1165,1058466323049865370),(1168,4464643547774184783897),(1169,1103448437078949944),(1170,113813011087519),(1171,7600842271569211555862),(1172,15435948096),(1173,972895730905194646),(1174,549499634591449143),(1175,1040449725315760270),(1176,128658230165627),(1177,968389380955103382),(1178,14430126247),(1180,304564381902401096526481186848),(1181,936862535503962271),(1182,114363102478503),(1183,87420771614784),(1184,12483674158),(1185,1058455326389821582),(1186,118211594494102),(1188,747680009636225049),(1189,118211594543254),(1190,70730203781850436070662176),(1191,1040455772025577647),(1192,1294399),(1194,8412710711890890293448),(1195,13960339658),(1196,8634058125027579388063),(1197,1103448437078818872),(1200,1094477526070509718),(1202,65894057876123486882488358),(1203,1094477526070542490),(1204,1040450275608510671),(1205,2028448958775171461897076169121826),(1206,113254932553775),(1207,50033148035101),(1208,1094495120471548054),(1209,129207314784410),(1210,1026938926232289433),(1211,529490330378455620131656477066798922178586),(1212,62266542601553249636319264),(1213,553978492321464352),(1214,1058466322915647686),(1215,6715263390866586460175),(1216,63173938059685388611739663),(1217,553960348433203222),(1218,549505681905401903),(1220,117655864999968),(1221,127007620407462),(1222,8634067138824709456076),(1223,11812593815),(1224,986391685037965471),(1225,35738154819616),(1226,8966176092744169619654),(1227,409860003831472150),(1228,133603213631631),(1230,351316508217262118),(1231,6715412063531567661088),(1232,64878568759355),(1233,68916704768358342830153928),(1234,1040449725517127830),(1236,13355311178),(1237,549505682375499838),(1238,129207784661197),(1239,129207784562893),(1241,788217356233130129),(1242,8375664079363223412878),(1243,927828388952268815),(1244,1099011914909311159),(1245,986375740105891982),(1247,2914864804417272725521),(1248,113260301525022),(1249,8670987648019868377263),(1250,119859250684024),(1251,15436914807),(1252,986391685037899935),(1253,986399379404029984),(1254,100063746310208),(1255,963800558974787610),(1256,292764215570333721),(1257,1089973376619864118),(1258,12282306713),(1259,15571149026),(1261,133056276414587),(1262,66527366496326),(1263,1035927978041524286),(1264,4464643547774251884569),(1266,544992186337976390),(1267,113811266068649),(1268,73450656103665879947215002),(1269,14497276114),(1270,125908712636539),(1272,118211594543306),(1274,4353683833214512390166),(1275,1094492919501873327),(1276,14362542169),(1277,64878904459323),(1278,972895729361543318),(1279,8633859946850014077069),(1280,711652312129151006),(1281,13825089600),(1282,119856968712281),(1284,100616052662417),(1285,133605831139541),(1286,1040455771153162409),(1287,3948013091778883608607),(1288,127008761307311),(1289,65289927295978364233457804),(1290,963870381184565280),(1291,96217939001497),(1292,1058466873409683661),(1293,118208238706833),(1294,7895891075568073588758),(1295,87421443186721),(1296,56630687948874),(1297,531473140380385302),(1298,1094492921246490777),(1299,128657491189824),(1300,10738720922),(1301,102815075917981),(1303,279240771163602966),(1304,113810192195737),(1305,981886983549706273),(1307,117655663566870),(1308,711652308370792478),(1310,968374535332282392),(1311,71031291772808704465240096),(1312,1089999760603856958),(1313,1053962171786838080),(1314,927827290380279867),(1315,4464503914743112024095),(1316,100617059385495),(1317,127005338452110),(1318,119309226336310),(1319,127008090284182),(1320,113812809629815),(1321,1089973926376087722),(1322,127007486197935),(1323,67078128648239),(1325,8375339773454902059063),(1326,896260311613825055),(1329,995409330659524750),(1330,6309142291667310993422),(1331,8043618185727237677083),(1332,601709891897276354259921199168),(1333,127558852731055),(1334,711652309981650974),(1336,544971293200973849),(1338,65289926854581615318982670),(1339,127008761258159),(1340,544992185666773017),(1341,698125018559299658),(1342,12349530255),(1343,963870386419859479),(1344,79172890796065),(1345,15089733922307694649371),(1346,972895730301067417),(1347,1094503917571096746),(1348,1089988770051088473),(1349,698092029250625550),(1350,65892286822053728135725086),(1351,252563344724350999822212415498),(1352,725166959234351120),(1353,528136512374640449199211136474513553014818),(1354,698105774689484831),(1355,1040432131183337631),(1356,1089970077414260850),(1357,14430126223),(1358,133053592027315),(1359,810743601982406719),(1360,4058765631409378418702),(1361,15503999159),(1362,125359158263965),(1363,1040432681274720431),(1364,100065759207481),(1365,824258249557745814),(1366,127008761372855),(1367,133605830860978),(1368,113261912113209),(1369,1040450275608436886),(1371,1089973926376063130),(1372,7933045790085596438560),(1373,130305953980587),(1374,73147945028910507017625755),(1375,15772336247),(1376,7564079388915934544008),(1377,127008023134391),(1378,1058448728716075162),(1379,118761685434439),(1380,4665414777546452971141873311023151),(1381,120407261962397),(1382,4464643538427195088921),(1383,8929287102147990094003),(1384,127008761258150),(1385,127008761258167),(1387,127008761110687),(1388,66527366225945),(1389,1094492921246458006),(1390,1058442131310518414),(1391,127008090284191),(1392,5906227232),(1393,118761685827743),(1394,35737282363406),(1395,1089973376687325334),(1396,1094503917571203273),(1397,1089998115900416159),(1398,85772107784216),(1399,1053962173465026702),(1400,127008090284215),(1401,8634058125026035843231),(1402,8929215044004330766538),(1403,8929070911221921120426),(1404,292764215503224857),(1405,8670992143371077992590),(1406,14564376781),(1409,133606435258599),(1410,127005942538393),(1411,1058470170803519662),(1412,8670996655769617293516),(1414,13356171447),(1415,968374536407081114),(1416,133603213639863),(1417,6044430440735662447284741625708582),(1418,788217356501598353),(1420,127008761372879),(1421,495431696293117966),(1423,8929215044004330725581),(1424,11031603344631304355874),(1427,972886933268275348),(1428,8412701696994047139994),(1429,896281202939060246),(1430,1062970472500002995),(1432,4501523517975896342554),(1433,129207314809039),(1434,117570471175457090184601610),(1435,1040432681274695830),(1436,127007553347729),(1437,113810125045910),(1438,118761685901495),(1440,1026938926433222798),(1441,130307833036971),(1442,4058747614811778531342),(1444,3357699267022003896351),(1445,103916332564659),(1447,6604483882421463040082),(1448,120409073991837),(1449,127008761307319),(1450,127558852665527),(1452,133055538471123),(1455,133605831155925),(1457,113261912383542),(1458,122406174417886809864421391),(1459,12214255646),(1460,1058449279075868826),(1461,1058472916629209118),(1462,109413152407694),(1463,936862535235526815),(1464,1094498968963571890),(1465,8670987648019868508330),(1466,819754099772031039),(1467,8966176092744169758924),(1469,1040428282691272873),(1470,11812593834),(1471,3837386685927263756335),(1473,1089938187684266046),(1475,9039999101135031689382),(1476,837768498281513018),(1477,8412692696942356586638),(1480,96218006151318),(1481,96218006151321),(1482,963870384003596350),(1484,1058432781971808286),(1485,4353895519991332724758),(1486,914291202865094670),(1488,810742502202261534),(1489,101717040857255),(1490,96768768655519),(1491,103915594293407),(1492,129207784399021),(1495,133601266884638),(1496,12416606375),(1498,2914864812663677116442),(1500,127008761053359),(1502,6174277649),(1503,1094503917571063974),(1504,1035945575864393792),(1505,1094503917638443174),(1508,129207784300717),(1510,10671562897),(1511,842269349196808334),(1512,8523413694331284480198),(1514,1058466322714157231),(1515,1053962723422486682),(1516,118209245339802),(1518,96768768680081),(1519,100617260753046),(1520,67078129016894),(1522,96218677321873),(1525,50583373881369),(1526,36876591447815424607707186),(1527,990912328639144093),(1528,15638143144),(1529,15638143161),(1531,127005875183673),(1532,129206173704365),(1533,118209782366383),(1535,7600878300365559554063),(1537,481935193277063182),(1538,4353827965996922167366),(1539,35737886384160),(1540,1089973376687399062),(1542,8670996655768945770638),(1544,8744810635517526139046),(1547,4353895520541424107599),(1548,85766202204185),(1549,127008760987814),(1551,581888342203303770540000665626),(1553,8707921672960638042284),(1554,680093575471693855),(1555,101167352111263),(1557,127007485976746),(1560,98967590600824),(1562,124806650757288),(1563,8412557571359201657000),(1564,26297051454946046162239519),(1565,113811266068646),(1567,4464643538427194843158),(1568,129205167063215),(1569,1099011914909573335),(1570,15089733908563597959195),(1574,1058448728514674833),(1577,8412557571909225906343),(1578,69823878640316744065187990),(1579,113811198918822),(1581,126454441304094),(1584,8375664084311025746090),(1585,16242098295),(1586,102816485359770),(1587,819743103312715800),(1590,8486430115490425069607),(1591,4501298320399321505818),(1592,128658296397871),(1595,481917598943272974),(1596,6174736416),(1597,8523219956523910791200),(1598,8929151952371149299727),(1599,128655343706227),(1600,644048833722179606),(1601,355810211233259542),(1604,1035926881885814886),(1605,644050482989621270),(1606,1035927977906790439),(1607,8966144560948835467414),(1608,4058639521273291726862),(1610,806210858115325990),(1612,1094503914618151085),(1613,299617156619161784526542594073),(1616,8412557571909225906326),(1617,355810761995763743),(1621,67078129041470),(1622,128656685785135),(1623,101716705263788),(1624,62870562861605474578579596),(1625,599225242899971096030614863889),(1626,463918595744325646),(1627,66526628208720),(1628,4464648029931456340016),(1629,14563270688),(1630,117657945374752),(1632,644064778452729887),(1633,14831706144),(1634,824254949747793983),(1635,3357663238224448061471),(1636,4058639516323945988113),(1637,15705358447),(1638,4464404833902378016800),(1639,819740898450939932),(1640,67078128623663),(1641,73146727214986083770294298),(1642,1089984367172452384),(1643,3800470679781707800623),(1645,391843957598208031),(1648,73144550499180990211416095),(1650,127008761110703),(1651,644062579161038879),(1652,13825605713),(1653,126456051982423),(1655,842269349196734606),(1656,113255603765280),(1657,1040449725517127703),(1658,95667712679960),(1659,824254950418817166),(1660,6715006691184377847834),(1661,14026506272),(1663,1000292125438272179209521856541),(1665,544971292731105312),(1666,15369650290),(1668,62266395036612806949855264),(1669,1053962173397557326),(1670,819734301381173264),(1671,927820692370874383),(1673,54408008319258495233228832),(1674,114912791191752),(1675,15052993575241854238749),(1677,1053968764830138430),(1680,8043744286519219970071),(1681,35737886392351),(1684,8117382631936224346265),(1685,69519949783159397037760543),(1686,133054732361806),(1687,14026473504),(1692,128658095661223),(1693,120409073909919),(1695,927841584031473721),(1696,6715425585332478287929),(1697,50033080926237),(1700,292766964349526048),(1701,126454441369630),(1704,534845109737661303627906728072),(1707,119857237172288),(1708,102262836715584),(1709,1026919682966642856),(1711,126456051982451),(1716,1053955574985613390),(1717,36574359938862523666063391),(1718,1053944575439527979),(1719,119858982215770),(1720,128655343706232),(1721,1053944577990287390),(1722,128657491189880),(1724,1053968771272630374),(1725,1053944579600900150),(1726,7600896314764337471503),(1727,1089973375009251358),(1728,981886983952359454),(1729,102266796171322),(1730,117661569572942),(1733,86871619674145),(1734,981886983549706264),(1736,981886985562972214),(1737,113259898937422),(1739,102264782659642),(1740,1053962173465280654),(1741,8523373161384681029832),(1742,119861129699418),(1745,8670987648569691291822),(1747,1053968769125146726),(1748,1040455773166624918),(1749,8966158069548157657238),(1750,126456320417850),(1752,119310770569368),(1753,1094501717473976503),(1755,16242229367),(1756,1040450275608486038),(1758,128658297176175),(1759,981897980947685454),(1760,968390482211307670),(1761,69823878775441777262977166),(1762,67078128672815),(1763,1040455771018895529),(1766,127005942538399),(1767,968374535937319057),(1769,133605361377423),(1770,927820696128970767),(1771,9664077871),(1772,544971292731113504),(1774,981870490338172944),(1777,14563377184),(1780,837748703783444496),(1782,837753101829955608),(1785,981886983012835344),(1789,463918595676954641),(1791,544998782938046486),(1792,927843783725760544),(1794,1035947773545898086),(1795,126456320352314),(1797,963869287847886937),(1799,1035930177131929702),(1800,102262836756595),(1802,109409527980130),(1804,15436021871),(1805,544971292194111513),(1806,10604445729),(1807,102264782405665),(1810,73753109063622956552773786),(1811,68916852360328629752225946),(1814,115458788237401),(1815,133605092925618),(1817,119859250683968),(1818,927843786075037774),(1819,113260301500449),(1820,120410617389210),(1821,126454441230369),(1822,981886983952359457),(1824,66497856869826268782346380),(1825,121510732693532),(1826,824246153520562329),(1827,549504033443430435),(1828,128658296397888),(1830,1053929182411538462),(1833,1053968767246000158),(1834,10470162465),(1835,15369224225),(1836,71032804604059206840533146),(1837,73148683042801838890270862),(1838,8966158060200966676649),(1839,1053956124741918895),(1842,8080642281021287686286),(1843,8929210538203599462559),(1844,1089990971021189270),(1845,88515048570927),(1846,65289853522512868277403784),(1848,968370137823649937),(1849,8966171583096624423118),(1851,6715299425711926149152),(1852,118761685901471),(1853,837748699890663473),(1855,1058472920723611790),(1857,65289816399338940839149704),(1858,128655075237994),(1859,85769960300575),(1860,6862481561285260869664),(1861,549505682375368766),(1863,126457662595150),(1864,1089971173032583200),(1865,6174670880),(1867,119857371365409),(1868,113259361976353),(1870,1053921484755968033),(1871,128653464518689),(1872,128653061865505),(1873,837756952133451792),(1874,549502383840256055),(1875,50582837010463),(1876,10671570977),(1877,128656685785152),(1879,119311039037584),(1880,15436013632),(1881,15705161839),(1882,950326597691981850),(1883,67078129041467),(1885,95665699864638),(1886,119860592590929),(1887,549504032906371119),(1891,1892581),(1892,37177383831479907757850655),(1893,10603716663),(1894,133056342933615),(1895,43985767317518),(1896,66526292598816),(1897,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15bc0cc84c30ae5 0x9cc3f4856907ee 0xd2475a8430825b 0x1fa42b781990b3a) (w 0x35c13980d11ade 0x2024394836d027e 0x1d443f4856f0332 0x35bc2b1812d0eb6)) (q (w 0x66405a827301a2 0xefc550419b8ade 0x1340cd41cf8c6e 0xec02d8729039e) (w 0x35bc096875b0336 0x158c2d2869301a2 0x4c5a040d184e6 0x66e1c58328825b))) (q (q (w 0x1fa20e7ccc10761 0x16c6e142bf84e6 0x2d2c720440189a6 0x23ac0cd445d84a2) (w 0x97c6ad419b8686 0x834613829308ca 0x142617787c088c7 0x1b6a29dc30f0e09)) (q (w 0x1cac17c86c30732 0xbdc378870512a2 0xd22bacb830ae7 0x32aa2c6c0551236) (w 0x301c36145a78046 0x1d722dbc705114e 0x1c1432985b70552 0x1b0c67087048b6f)))) (q (q (q (w 0x11ec4538cfa8b9b 0x2c9c14a8d228ba3 0xca42e887c307fe 0x1e1c46a83af1612) (w 0x89c2db874d0232 0xd41bc86c30e0a 0x1442e6872700aa 0x16ca2e6c5cd0e4e)) (q (w 0xa6c2dc897701b2 0x14942e68caa8ba3 0x1736361857307ee 0x2a2c23ccb9d08f1) (w 0x180e0578db88bc3 0x1c5c354852502fd 0x18d438288a70e96 0x16da0bfc6c30b9a))) (q (q (w 0x17360bf8691179a 0xbf230cc03710d9 0x3a44054802318fa 0x5fc34888a70b6e) (w 0x14943828635044a 0x15cc1fb8a570d86 0x1cd20bfc6c30b9a 0xa7c21c86db1cce)) (q (w 0xc443ae803502fe 0x8bc27a88a70ae6 0x1d52112c8a70aea 0x148c29087270fb6) (w 0x3b322dbc705044a 0x21b411281dd1856 0x1c140bf8169079a 0x5fc5c986350b6e))))) (q (q (q (q (w 0xf3405389b2879b 0x142c3d343cd82fe 0x1d545b788210792 0x32ac29185210e4e) (w 0x313410d886d006e 0x1c1409e80150026 0x15cc1fb874d00a6 0x274436d45b782fe)) (q (w 0x2e4431a822f0166 0x16dc38288a702fe 0x3b322dbc3cd0ca6 0x5ac31a8225035e) (w 0x5fc10d85b710da 0x6bc7668caa844b 0x8945b480f3006a 0x5fc2b983f70436))) (q (q (w 0x110c29a422585b2 0x21b401b875d0552 0x1736453857307ee 0x7745b4812f0449) (w 0x194c16c817f0b9a 0x4be38285b7079a 0x10cc21c86030e69 0x229c3a986530932)) (q (w 0x1d543ae85230e4e 0x10e412d42258a42 0xd0c194873507de 0x15c3c483b10672) (w 0xf0c1e085330c6a 0x1c5c11283b5078a 0x148c39383f70e9a 0x5fc29087550eba)))) (q (q (q (w 0x96e4538ed0844b 0x1d7412d82470e4d 0xd244ba425b82fe 0x1d3401a861917aa) (w 0x1cd4655817f0e0a 0x8942b983f704b6 0xaa451f861884b7 0x96c32985750e0a)) (q (w 0x229c0bf85730eba 0xa6c13c425b844a 0x30dc62686db0322 0x16e40ab81b50c6a) (w 0xde417082e30e4e 0x162c06b8673047a 0x2da45a882d10fae 0x1aa430c82b703ba))) (q (q (w 0x15cc1fb874d0e96 0x5fc5e482d909fe 0x1a44382803508a2 0x4be12d84c7025e) (w 0x4be09782250ae9 0x1920abc51f0eb1 0xc3a0dac013001a 0x4be3828573025e)) (q (w 0x1543ac851f1d6d 0x4be10e83f7025e 0x2b841dd840f0749 0xf362b9861084b7) (w 0x5fc11882331531 0xfde12f882e87df 0xa7c32981fb0db5 0x15cc3048a71052a)))))) (q (q (q (q (q (w 0x19cc3ae88a702fe 0x15d43788619006e 0x15d402a8c410e0a 0x8c66a41fb82fe) (w 0x229c4bd829f0db6 0x2a243ae87050c32 0x154620857503f6 0x14ea0fdc17f0aea)) (q (w 0x7ec10e88a70ae6 0x26c659453385b2 0x15cc1f78af70c6a 0x2da406b81fb114e) (w 0x77429989c90d22 0x15d401a817f00aa 0x26c1248cd28137 0xb4406b88a70816))) (q (q (w 0x2da40ee89c90d22 0xd40bf80550a66 0x35c1e6409b8aea 0x2da40ee89c90d22) (w 0xd40bf80550a66 0x17fc3ae43cd8aea 0x18d43828c4d0322 0x1a5229dc05502fe)) (q (w 0x1b6a2b9c379068a 0x18d41f782490a76 0x1cd42b98727079a 0x14cc168823d0136) (w 0xd402a817f03ba 0x4ba04dc1fb0aea 0x26c37881fb114e 0x26c0ab82250137)))) (q (q (q (w 0x7140dd84ec8137 0x55e0d78c4c825f 0x2a9c16881f518c1 0xaca0bfc1ad042a) (w 0x30dc5fc823106d2 0x19401d86ff0382 0x315c37b8523042a 0x19453e81dd035a)) (q (w 0x292441741fb835a 0x1c1a0fdc1dd03f6 0x1be442a84f11242 0x2fec5df84ed0c86) (w 0x2a9c14a8015015a 0x27ea112c1ad105e 0x1bc37b82498a46 0x21540fd809b0dbe))) (q (q (w 0x7e442b406f8d62 0x2ee40e28d5b0eea 0x1bfc5e184c30496 0x10b2112c225035a) (w 0x2b9a159c4e717e6 0x8940fd81ad0172 0x1be358822500de 0x22c403784c910f1)) (q (w 0x7ee358806f035a 0x30dc1d68dc7131d 0x6b437f81fb03ae 0x1ac403784c91016) (w 0x7ec00a882e83f7 0x1ac403784c9129e 0x1bc264891483f7 0x1ac20fdc6b103f6))))) (q (q (q (q (w 0x32dc383422580ba 0x7bc37c859b08f6 0x1e4c2a185470566 0x266441788651822) (w 0x8544c78bb90022 0x1bc35881ad0dfe 0x237c20a41ef83f6 0x2a8437d875f0df2)) (q (w 0x2fcc3e2832b1956 0x188c1df867f0246 0xeb619587c48567 0x1f040f882b310ca) (w 0x83c0e0823b03ea 0x1640378eab0e06 0x89437b86b103f6 0x26640f1420f8c46))) (q (q (w 0x83c10a81ef0312 0x1ac40d681fb00de 0x188c11286f7077e 0x23642e741ef94fa) (w 0xd0c37c8623078a 0x71443283ad0dee 0x219c0f686230476 0x1ac40d681ef0432)) (q (w 0x83e02086f683df 0x2584059867f0036 0x7ec037803b1162 0x1ac40d681ef0c46) (w 0x19fc1a1820e844b 0x11940e280b710ca 0x83e0d6803b0432 0x83c3ba824b17f5)))) (q (q (q (w 0x219c10c81ed044a 0x6b431181ef0076 0x20ba0f6c1fb0d62 0x1dd40fd824b0172) (w 0x7b435882310466 0x7bc74586f883df 0x147c12580210e0e 0x48c11882330eea)) (q (w 0x7ec03787030d62 0x1ac40f684bd03da 0x7b6292892900df 0x32aa0f7c0b706c9) (w 0x147c48b420f8ad2 0x10453a89be844b 0xeb6292863c8567 0x148432381e50c9d))) (q (q (w 0x4c00a88b10a46 0x140c029813d01da 0x2efc04d4053875a 0x11f423f85dc83cb) (w 0x5045158a32875b 0x19221e6caed1b16 0x319c31f8a1b0b62 0x14c0a08d8b1412)) (q (w 0x362c5768451079a 0x192a029c1410c2e 0x2bb40a080531596 0x2dc404d43cd9b16) (w 0x187c02086cc87df 0x18dc0208728882b 0x13d46ee8c78885b 0x12ee25d809a88cb))))))) (q (q (q (q (q (q (w 0x143a273c8f31591 0x12ec282453394ca 0x3664010852716e2 0x774167875b098a) (w 0xecc1b48757039a 0x315a25dc34500ba 0x1743a884bb025a 0x23543f880fa825b)) (q (w 0x12ee1a2805d0ea2 0x35c472f852713bd 0xe7435787570eb6 0x12d2096c12d0976) (w 0x21416644bb814a 0x4b439b80d70816 0x174482412d9856 0x30c402e8902859b))) (q (q (w 0x149e166826105aa 0x30c41738e870259 0xb9e5be82cd03ea 0x24065814d0e0d) (w 0x98c09681410026 0x4741668c3104be 0x149c17382d118ae 0x18dc0a8812c829b)) (q (w 0x2df40a682310e0e 0x5044b7412d8a4e 0xec43a188d3076a 0x86c00980170cea) (w 0x1a4c02e80ed01e6 0x1f72096c527025a 0x5363f48db713ee 0x1a4c14a83d50c6d)))) (q (q (q (w 0x87402c8a7d009e 0x219c0d6806f042a 0xb360a685a90402 0x86c0e28bf10f35) (w 0x1f9c5be81af14d6 0x8520a6c14d059a 0xbb461842cd843a 0xb5413082150342)) (q (w 0x1b7476582d91166 0x30c2173c96705aa 0x544175863717ca 0x98438382e71d0e) (w 0x30c20a8c69305aa 0x54402c8ba7120a 0x29020a8c26105aa 0x25440d5814d00ca))) (q (q (w 0x13c4548636829b 0x176c3498951029a 0x2a740d58707059a 0x54409688e705b2) (w 0x3520a6c2d705aa 0x5460e484fd038e 0x1a4a0e3c3cd0c85 0xf9404d42cd9402)) (q (w 0x92e125809a85cf 0x26a126c24d0135 0x152c04d42eb8aae 0xf962a4809a87ab) (w 0x26a293c54d0135 0x14dc2ad44c38986 0x132629b84c88a77 0x26a2a1c5430135))))) (q (q (q (q (w 0x150404d45478a8e 0x94e29b82528a83 0x26a1f5c53707d5 0xf8404d45498aaa) (w 0xf8e1f1809a87c3 0xfb21f4c53707d1 0x151404d43ed8a6e 0x93e127809a8a8b)) (q (w 0x21422a5c53710a9 0x14dc263454d8a6e 0x15564b0809a898f 0x26a19ac5370669) (w 0x1e6404d45579416 0x15d6512809a8ab7 0x26a1c0c5370701 0x14dc2f4458b8ebe))) (q (q (w 0x16de29b8aea8b63 0xd2a2e6c53715e9 0x265404d434b8a6e 0x17765af809a8bb7) (w 0x2b9a132c2650135 0x16ac04d45e98a6e 0x180e5bb809a8b57 0x26a308cb030135)) (q (w 0x310c04d45018a02 0x1866588809a8c2f 0x26a30dc9b90135 0x181c04d462d8f82) (w 0x18d6557809a8c0f 0x26a31cc8ff0135 0xd5404d463d92e2 0x1926647809a86ab)))) (q (q (q (w 0x26a325c8110135 0x2a1c04d464f905a 0x194e5c3809a8ca3 0x318a32bcbaf0135) (w 0x14dc44146598a6e 0x198e29b8db68cb7 0x34b2333cdab0135 0x128404d46698a6e)) (q (w 0x19ae29b8abc8943 0x39a2339ce2f0135 0x14dc14746918a6e 0x1a5629b8d7e851f) (w 0x399a354c5371cb5 0x14dc54446c38a6e 0x124e29b84928db7 0x26a070c0e10135))) (q (q (w 0x39cc04d46f19b66 0x1c163de809a8dff 0x26a38bc9e90135 0x259c04d47279932) (w 0x179629b85e48e5b 0x26a398c537159d 0x14dc58f47359786 0x1d2e3f5809a8e6f)) (q (w 0x26a142c2850135 0x14dc55b474d915a 0x1d5629b8b588ea7 0x15201ac5370069) (w 0x266404d40558a6e 0x1d76421809a8eb3 0x294a3afc9110135 0x14dc2d047618a6e)))))) (q (q (q (q (q (w 0x1dc672e809a8b43 0x26a3bfc53713a5 0x14dc01b478d8f76 0x87e10f809a806f) (w 0x26a3c9c53713b5 0x1e2c04d479994d2 0x1426284809a8f17 0x26a3d8cae90135)) (q (w 0x47c04d449f893e 0x186030809a823f 0x30220ffc53703fd 0x14dc20247bb8a6e) (w 0x1ef656d809a880b 0x26a2c6c5370b19 0x5ec04d47c19156 0x26e6e9809a82f7))) (q (q (w 0x188a0fdc53703f5 0xa7c4e245379a1a 0x1b406a47df9b22 0x1b60b7808f0236) (w 0x1b433a82e30ba1 0x10cc23d830f05b2 0x12cc11387af1d26 0xa5c14a83b50f9a)) (q (w 0x1c6435588bb05f2 0x153c14f87510e9e 0xb04194406d84e6 0x332c3b4846706ea) (w 0xb062b28caa81ab 0x75c167864b0509 0xa164748b7d098a 0xbe6206859107a9)))) (q (q (q (w 0x50463c446785a2 0x16405a813d0866 0x166a2e8c0170a2a 0x178c271818f03f2) (w 0x83423382cb049a 0x1d542e8847b050a 0x5c0d08515126a 0x1645ec80f3035e)) (q (w 0xa161a28958841b 0x14741428eb31955 0x344468820d00ca 0x2f64079811d1226) (w 0x32aa0f7c1ef00b2 0xb9c5eb420d80aa 0xb2e02c88b4850b 0x119e37185290ddd))) (q (q (w 0x1d0a271c4931955 0x14ac05f45158872 0x147c39f45ad8b5a 0x178e01d88a28ba3) (w 0x14a39fc3c312d5 0x1ebe3ba805382ca 0x2d9a3f5ca4d09c5 0x244c4a847ed8292)) (q (w 0x1b3427c86d09023 0x10cc63c8ae10902 0x19ec0a386d50f46 0x13e6364865d03de) (w 0x51c4088a3f00a9 0x2aa432e81ef0cf6 0x124c65586c909f2 0x126227cc811149a))))) (q (q (q (q (w 0x17ac67f48158786 0x1a5c36986c9102a 0x120c36e84330d96 0x2fc32e8de3090a) (w 0x187a27cc81109f2 0x5240ae867b1436 0x52632e84f90282 0x1dfc52684931d6d)) (q (w 0x36c20a4c1490d8e 0x2c24106415d863a 0x1b5457086cd0e6e 0x159c4088a4d0866) (w 0x1b4423d81490332 0x19743f6865d0902 0x10cc3f68c788293 0x19ea0a4c1490cba))) (q (q (w 0x1e8c31f44f9945e 0xfe457083e9029e 0x28ac71c86cd0cf6 0x15407889731612) (w 0x10cc36a8037006a 0x18743f543f98292 0xb459843f987f2 0x16cc07481270bd7)) (q (w 0x126463c834d075a 0x345230ec3f50142 0x1b221aac70506aa 0x66239bc9130f06) (w 0x2a0438347838952 0x38cc0b38df28fdb 0x1b7c0af865e902f 0x20a61828caa904b)))) (q (q (q (w 0x230a257c3c1095d 0x59460c435786ae 0x19ba421c1c7105b 0x289a337c70102be) (w 0x295a030c03500c2 0x15fa428c6b10246 0x15542a5817501e6 0x16822a5c00d001e)) (q (w 0xd40798175173a 0xec2aa854b10a2 0x1ac4007800d0a62 0x13431183bf00b2) (w 0x29943a94175927e 0x3b3a2a5c0f30246 0x152c08f870303c2 0x1ac46eb803b00c2))) (q (q (w 0x13431183bf00b2 0x20ac52b4061927e 0x1ac403081230136 0x2a8437d41e180b2) (w 0xec08f870303c2 0xefc02c86b10a62 0x83c49f804d0c46 0x14c409186c900c2)) (q (w 0x5d449f80590d62 0x2241f98c1680c3 0x254451741758776 0x35c04b867b0e6e) (w 0x9940f0c4751192 0x14021dfc2e70862 0xfce23d87371bc6 0x10cc2a5cae10d99)))))))) (q (q (q (q (q (q (q (w 0xfcc1df8501068a 0x366c26243bf8e6e 0xefc18e832306ee 0xefe17385010e0a) (w 0x35c1f9c6b5145d 0x78617381e08d6b 0x1943568bff1921 0x252c19586cd131a)) (q (w 0x19ec1df81e10862 0x26c38283691192 0x140452682e7126a 0x1cdc4a5854a83c3) (w 0xefe280843305ce 0xefc04b80b509f1 0x1cdc0f086c705ee 0x786173847501ae))) (q (q (w 0x11ec219873718f1 0x243a0f0c50103c2 0xb42fa8371070a 0x1a5c3b383a50742) (w 0x13fc22887370d96 0x66405083bb0a46 0x1cdc570402d83c2 0xb40f08199081e)) (q (w 0xdc61eb8860805b 0xe1602a8b090069 0x152a1d0c8110fd5 0x1cdc21983a1070a) (w 0x5bc1fc43858daa 0x187c1c2815d0292 0x1cdc2198499078a 0x45413182528293)))) (q (q (q (w 0x1cdc2a5438585a6 0xb3c43343a19066 0x16452543bf905e 0x13e604b82fc87f3) (w 0xa0a2a5cebd0931 0x1b1421e811d04aa 0x18c67a86b70d62 0x2cc62a4255817e)) (q (w 0x9563d486bd04aa 0x12fa141c1dd07f1 0x95612a82830992 0xbfa141c8070ea1) (w 0x1abc662864d00a6 0x6340c5879f0b96 0x193217fc73b030e 0x16c4662847b17d6))) (q (q (w 0xe74193832505fe 0x1fbc3cf85cb0d5e 0x1bac26c861b09ae 0x61c0c584d305ee) (w 0x2dd454f8951031a 0x62c0c681870eea 0x1364269819485ff 0x134c1bc850c832b)) (q (w 0x350440145b189ae 0x184464487511c16 0x135426c86170c36 0x62c0c681870eea) (w 0x28ac22a45f589a6 0x1934345816d1962 0x18bc3dc803b0096 0x32246fd832f196a))))) (q (q (q (q (w 0x134c3f780bf1d8e 0xc941e582ff09ae 0x16c439083bb0642 0x61c0c6818b0b96) (w 0xfa401d8478864b 0xc9c07980b3027e 0x11562d887210b3e 0x132c72b84031741)) (q (w 0x61c3ba87110d4a 0x2fc22a818b031a 0xbfc26b84d30fde 0xc9436a85b10e42) (w 0x134c3f780bf044e 0x61c3ba82ff09ae 0x1c841dd818b031a 0x1a2a192c5f50b62))) (q (q (w 0x14cc01d804b1cca 0x134c3f780bf044e 0x61c3ba82ff09ae 0x16c4390818b031a) (w 0x143c0e682e488ab 0x115436a8ec71912 0x1fbc05f8227064a 0x61c3ba84d709a6)) (q (w 0xc9617f818b031a 0x1c843088c171911 0x382c1e982510046 0x185c3ae8d050b96) (w 0x136426983250f26 0x62c0c6818709aa 0x17fc3a843258b3a 0x8f405f8c89032e)))) (q (q (q (w 0x1d743f786d51d8e 0xc9401a89ed032a 0x61c3ba84d709a6 0x65617f818b031a) (w 0x1d446a08e0b1001 0x61c0c6818b0eea 0x24c430b859d1912 0x15430d81870316)) (q (w 0x65429c84d309b2 0x32ac0cacec7031a 0xbfc05f852f0aca 0x634128875c864b) (w 0x35429287ce88ab 0x61c19084d3031a 0x35617f84d5064e 0x134c0a5c14b09d5))) (q (q (w 0x6340c3877509aa 0x271c75f43218316 0x308c3a481d30642 0x1bac0ca84d709a6) (w 0xc860c582ff017e 0x32240ca82ff100d 0x115426984d51016 0x1d440c681870316)) (q (w 0xa0c64443218642 0x61c269818d1016 0x65417f84d50316 0xa7c21c85348507) (w 0x18bc0778502864f 0x57c0b38e570cda 0x6340c387750282 0xc9c36a415f8316)))))) (q (q (q (q (q (w 0x6340c387750506 0x57c0ca82ff0316 0x115619087510aba 0x344a23cc0b90f75) (w 0xbfc0c5818d030e 0x166c248866c8a07 0x350428182d905be 0x57c22a872f08f2)) (q (w 0x61c3ba84d709b2 0xc84375818b031a 0x376439f8e9282bf 0xb6416d859b08f6) (w 0x136429a8503087e 0x1c4435284d70996 0x1d442b4819505fe 0x61c0c687751a82))) (q (q (w 0x18ba21fc18b04e6 0x59c72b87af1ce2 0x62c0c681870eea 0x202c3c88c8888ab) (w 0x115421f86d501aa 0x61c269818d0e5e 0xc8437584d50316 0x1d4206ac15f0e76)) (q (w 0x6340c38775064e 0x159c0ca82ff0316 0x395c5c987ae887f 0xa0c36a843f0282) (w 0xc840c5818d030e 0x35606a815f0e76 0x1d120afc0b90d21 0x135426983250296)))) (q (q (q (w 0x62c0c681870eea 0x1d2417f80bf03a6 0x135c26980d51846 0x35619086eb0316) (w 0x134c30d855d0ea1 0x1d420a5c0d509b2 0x52e0a586d50ac6 0x134c3f78be10e91)) (q (w 0x3540ca82ff09ae 0xbfc0a58ebb0296 0x59c5de40d5832a 0x61e0568a6c8297) (w 0x25c0c3883b0831 0x21f20c3c68507a6 0x62e34286931076 0x61c0c6c4211679))) (q (q (w 0x65650e8198830f 0x6341e980970fba 0xf4c0ca41d3815a 0x262c1f183288507) (w 0x2354087838b0992 0xbfe06a800d09de 0xa0c6ce89971071 0x74c04280ad05fe)) (q (w 0x4c0c68187012e 0x61c0568e1c830f 0x6362b3841c830f 0x19a0c3c015030d) (w 0x137c4c78c570bfa 0x336c33f40678026 0x1d8c14a897b0d92 0x389416c82ef02e6))))) (q (q (q (q (w 0x8411e88df0c96 0x1b7c2cc8c0683a7 0x19c05f81d30507 0x32ac01085870a8a) (w 0x1abc1f187c91996 0x1c05d8199073a 0x11ac238810f0716 0x5446a84c50766)) (q (w 0x237c0c386cf001a 0x22341f4406781aa 0x1d6a033c10f00ce 0xf4c04b806710fa) (w 0x3400a88d50332 0xf8a033c1870d9e 0x19c3e68ccb041a 0x23541ce86af0d9e))) (q (q (w 0x61c0068015021e 0x5400982ff01aa 0x74e290873c80cf 0xf44087420d932e) (w 0x19c1f38323063e 0xc963c287068643 0x1b20c5c0970315 0x65c4408d23008a)) (q (w 0x66420c8833044e 0x1b60cc88050b3e 0x2fc036887d0ead 0x25c1ce86af036a) (w 0x1062036c6cf0332 0x25c2c4806d0dca 0x1b3c190819907a6 0x61c00a801303ca)))) (q (q (q (w 0x1602036c06707da 0x3a407286ab0e9e 0x1184234843908fe 0x25c0368419146e) (w 0x4c0f286cf0316 0xda41f3832306fe 0x43c00680150766 0xfb41e981870332)) (q (w 0x21f43a1406d80ce 0x794367809700da 0xf9c191837f0026 0xfb400680150766) (w 0xf4c0c3819900ce 0x19c1f0810080cf 0x2264114406d81aa 0x19a087c6870c56))) (q (q (w 0x265c087418b815e 0x43e2e3815309ce 0xac40e58ba9031d 0x1de4087864b046e) (w 0x1034168422981aa 0x151c11b82b10396 0x1de4114810f0a16 0x25c1ce86af017e)) (q (w 0x4c0f2800700da 0xe2c194835f0766 0x1e741f08425001a 0x19c21081870316) (w 0x1f4c4e2400781aa 0x1abc6558d8d1be6 0x79403687e9073a 0x6d403384250026))))))) (q (q (q (q (q (q (w 0x43e0c3818b000e 0x43c32b820d1c0d 0x4c0f28007036a 0x25c036818b02a6) (w 0x1e72003c067084a 0x10940038335111a 0x1262036c0670842 0x129c33d410f940a)) (q (w 0x6d46cb8517132e 0x1abc24c8ebb012e 0xd4249810f073a 0x61c0c588f7076a) (w 0x1e0368067000e 0x1e003818b1c39 0x1094003800d11a9 0x243468d400780ce))) (q (q (w 0xe7435780550992 0x1324009890d1abe 0x19c1738187000e 0x19ec496868c80db) (w 0x394c036851d030e 0x19c1ce86af000e 0x1e6c4c5819a821f 0x10843ce84db0026)) (q (w 0x61e033810f07c2 0x43c0c384c917a1 0x1c03384250842 0xc8c1bf87be821f) (w 0x1b42108425066a 0x54a0c3c00700ce 0xec6cc418b815e 0x62c1ce86af0252)))) (q (q (q (w 0x1c0368425012e 0xec2003c067021e 0xf8400387cd084a 0x3406a8067030e) (w 0x1a033c0b5000f 0x25c0ca406d8166 0xbfc480410f87a6 0x16c009806d0d9e)) (q (w 0x19c0878015000e 0x794367810e830f 0x540c3837907da 0x29c03680670026) (w 0x10740cc4067800e 0xf4c04b832b084a 0x19c492800680db 0x11143e44007802a))) (q (q (w 0x109a033c0d50846 0xfac070410f800e 0x62e01b8caa830f 0x61e191848f030d) (w 0x1f220cac0d50651 0x3543e3419b81aa 0x83606a87a28397 0x25d2114c0d51061)) (q (w 0x3544d1423781aa 0xbfe06a87a68563 0x1daa0c7c0d5031d 0x354245432181aa) (w 0xca606a85da8647 0x1fc219ac0d51681 0x354552435f81aa 0xfb606a880886ff))))) (q (q (q (q (w 0x21ca20cc0d511d9 0x3542d5442181aa 0x109606a88f88847 0x2e2a213c0d50c05) (w 0x35461b443f81aa 0x118606a8c5288ab 0x3282234c0d50be1 0x354324447f81aa)) (q (w 0x123e06a89548917 0x3962265c0d51651 0x35471344d381aa 0x135e06a871689ab) (w 0x33a26cc0d51ab5 0x3543e640cf81aa 0x40606a810089bf 0x7ca0adc0d502b5))) (q (q (w 0x35460641f381aa 0x140e06a879889cf 0x1762231c0d508c5 0x3540bd450b81aa) (w 0x35606a8b0882f7 0xe1c06180830189 0x25042d685b48107 0x13fc1b78319062a)) (q (w 0x1c6dc40c38dc2 0xea438540c592d2 0xc642c188f4870f 0xc54150450f862e) (w 0xc4c1d442a1862e 0x162415043a9862e 0x1a02299c70d0543 0x143c37042a18542)))) (q (q (q (w 0x160627889228a73 0x79e18c831303cd 0x1d9c3848667070d 0x1c6418b83150626) (w 0xa7c11e827b012e 0x167438c86f5060a 0x1c4a1c3c02100aa 0xc6418983870efa)) (q (w 0xe1e27f859d0a4a 0x32aa2d5c89d0bfd 0xe1e1828525070e 0xe1c2d8c5630e31) (w 0x16d62928828870f 0x55418845cb8ad2 0x34ea2ecc227060a 0xa7c2ec86811cd6))) (q (q (w 0x176638c85cb006a 0x1bd20f3c1e70e25 0x27722ecc6b30bb2 0x15da2edc3190626) (w 0x1cd42dc84f104ba 0x1a7438781910326 0x7a40ea85d70b56 0xa7c15b8001039a)) (q (w 0x1acc38a85db0e26 0x304322400185b2 0x1b411e80d304f6 0x154421984a107aa) (w 0x50426185770af6 0x1cd431484f10392 0x4102819103ca 0xa7c1138525060a)))))) (q (q (q (q (q (w 0x1c642ed87130986 0xc1418587150d66 0x1acc38c829f044e 0x167438c829f0622) (w 0xe1c37a8227060a 0x1aca000c5d90d66 0x6a40f2406d8b6a 0x42d8806c8183)) (q (w 0xde417389f08003 0xc54189876680db 0x149443b870c8327 0x99426181e683ab) (w 0x1acc182827303aa 0x16c406187150dc2 0x1b842d8850f0002 0x15bc1d440018002))) (q (q (w 0x438c80c38e16 0x7562618da28003 0x56a0f3c1190849 0x56e26180c50bba) (w 0x97602e83450335 0x6d4182c05d0669 0xc4c4ee87188617 0x1c4a1c3c7130632)) (q (w 0x30ac38444f18f6a 0x15437081dd0326 0x143e1c380010b06 0x192c5d4835b031d) (w 0x30a1adc4c303ba 0x162438c870d04ca 0x9cc261835b0dc2 0xec64840c38002)))) (q (q (q (w 0x3cc16786810436 0x6bc25f854717ae 0x91c38483150626 0x842c2870d0002) (w 0x143c061871506de 0x2842061c3870b3e 0x2f8438a436f8986 0xe1c46883670a1f)) (q (w 0x14fa1b3c0010186 0x14e229fc3170632 0x2344655436786ce 0xd9c38485230186) (w 0x130c508800086cf 0x1c22000c38706ce 0xc4c00083678ece 0x2344061850f062a))) (q (q (w 0x64c3a540018b62 0x1b2a061c0010d96 0x1c52287c0010b4e 0x149428f86b306de) (w 0x1c2401184f10a1e 0x30c37082f70326 0x1c621b7c0010d96 0xdbe385836f0ac2)) (q (w 0xb9c0c981a50e11 0xdbe00086cb06de 0x13c638c85610751 0xdbc299450f8e16) (w 0x1a02299c0c30dc2 0x14ce384853300b6 0xc5c18a8a7b0ff5 0x1b842c480010d96))))) (q (q (q (q (w 0x143c1b7870d0186 0xdbc38682a10a66 0x30e0c980c30dc2 0x19120c9c5250d65) (w 0xbec359843b198a 0x301400086cb0dea 0xbec359879f0e16 0xc5c18985a90d5e)) (q (w 0xa8600086cb0dea 0xd9a17dc53f0185 0xd9e18a83130046 0x1c621b7c0010d96) (w 0xdbc17d843b8aba 0x13921b7c0c3047a 0x30c18c83130aca 0x3194176818e89cb))) (q (q (w 0xd437080f31322 0x295a287c0c30b06 0x20bc359850f0876 0x6f40c884e50e26) (w 0x2dc1b7828d0526 0x30c15084f10e16 0x64a150c0010d96 0xa8400086cb152e)) (q (w 0xdbe29082a08327 0x64e1b781930e25 0x169438583a90e31 0x16945a7819286df) (w 0xc5c18c82a10b3e 0x254452b41938186 0xa86061843b0326 0xea606283211039)))) (q (q (q (w 0x30c18b83130319 0xc4e21d80c2831b 0x20bc43380971901 0xbec282823d039a) (w 0x254418c83150626 0x1bd40c9868102aa 0x1acc1c380010d96 0x24341b742fb8542)) (q (w 0x132417d85290e12 0x1acc0d680c309fe 0x436583870542 0xa5451f85e885f7) (w 0x5544a880c3166e 0x6b437a81930d02 0x1b2c1c382a10d66 0x30e17d87150002))) (q (q (w 0x25c0c680b90e15 0xd9c00086cb0186 0x2b82000c0010d96 0x1b6c2c18037104a) (w 0x6361ba81948187 0x64e02380e9024d 0xa864ea82ab031d 0xbee02a81ab183d)) (q (w 0x38d43dd80b90185 0xbee17d80c38046 0x49a189c0b10bd1 0x8c2c1811d1afa) (w 0x65217dc2fb017e 0xd5c1ef84cb06ee 0xc565788ac30362 0x65218bc8410561))))))))) (q (q (q (q (q (q (q (q (w 0x13409f431987be 0x160c4128c0686af 0x18845e681a31ab2 0x1aa471a80431ab2) (w 0xdc02a85a3017e 0xec01a8583108a 0x383c2148dec86cf 0x86431081af1ce2)) (q (w 0x1664188821d045e 0x1b0c3bf85a31ab2 0x211401a8e110b06 0xd9c01a813d0282) (w 0x3d423b43678076 0x131c19f87f886df 0x8a42c983590a1a 0x15401b803506de))) (q (q (w 0xdd6235846886b3 0x1e21c3ce2d15c1 0x1ffc00f884102e2 0x2b741c883870562) (w 0xec71a80410c42 0x106c2c1867d1c22 0xd9c1ac8377006e 0xd641bc8055006a)) (q (w 0x7e1b38055006a 0xde46d1892f098d 0xd42d180bf1afa 0x10601d858300aa) (w 0x1d4a00fc367003e 0x12c2e9435988e2 0x11a670e843b8f42 0xd41bc89b71082)))) (q (q (q (w 0x10ea235c36700aa 0x2fbc215841b041a 0xdd44db846b0562 0xd41bc801f06ee) (w 0x24d2158c36700aa 0x77403281ab06b2 0xd42d182b1017e 0xac600f803b00aa)) (q (w 0x1943eb81af098d 0x8dc23489b686b3 0x227c26389ad06eb 0xd41ac80bf06ce) (w 0x15401d801f0562 0x7da21dc0170b46 0x5c611b879502e2 0x734353804b1339))) (q (q (w 0x106c0b885190a22 0x293c49a89b707be 0x5c004843b0362 0x227c4578ed30322) (w 0xd41ac80bf06ce 0x15401d801f0562 0x72400c41718b46 0x10ee1a484ed03ef)) (q (w 0x164c19f831908e5 0x131c4d6850d06ea 0xd9c44f81710876 0xac401a8359017e) (w 0x168c02a803b003e 0x56442489b6803f 0x6d405f80f102e3 0xec00a88d50b46))))) (q (q (q (q (w 0x7c05c80b5015e 0x5c2158c03500aa 0x6d405f80af0172 0x5446a80b50b46) (w 0xb4a18cc03b003e 0xc6402a43598e62 0x1d4a18cc2ef006a 0x11dc18c83591576)) (q (w 0x7c00a88d50172 0xac4178803b00aa 0x12440b842b1806a 0x168c0da80bf0562) (w 0x235405780b50172 0xd402a801f002a 0x267c6ac41718076 0x50c05c85a3131e))) (q (q (w 0x2d433e80370cbe 0x1040578ded0b06 0x7e00f80b502e2 0x85c5e78261031d) (w 0x16c19a404183ba 0x5c63fa86928287 0x373a158c03509c5 0x184c0cc416b82d6)) (q (w 0x4aa178c32b0686 0x167c02583a708be 0x1cd42c083d48257 0x8f40c880210986) (w 0xc662b1827b04fa 0x2aca1acc49f0a39 0xca21b3c195084e 0x155c1b3831d0692)))) (q (q (q (w 0xca21acc3590986 0x10c2194c3490f62 0x293c1a484e90a8e 0x402485b286cf) (w 0x1de43f4874086eb 0x25c1f643a78402 0xa40728a8e8877 0x4a4517841d086e)) (q (w 0x41eb856707ea 0x117e05283f4883b 0x11a60cc881b10bd 0xa4c031825f0569) (w 0x48c0d587f2856b 0x11ae17b88d10d8e 0x11ac05982b50521 0x234417b86c712a2))) (q (q (w 0x67c1e7846e856b 0x1fcc4a888d10d8e 0xf3e17b82b50246 0x11bc50685b70985) (w 0xad40cf8951079e 0xbdc36381230fe6 0x2dc23443cf91a2 0x254414880970152)) (q (w 0x234436382b5033e 0x1bb417b81230fe6 0x2e944a8446985ee 0xbdc36382b5033e) (w 0x70409187f311a2 0x67e15a83cf08d2 0x2c3a15acdcd12a1 0x2dc14886190cd6)))))) (q (q (q (q (q (w 0x254217bc19f12a2 0x1b021e7c19f108a 0x1ae41eb884b1752 0x29f4230823d079e) (w 0x67c4a880b3051a 0x1cac35f82f70d6e 0x33d21e7c2b5098e 0x1b1404b80a9187e)) (q (w 0x25442d483cf0522 0x1afc17b86b7065e 0xad635782b50e56 0x7ac15a8619033d) (w 0x254215ac9510166 0xd940cf42f78166 0x29e217bc2f712a2 0x33d409186c5087a))) (q (q (w 0xbdc39582b500c6 0x1cac3e586b88247 0x67c07680f301ae 0xefc180436592a2) (w 0x25440cf80b300b2 0x1afa180c12306ca 0x2cc2aa8bdf0362 0x1cac0918301049e)) (q (w 0x24c0cc8951033e 0x662091c2b512a2 0x24e4a882b50126 0x4e40a08ae10d5d) (w 0x1b12091c12312a2 0x33d40498123087a 0x254405982b500c6 0x234448982f70e56)))) (q (q (q (w 0x24e655806392a2 0x84434941239b7a 0x67e10887288273 0x180401d80d70081) (w 0x18c13d42b58952 0xbde480892e84f7 0xc063bc830b0ed1 0x24a185cce709cd)) (q (w 0x18c42643659996 0xf3e0318c9a877f 0x82221ec0631999 0x18c103420980c6) (w 0x8160318204840f 0xc42105c0630415 0x18c187431180c6 0x4a60318128861f))) (q (q (w 0x9f2093c063024d 0x18c186427d80c6 0x9e60318278861b 0x127213fc06304fd) (w 0x4001446980c6 0x11ae00085be8007 0x121a237c0010b81 0x42f644738002)) (q (w 0x127600085b2890f 0x2a0a05fc063017d 0x18c44b44e58002 0x14160008c4489e3) (w 0x2c4a287c0630b75 0x18c0ce452980c6 0x2260008088833b 0x2cd2299c00116c9))))) (q (q (q (q (w 0x468b45398002 0x22e000808a8a7f 0x25922bbc063137d 0x18c4d5458180c6) (w 0x168e03188068b27 0x261229ac0630a69 0x18c73b45a780c6 0x16ae03188348b53)) (q (w 0xa02017c001005d 0x18c63d428180c6 0xae000802a8b63 0x742183c001060d) (w 0x18c51f41d18002 0x100e00084028b67 0x28a1a8c06306a1 0x18c14540a380c6))) (q (q (w 0x16d60318a928517 0xee22ddc06314ad 0x18c2f043b980c6 0x17060318bb48b7f) (w 0xaca1d6c0010759 0x18c27142b380c6 0xc9e031832689c7 0x62a160c0630581)) (q (w 0x18c5ca418b80c6 0x4031861c8ba7 0x5d600081748baf 0x64a000c0010105) (w 0x18c107408380c6 0x83e03182fa8327 0xac20b8c06302e1 0x18c09542b180c6)))) (q (q (q (w 0xbee03183188257 0x107218cc0630825 0x25c1f9406380c6 0x107611e827a8827) (w 0x3aca12ec25d017d 0x218a1adc76906b6 0x15bc05145d9823a 0x176e2b08acc8147)) (q (w 0x1c21e7c55f079d 0x33ac25b40718a42 0x177629183a4896f 0xc9a04ecceb0139) (w 0x124c1a943278ac2 0x9560f7825486a7 0x96a2f0c83d1c99 0x474184425b8a46))) (q (q (w 0x17b633180928613 0x31c42f8c0550125 0x1b6411286c68beb 0x19f46b98eb6844b) (w 0x4a41cf8a228bfb 0x180e04b8128873f 0x2b02308c2e708e9 0x14c4049461b803a)) (q (w 0x13142a38ac28c3b 0x82426e83a48c5f 0x191606b812689bb 0x24a324cb93017d) (w 0xec093456b8ad6 0x199e3ee80928c9b 0x24a335c83f0125 0x7040c7466d806a))))))) (q (q (q (q (q (q (w 0x1a1e05c83348d03 0x24a345c3ed0331 0x3a400046919d66 0x53c1f98c790932) (w 0x442000c4430132 0xb2c72440e9817a 0x20b437b88b90636 0x5940a080e90a46)) (q (w 0x2fa05ec0bd1c3a 0x2e4a05ec0bd0a4a 0x28c2074c8df0282 0x189c46f814f8282) (w 0x71c07480bf0a62 0x2e4c43740e9817a 0x50451888df0282 0x71c074816711be))) (q (q (w 0x2f340e340e9817a 0x18e2165c0e9017a 0x296c277431b8986 0x6474b80af0332) (w 0x740d7873711aa 0x2f40e38161068e 0x2fc013867d16d6 0x1a7616580e90a4a)) (q (w 0x12e41218bed0331 0x6427786df015e 0x740d7815703ca 0x1cdc1a388d51d2e) (w 0x167c34e815503da 0x2fc05e81c70b4a 0x14416580e90a4a 0x148c71b40bd81d2)))) (q (q (q (w 0x19f205ec2cb017a 0x46a074c6df02aa 0x16fa277c03105e6 0x1a96025869d8776) (w 0x4ea356c0230125 0x14b45a246af8076 0x3140ae80d48a5b 0x1ac659b80be82bb)) (q (w 0x2cda359c5230e39 0x238c16343f787ee 0x90c47e42c78bfe 0x1ade29c83ac8bff) (w 0x197235cc3c30759 0x89c01746bd9a86 0x1bec07586de8d7f 0xd3c24e83ac8d83))) (q (q (w 0x20c07284590eca 0x3962e080be8107 0xd3e057801d04d1 0x27ea22cc08f0329) (w 0x16ec05f46c38ad2 0x9ac12f85268d8b 0x9ae12380be84bf 0x24a365c0d10125)) (q (w 0x39b421546d58a3a 0x25c13e46e19d06 0x1bd629289fa8dd7 0x19e1f680670189) (w 0x160219ec33d0329 0x15140fe45819132 0x1b2a0fec0c7031e 0x7f414845318a62))))) (q (q (q (q (w 0x1cdc4ea85070526 0x3c00281410a62 0x205c2bf8e551d32 0x39540c3846d112a) (w 0x47457182371536 0x5045c980bf016a 0x7f602d8011009a 0x10c211bc8170125)) (q (w 0x18c2236c42f0eaa 0x1da0b3c70102ce 0x4f203bc07f072e 0x7f605a814103fa) (w 0x7f4099804d0221 0x357c2f84133816a 0x237c30d820c83fb 0x4cc0a087051c3a))) (q (q (w 0x3872298c09b0a02 0x14042988323088e 0x38da298c1330836 0x12cc2ae80510c3a) (w 0x2fc0788531006e 0x8340198079009e 0x387400e81410836 0x1832298c13311be)) (q (w 0x38dc29884cb06d2 0xcc03c803b00a2 0x106c0a08447041a 0x4cc70e88df003a) (w 0x7040fa818e8a63 0x228208bc081022e 0xc40ca818f067e 0x1e6c03c40318066)))) (q (q (q (w 0x334069808f0062 0x2bc00e8531069e 0x50470e841b11be 0x504509433f8266) (w 0x4cc70e813311be 0x186e0998e1c8a63 0x34c066808f0061 0x2bc46f801d069e)) (q (w 0x4cc0a085310c36 0x2bc00e86e08063 0x5040188159028a 0x236c71d40318266) (w 0x13c05f821d0076 0x45a0a2c13311be 0x1cdc3ac829101f6 0x2bc3f184ed028a))) (q (q (w 0xcfc2bf8011001e 0x14454d8187046a 0x7403c804f0102 0x106c10680330282) (w 0x3874099803111be 0x4cc46f400f8266 0xc400e8e1c8063 0x70426c40318266)) (q (w 0xaba019c2190436 0x166c29d85450526 0x70465781f500f3 0x5c1ca80770066) (w 0x1e6c2178195030e 0x23c26f884113d6 0x5041a780d3019a 0x237c20d8031001e)))))) (q (q (q (q (q (w 0x2060998e1d015e 0x2f74047c0370d89 0xab40e083550926 0x99c177818f01f6) (w 0x31c27781130236 0x137c190841b0282 0x237c222820d072e 0x4cc70e8081001e)) (q (w 0x3a7c6018e96818f 0x1dc0ef803b0a22 0x38dc46f814117ba 0x1a40dd8018819b) (w 0xbcc20c818f019a 0x137c1da810905de 0x32c04688df072a 0x1a670e841b0282))) (q (q (w 0x150427487a51c75 0x1a42cd85510a76 0x107c06380cb011a 0x2bc20d80310282) (w 0x12cc1ae83210866 0x111410683950396 0x4cc70e8081001e 0x10cc2e2859a80d3)) (q (w 0x83419083950966 0x1a421883491c76 0x4cc70e8081015e 0x8cc04740c7801e) (w 0x42422e818f0a4e 0x50458680cb011a 0x157c46f841b1c3a 0x1a02046c4b31c76)))) (q (q (q (w 0xbbc179808d04ce 0x1dc1a480c70b22 0x5040348a9b0862 0xc84057841b0062) (w 0x204106839711be 0x3e00781331c3a 0x312018c4df075d 0x25140ca40698866)) (q (w 0x197c0a3867c80ef 0x23610980be8103 0x24a047c0bd1d55 0x15c05f40c78a42) (w 0x160c0408d588197 0xa7413e4081806e 0x3ee2198ac6819b 0x3c37b8a0307f9))) (q (q (w 0x6541a580e08213 0x1afa089c39309be 0x10fc21841178a4a 0x2f3474e411b885e) (w 0x4ce3818e9f1d42 0x51602f80070279 0x19a0a3c0af1295 0x35c2a941599982)) (q (w 0x72e20e8020830f 0x8120efc0550325 0x2fa0dbc1b9036e 0x75c05f41b9980e) (w 0x8165e780be83af 0x24a109c217017d 0xad405f42178cb2 0x99e2b08092846b))))) (q (q (q (q (w 0x24a14ec3530cfd 0x12fc05f42b59c66 0xf4c4ad84a08643 0xcfe154856106fa) (w 0x2fa1a5cd750125 0xe7c24c434f8b66 0x72e0e5809286a7 0x72a020c041017d)) (q (w 0xbec04941cb8546 0xd5651380928547 0xeb21aec5d70949 0x12941a683710bce) (w 0x38d21a6cc790932 0xec322437195c2 0xe4e21684a886fb 0xe5633f854f0a69))) (q (q (w 0x11ba1cbce070125 0x18c1c181d10142 0x168c25941d1869a 0x5e40bb820a869b) (w 0xe7e2bb86368417 0x299c0e885eb0605 0x159c1eb8e470d8e 0x29403143fd806a)) (q (w 0x159c0ff8e4707fa 0x18e0cc83d7006a 0x16c21ebc5210dad 0xcc59b43fd85be) (w 0x107e118844e8833 0x119221fc9290125 0x41406744458872 0xe7c39440cf8216)))) (q (q (q (w 0xe92082c2110d26 0x103c3498729085a 0x41608284990422 0xb6052802d0d99) (w 0xc3c186822f0a6d 0x243c1f887288217 0x4e64e08138861f 0x18121cfc4110931)) (q (w 0x10621d2c4c108de 0xec1fbc1ad07ee 0xfcc0938097081f 0x99e13381988833) (w 0x2dcc328442d801e 0x2941948198889f 0x10ea250c3f308cb 0x1a40cc443b8076))) (q (q (w 0x265c21d830280d3 0xc4e1898d928877 0xfcc10680990ca9 0x12fe05c89a4894b) (w 0x73a26cc4c316a5 0x20c20c41cf8686 0x2b8427d8e93017e 0x1b8c37985230776)) (q (w 0xd437386e90d32 0x1446075841889df 0x20ba072c0eb01ca 0x106405f4531812e) (w 0x6b405c85e88a77 0x144628886c48a83 0x16ea2a8c0e50cd2 0x170429d45778cd2)))))))) (q (q (q (q (q (q (q (w 0x2c40d685e88a77 0x84450280bf0332 0x1d0c1dd8ae109a2 0x13bc2a880350e3a) (w 0x11a437144ef806a 0x16e22bfc4930aa3 0xffc45b45b38a72 0xfae0b7842b07d6)) (q (w 0x171601a849308d1 0x49c0a5803d0d6d 0xe041bf83eb0c4e 0x6642198441012e) (w 0x9ec32382d9148a 0x17fc44883270a6a 0x1ca43668ab10486 0x4742e2871f0d3e))) (q (q (w 0x13bc2bf80eb0926 0x1acc049403d806a 0x13bc249803d06ff 0x7440cc403d806a) (w 0x25c01d804507da 0x31437241d1817e 0x2c140d143818866 0x15741c08535052a)) (q (w 0x68e01e80350de6 0xfb21f5c64d110d 0x1d0c66084ef8172 0x68c01e855d0cb2) (w 0x265c20c81d08347 0x3ac1ce84db0606 0x10e4062819883a3 0x9aa2bfc5350866)))) (q (q (q (w 0x68c33645c58a4a 0x14d20d1c03d0b8a 0x10cc21d85c58b32 0xd426d8063018a) (w 0x68c249803d073a 0xe061c085c48877 0xc42034c0690a69 0xa7c03445c5845e)) (q (w 0x10ec3a186d1064e 0x68c249803d006a 0x11a437b403d82aa 0xec0334069806a) (w 0x136c0ac80628347 0x19340334063873a 0x17fc03186428877 0x1a6c01a81d10d92))) (q (q (w 0x1a436f86fb0dfa 0x6640f6828080c7 0x153437d8063001e 0x662034c03d0e0e) (w 0x1cdc052800f1bfe 0x18c007819900d2 0xf437d87070a9a 0x20bc3178628807b)) (q (w 0x331c05f81ad166e 0x151c1c340638652 0x1bcc59b882f0c52 0x2c42fb4069835a) (w 0xeec26880bf00d2 0x167437186f31072 0xe8c20780be80d3 0x2fa0e8c36d198e))))) (q (q (q (q (w 0xe7c0cc428187ee 0x25c0e8875b0652 0x169439483bb132e 0xe1e4cb806883a3) (w 0x6641c3809700c5 0x18e03481d10ac2 0x21c122846b0bbd 0x89c0228a0f1972)) (q (w 0xca439283f7017e 0xc0c4cb803b012e 0x15840cc80630d3e 0x18e139806903a2) (w 0xe3a034c9971b05 0x11c23785f907b6 0xdb430783a308fa 0x1a4232809f0eb6))) (q (q (w 0x16742d286ab0dba 0x360c41383bb0fca 0x10cc4d4842e80d3 0xdb45708997012e) (w 0x1a42b183290db2 0x18c41387e71b06 0x1a62618ce480c7 0xfda043ca0515c1)) (q (w 0x21e04380b11916 0x20bc31485471571 0x6b40438097166e 0x35bc75e84d1017e) (w 0x18c38e87431b3a 0x20c74940638b3a 0xeec291853b15c2 0x35f422b8ea68107)))) (q (q (q (w 0x1ba434c8082810f 0x1a405f408381ca 0x2c62928eb3013f 0xd846df84190d89) (w 0x20e031811d0106 0xdfc42e8ec9013d 0x18c041871d0dce 0x39623282fa8107)) (q (w 0x166423481d190ba 0x268401e86f30d8e 0xf404180630a46 0x24c2508eb2848b) (w 0x9141b08dbf0d9a 0xf40418063023a 0xa7c0e88092848b 0x91435987430da2))) (q (q (w 0x18e01e80630106 0x46a041cd7d0d7d 0xc0c1f9803b012e 0x144310411b8686) (w 0x13ec1da83c50762 0x13a42618e5f017e 0x1bcc41c80c50686 0x2afa0e8c5a50046)) (q (w 0xeb2122c03d0652 0x284022849d102a 0x66405f841111ba 0x25c01d83ed07ee) (w 0x1d3c35583250c16 0x47401e806303a2 0xc0c01d82f6864b 0xc942b081990686)))))) (q (q (q (q (q (w 0x18c01e81d1048a 0xec4028862a83a3 0x2fc27d83b5078a 0xd0c27484c31cbe) (w 0x7443a18d9d018a 0x18c011803d0b4a 0x8c03486c483a3 0xc9620b8092848b)) (q (w 0xf412285110046 0xdb60e880630046 0x9141bfc5d10125 0x7440318023007a) (w 0x15c17b41d186da 0xbde52883ea848b 0xf1c12c84a50db9 0x91405f81cf076a))) (q (q (w 0x1f9c0628a5105ee 0x13a42618d6f01d6 0x1f9c6c18a51018a 0x73e0e88063007a) (w 0x1b1c2cc80e50701 0x73c0e880630de6 0x284403140e5807a 0x14d2122c03d0986)) (q (w 0x371405f42f79066 0x73c0728589048a 0x21740e7832481cb 0x294345424581ca) (w 0xc0c4cb803b012e 0x2aa21c0c6dd06db 0x314219853502b2 0x121c2e1802a82b3)))) (q (q (q (w 0xe0c23e83c30142 0x1b6446e8211132e 0xa9415386d30d2e 0xbda015c0eb053e) (w 0x5640cc802b1692 0x73c0e880630702 0xae12280e510ba 0x3960cc82fb064d)) (q (w 0xa7c26184651632 0x21741bf41598e86 0x73c01586d102b2 0xae01e806303a2) (w 0x148c4e686c10a75 0x18e0158e330dee 0x1bf42e786b911b9 0x265c02280a1093a))) (q (q (w 0x1bc08d81990606 0x1b7c36086fb0d36 0x1b2208dc0630056 0x1b7c031811b06da) (w 0x22c2015c02b0df6 0x5540154063835a 0x2b4422c81508237 0x54621384c30e6a)) (q (w 0x3c0cc856108d1 0x46c3838e330dee 0x1e3c17f41598056 0x29446282f10076) (w 0x237c21c81610e6e 0x1b0401e811d0986 0x3c0cc811b0e0e 0x10b201ec1590056))))) (q (q (q (q (w 0x1c1c01e87030a3e 0xae015811b1c66 0x2fa01ec4330565 0x2b8426886e50a82) (w 0x46e37183bb0de6 0x197c07fc0ff121d 0x46c2d8820f006e 0x1574234411b8dc6)) (q (w 0x49a0e7c6f302b3 0x3fc1f98539008e 0xb8c170822d0b72 0x197c07fc43d0622) (w 0x1b1c2cc81cf006e 0x1bcc34c86e90236 0x35c29d411b8dc6 0x19d44fd8659062a))) (q (q (w 0x5642d8852305be 0x56608d85830056 0x46c0ac84930491 0xaa4202864682b3) (w 0x10e41898198839f 0x73c29a41d18e52 0x19a439481ad03a2 0x129c04b8a4e839f)) (q (w 0xc9c29a81990866 0x2fc0e786cd1562 0x56439486690dea 0x20a08dc11b0b06) (w 0x148c34c86e9023a 0x56621c83528107 0x7463a786ab0d7d 0x2b4c211420f8096)))) (q (q (q (w 0x49c26189ad01ae 0x1a405f804b0056 0x29dc21142458236 0x83c05f860101ae) (w 0x130c36e8523135a 0x6643f3802d02b2 0x130c015824504ca 0x12c08b41598236)) (q (w 0x36140588092841f 0x6c40a842458652 0xaec522830902de 0x26b403480bf0162) (w 0x1b8c12285b10986 0x1a608d81590056 0x914034833f0c8d 0x1ca419481990872))) (q (q (w 0x392034c11b02b2 0x1b34558826508ca 0x130c0ac872900d2 0x2cca034c02b0236) (w 0x664058c4391a5e 0x111c1be84d281cb 0x574062834309de 0x1bcc66880be8237)) (q (w 0x16841be86a882b3 0x1a4123811b06f2 0x29540ac42458056 0x56624983791c22) (w 0xea4123c3f10331 0x2fa124c37908f6 0xed452a803709a2 0x4741248b3306de))))))) (q (q (q (w 0x1a4122815906f2 0x28446d141598056 0xac03481590986 0x7ec52e8a8480d3) (w 0x56475286c882b3 0x10cc22181990c86 0x1b7c6ac8ae10b9e 0x1bdc2918a030e0e)) (q (w 0x173c0cc415980d2 0x1a4501832903f7 0x46c00d415982b2 0x46e034802b02b2) (w 0x111c26980d70875 0x272a122c0c50686 0x66421c80a50d6a 0x46c364829d048a))) (q (q (w 0xde40348707023a 0x368a034c02b02b2 0xde403484c314aa 0xc6a034c02b02b2) (w 0xa7c151411b87c6 0x9260aa806882b3 0xa8e19c83c90755 0x1734003801d0511)) (q (w 0xde415183230f86 0x6c44d681508547 0x18d46a842a98986 0x5440b180130352) (w 0xaa426189ad084e 0x38740a0802b003a 0x1a408e88df0836 0x2a3)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,299611716010112045488078577689),(1,218255339962378),(3,14161666199),(5,1277980),(7,1761313),(13,117661637206080),(15,118205755318287),(16,15704932475),(17,13893034107),(18,128654806835287),(19,6899870500373311791134),(21,127008224264223),(22,581898014753630906328421752855),(23,2231312664056356490545854004060174),(24,954876934013198478),(25,833264898855452814),(26,14630740083),(27,102265118482547),(30,532347465636633697032274698257),(32,1058448727105191982),(41,83568991150113),(42,15704481907),(48,102815008677952),(49,8634116660276856479886),(50,1058448728514674830),(51,1040449725315358862),(52,1058472918507585567),(53,19608141404119561020420062722006466570),(54,1058466323385409650),(55,127005874454574),(56,544992184458731567),(57,66498631664601462463430801),(59,968390482211733654),(60,39216688530718176048950521532924608662),(62,62870636585529175610343564),(64,837756400364838945),(65,510087514151067083025942839327),(66,117661637238967),(67,2297229951784391287302648035117810616753315871),(68,2312449737668461176812097617125410),(69,4206118886174890352650),(70,792727004046802990),(71,1040444771069853729),(72,120402764980251),(73,8188248174),(77,120410952818802),(78,69519949927279535533473871),(79,1058472918306930734),(81,391845606865551379),(88,8670956116769457758240),(94,129208119320609),(95,1425454),(96,1058472919314014322),(97,837770147749912691),(98,127008090284239),(99,8188248167),(101,113809185431598),(102,4353724365610353369110),(103,66800678634038988901654678),(104,7986405406),(106,1058466323519627468),(112,995415378846400626),(114,8670956120623520096288),(116,102265185058849),(125,118207567044679),(126,8006855318472157102278),(127,20106601872821391062654350598839984157),(128,118211728760977),(129,1035945568885145632),(130,62265509529859520035684384),(131,128657491681403),(132,7933027775689100099598),(133,819734301381197856),(134,549504033107746863),(135,972895730905170071),(136,10201727009),(137,8154442783510117359761),(139,30225543778783187941187598),(140,1058466322848489614),(141,71032915284526946693070962),(143,129202213765184),(145,1053968770467315830),(146,71032472517629884062892174),(147,17594266632206),(148,17594266599438),(149,37177826616394118884220950),(150,932347938948333688),(151,127006882013353),(152,1053962170042114076),(153,15704342561),(154,720663361889706129),(156,927828390495649822),(161,118211392823446),(162,950373332574011551),(163,118211594543257),(164,119309226369078),(165,6174547985),(166,8486344543255389225080),(167,113810125037601),(168,1058472918508257311),(169,86871620321313),(171,1058472918575866001),(172,571964872509834101766406725654),(173,1058472920455176306),(174,8671010166568365187224),(175,981902930159788147),(176,13893034017),(179,126453501706273),(181,968374535870193809),(184,711635819052253214),(186,2393614045658276182678568507662370),(189,581898015011997952938223976562),(191,69823841746828046554751146),(192,14905419600110310195234),(195,66193042451866940881461270),(197,837755850273480814),(198,1058462474557808840),(199,12081004712),(201,67077927714871),(202,14228750536),(204,1753174),(205,977397681265098894),(206,727941992323222015751049527336),(207,927789357363478560),(209,1040449725315358735),(210,118211594543287),(218,129205167054999),(219,495427298246606889),(220,95661874151456),(227,10200817688),(228,1908873),(229,70726625091006877292240918),(231,38385637015236807501523521726612774944),(232,36271833164894907792613390),(233,126458467835994),(234,71032915284523648158122098),(235,102815948431406),(239,128650578870327),(240,986406528108871734),(242,1058472919313989746),(243,8670956118424497504398),(245,101167352111254),(246,12281831488),(247,118210050777247),(248,128655343706176),(249,1067469673812541582),(251,1049447575969775758),(253,117653113405472),(254,1053968768856645742),(255,981902374430728293),(258,842268248410013742),(259,495422350444281870),(260,495422350444249102),(261,60476293931022),(262,119311441690777),(263,30226060368689192061108255),(264,66526292607008),(265,1058448728111824942),(267,117655932395630),(271,120404644347993),(273,117269494144196338226946082),(274,1053944579600859190),(276,14832853192),(282,71031291376486438624559135),(283,8043618164840812363809),(284,6641625099887354978334),(288,128655411290235),(290,581901642010853766051817324575),(291,117655865098272),(292,1058472918507855903),(293,100617462112370),(294,102816485367922),(295,102816619585650),(297,100067639189619),(298,69822365953252905672663086),(300,4464648038178196152352),(301,391856600438202382),(302,977399330868158510),(303,115461137539186),(304,102816485294234),(306,8338914727845095194738),(307,117655932444782),(308,7969808679346279465096),(309,15503843374),(311,544992185599664183),(312,53199193202680189032800401),(314,35968458011863079559888927),(315,4390617853758443618327),(316,531455546046693414),(317,531455546046693398),(318,531455546046595094),(319,531454995955236886),(320,1040432129304018990),(321,837769590141739040),(322,8634062633025789968498),(323,6899906540717217112215),(324,7859263322892843270280),(325,1053942375476756512),(327,70428452365695938834120819),(332,11053922031468704976763639736124109587891098009634),(334,8670789456647290773568),(336,101717107900569),(337,39050758155082769678435916055510655091),(344,119858982183022),(346,981886981267898432),(351,15436013623),(352,67077927714919),(353,4538444013425616412704),(354,35738087563281),(355,3549773292486901275267282929860634),(357,10671218721),(358,86871619870750),(370,463901001410535466),(371,120410953375858),(373,16443154546),(376,8523328116583991533599),(380,851283145856974962),(381,69820004526785198222139414),(382,453131393155261185790444830734),(384,1058472370699198575),(385,409860003831472142),(386,118211392954518),(387,123614694350583922761637902),(389,581898014790398278840720031775),(390,35738154893344),(391,113255872389152),(392,35737886392352),(395,7933050324479871901849),(396,126452025442351),(400,15503999022),(402,1053944575574327354),(403,4501550537373160759328),(404,129208120172658),(406,2089335804690288544766284617924618),(408,101709188030496),(409,1468229558850879559),(410,118211392749710),(414,1040449725651321031),(416,128657491189793),(421,1053962167626154094),(422,86869606719521),(423,8670811923511693918240),(424,67078330368055),(426,1053962167491870784),(427,87421510402193),(428,1040449721489907826),(429,927844339320504431),(430,2474738728081042623336534207889439),(431,118211392954527),(432,8043708259925788049435),(433,8634112174265387573287),(434,128658296488054),(435,1040449723436286066),(437,70729835076710823032373384),(439,8117553791813754798236),(440,7600896295526709526560),(442,14351922699557398528015),(445,8043613682685285965914),(450,544750443698991235197847158899),(452,4501501008774590865485),(453,113813212414094),(454,121510666289355),(456,111611974221965),(457,62264992912926418579750943),(458,55011954513096951298523166),(459,1035930177064845370),(460,102816619552927),(461,50029926785041),(464,117661570089014),(466,4206335084794386464778),(467,126456052006959),(475,7785057471694914379807),(476,71032730740468381821296654),(479,126457662619766),(486,83567246057496),(487,4464575984431777832985),(490,134155586650226),(491,126456051916854),(492,481939042305957930),(494,836883134074858717998156529682),(496,118211795902578),(497,120410819158130),(498,134155586912370),(500,117661972979827),(501,65591863557932041686474778),(503,1017933926738837618),(504,66526628208672),(505,17594266632214),(506,517963990832963606),(508,127005338452127),(509,127008022716505),(510,8523219956523709235229),(512,69823841881953629843873951),(513,2494983993135695768517623094181919),(515,1053962169773678616),(518,124807254859944),(521,83015275634714),(522,7600878292668978028559),(523,128655343607866),(524,8523220016995036815386),(525,10604478497),(526,806209208243904534),(527,129204361732241),(528,986402131404865678),(529,986400482003206258),(530,120410617757896),(531,1058472920589369458),(532,66527366144025),(542,544971293066715168),(543,126452025442368),(546,8043483056852192387104),(549,12148154512),(550,819754099772031030),(551,71032915316054894205812850),(554,842273747646120104),(558,66497783087353573571510412),(559,4243161012903638130719),(560,842274297670369447),(561,6752305564330484818070),(563,1053955574985515066),(564,8188248143),(565,222653386473482),(566,981902929555538035),(567,224852409729034),(569,30226576990133590396829724),(572,968376186748395635),(575,842274297670369430),(579,1837523629186318408),(581,986406526230118514),(583,995414279334756552),(585,12214788211),(586,1053962171786944566),(587,128656685858927),(588,5906235424),(589,47834259185689),(591,1040451924875460722),(593,1053962170176331806),(596,391843406298734606),(597,2914833287466285522966),(598,819738700904136727),(599,6174736461),(600,7600878256385832640544),(601,10604183585),(602,292751570045681678),(603,69520835506141545387188306),(605,3210026233039958564878),(606,127005405601937),(607,1040449725517127863),(608,194621209395299),(609,129208120270962),(610,15705358563),(611,15436898419),(612,15705333875),(613,986399382491603098),(614,79170743304224),(615,2914833287466285522969),(616,4501550533524869996576),(618,8080642294766793973914),(619,6936818041063652671602),(620,1058472919918108786),(622,294662978610349518316584165390),(623,116562259992721),(624,113811735838895),(625,100063746351214),(626,1842004685469507611),(627,1058466322848104590),(631,1040449725315604622),(632,63229301448791),(634,5905842193),(636,453119302236781511120410304526),(637,36876702105751971378356256),(638,15638003880),(640,120411020517490),(641,71032288036674493754171456),(642,1841990941372817435),(643,55315034689386229911437448),(644,842273747042017394),(645,7933018782787859325073),(647,544983387358937113),(650,119852807954519),(651,12215058489),(654,128657491943547),(659,134154512908402),(660,737845512785097024938428432422),(662,463918595677175822),(664,1040432131183337495),(665,14942074387581001416719),(666,4501537027124034469920),(667,100065222270992),(668,14351814606019314769930),(670,15503999127),(671,1837523629790265373),(673,134705409581170),(674,134704335839346),(675,124808731189362),(676,16443416690),(677,981897974504947744),(678,7986896960),(679,100066161795102),(680,927843786007953466),(681,66194370752548790237134870),(682,842273746773524594),(683,124259244089458),(684,986402129592967232),(685,1058473471284658290),(693,67077592113239),(696,123314861355260900778098742),(697,1058466323385409711),(698,968391028410359922),(699,927808601165774895),(700,8117414156033902870561),(702,114363101986887),(703,571990864562561298478777434144),(704,69521278336098903370973231),(709,986407080079966322),(710,945869731537051763),(713,67078330368103),(716,102266795671609),(720,986405979695562867),(721,8188272743),(723,67078330310703),(724,819738699427610656),(725,26391433494542),(726,11677851755),(727,127558852731046),(729,2028377149487147582856308617043978),(730,64469789108232476598198605441363394594),(731,1040433780786192499),(733,8188248111),(734,126454038265912),(735,542281209871170356056636514318),(736,355810211233259546),(738,35737886261265),(739,1035927980457787422),(740,14610375311811408511034),(741,67077927264303),(745,117659958984814),(746,3350823),(748,981886983817388059),(749,544983388365709337),(750,43985767284750),(752,1053942378967023646),(753,113812741693455),(754,8634062632476034154611),(758,126452025417838),(759,3252579),(760,128650780237934),(762,1053968764561678383),(765,86864707313694),(766,8633913982896099409950),(768,391843406298734618),(769,83015275634702),(771,842274297670320242),(772,292766415130460189),(774,5302206478),(776,990912328974418034),(777,396364600662482975),(778,66527366152217),(779,1099002568590942322),(780,102816686727282),(782,67078128787503),(786,127008761110678),(788,127008761127078),(790,846779546565165170),(796,1017928976990388338),(798,986407080079573106),(802,85214298890254),(804,87971601784878),(805,124257364779122),(806,78617229123610),(807,1017933376915914866),(809,9039972078437486870642),(811,86869069914142),(812,14362271859),(813,126458199466099),(817,15436013683),(819,126458199490670),(820,113257684557902),(821,927828392845164574),(822,119854687215726),(823,126454307012641),(825,118211795632242),(828,1058466322915647630),(835,118211393020046),(840,128656685875318),(842,837756400364838942),(846,66196436751851297194631182),(848,129206509478058),(850,66196436751851298201272351),(851,6715326447308683608094),(854,113811735363694),(855,87971601793039),(856,1040432681274490926),(858,85214298890262),(861,824246703410585742),(862,6715317454405227692064),(863,272377034186562443665748516878),(865,63229301055543),(869,67077591719966),(871,126458199982199),(874,1053962174001496174),(877,963872583094001753),(882,117660227149882),(885,680108418677530662),(888,1040449723973427314),(890,64878904041519),(895,8634067138824910782578),(898,990912328974811250),(915,1058448729051603058),(918,842273747041992818),(921,1053944577856069660),(922,1058473471284396146),(923,12214255649),(928,67078129041455),(931,120409074057373),(933,102816619053134),(934,842273745968218226),(937,842273197286178931),(940,102816619290738),(943,109413957820530),(944,842273197487636595),(945,534854176828936409132123234440),(947,5302206534),(948,15436726383),(950,126453501706321),(951,113813011112078),(952,8523287577596651708530),(953,100617260753049),(954,98967590600768),(955,8375353294700285845542),(956,15436464239),(957,544992735355478071),(959,837769594504372278),(960,126454038577241),(961,963800558974787598),(963,1058459725644046478),(964,1058459725644292241),(965,8670811988390866919538),(966,74055414373065701268734066),(968,63229301415995),(971,86871082934302),(973,14497276047),(976,7600743148397011525664),(981,128107132076235),(982,360331405596942367),(985,66528238952535),(987,6161744005855139651682),(989,837770147750133875),(990,968391028141899890),(992,8338910223695779127410),(994,43435407056910),(1000,113261912137782),(1002,119859250684011),(1004,126458199482487),(1005,127007553347743),(1006,15436791927),(1007,8043618185731868467257),(1008,963872580207853600),(1009,15638143153),(1011,14362787959),(1012,15436529783),(1014,9664659489),(1015,1062978719843836079),(1019,8043744274978979127376),(1021,968374535870169230),(1022,35737282363430),(1024,545000433010802744),(1025,66527366414392),(1030,963836846080000032),(1031,968361891486441614),(1033,932341340871843994),(1036,292766965087731744),(1039,120410416455834),(1040,932356186829086879),(1041,120410080534685),(1042,102265050841121),(1043,113261912449102),(1045,117659958960192),(1049,117659958714422),(1051,932341891634380959),(1053,117658348347422),(1055,113260301770782),(1056,14430052505),(1057,10470228001),(1058,986391133402873998),(1059,15638077608),(1063,932341340804694166),(1065,12214788160),(1069,968388282987126926),(1070,128657491705979),(1077,8486340029205837258813),(1080,914297800673083418),(1082,968388282987135121),(1084,15503999119),(1088,4058499894839288782862),(1090,8486340030308973068315),(1092,15704899695),(1093,111611974123661),(1095,127007553347726),(1096,517946946456313882),(1097,62266395009586261450416160),(1098,968376734893449369),(1106,102816753819802),(1117,83567246254135),(1118,517972787932512298),(1119,1053944579064004651),(1127,463919145969901590),(1129,113810192195734),(1130,1058466322848465038),(1131,396364601467789343),(1133,463901001410535438),(1135,10604380193),(1143,10201276503),(1144,8523332624587973640208),(1147,118211460325521),(1149,121510666248348),(1154,96218677321870),(1155,7785332210516859183202),(1156,4353841476793455075353),(1159,6174662688),(1161,12215115830),(1171,7600842271569211555862),(1172,15435948096),(1173,972895730905194646),(1177,968389380955103382),(1178,14430126247),(1180,304564381902401096526481186848),(1181,936862535503962271),(1182,114363102478503),(1185,1058455326389821582),(1186,118211594494102),(1188,747680009636225049),(1190,70730203781850436070662176),(1195,13960339658),(1196,8634058125027579388063),(1206,113254932553775),(1209,129207314784410),(1212,62266542601553249636319264),(1213,553978492321464352),(1214,1058466322915647686),(1215,6715263390866586460175),(1216,63173938059685388611739663),(1217,553960348433203222),(1220,117655864999968),(1222,8634067138824709456076),(1223,11812593815),(1225,35738154819616),(1234,1040449725517127830),(1238,129207784661197),(1239,129207784562893),(1241,788217356233130129),(1242,8375664079363223412878),(1243,927828388952268815),(1245,986375740105891982),(1249,8670987648019868377263),(1250,119859250684024),(1252,986391685037899935),(1254,100063746310208),(1255,963800558974787610),(1259,15571149026),(1264,4464643547774251884569),(1266,544992186337976390),(1267,113811266068649),(1269,14497276114),(1274,4353683833214512390166),(1276,14362542169),(1277,64878904459323),(1278,972895729361543318),(1279,8633859946850014077069),(1281,13825089600),(1282,119856968712281),(1284,100616052662417),(1288,127008761307311),(1290,963870381184565280),(1291,96217939001497),(1292,1058466873409683661),(1295,87421443186721),(1296,56630687948874),(1299,128657491189824),(1300,10738720922),(1301,102815075917981),(1304,113810192195737),(1308,711652308370792478),(1310,968374535332282392),(1313,1053962171786838080),(1315,4464503914743112024095),(1329,995409330659524750),(1331,8043618185727237677083),(1333,127558852731055),(1342,12349530255),(1343,963870386419859479),(1346,972895730301067417),(1350,65892286822053728135725086),(1352,725166959234351120),(1354,698105774689484831),(1357,14430126223),(1361,15503999159),(1365,824258249557745814),(1366,127008761372855),(1368,113261912113209),(1373,130305953980587),(1377,127008023134391),(1378,1058448728716075162),(1384,127008761258150),(1387,127008761110687),(1388,66527366225945),(1390,1058442131310518414),(1391,127008090284191),(1392,5906227232),(1394,35737282363406),(1399,1053962173465026702),(1400,127008090284215),(1401,8634058125026035843231),(1404,292764215503224857),(1405,8670992143371077992590),(1406,14564376781),(1410,127005942538393),(1411,1058470170803519662),(1418,788217356501598353),(1420,127008761372879),(1421,495431696293117966),(1424,11031603344631304355874),(1427,972886933268275348),(1429,896281202939060246),(1430,1062970472500002995),(1433,129207314809039),(1436,127007553347729),(1437,113810125045910),(1438,118761685901495),(1441,130307833036971),(1448,120409073991837),(1449,127008761307319),(1450,127558852665527),(1457,113261912383542),(1459,12214255646),(1460,1058449279075868826),(1461,1058472916629209118),(1462,109413152407694),(1463,936862535235526815),(1469,1040428282691272873),(1470,11812593834),(1471,3837386685927263756335),(1476,837768498281513018),(1484,1058432781971808286),(1485,4353895519991332724758),(1489,101717040857255),(1492,129207784399021),(1496,12416606375),(1502,6174277649),(1504,1035945575864393792),(1508,129207784300717),(1510,10671562897),(1515,1053962723422486682),(1516,118209245339802),(1518,96768768680081),(1527,990912328639144093),(1531,127005875183673),(1532,129206173704365),(1533,118209782366383),(1535,7600878300365559554063),(1538,4353827965996922167366),(1539,35737886384160),(1549,127008760987814),(1553,8707921672960638042284),(1554,680093575471693855),(1555,101167352111263),(1557,127007485976746),(1562,124806650757288),(1564,26297051454946046162239519),(1565,113811266068646),(1574,1058448728514674833),(1579,113811198918822),(1581,126454441304094),(1584,8375664084311025746090),(1590,8486430115490425069607),(1591,4501298320399321505818),(1592,128658296397871),(1595,481917598943272974),(1596,6174736416),(1599,128655343706227),(1601,355810211233259542),(1606,1035927977906790439),(1610,806210858115325990),(1617,355810761995763743),(1622,128656685785135),(1626,463918595744325646),(1629,14563270688),(1630,117657945374752),(1633,14831706144),(1636,4058639516323945988113),(1637,15705358447),(1639,819740898450939932),(1643,3800470679781707800623),(1650,127008761110703),(1652,13825605713),(1655,842269349196734606),(1656,113255603765280),(1657,1040449725517127703),(1659,824254950418817166),(1660,6715006691184377847834),(1665,544971292731105312),(1668,62266395036612806949855264),(1669,1053962173397557326),(1671,927820692370874383),(1680,8043744286519219970071),(1681,35737886392351),(1684,8117382631936224346265),(1685,69519949783159397037760543),(1687,14026473504),(1692,128658095661223),(1693,120409073909919),(1695,927841584031473721),(1700,292766964349526048),(1701,126454441369630),(1707,119857237172288),(1708,102262836715584),(1711,126456051982451),(1716,1053955574985613390),(1717,36574359938862523666063391),(1718,1053944575439527979),(1719,119858982215770),(1720,128655343706232),(1721,1053944577990287390),(1722,128657491189880),(1724,1053968771272630374),(1725,1053944579600900150),(1726,7600896314764337471503),(1728,981886983952359454),(1729,102266796171322),(1730,117661569572942),(1734,981886983549706264),(1736,981886985562972214),(1739,102264782659642),(1745,8670987648569691291822),(1747,1053968769125146726),(1748,1040455773166624918),(1750,126456320417850),(1758,128658297176175),(1759,981897980947685454),(1760,968390482211307670),(1762,67078128672815),(1770,927820696128970767),(1771,9664077871),(1772,544971292731113504),(1774,981870490338172944),(1780,837748703783444496),(1782,837753101829955608),(1785,981886983012835344),(1792,927843783725760544),(1794,1035947773545898086),(1795,126456320352314),(1800,102262836756595),(1802,109409527980130),(1804,15436021871),(1805,544971292194111513),(1806,10604445729),(1807,102264782405665),(1817,119859250683968),(1819,113260301500449),(1820,120410617389210),(1821,126454441230369),(1822,981886983952359457),(1825,121510732693532),(1826,824246153520562329),(1828,128658296397888),(1834,10470162465),(1839,1053956124741918895),(1848,968370137823649937),(1852,118761685901471),(1853,837748699890663473),(1855,1058472920723611790),(1858,128655075237994),(1860,6862481561285260869664),(1863,126457662595150),(1865,6174670880),(1867,119857371365409),(1868,113259361976353),(1871,128653464518689),(1873,837756952133451792),(1875,50582837010463),(1876,10671570977),(1879,119311039037584),(1880,15436013632),(1881,15705161839),(1883,67078129041467),(1892,37177383831479907757850655),(1895,43985767317518),(1896,66526292598816),(1897,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x664047856113f5 0x92436f8707001e 0x50401582a300d2 0x237c70e841b001e) (w 0x1a60a8811d00d2 0x24c2648aad0cb1 0x154271806900aa 0xff4379408f80d2)) (q (w 0x22fc0258b1a82a3 0x23a0b1c0bf0e52 0x662124c0691d66 0x2c6410b42a389e2) (w 0xace28f875a8553 0x13240478a111111 0x2b0a047c24900d2 0xe24239424985ce))) (q (q (w 0x2b8421b84351d26 0x339425c82490332 0x125c0b181510776 0x23c01584510e52) (w 0x35c408e84b30e9e 0x12fa0a8c0690eb6 0x2b465e416385ce 0xd1c4478019076a)) (q (w 0xaec01d8ae48577 0x22fc69c8b550392 0x58c5a98e5f017e 0x12cc047802b02a2) (w 0x27aa0a8c069023a 0x263418e834901fa 0x1f9c66182e70dfe 0xac39484690e52)))) (q (q (q (w 0x35c408e84b3011e 0xfca07ec15100d2 0x35c30842bb81ba 0x25c63c83f308f6) (w 0x3141738433134a 0xb9c67982ba85c3 0x38e215dc0930fce 0xb9c4d280970d6a)) (q (w 0xbde17087e685c7 0x17e421b833307b9 0x38c27285530be6 0x664052860101ae) (w 0xaec33a82f705c6 0x1b7407e839d0566 0x12cc3798d7102a2 0x114426d811d0d56))) (q (q (w 0x3f6015808f00d2 0x35f4031c063017d 0x47417385bf0076 0xeec3f084670dc6) (w 0xac04780690dc6 0x23c124802a82a3 0x154c2a385308567 0x106423d80d708ea)) (q (w 0x6642b0843918f2 0x371215dcce50492 0x3b246b442e38ac2 0x2fc124819905c6) (w 0x23c034802b0576 0x5460aa815101fa 0x9ea124c6090ce1 0x841ac823d012e))))) (q (q (q (q (w 0x2940ac42bb86a2 0x158c14f82ba82b3 0x5641d042bb83c2 0xac15d81990fce) (w 0x3acc0a880fd011e 0x1584356415180d2 0xfca0acc1630332 0x5640154163830e)) (q (w 0x5de0bb87fc82b3 0x1a40ac8e5f1111 0x56607e808f02a2 0x61e3f3856303c1) (w 0x98e204826304a1 0x5640c380690449 0x89607e802b011e 0x2940b1c43902c5))) (q (q (w 0xb840cc82250577 0x3f40ac818702a2 0xae0aa802b011e 0x7c438382b304cd) (w 0x1bc03487030a56 0xaec0cc408f8056 0x5460f8809281fb 0xac047885300d2)) (q (w 0x1a401587030a3e 0x1aac10787288057 0x1964356408f8e9e 0x61e3dd80be82b3) (w 0x35c06e8e4308ed 0x99e01585ec844b 0xac159c663072d 0xd413342bb806a)))) (q (q (q (w 0xfd404b87ba84cf 0xb8e23c81990872 0x90c181803b058d 0x1de401a82e307ae) (w 0x99c70c81d301d6 0x24a121c02b0576 0xaee33182679c22 0x1b8c0618083017d)) (q (w 0x1b1c2cc80fe8107 0x24c01b865f0106 0x1ba415d86630dc6 0x1882041c02b0d32) (w 0x12240f980570296 0x24c01b836f08f6 0x20c6d183790a1a 0x90c08e8663098e))) (q (q (w 0xac33189fb0056 0x206416c80728107 0x8a421283d107fe 0x4640f9821d01ea) (w 0x2ccc02e84e10b42 0x14344d680d5167a 0x662039c4c706f2 0x1cc1eb83270ae6)) (q (w 0x386470387790b3e 0x47412180830ed2 0x332c2f840738056 0xac33180730107) (w 0x30e23c80be80e7 0x2fa06ace190575 0x356404940f59cbe 0xac331807301ff)))))) (q (q (q (q (q (w 0x90c01589288487 0x36b4049407380e6 0x164c39e42438056 0xac12180eb0e86) (w 0x124430886668577 0xb1e06e80d70cea 0x157c1738e391109 0xb1c04980d70fb2)) (q (w 0xac08e82bb0486 0x3a9c37142bb80e6 0x44c47b42c78046 0x1b8a089c57501c2) (w 0x37cc2ba890f0202 0x1664000814b0c82 0x1ba403982c70d8e 0x1764373845b0d32))) (q (q (w 0x271412382bb138a 0x52e15d86e708b6 0x2a6c28d82f300f1 0xcc1bd8575055a) (w 0x2b64148824b1b1a 0x2fc0d580b917f6 0x8c1b080e11d92 0x27142ec885d023a)) (q (w 0x1624039802b1c0a 0x1e421e8a6680f3 0x25ea03cc2bd138a 0x14542a542478fbe) (w 0x6641238023058f 0x52c2c482bd00f2 0xc2e440798576 0x2e413284c509fe)))) (q (q (q (w 0x38e432f80db01b2 0x35c22882e70916 0x3b4437140038d32 0x1bcc00181990046) (w 0xac03982bb00f2 0x36413786c681b3 0x1bcc37680030332 0xaec03c80730056)) (q (w 0x184451081988007 0x19d439483690922 0x37406b8757044a 0x8ac40c40d98046) (w 0xc3415282a70302 0x2b8438f869f08d6 0x36407180e7043e 0x1cc0158023057a))) (q (q (w 0x36600180790576 0x1ca206dcccf12f5 0xde4071c0a51736 0x16743ab8d710dba) (w 0x52e3e8821081cf 0x1b62112c439096d 0x39c1128379087a 0x11dc30883d30332)) (q (w 0x36406d84911c72 0xc2c380dd057a 0x47406b82bb00f2 0x21a001c0730056) (w 0x1e637183bb023a 0xcc188804f1cf5 0x7ac0d582950556 0x19040568079017e))))) (q (q (q (q (w 0x1bcc376802315b2 0xbac2cd40878dce 0x142c5ee85191712 0xb644e780e1083e) (w 0x8741178df3087a 0x1e43208311017e 0x1b1c42e86e70852 0x1e637686f3010e)) (q (w 0x1a6437480010c81 0x23ec24740018de6 0x65206cc20d0226 0x19ca06dc4df10b6) (w 0x36c1f0854904c6 0x1e2402b820d01b2 0x17146f981b910ba 0x1b9c00089cf00af))) (q (q (w 0x21c2cc80790d8e 0xac12180730006 0xa4412580328003 0x1e605c81ab17f6) (w 0x21e326808f017e 0xf841a2810107d5 0x21e04381a5167a 0x21e04387dd1d6d)) (q (w 0x21c047c7e90125 0x400180730056 0x2fc3268078810f 0x36e747804b01b3) (w 0xca06ec1270126 0x372070c1eb0356 0x37603980030056 0x6ac070824b0525)))) (q (q (q (w 0xac06e866681c3 0x21d206ec02b011e 0x9641da876d10e2 0x69418283d3017e) (w 0x1cf42af87d90172 0x92c55540e78abe 0xac07380928203 0x21e06e8003010e)) (q (w 0x23a06ec305017d 0x362043c02b010e 0x3660118dbf1d92 0x8c06c82c70331) (w 0x16cc13d40d98b12 0xae416d82dd045a 0x1a8c2ce843d0622 0x36fc02385890e72))) (q (q (w 0x36443ef8127138a 0xc000808701b2 0x28142bd404780e6 0x1f7c2c4859d00ae) (w 0x36470289c509e6 0x36402383f31a42 0xac00080870b12 0x49a000c00300e6)) (q (w 0xb9c0d287dd01b6 0x1cc01580930fba 0xac04780010006 0x15e10f8ae0808f) (w 0x21e01186f30dc6 0x109203cc09b00f1 0x210403b80d986ee 0x3b243d080b90f7a))))))) (q (q (q (q (q (q (w 0x8c1738079017e 0x1e620980e080ef 0x36e01d804b017e 0x14cc0c082dd1325) (w 0xa9415383f30142 0x1a7c03c80bf180e 0xec06d87290e3e 0x8c03b8199024e)) (q (w 0x15c6b84077810e 0xc03b80231ad2 0x15e0008073008e 0x1de57084330a01) (w 0x2bea03cc0d90419 0x25142188425002e 0x12c05f83f3012e 0xb9c13281270076))) (q (q (w 0xb601683f2810f 0xc1ce80870332 0x21e039800100ae 0x1b74394806d139d) (w 0x251403c864681b3 0xfcc04b80990c7a 0x1e617381e100da 0x66405880730059)) (q (w 0xc04380d900f2 0xb6039800100ae 0x13146bd8265139d 0x40238057005a) (w 0x6039802b0006 0x2fa001c04f017d 0xcdc0c6402d89c2 0x40158e06808f)))) (q (q (q (w 0x17461280e0809f 0x15e3b4877903a6 0xc1203cc52110d5 0x1de43b483f3012e) (w 0xc9c0cc408781d6 0xf5c70c859f010e 0x74c02780010056 0x1cc000804f00ae)) (q (w 0x1b4072404f8056 0x38643b48ccb00af 0x1cc027802b0002 0x83449581948003) (w 0x35c01d84e6809f 0x10fa043c6010952 0xac0008eb11c66 0x84403b819881b3))) (q (q (w 0x1c1c03986f71406 0x5ea06dc00101b2 0x6c67c40e1823e 0x137c53187050332) (w 0x139c33c80d701c2 0x36c08f811d06f2 0x6e06c800100e6 0x3ac400d8e4902a1)) (q (w 0x199a000c02b0002 0x38f4015801b801e 0x2039c001023a 0x200dc02b0036) (w 0x280c65a40d982aa 0x10e438088cf0242 0x3c37b81990e0e 0x10e40ba87b281b7))))) (q (q (q (q (w 0x36401580da81cb 0x137c33c40db8002 0x2040f8811f01c2 0x237c03980db0036) (w 0x24a406c8001023a 0xba000c02b01b2 0x8b4188401b8416 0x33dc0c7402b8536)) (q (w 0x6c42d7407395ba 0x36e12d812881b3 0x10ac21783df0679 0x39e3bf84e281c3) (w 0x3ae09485e30931 0x834070411385e2 0x48657e842681c3 0x106a0a8ca11017d))) (q (q (w 0x1eac03f41758922 0x306c265801d038a 0x5ee568887909d6 0x1ca20c0c56f08d1) (w 0x16b4099418d8a46 0x6e65b683b2834b 0xe920f5c4c10f6d 0x95c045417d82fa)) (q (w 0xa40cb827f04fa 0x22e65d842e8053 0xcdc106810f009d 0x26bc2ab804f832a) (w 0xfcc0148128821f 0x89615f83be8417 0xde40a2805f03cd 0x79e36d8ae0828b)))) (q (q (q (w 0x24ea115c0d10cd5 0x4961bc805f024a 0x1bca116c93b017d 0x191a121c64113c2) (w 0xf5204ec49b013a 0x8040d9424784a2 0x7660ec80be8367 0x2fa0eec1dd017d)) (q (w 0x17405f41ab8356 0x6be0d780be80bb 0x2fa0d0c1a1017d 0x85405f405980b2) (w 0x86610c80be842b 0x2fa10dc21b017d 0x8043bc41ad835a 0x17e02f80be84af))) (q (q (w 0x2fa119c233017d 0x80444442318462 0x98e41080be84b7 0x2fa13dc905017d) (w 0x804583427f936a 0xa961af80be8537 0x2fa153c959017d 0x2df405f42ab96f6)) (q (w 0xaee4e180be8573 0x2fa15ec773017d 0x2fec05f406580ca 0xb6e42780be858f) (w 0x2fa16ecc27017d 0x2dbc05f42e3931e 0xbc6100898085d7 0x2fa179cc61017d)))))) (q (q (q (q (q (w 0x80461142ff99ca 0xc1662b80be8607 0x2fa184c201124d 0x33bc05f4313989a) (w 0xc6e1008da2862b 0x2fa18ec4d7017d 0x8044ff4323897a 0xcde53580be8667)) (q (w 0x2fa19ccb69017d 0x20dc05f433d958a 0xd1640980be867f 0x2fa1a8c7ef017d) (w 0x39c405f43539792 0xa1e14380be86bf 0x2fa1b0cc2b017d 0x285c05f436d9366))) (q (q (w 0xdde4f380be86df 0x2fa013c027017d 0x9c405f437b8ab2 0xdf65ee80be84e3) (w 0x2fa1bfc943017d 0x1e2c05f42398472 0xe0e57980be8703 0xdaa1c3c463017d)) (q (w 0xe6405f436b8402 0xe3e61d80be8713 0x2fa0dac1b5017d 0x55c05f439797b2) (w 0x5fe0bf80be82af 0x2fa0a6c14d017d 0xfe405f412d825a 0x7be0f780be8733)))) (q (q (q (w 0x2fa12ac255017d 0xd6c05f439f962a 0xce01980be86b7 0x7520a2c145017d) (w 0x8040d241d58402 0x1ce03980be834b 0x2fa0dcc1b9017d 0x73c05f4201883e)) (q (w 0x2fe09280be839f 0x23ba092c00f0331 0x4f404b88cf014e 0x4940a08cb50076) (w 0x14843c8867c8747 0xea63bd8198874b 0x10cc21c85010d09 0xe940638d811002))) (q (q (w 0x153c3468693057e 0xe3a1d2c2730002 0x98c0a28075002e 0xde418d80bf045a) (w 0x1e4205fc4c7135e 0x51636f87011252 0x31a116c0350565 0x1e44484263857e)) (q (w 0x203c16d816901ae 0x14d40cc87810156 0x95c02f8263064e 0xe9415f822d0126) (w 0x1bb203cc29f006a 0x28c4029422d8b46 0x50411689fb03a6 0xd415f814500f2))))) (q (q (q (q (w 0x14e06a83a5017e 0x1e63b482bf01fd 0x17146f68bcd1bd1 0x31c01b88250852) (w 0x1e414f82bf0dda 0x1da41d282bf13f6 0x14c3b4826700a6 0x365c1214037857e)) (q (w 0x171431083a906be 0x9cc2cc86df057e 0xe9437686f309e6 0x5045188e1e80a7) (w 0xa0a029c3a500a6 0x1dec092407984e6 0x1b7c279805300f2 0x164a029c6ed0de6))) (q (q (w 0x2fe380837b1c66 0x15e2c980571c65 0x109400a82890061 0x1dbc1d98e55143e) (w 0x38cc1bc811f1046 0x49428786430126 0x2fc0cb80570282 0xafc38087071252)) (q (w 0x662018c3a5006e 0x14d419384331cf2 0x9bc7024057853e 0x24c15281990162) (w 0x2fe1d28031057e 0xafc05f859f00ad 0xf3202bc3a50062 0x50432480bf82ca)))) (q (q (q (w 0xc41d28057018f 0x15c681803080af 0x208c401866e81ab 0x200c70240ff86f2) (w 0x10e418c829f01fe 0x15c06a8125057e 0x166a02bc031074a 0x7cc225878d05ea)) (q (w 0x5c1f1821909be 0x6e4114842503b2 0x46433c88d51046 0x24c02f89c506f2) (w 0x38641d28037057e 0x24e42dd40d580ae 0x28c41e640ff844e 0x35407f814102ca))) (q (q (w 0x14c01880570eae 0x1332018c3a5057e 0x190c719821f179a 0xafc38084290126) (w 0x3a8c32040538ed2 0x15e3768ad90b8a 0xc3407782df0015 0x13cc14f83a9072e)) (q (w 0xdc03b810281ab 0x35401887230776 0xdc029829f00ae 0x37ca02bc3a50062) (w 0x36342e280a706da 0x24c02b8e050c2a 0x14c14f8769057e 0x14e1d280370062)))))))) (q (q (q (q (q (q (q (w 0x1c0450183a30ded 0xe940188053018e 0x26ec304867480a7 0x1c1c02c8077197a) (w 0x24c4e287290776 0xe9401b80310ed2 0x15e02986f3057e 0x26ec31b82c50ce9)) (q (w 0x15c45d8059179a 0x1da415f8093138a 0xc438386f3074a 0x1d5c1dd83a300a6) (w 0xc41d280530e52 0x38cc03b880c80a7 0xafc50186f70126 0x301c02940578ed2))) (q (q (w 0xc401b8057053e 0x1c045e0807080af 0x3814077813480e3 0x9bc0a081670cde) (w 0xe940b283cd044a 0x15c007812500e2 0xe9a02bc03100a6 0x1d5c37982731272)) (q (w 0x335a038c707044e 0x32d402480a302fa 0x32341dd8071024a 0x15c37987290eae) (w 0x13fc139803100a6 0x1ef40274031806e 0x5043248e1e806f 0x14e02c813a8093)))) (q (q (q (w 0x66202bc0870331 0x10e41ca4071952a 0x9ac01840c78d26 0x8bc1918de881ab) (w 0x16642a88311043a 0x1a411540ff8dbe 0x862081c5830062 0x6bc02c83370fc6)) (q (w 0x27ec07f411995be 0x1a406880d504e6 0x46408141358062 0x1a406880d501fe) (w 0x1bda081c2730062 0x63208cc7071da2 0x66408c8135064e 0x35413980ff0b06))) (q (q (w 0x40c018806901a2 0x34405e809281ab 0xc4034869501aa 0x12416586c2817b) (w 0x16ea024c0d5017a 0x12205ec0d10d2a 0x34437a407980f2 0x1e401880690092)) (q (w 0x2094292818a80f3 0x124018806901a2 0xb2c4fd40d580f2 0x12405e80d101aa) (w 0x12603c803100d2 0xc403cc4c30641 0xc6c15a40bd8092 0x66406881190986))))) (q (q (q (q (w 0x12403480bd0652 0x35605e8d030062 0x3fe3838c070179 0x16d405183750411) (w 0x2ac40ca8ad10322 0x27140ea811b135a 0x1d3c11380ff0126 0x35437987070d56)) (q (w 0x1a4194819901a2 0x12405e84c30a4a 0x4da051c2730062 0x18e414d801308e2) (w 0x47c0ca8ad10986 0x1a45b5811b135a 0xc426180bd0282 0x356051804904e6))) (q (q (w 0x3fe26181c913ad 0x1a406880d50569 0x35601880bd0a4a 0x2e8a081c1bd031d) (w 0x1bac08dc0d304d2 0x50403480d10322 0xc402480ff0146 0x194c123413584e6)) (q (w 0x306c0c281830606 0x12405e84c3026a 0x34a05ec2730062 0x71c05e8295014e) (w 0x2dac09080d502ca 0x28c007814100d2 0xc6018804901fe 0xd92024c0010cf9)))) (q (q (q (w 0x1a60188c7f0ad2 0x28e0188c7f0325 0x3acc05ec4c902a1 0x1a605180690062) (w 0x24a051c2270515 0x31fc03480d584b6 0xfa2034c5690062 0x124471c811507fe)) (q (w 0x4d60188324822b 0x131427982650751 0x35c436f80691b4e 0x9cc01886ef0faa) (w 0xd6404b82fa826f 0x1a60188d7100d2 0x1a4372826b1c01 0x9cc09a8599026e))) (q (q (w 0x3a22034c2731b06 0x1a636f8069044e 0x94209ac4010189 0x8424880ef1a52) (w 0x50401882730682 0x3a470f88250126 0x4942b78031082e 0xc41b2406980d2)) (q (w 0x1a32074c00101a2 0x43654137869a 0x1ccc077839e8277 0x1714319830d05be) (w 0x35cc14f8133180e 0x7c46b8858710ba 0x4034803101d2 0x4ec1358eb281d3)))))) (q (q (q (q (q (w 0x34401880d50062 0x222a06ac0e90002 0xe7c22e82510312 0x92424880ef1046) (w 0x217401080690b0e 0x9cc01881f1053e 0x161c6b981330146 0x406a81f11ae2)) (q (w 0xc6034803104e6 0x1e42034c21d0b51 0x4346867d18b6 0x244c05981868147) (w 0x19ea051c0310146 0x198c1b240d581ea 0x1a4c011859281d3 0xc433d86570d1a))) (q (q (w 0xc12051c0a30002 0x2cc0d5802d070e 0xb601880a31226 0x1ac2051c0311225) (w 0x15fc14a8a39015a 0x1a4c33f86951732 0xb400080310cf6 0x28c059828081eb)) (q (w 0x2f401680f500be 0x244c5b540bd805a 0x2f406a809f813e 0x3560188001005a) (w 0x35402f80630146 0x401680bd013e 0x58439b402d8062 0x2d9a016c031005a)))) (q (q (q (w 0x3712031c0010062 0x27e000867f1a96 0x27c05981430ccd 0x18c011802d04ae) (w 0x8c5cc8dc480c7 0x19fc018802d0cf6 0x1e5a04fc0010d26 0x1a4c27d83b51672)) (q (w 0x14ac33d80a38046 0x18c016809f0d1e 0x27e000867f0062 0x19ec01185bb0059) (w 0x27c007883b0062 0x1364031402d8002 0xc4489802c813f 0x2f42db802c817b))) (q (q (w 0x27e05e809f00c6 0x2d541a3805b03ed 0x2f45a980b31a72 0xb6031802d013e) (w 0xcd2031c7910e01 0x24a04fc05b016a 0x1a4c41f86951732 0x126205ec02d0002)) (q (w 0xeec0498d81043e 0x1a4c341883f1732 0x2f605e802d0002 0x35601880010cf5) (w 0x10cc195842f0331 0x2b843d680db012e 0x26dc37b867f0612 0x1a4a07aca03005a))))) (q (q (q (q (w 0x1bc031413389a2 0x3d40168eb300c7 0x2f406a802d0092 0x4e406181988093) (w 0x4cc06a8001005a 0x12400086830776 0x12601680bd18fe 0x2a1431e832b1519)) (q (w 0x10cc22182cd147a 0x66434983bb15c2 0x1a3c1dd86930422 0x2f402480d50d06) (w 0x18a024c001005a 0xc436f86c903da 0xc45b180e680c7 0x30c10b40bd805a))) (q (q (w 0x1b6c1b840d5817a 0x2f4061802d01aa 0x1da429181ce8187 0x18c01680c30b3e) (w 0x244c0244063817a 0x5b432140bd8062 0xec6878443027a 0x1bdc084870715c2)) (q (w 0x2dc01680630a4a 0x18a061c0bd0092 0x7c17e40d58b76 0x1494061822701aa) (w 0x2f402480b700c6 0x1242db80bc8187 0x25e2061c0c30cc6 0xb408c40d5805a)))) (q (q (q (w 0x3d6061819901cf 0x67c3d08bcd19d1 0x12401680630267 0x3d607a80c30332) (w 0x159c07a81e70b75 0x18e03180c30332 0xec0268dd705f9 0x92c019404d816e)) (q (w 0x2cc02c82dd0526 0x18c05e80490356 0x7846c883a68187 0xa5449940f58062) (w 0x38cc10f82e71002 0x3ac438380930e02 0x24ca09cc0b70a4a 0x4ee05b82e70662))) (q (q (w 0x27f20a1c5bb0185 0x12646038433052a 0x5160168dbf0776 0x37543fd816b01f1) (w 0x13ec3ab84dd0076 0x5140a18e8f0776 0x149409c82270276 0x12403180f5016e)) (q (w 0x285207ac02d0186 0xb401880f98fa2 0x2f346ea413981ea 0xbf424c843913f2) (w 0x4cc1dd82270166 0xb4061852501ce 0x12409c80f50332 0x1bdc1fd8ae081cf))))))) (q (q (q (q (q (q (w 0x364427d40f5805a 0xc43e881e10dba 0x352099c02d0a4a 0x1ca427d8ce902d6) (w 0xd64113802d0a4a 0x30c07a8133016e 0x35607380630092 0x17540ce81b7180d)) (q (w 0x16ec27d85711ada 0xd6419480d50776 0x3d41138133016e 0x149403180490062) (w 0x102c07384db0186 0xb450181fb01ab 0xb46b48dc481eb 0x4cc2618ad68267))) (q (q (w 0x12401680631b0a 0x4cc1dd87e08267 0x39c06a80f5017a 0x130c31241398186) (w 0x2a4406b8c6e8277 0x332401d813d027e 0x8446b6875b18ee 0x35c20a1c3bb044e)) (q (w 0x149409d81430422 0xeec024819900c6 0x35407a80bd0266 0x18e09c80c301ce) (w 0x18c05488ef15c1 0x39c02480bd0266 0x30c07a80d50332 0x1cc0f1808c8093)))) (q (q (q (w 0xc11c81ab04e2 0x1cdc056801d0a0e 0x392031c1410062 0x18c2dd80810b12) (w 0x49470e841b11be 0x19f4024800f1076 0x1a3401686830cee 0x2daa031c0010d26)) (q (w 0xb433e883f13f6 0x124007883b0bfa 0x18c0168001107e 0x40a08a088003) (w 0x18e01880490e6e 0x39142b080ef046d 0x395408887ed0a46 0x1cdc092802d1d32))) (q (q (w 0x18c00080310092 0x39545e688428003 0xc615b8000805b 0x2f0429f801f060d) (w 0x2b843b3890f0882 0x198437b86fd0d36 0x19fc38386c90836 0x2d441b48379011e)) (q (w 0x40ee84c70a26 0x13cc0f5821a8093 0x1c1c380811f0bde 0x77427f84510b92) (w 0x23c01880010fd2 0xf45e040498092 0x188c01d87c509ea 0x19437b8a0311be))))) (q (q (q (q (w 0x19fc0d583050626 0xf600081dd0092 0x4024cd3f069d 0x66400f860c80c7) (w 0x49a039c767065e 0x1cc0314081803e 0x144c1b483790126 0x131c5a8841b0fd2)) (q (w 0x18e000803d03ba 0x1b5c3ab829f069d 0x2d4420d806300e7 0x18e000803d03ba) (w 0x7741bc805d0371 0x4024808d8002 0x10cc2c581988093 0x2794570832b065e))) (q (q (w 0x1dc11a8198817b 0x405e86dd0d26 0x17bc260804900e6 0x11445a885c90836) (w 0x18c01e81dd09fe 0x1260188001011e 0xd3c0da829508fd 0x106c00084c706a6)) (q (w 0x12401e81dd16a2 0x93c17c403d8002 0x12401e862d0702 0x2343b4800103ba) (w 0x12666581fc807b 0x124471c8abb1659 0x3c41778ed30e8e 0x1d4c00040638002)))) (q (q (q (w 0x1de126800080e7 0x2046c2e90001 0x77400040bd83b6 0x35607880008187) (w 0x2072c0f30001 0x3b400040e7859e 0x3be168800081db 0x2078c2d50001)) (q (w 0xbbc00040f385a6 0x44616b800081eb 0x2099c24f0001 0xb24000413983ae) (w 0x50e17680008277 0x20a2c5550001 0x2724000416184fe 0x5ae15d800082cb))) (q (q (w 0x2032c0650001 0x2fbc0004187840a 0x6365a880008317 0x20c8c8a50001) (w 0x1184000419d88aa 0x6de30380008357 0x20dcc0310a51 0xbcc00041bd8c96)) (q (w 0x73e18a8000838f 0x20e9c6f10001 0x28ac00041d5863a 0x76644a800083af) (w 0x20edc72d0001 0xcf400041dd8672 0x79e69d800083c7 0x20f5c3510001)))))) (q (q (q (q (q (w 0xd3c00041ed8426 0x7ce143800083e3 0x20fbc74b0001 0x103400041fb8e8e) (w 0x8165d4800083fb 0x2109c74d0001 0x1d7c00042198eb2 0x8963b08000843f)) (q (w 0x2013c0270001 0x90400042298ee2 0x8b630c80008457 0x2117c37f0001) (w 0x1f0400042378712 0x21604280008473 0x20dac1b50001 0x5fc000415782ae))) (q (q (w 0x5360a6800082ff 0x2120c2610001 0x4b400042438e4e 0x91e1c28000825b) (w 0x20f7c1ef0001 0x184000424984aa 0x92e284800080c3 0x2126c8450001)) (q (w 0x8d400040418082 0x93e1808000846b 0xa2000c35b0001 0xc410540298062) (w 0x82e13d818e8063 0x122128c241030e 0x15142cd4049807a 0x124440f8e391686)))) (q (q (q (w 0x7ee06a80f503f6 0x95630b858f0c21 0xf4130c7e906c9 0x66c3b180ba84c7) (w 0x5cc18f833b0032 0x8cc0e081c30846 0xddc0d0881f04aa 0x840c780e700ba)) (q (w 0x13140fd82630456 0x2ee09c8049007a 0x66e1f780e70509 0x70667482110725) (w 0x1a4a0e1c23306f9 0x33a410886dd0382 0x23c115818f0386 0x66c0cc81391996))) (q (q (w 0xf426280490176 0x155c12e85008177 0x29fc1f985c68337 0x3abc06b81730236) (w 0xe2c1d88187039e 0x2400b80130416 0x24c115830500ba 0x332c0c6819b0d9e)) (q (w 0x2ec024803d098a 0x26c49a821a8013 0x4e05d804905ce 0x1a4c2a784391001) (w 0xb0c67840178d1a 0x534078843905b2 0x3e400b860101ae 0x98c00981990b3a))))) (q (q (q (q (w 0x632004c0090176 0x124004841b03f6 0xedc5eb4013807a 0x38dc06a8027065e) (w 0x49420d88df1c76 0x3c367803d0e6e 0x1a1a004c0130012 0x32f2009c08500ba)) (q (w 0x8200bc3bb057a 0x3a4024c0550266 0x4cc1f780168137 0x24262809b03ee) (w 0x15ac0924017807a 0x2402480171c76 0x1d5a004c03d1996 0x20cc21c869301c6))) (q (q (w 0x5e3f48199096e 0x7aa01ec8bd0eb5 0x26e26381dd0b2a 0x26c66587e90cd9) (w 0x1fa41df409b8012 0x35e413781988177 0x98424a8a270a3a 0x332c3f4834b0186)) (q (w 0x63a071c0090186 0x3c418281430342 0x2ec074c0e30482 0x35e46b581988177) (w 0x128c6ba8d0b0a3a 0x1fa400480bb092a 0x47a05dc0c301d2 0xb6402080030216)))) (q (q (q (w 0x125421e8a268217 0x3a43b4808f0216 0x3d420d82d9029a 0x26c05d80f10012) (w 0x2ee01080928137 0xf5c11a824f0331 0x2bba047c08f18b6 0xd9202ec30500ba)) (q (w 0x29fa047c7e9011e 0x150c06e859b019e 0x2ec40c782050a36 0x3dc07a80ef00ee) (w 0xec04b806503da 0x1a8406b812707e6 0x37603b820a819f 0x3a62a781f10cfd))) (q (q (w 0x23c01a80e3019e 0x2402e80090136 0x117c09b408f81c6 0xd439b81251d2e) (w 0x33e09681250872 0x32c10080dd01dd 0x32e20d88df01ea 0x33c065800900b9)) (q (w 0x17600480e3011e 0x1da43f480090cd9 0x151c077408f80ba 0x1940f6893503fa) (w 0x49c11a803b0332 0x32e0b580d70186 0x7f4226807701dd 0xec20a81ed0402))))))))) (q (q (q (q (q (q (q (q (w 0x35c06581270186 0x26c00480e902d6 0x273a047c08f00ba 0x24c24a84a30a3a) (w 0x35c3f48009011e 0x23e02e87690136 0x10e41978613004d 0x12cc71d8e3711be)) (q (w 0x1740478737024a 0x176263816a804f 0x5ac009c013004d 0x3da047c009098e) (w 0x30c04781db0496 0xd72047c0270012 0x26e34f871b0872 0x41c33180130245))) (q (q (w 0x4e0138009011e 0x4c09982c70471 0x9c004808f098a 0x39406180728013) (w 0xfc401e87568027 0x11d423d8073039a 0xb6c210800706d2 0x4c072819900be)) (q (w 0x1f74091800903de 0x240f7801300aa 0x5041a285e4804f 0x7bc0728013004e) (w 0x1d409e40138012 0x7b417581b50476 0xcfc02f81f9045e 0x131c06181eb00ba)))) (q (q (q (w 0x9c3ee8082804f 0x4e00481ef0026 0x1a2013c0590081 0xb6c1bd82e306de) (w 0x27e201ec00901ca 0x10607281ef06de 0x2f5c1e9836f0139 0x39401381ef0332)) (q (w 0x7bc020803d01f2 0x50402940278012 0x9e00480e5004e 0x4b401381ef0fed) (w 0xed406181b511a6 0x2402f822f05d6 0x2fe41c6859a807b 0x1dc2a18c350a36))) (q (q (w 0x1640f681fd01de 0x30c15c803d02d6 0xf601380130012 0xb6c26280e70c9d) (w 0xe0c15381ef002a 0x240098027007a 0x36f40f786668083 0x14e004803d0082)) (q (w 0x120c1de86a30111 0x2f341f88ddd0902 0x101c1b780ed0262 0x35d419784390bb6) (w 0x14c24a8d0b1af2 0x9c00981ef0332 0x4e004803d0082 0x5040eb86491085))))) (q (q (q (q (w 0x22009c0090026 0x291a004c013046e 0x63a009c199047a 0x672013c1390386) (w 0x2ea01ec2330462 0x9ac00440418926 0x14c759804080a7 0x3acc05d404183c6)) (q (w 0x35ba02ec05303c6 0x3a14413828507b2 0xf5425c805d0fce 0x10407981e30b22) (w 0x10608881cd00a6 0x30c26481510011 0x15402ec4930d22 0x4bc171405f8186))) (q (q (w 0x412034c3670692 0x1d667481991d66 0x9ac013806911be 0x4ec02f807703aa) (w 0x9e02080090186 0x6bc10a405f80e6 0x2401380f103ea 0xaac008812e80d3)) (q (w 0x1dc034818f04a2 0x9c004805f0082 0x10604b89f4804f 0x9c073802100b9) (w 0xec00c405d8186 0x17841f98097024e 0x6bc19b83490392 0x9c073802101ae)))) (q (q (q (w 0x31a02fc0090186 0x6643f383a10c02 0x39c01080d700be 0x17e02980c3004e) (w 0x24a034c0d50835 0x8402980898002 0x9c00787e701ce 0x9e061805d00be)) (q (w 0x14e01383610011 0xae4112812f0475 0x6bc10d801102ae 0x1a4202ec009004e) (w 0x124c013800906c2 0x1d202ec05d00aa 0x13b43f1879b00f2 0xae410d80030022))) (q (q (w 0x1740138053035e 0x1f8c06940538012 0x112c09784ed055e 0x34008800502a6) (w 0xae40d7821b0006 0x9c00480530282 0x7d40e38a7c8007 0x194061821501e2)) (q (w 0xc0d682ff0992 0x237c18840058012 0x140f98291052a 0x8540bf821d007a) (w 0x6b403784c90186 0x16004800305fe 0x6dc0c882190065 0xfcc41d400d835a)))))) (q (q (q (q (q (w 0xc7c1f380690126 0x8a4276825f09fa 0x35c10c821f0066 0x148c04b82c7001a) (w 0x4cc0a281b70092 0xbfc00284c303ee 0xe0048003035a 0x4fc0b08015025d)) (q (w 0x4e40c780590642 0x241cc80030012 0x1c16d40058006 0x8ac13685270112) (w 0x92403c807703aa 0x2400281850312 0x1600181ef0fce 0xc00481390731))) (q (q (w 0x39c00080ba801b 0x92403c839904d6 0x243f38005001a 0xc11b800303de) (w 0xa72001c3190003 0x5c00f83171636 0x143423a837907a6 0x25cc26385950b2e)) (q (w 0x357c0018257039a 0x94c07940058002 0x34240cc4005800a 0x95c002866c8013) (w 0xa002cd5f0002 0x1404140039abe 0x100c36640059abe 0xcac1dd85dc801b)))) (q (q (q (w 0x66404b820d085e 0x133c5bf84ab0c86 0x1bdc27980010d92 0x5668180008023) (w 0x546468ca30e51 0x160028072802b 0x5e0f48b210371 0x89c6a482d901e1)) (q (w 0xa5c13c40278002 0x3d408a4033847e 0x88c29c827c807b 0x1c7c34f80331bb2) (w 0x11402589b71562 0x1d5c68187008067 0x167c10440538002 0x348a02cc001032e))) (q (q (w 0x12c27386f71562 0x15401a80590076 0x1a9c33f40598002 0x14c000805900bb) (w 0x13540cc40598006 0x122418584df12fa 0x1c1c008837908ee 0x89c0008dd712e6)) (q (w 0x25b2008c00100a6 0x4401d804b09ce 0x4001803500aa 0x402c85fb00b2) (w 0x14e369801a8023 0x401d84e717fd 0x402986c880b3 0x89c36440538b3e))))) (q (q (q (q (w 0x4433d805900a6 0x4001803500aa 0x5d4123841a8023 0x140468003006a) (w 0x1c4002c0110282 0x1400180d70102 0x1ff400b89928023 0x301c14b82270056)) (q (w 0x1a3429781970cfe 0x400886770d12 0x2c436e401189fe 0x49c00f8bff0332) (w 0x4433d8003006a 0x17d400280d70002 0x1a6a001cd5f0002 0x3762002c17902ee))) (q (q (w 0x1bdc39480330406 0x77a008c04b0ad2 0x1b2200bc00104b6 0x43698697022e) (w 0x5c019c67b0057 0x1662dd800080a7 0x314151405f8ace 0x1b64295805317fe)) (q (w 0xc00080170292 0x14e02e8000802f 0x196070864512e5 0x742034cc070001) (w 0x42928069053e 0x194321406f80a6 0xd409480970132 0x429280530326)))) (q (q (q (w 0x1e0c001801700de 0x14c008806580a6 0x9140ae40118002 0x39fc01a85ca80df) (w 0x5c00080650076 0x2008c0110006 0x2ffc01540659906 0xae008867b0002)) (q (w 0x17a019c0110065 0xcc01d8e7f006a 0x52401580c50332 0xe00180170022) (w 0x460cc8cbb15e1 0x2e4578828f01b1 0xae0cc80178362 0x27e43838bf7180d))) (q (q (w 0x102c0008ae10872 0x1c7c292801a8067 0x1c6000896d0dee 0x260a031c0630319) (w 0x121c282846f0142 0x84424284830786 0x1c403ac045061e 0xcc38f869f0e52)) (q (w 0xac031800b0002 0x19a2005c0590006 0xc00585670022 0x4600b80028017) (w 0x83c394809b0e39 0x1432c803503fe 0x2c00881990232 0x25c07d40058002))))))) (q (q (q (q (q (q (w 0xeec6418ae10f5a 0x12c27c8c828017 0x69c05e818e8023 0xa3414981110322) (w 0x461138010802f 0x301c14a8b051471 0x400180050cfe 0xa540d58948800b)) (q (w 0x65442085bd0c86 0x1c1c05c869d07be 0xae00085250dee 0x89c019c0b905f9) (w 0x26b4102802b0002 0x131c2928035003e 0x24c0018001000a 0x1433180010a4a))) (q (q (w 0x26dc06d86f88057 0x3b4437c40598dee 0x3b3a038c6f70e0e 0x12c1dd83b906d2) (w 0x1de0008227098e 0x1c6c33280750035 0x1dc38f869f0e52 0x18c0008525044e)) (q (w 0xac0028071006a 0x196c00085250126 0xca00dc0050056 0x7e33f8227003e) (w 0x7c3428ed10d25 0x1a0c00085250006 0x1a342b285bb0036 0x1600d8001000a)))) (q (q (q (w 0x6e37b800b00b1 0x15429280110aed 0x1400080030036 0x6e30182fc8023) (w 0x1402a852502e1 0x6a002c0010022 0x12e44834011844e 0x8c6d48017134a)) (q (w 0x25c09380d7010a 0x5e00280030252 0x400b80110a99 0x13bc0ac40118006) (w 0x1400180110076 0x8c26482a88023 0x17b400180050022 0x4600180050046))) (q (q (w 0x96c002806f02bd 0x4400082570006 0x460018005010a 0xc33f80a30009) (w 0x5e00080110a4a 0x5c346852f0581 0x4400280230002 0x35401e40038006)) (q (w 0xc00781410836 0xc02f8124800b 0x11b2001c005006a 0x13408440058692) (w 0x4605b87fb0076 0xb200bcd571779 0x89c2d4401b81da 0x4fc05a8988803f))))) (q (q (q (q (w 0x8e501870700c2 0x29c09f803b040d 0x40118227003e 0x8e0018073039a) (w 0x2cec003858d0e81 0x124c00180010046 0x1c07282b0800f 0x4410b40078006)) (q (w 0xb640e681648023 0xd4011c993040e 0x44059813f0076 0x18459d83571bae) (w 0xc00080b3027e 0x142f64011800e 0x85c05980e5006a 0x440728007006a))) (q (q (w 0x1600085250006 0x504001801b1451 0x3343234003800a 0x301c2de400598da) (w 0x145c0008329000f 0x1a008c0031c3a 0x792003ce1d0a2e 0x8140c781a91656)) (q (w 0x27e400384c3037a 0x440cc8a7f0fce 0x1bda003c0030002 0x190c33f86c9099e) (w 0xc2618aa28023 0xae14a822c8037 0xac034402d8b7a 0x387401680030067)))) (q (q (q (w 0x35c109402d8006 0x46418127012e 0xb201ac00303ee 0xd2003c0070036) (w 0xc0fb80010096 0x301c18480008037 0x44000402d8002 0x1040f040119c3a)) (q (w 0x8428e8359047a 0x465685170126 0x19444940358006 0x4003803514fe) (w 0x96201ac0111c3a 0x413a86dd0fa2 0x387401a80011126 0xb9c36a40358022))) (q (q (w 0x32b403280971b82 0x1c01a84c50aae 0xf670e80010006 0x1c8c020c0990061) (w 0xc01e86470d9a 0x1fa401a8e1d0002 0x29fc032403d806a 0x12c00286cc8097)) (q (w 0xd401e8a7f0d9e 0x160088e1d0002 0x1431d8af90cf5 0x160008e1d0022) (w 0x1c00280490d21 0x387400d8004800f 0xc0e98d4a8023 0x1400380111076)))))) (q (q (q (q (q (w 0x1e0018328800b 0x4607280b50915 0x1c1c221800f19e1 0x3b475440358c86) (w 0x66408c803d9086 0x236a01ac005006a 0x113a025cdd71a1e 0x93409f864f01ce)) (q (w 0xc26188790a7a 0xd405f8068809b 0xac60340558a2e 0x15401980348057) (w 0x86409e40338006 0xcc0a080030166 0xc2002c00500aa 0x1b2438080990ada))) (q (q (w 0x7dc0ad867f0c86 0x140008003073a 0xe740fb8001003e 0x1c02019c003000a) (w 0xec201ac6c90082 0x1bea020c3af008e 0x1b244158909010e 0x664000867f0c86)) (q (w 0xc002839d03ee 0x63c1a380c0808f 0xc26181bd040a 0x400f804680ab) (w 0x14001839d03ee 0xf3c383401f8066 0x301c32186c90e02 0x3aa019c1990a2e)))) (q (q (q (w 0x19fc32186c90132 0x10cc1a1839d03ee 0x145c0008c07018a 0xc002839d03ee) (w 0x19fc01a8642808f 0xe740fb87e90002 0x46038003000a 0x141ce81f70a2e)) (q (w 0x1b2201ac0470006 0xe740fb867f0226 0x43420e8024808f 0x1b72012c00104b6) (w 0x94000863f1c36 0x29fc0cc89f9008e 0xd43f38517003e 0xc002839d03ee))) (q (q (w 0x7dc01a80010066 0x38740018005073a 0xce1da88f0803f 0xbda01ac11f09cd) (w 0x11e001839d03ee 0x7a02cc00300d9 0x72a02fc005013e 0x15402f8199095a)) (q (w 0x7c489811d01a2 0xc002839d03ee 0x211a02fc7070c86 0xd1c2ad81e5037e) (w 0x1a2032c0030fb6 0xc1ce81f70a2e 0x96c02f800500d3 0x7c002800100ca))))) (q (q (q (q (w 0xc072803480bf 0x39402d84e6806b 0xf3c04f819880b7 0xe740fb86c90e0e) (w 0x190c38080010006 0x1a4002805f003e 0x1600f803d000a 0x7e00180310001)) (q (w 0x40168c831561 0x260048000805b 0x34aa01ec0030a01 0x89c6918ab1053e) (w 0x15a004c0010012 0xa4300405780b2 0xa605280030002 0xf2c069807d02e5))) (q (q (w 0x1cd45688629038a 0x63c29e88790352 0x8144d681bd0072 0x130c00380ff0242) (w 0xe603180050006 0xf4106848d1431 0xf6002800305ce 0x1b5c5ff87d11969)) (q (w 0x2402e405f8d9a 0xe401e819900be 0x20cc69740098002 0x16402e805712ae) (w 0x26000800906f2 0xc12182a10459 0xb2004c009000a 0x1540018b6b014a)))) (q (q (q (w 0x15407c80070332 0x25c045402d800e 0x280c2ee832b0252 0x43a01cc9b70dee) (w 0x13cc00280390eee 0x95c0018701032e 0x29401840398002 0x1c1c38080390332)) (q (w 0x1fa400080030d92 0x89c00a4039805a 0x40188756802b 0x468180030fd2) (w 0x5600a80008063 0x73468182e50ead 0x25c00a80370d42 0xb400280030062))) (q (q (w 0x560008039044e 0x1d5c64680291101 0x340c00082270fd2 0xb412b80150332) (w 0x3200ac0010072 0x363698697044e 0x15d432e80df07e5 0xa60028003009e)) (q (w 0x20cc1f9845b18f1 0xec4bf87870052 0x1b4c34b80010d7e 0xc601780008053) (w 0xc401d82f10081 0xc00087bd006e 0x25c3698697000a 0xec40be8e148063)))))))) (q (q (q (q (q (q (w 0xed4017803b008a 0x66441980a10932 0x1d0400680290062 0x1b4c36886d70dba) (w 0xe411380150d2e 0x95c00484ff0006 0x17401687e90002 0xac33f40098002)) (q (w 0x400180090036 0x3540d4817a8013 0x106c46f8141000a 0x15400184c30012) (w 0x140c27b855a801b 0x3a5c0c0812b0656 0x6f471b8775001a 0x42618055040a))) (q (q (w 0x4940528003001e 0x2f04602400d8012 0x62c27383d31c6e 0x3c08f80d50922) (w 0x106c25981250872 0x16aa007c0090006 0x14bc00182990442 0x40cb84f30af6)) (q (w 0x12ba00ac56f0872 0x29446b832d08a6 0x54022856f0126 0x3a5c000852f0872) (w 0x1bf40068e3b001e 0x4942b784ff0d36 0x1cdc0aa80090966 0x9bc346400d8012)))) (q (q (q (w 0x12cc006867f16d6 0x2409287370006 0x3e0568004801b 0x51414681010205) (w 0x4cc12580bd001e 0x106c00680050006 0x1a9400040098012 0x3e0868000801b)) (q (w 0x24a00ac2770969 0x2c37b4029892a 0x3f4001800105c2 0xd62005c8530e0e) (w 0xae0028003015e 0x89c1888c391561 0x2a54211402d8002 0x223c1c586370792))) (q (q (w 0xd1c25d803b007e 0x2940168025053e 0x4001802b0332 0x209a012c00b0b3a) (w 0x94007804704ea 0x2e000825b0016 0x24000825b1485 0x209c0d18014804b)) (q (w 0x3c3f38275044e 0x140058025129a 0x2e004800104b6 0x52c10884f50065) (w 0x1b7400181e10332 0x2c00181e11066 0x140288066801f 0x1142be806a802b))))) (q (q (q (q (w 0x1f9c41981170076 0xf0430f80150332 0xed43e883c50786 0x3c24a86d109f6) (w 0x1a5c36986c90dba 0x24000825b0016 0x147400980208017 0xb9c006400f9aea)) (q (w 0x51c37b40138006 0xc17380050026 0x400684b08027 0x31c4001801305ce) (w 0x51c00580090002 0x36002800305ce 0x1fa40b1801f0ead 0x2c0068199014a))) (q (q (w 0x14b404885c0801b 0x45ff86cd18f2 0x20cc0cc800b0dae 0x4e006800303c2) (w 0xe4200ac6b5004d 0x60c03d807f02de 0x40d9893d0376 0x25200fc005003a)) (q (w 0xf8c2248b27031a 0xf92012c0050006 0x10941b981950a92 0x25c00c833b004a) (w 0x741b5801f002a 0xa541da861f00a2 0x4603849909ea 0x78441984c5000a)))) (q (q (q (w 0x2400580030456 0x164c009800d0d92 0x31c400686dd0dae 0x3600580090002) (w 0x240008c7106a9 0x4e006800b0fd2 0x31c4009800f0219 0x2c3f480090002)) (q (w 0x46388029001a 0x3400587e90012 0x3600d800b80a6 0x124000861d03ed) (w 0x74c41d400f8006 0x2c006800f1a96 0x632005c0090006 0x35424885790666))) (q (q (w 0x42c280f51d2e 0x237c0048e9f0836 0x40d280930016 0x49439b856f0012) (w 0x1584259400d8016 0x124049800b024a 0x400581a5001a 0x29c59d40098012)) (q (w 0x1c026400b81ca 0x932003c00900ca 0x145138061014e 0x2ac24f400d8012) (w 0x8a007c0050006 0xc42009c2270b3e 0x89c00980430a6e 0x79c0b68ce9033e)))))) (q (q (q (q (w 0x1c00680050002 0x2c004800f0332 0x1252007c009000a 0x340078001129a) (w 0xec011400d800e 0x4e5e68004801f 0x2c6200ac16903ad 0x344e64019826a)) (q (w 0x6e000800704b6 0x34436e87d109a1 0x2ac3de80190b76 0x47400280030002) (w 0x6c2e9800d0012 0x4003825b001a 0x2e0058004800f 0x5040eb8bcd1ca9))) (q (q (w 0x1e0048005000e 0x1c02006c0130011 0x18da009c6c90096 0x6633a87430736) (w 0x160468186bd0d99 0xc0ec80110032 0x1c0098009000a 0x3c12640118002)) (q (w 0x3e0028001014e 0x2400784450031 0x6640098dd704ae 0x1c00680010022) (w 0x4600a8004801f 0x5a007c009001e 0x4e0048623006a 0x301a00ac2110031)))) (q (q (q (w 0x66400a83c50a6e 0x44009809f00b6 0x240078001001a 0x1c042d387068023) (w 0x325424a4013944e 0xc640108d7506c6 0x44007800b0026 0x1c00080090fd2)) (q (w 0x32d407686ae8003 0x59c72a8e9919d2 0x504092814f001a 0x1c00480050002) (w 0x8e412184c48003 0x6c435d80c9150a 0xab40c78219043e 0x84c146810101ca))) (w 0x409980a9028a 0x280030012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h56 h67 h69 h95 h126 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1129,(R u98 Z2154 98),Z3769⟩,⟨Z405,Z1369,(R u48 Z2333 48),Z3967⟩,⟨Z698,(R u63 Z1568 63),(R Z2721 u181 181),(R Z4073 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u63 Z3136 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u67 Z175 67),(R u56 Z1186 56),Z2200,Z3902⟩,⟨Z525,Z1403,(R u63 Z2394 63),Z3995⟩,⟨Z729,(R u98 Z1737 98),(R u63 (R u56 Z2811 56) 63),Z4107⟩,⟨(R u67 Z949 67),(R Z1979 u167 167),(R u63 Z3239 63),(R u67 Z949 67)⟩⟩,⟨⟨Z309,Z1247,(R u48 Z2240 48),Z3924⟩,⟨Z572,(R Z1469 u157 157),Z2513,Z4029⟩,⟨Z777,(R u67 Z1782 67),Z2946,Z4130⟩,⟨(R u82 Z1007 82),(R u56 (R u48 Z2025 48) 56),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z350 u69 69),(R u82 Z1319 82),(R Z2297 u173 173),(R Z3946 u96 96)⟩,⟨Z628,Z1512,(R Z2616 u179 179),Z4051⟩,⟨Z794,(R u98 Z1839 98),(R u63 Z3024 63),Z794⟩,⟨(R (R Z1072 u69 69) u81 81),Z2093,Z3601,(R (R Z1072 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z1154 u151 151),Z2166,Z3849⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),(R u126 Z2361 126),Z3973⟩,⟨Z703,(R u63 Z1573 63),Z2736,Z4079⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R u63 Z3140 63),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u56 Z1192 56),(R Z2218 u111 111),Z3907⟩,⟨Z544,Z1413,(R u63 Z2401 63),Z4011⟩,⟨(R Z749 u143 143),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2820 63),(R Z4112 u124 124)⟩,⟨(R u67 Z953 67),Z1985,(R u63 Z3243 63),(R u67 Z953 67)⟩⟩,⟨⟨Z316,Z1262,(R (R Z2270 u112 112) u124 124),Z3929⟩,⟨Z610,Z1478,(R (R Z2539 u81 81) u97 97),(R Z4035 u96 96)⟩,⟨(R u48 Z781 48),(R u67 Z1792 67),(R (R Z2959 u123 123) u125 125),Z4144⟩,⟨(R u82 Z1012 82),Z2044,Z3489,(R u82 Z1012 82)⟩⟩,⟨⟨Z389,(R u82 Z1328 82),(R Z2302 u173 173),Z3951⟩,⟨Z633,(R u126 Z1533 126),(R (R Z2641 u119 119) u123 123),Z4057⟩,⟨Z804,Z1852,(R u63 Z3031 63),Z804⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3635,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1161,Z2180,Z3866⟩,⟨Z504,(R (R Z1392 u95 95) u123 123),(R u126 Z2365 126),Z3978⟩,⟨Z715,(R (R Z1631 u64 64) u160 160),(R (R Z2750 u119 119) u125 125),Z4088⟩,⟨Z917,(R u98 Z1938 98),(R u128 (R u126 Z3216 126) 128),Z917⟩⟩,⟨⟨Z287,Z1211,(R (R Z2222 u111 111) u123 123),Z3912⟩,⟨Z548,(R (R Z1443 u96 96) u124 124),(R (R (R u48 Z2458 48) u64 64) u176 176),(R Z4019 u96 96)⟩,⟨Z755,(R Z1768 u3 3),(R u63 Z2826 63),Z4118⟩,⟨(R u67 Z963 67),(R (R Z2009 u111 111) u119 119),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u67 Z963 67)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1282 u73 73) u81 81),Z2276,Z3935⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z4040⟩,⟨Z785,(R u34 Z1810 34),Z2965,(R Z4150 u124 124)⟩,⟨Z1032,(R (R Z2063 u112 112) u120 120),Z3498,Z1032⟩⟩,⟨⟨Z394,Z1337,Z2320,Z3956⟩,⟨Z654,(R u126 Z1545 126),Z2647,Z4062⟩,⟨(R (R Z826 u96 96) u112 112),Z1877,Z3042,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1108 82),(R u34 Z2119 34),Z3644,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1180 u95 95) u119 119),(R Z2193 u171 171),Z3896⟩,⟨Z518,Z1398,(R u63 (R u48 Z2385 48) 63),Z3985⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u126 Z2787 126),(R Z4099 u124 124)⟩,⟨(R Z938 u3 3),(R u98 Z1948 98),(R u126 Z3222 126),(R Z938 u3 3)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1233 u96 96) u120 120),(R u48 Z2229 48),Z3918⟩,⟨(R u67 Z558 67),Z1454,Z2488,Z4024⟩,⟨(R (R Z773 u95 95) u111 111),Z1778,Z2918,Z4125⟩,⟨(R u18 Z981 18),Z2018,Z3321,(R u18 Z981 18)⟩⟩,⟨⟨(R u67 Z343 67),(R u18 Z1299 18),Z2285,Z3941⟩,⟨Z619,Z1500,(R u98 (R u82 Z2587 82) 98),Z4045⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),(R u126 Z3010 126),Z4159⟩,⟨Z1053,Z2077,Z3524,Z1053⟩⟩,⟨⟨Z401,(R Z1363 u155 155),(R (R Z2328 u111 111) u125 125),Z3963⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1560 63),(R (R Z2694 u120 120) u124 124),(R Z4068 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z3094 u64 64) u188 188),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3706,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1135,(R u98 Z2157 98),Z3773⟩,⟨(R u1 Z411 1),Z1370,(R u48 Z2342 48),Z3969⟩,⟨Z700,(R u63 Z1569 63),(R Z2722 u181 181),(R Z4074 u96 96)⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R u63 Z3137 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u67 Z176 67),Z1187,Z2205,(R Z3903 u96 96)⟩,⟨Z528,Z1404,(R u63 Z2396 63),Z3997⟩,⟨Z736,(R u98 Z1739 98),(R u63 (R u56 Z2814 56) 63),Z4108⟩,⟨Z950,(R Z1982 u167 167),(R u63 Z3240 63),Z950⟩⟩,⟨⟨Z310,Z1248,(R u48 Z2242 48),(R Z3925 u96 96)⟩,⟨(R Z588 u140 140),(R Z1470 u157 157),Z2525,Z4031⟩,⟨Z778,Z1789,Z2947,(R Z4131 u124 124)⟩,⟨(R u82 Z1008 82),(R u56 (R u48 Z2028 48) 56),Z3328,(R u82 Z1008 82)⟩⟩,⟨⟨Z353,(R u82 Z1322 82),(R Z2298 u173 173),Z3947⟩,⟨Z630,Z1514,(R Z2619 u179 179),Z4053⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),(R u63 Z3025 63),(R u48 Z795 48)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2096,Z3613,(R (R Z1074 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1155 u151 151),Z2170,Z3854⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2362,Z3974⟩,⟨Z704,(R (R Z1628 u64 64) u160 160),Z2745,Z4081⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R Z3149 u62 62),(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u56 Z1197 56),(R (R Z2219 u111 111) u123 123),Z3908⟩,⟨Z545,Z1423,(R u63 Z2402 63),(R Z4013 u124 124)⟩,⟨(R Z750 u143 143),Z1746,(R u63 Z2821 63),Z4114⟩,⟨(R u67 Z960 67),(R (R Z2005 u111 111) u119 119),(R u63 Z3244 63),(R u67 Z960 67)⟩⟩,⟨⟨Z320,Z1265,(R (R Z2272 u112 112) u124 124),Z3930⟩,⟨Z612,Z1479,Z2541,Z4036⟩,⟨Z782,Z1799,(R (R Z2960 u123 123) u125 125),Z4147⟩,⟨Z1021,(R (R Z2058 u112 112) u120 120),Z3493,Z1021⟩⟩,⟨⟨Z391,(R u82 Z1329 82),Z2307,Z3953⟩,⟨Z634,Z1534,(R (R Z2642 u119 119) u123 123),Z4058⟩,⟨Z805,Z1854,(R u63 Z3035 63),Z805⟩,⟨(R u18 Z1093 18),(R (R Z2115 u73 73) u97 97),Z3639,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1176 u95 95),Z2185,Z3868⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),(R Z3979 u124 124)⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4091⟩,⟨Z922,(R u98 Z1942 98),(R u128 (R u126 Z3217 126) 128),Z922⟩⟩,⟨⟨Z288,Z1214,Z2223,Z3913⟩,⟨(R u67 Z555 67),(R (R Z1445 u96 96) u124 124),(R (R (R u48 Z2459 48) u64 64) u176 176),Z4020⟩,⟨Z761,(R Z1769 u3 3),(R u56 Z2865 56),Z4119⟩,⟨(R Z965 u81 81),(R (R Z2010 u111 111) u119 119),Z3317,(R Z965 u81 81)⟩⟩,⟨⟨Z334,(R (R Z1285 u73 73) u81 81),Z2282,Z3937⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z4042⟩,⟨(R u48 Z786 48),(R u34 Z1812 34),(R Z2990 u62 62),Z4153⟩,⟨Z1038,Z2064,Z3500,Z1038⟩⟩,⟨⟨Z395,Z1341,(R (R Z2323 u111 111) u125 125),Z3958⟩,⟨Z660,(R u126 Z1546 126),(R u56 Z2652 56),(R Z4063 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),Z1880,Z3081,(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3651,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z1181 u95 95) u119 119),(R Z2195 u171 171),Z3897⟩,⟨Z519,Z1399,(R u63 (R u48 Z2388 48) 63),(R Z3987 u96 96)⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R u126 Z2788 126),Z4103⟩,⟨(R Z940 u3 3),Z1955,(R u126 (R Z3228 u125 125) 126),(R Z940 u3 3)⟩⟩,⟨⟨Z300,(R (R Z1234 u96 96) u120 120),(R u48 Z2230 48),Z3919⟩,⟨(R Z561 u73 73),Z1456,Z2499,Z4026⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1779 67),(R Z2933 u185 185),Z4126⟩,⟨(R u82 Z997 82),(R u56 (R u48 Z2019 48) 56),Z3322,(R u82 Z997 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u18 Z1303 18),Z2286,Z3943⟩,⟨Z620,Z1501,Z2594,Z4047⟩,⟨Z791,(R u98 Z1829 98),(R Z3015 u124 124),(R Z4160 u124 124)⟩,⟨Z1058,Z2088,Z3525,Z1058⟩⟩,⟨⟨Z402,(R Z1364 u155 155),Z2329,Z3964⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1562 63),(R (R Z2695 u120 120) u124 124),(R Z4069 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u69 69) u97 97),(R (R Z3096 u64 64) u188 188),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3745,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1151 u151 151),(R u98 Z2158 98),Z3774⟩,⟨(R u1 Z417 1),Z1375,(R u48 Z2344 48),Z3970⟩,⟨Z701,(R u63 Z1571 63),(R Z2726 u181 181),(R Z4076 u96 96)⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u63 Z3138 63),(R u82 Z907 82)⟩⟩,⟨⟨Z184,Z1190,Z2211,Z3904⟩,⟨Z531,Z1407,(R u63 Z2398 63),Z4002⟩,⟨(R Z747 u143 143),(R u98 Z1740 98),(R u63 (R u56 Z2815 56) 63),Z4109⟩,⟨(R u67 Z951 67),(R Z1983 u167 167),(R u63 Z3241 63),(R u67 Z951 67)⟩⟩,⟨⟨Z314,Z1259,Z2253,Z3926⟩,⟨(R Z590 u140 140),(R Z1471 u157 157),(R (R Z2537 u81 81) u97 97),(R Z4032 u124 124)⟩,⟨Z779,(R u67 Z1790 67),Z2948,Z4142⟩,⟨(R u82 Z1009 82),(R u56 (R u48 Z2031 48) 56),Z3352,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z379 u136 136),(R u82 Z1323 82),(R Z2299 u173 173),Z3949⟩,⟨Z631,(R Z1525 u62 62),(R Z2620 u179 179),Z4054⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),(R u63 Z3029 63),(R u48 Z796 48)⟩,⟨Z1076,Z2102,Z3632,Z1076⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1156,Z2174,Z3857⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),(R u126 Z2363 126),Z3975⟩,⟨Z705,(R (R Z1629 u64 64) u160 160),(R (R Z2747 u119 119) u125 125),Z4083⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u128 (R u126 Z3214 126) 128),(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u56 Z1200 56),(R Z2220 u123 123),Z3910⟩,⟨(R u67 Z546 67),Z1428,(R u48 Z2446 48),Z4017⟩,⟨Z751,Z1754,(R u63 Z2823 63),Z4116⟩,⟨Z961,(R Z2006 u111 111),(R u63 Z3245 63),Z961⟩⟩,⟨⟨(R u67 Z331 67),Z1268,(R (R Z2274 u112 112) u124 124),Z3933⟩,⟨Z613,Z1481,(R u34 (R u18 Z2551 18) 34),Z4038⟩,⟨Z783,(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4148⟩,⟨Z1023,(R (R Z2061 u112 112) u120 120),Z3495,Z1023⟩⟩,⟨⟨Z392,(R u82 Z1332 82),Z2309,Z3954⟩,⟨Z647,(R u126 Z1535 126),(R (R Z2645 u119 119) u123 123),Z4059⟩,⟨Z808,Z1866,(R u63 Z3036 63),Z808⟩,⟨(R u82 Z1103 82),(R (R Z2116 u73 73) u97 97),Z3641,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1177 u95 95) u119 119),Z2190,Z3869⟩,⟨(R (R Z510 u66 66) u73 73),Z1394,(R u126 Z2375 126),Z3981⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2753,Z4093⟩,⟨Z924,(R u98 Z1943 98),(R u128 (R u126 Z3218 126) 128),Z924⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1230 u96 96) u120 120),(R u48 Z2224 48),Z3915⟩,⟨(R u67 Z556 67),(R (R Z1446 u96 96) u124 124),(R (R (R u48 Z2460 48) u64 64) u176 176),Z4022⟩,⟨(R Z771 u95 95),(R Z1770 u3 3),(R u56 Z2869 56),Z4121⟩,⟨Z970,Z2011,Z3318,Z970⟩⟩,⟨⟨Z335,(R (R Z1286 u73 73) u81 81),Z2283,(R Z3938 u124 124)⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4043⟩,⟨(R u48 Z787 48),(R u98 Z1826 98),(R u126 Z2997 126),Z4155⟩,⟨Z1048,Z2065,Z3506,Z1048⟩⟩,⟨⟨Z399,Z1350,(R (R Z2325 u111 111) u125 125),(R Z3959 u124 124)⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1547 u96 96),(R u56 Z2664 56),(R Z4065 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),Z1881,(R (R Z3092 u64 64) u188 188),(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3670,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1182,(R Z2196 u171 171),Z3900⟩,⟨Z522,Z1400,(R u63 (R u48 Z2390 48) 63),Z3989⟩,⟨Z724,(R u98 Z1735 98),(R Z2802 u120 120),Z4104⟩,⟨(R Z941 u3 3),Z1958,(R u63 Z3237 63),(R Z941 u3 3)⟩⟩,⟨⟨Z302,Z1235,Z2233,Z3922⟩,⟨Z565,Z1457,Z2511,Z4027⟩,⟨(R (R Z775 u95 95) u111 111),Z1780,(R Z2934 u185 185),Z4127⟩,⟨(R u82 Z998 82),(R u48 Z2020 48),Z3324,(R u82 Z998 82)⟩⟩,⟨⟨(R u67 Z345 67),(R u18 Z1306 18),Z2295,Z3944⟩,⟨Z621,Z1502,Z2614,(R Z4048 u124 124)⟩,⟨(R u48 Z792 48),(R u98 Z1836 98),(R u63 Z3019 63),(R Z4165 u124 124)⟩,⟨Z1064,Z2089,Z3559,Z1064⟩⟩,⟨⟨Z403,(R Z1366 u155 155),(R u48 Z2330 48),Z3965⟩,⟨Z671,(R u63 Z1563 63),(R (R Z2699 u120 120) u124 124),(R Z4071 u96 96)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u69 69) u97 97),(R (R Z3097 u64 64) u188 188),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3756,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1153 u151 151),(R u98 Z2160 98),Z3848⟩,⟨(R u1 Z420 1),Z1381,(R Z2354 u62 62),Z3971⟩,⟨Z702,(R u63 Z1572 63),Z2732,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R u63 Z3139 63),(R u82 Z909 82)⟩⟩,⟨⟨Z185,(R u56 Z1191 56),(R (R Z2217 u111 111) u123 123),Z3906⟩,⟨(R u67 Z543 67),Z1412,(R u63 Z2399 63),Z4007⟩,⟨(R Z748 u143 143),(R u98 Z1742 98),(R u63 Z2817 63),Z4111⟩,⟨Z952,(R Z1984 u167 167),(R u63 Z3242 63),Z952⟩⟩,⟨⟨Z315,Z1260,Z2258,Z3928⟩,⟨Z607,(R Z1473 u157 157),(R (R Z2538 u81 81) u97 97),Z4034⟩,⟨Z780,(R u67 Z1791 67),Z2958,Z4143⟩,⟨(R u82 Z1011 82),Z2041,Z3488,(R u82 Z1011 82)⟩⟩,⟨⟨Z381,(R u82 Z1325 82),(R Z2300 u173 173),Z3950⟩,⟨Z632,Z1532,Z2623,Z4055⟩,⟨(R u48 Z797 48),Z1850,(R u63 Z3030 63),(R u48 Z797 48)⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3633,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1158,Z2179,Z3865⟩,⟨Z498,(R Z1391 u123 123),Z2364,Z3976⟩,⟨Z706,(R (R Z1630 u64 64) u160 160),(R (R Z2748 u119 119) u125 125),Z4087⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1937 98),(R u128 (R u126 Z3215 126) 128),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u56 Z1202 56),(R (R Z2221 u111 111) u123 123),Z3911⟩,⟨(R u67 Z547 67),(R (R Z1442 u96 96) u124 124),(R (R (R u48 Z2456 48) u64 64) u176 176),Z4018⟩,⟨Z752,Z1763,(R u63 Z2824 63),Z4117⟩,⟨(R u67 Z962 67),(R (R Z2008 u111 111) u119 119),(R u63 Z3246 63),(R u67 Z962 67)⟩⟩,⟨⟨(R u67 Z332 67),Z1274,(R (R Z2275 u112 112) u124 124),Z3934⟩,⟨Z614,Z1490,(R u34 (R u18 Z2557 18) 34),Z4039⟩,⟨(R u48 Z784 48),(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),(R Z4149 u124 124)⟩,⟨Z1025,(R (R Z2062 u112 112) u120 120),Z3496,Z1025⟩⟩,⟨⟨Z393,(R u82 Z1334 82),Z2311,Z3955⟩,⟨Z648,(R u126 Z1536 126),(R (R Z2646 u119 119) u123 123),Z4060⟩,⟨Z814,Z1867,(R u63 Z3037 63),Z814⟩,⟨(R u82 Z1107 82),Z2117,Z3642,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1179 u95 95) u119 119),(R Z2191 u171 171),Z3895⟩,⟨Z512,Z1395,(R Z2377 u112 112),Z3983⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u56 Z2757 56),Z4097⟩,⟨Z935,(R u98 Z1944 98),(R u128 (R u126 Z3219 126) 128),Z935⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1232 u96 96) u120 120),(R u48 Z2228 48),(R Z3916 u124 124)⟩,⟨Z557,Z1447,(R (R (R u48 Z2461 48) u64 64) u176 176),Z4023⟩,⟨(R Z772 u111 111),Z1777,Z2912,(R Z4122 u124 124)⟩,⟨(R u18 Z972 18),(R u48 Z2013 48),Z3320,(R u18 Z972 18)⟩⟩,⟨⟨Z336,(R u18 Z1290 18),Z2284,Z3940⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4044⟩,⟨Z789,(R u98 Z1827 98),(R u126 Z2998 126),(R Z4156 u124 124)⟩,⟨Z1051,Z2076,Z3517,Z1051⟩⟩,⟨⟨Z400,Z1351,(R (R Z2326 u111 111) u125 125),Z3961⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 Z1557 63),Z2683,(R Z4067 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R (R Z3093 u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),Z3697,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1184,Z2198,Z3901⟩,⟨Z524,Z1401,(R u63 (R u48 Z2392 48) 63),Z3993⟩,⟨Z725,(R u98 Z1736 98),(R u63 (R u56 Z2808 56) 63),Z4106⟩,⟨Z948,Z1965,(R u63 Z3238 63),Z948⟩⟩,⟨⟨Z308,Z1239,(R u48 Z2235 48),Z3923⟩,⟨Z571,Z1467,Z2512,Z4028⟩,⟨(R (R Z776 u95 95) u111 111),(R u67 Z1781 67),(R Z2938 u185 185),Z4128⟩,⟨(R u82 Z1000 82),(R u56 Z2021 56),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨Z346,(R u82 Z1316 82),Z2296,Z3945⟩,⟨Z622,Z1503,(R Z2615 u179 179),(R Z4050 u96 96)⟩,⟨(R u48 Z793 48),(R u98 Z1837 98),(R u63 Z3023 63),(R u48 Z793 48)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2091,Z3560,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z404,(R Z1367 u155 155),(R u48 Z2331 48),(R Z3966 u96 96)⟩,⟨Z681,(R u63 Z1566 63),Z2700,(R Z4072 u96 96)⟩,⟨(R u18 Z890 18),(R (R Z1903 u69 69) u97 97),(R u63 Z3135 63),(R u18 Z890 18)⟩,⟨Z1126,(R u98 Z2152 98),Z3765,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
