import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704809578) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 15638143177) (lf 139104127639725)) (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 133605092925651) (lf 1711436585662906428)) (node (lf 86321931657363) (lf 132504104607917) (lf 9150562459341049888920) (lf 3162443)) (node (lf 8043618172539944263826) (lf 68723839311917) (lf 1585320401323098144) (lf 128652524994576))) (node (node (node (lf 4764917767) (lf 14630469686) (lf 4764917767) (lf 4764917767)) (lf 123708011454617) (lf 1053962173196812426) (lf 1657386792259289136)) (node (node (lf 87420906365063) (lf 138553095848026) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 16443416787) (lf 3482023)) (node (lf 118208171548823) (lf 1089970077883973778) (lf 999920078253867210) (lf 3318163)) (node (lf 121506572181645) (lf 139100905971869) (lf 893029) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 12483084346) (lf 110511187370119) (lf 110511187370119)) (lf 1384611) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 114908697059465) (lf 15704342630) (lf 114908697059465) (lf 114908697059465)) (lf 8707709976289488486540) (lf 999917878962176198) (lf 3522847)) (node (lf 14563877013) (lf 12953493657) (lf 105181121517887267174711324) (lf 3457393)) (node (lf 122606352326811) (lf 1630403) (lf 132506789159081) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 95668787273890) (lf 123709085556881) (lf 991287)) (node (lf 5570256915) (lf 35737416622125) (lf 123709622509781) (lf 3506491)) (node (lf 102815008792731) (lf 103916399648939) (lf 139103053652125) (lf 85771570872336)) (node (lf 53328528793625) (lf 6912925767) (lf 131407411962027) (lf 131951999451166)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 1663051) (lf 132507057627309)) (node (node (lf 1171471) (lf 14362132566) (lf 1171471) (lf 1171471)) (lf 102816082665643) (lf 120410953375891) (lf 139104597410012)) (node (lf 954862087519248530) (lf 132503030800529) (lf 51133398212635) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 123710025212121) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 835638) (lf 13355786375) (lf 13355786375)) (lf 8265006124671624773776) (lf 5436448781) (lf 1085498367919390896)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 14564368533) (lf 3195149)) (node (lf 711652314142883974) (lf 1482931) (lf 999919527894007962) (lf 3490145)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 1941733) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 1482921) (lf 183623811121166) (lf 136905641320629)) (node (node (lf 114910844559501) (lf 16912449638) (lf 114910844559501) (lf 114910844559501)) (lf 1360113478899417102) (lf 999917878962077846) (lf 3309861)) (node (lf 7969714099905612644488) (lf 16711688361) (lf 123709890977949) (lf 3309941)) (node (lf 8191075032088930599054) (lf 11953940565911115726914) (lf 1925227) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 7046766631) (lf 132505178546321) (lf 843863)) (node (lf 12013707411) (lf 62125695688721) (lf 136904298930391) (lf 3408193)) (node (lf 102814874558603) (lf 103366643826858) (lf 9298167940976811278492) (lf 95667175669776)) (node (lf 18143888220177) (lf 1646665) (lf 1062978719843958954) (lf 1335350)))) (node (node (node (node (lf 1597579) (lf 123156980039726) (lf 1597579) (lf 1597579)) (lf 88521223381137) (lf 58829979607051) (lf 16175194347)) (node (node (lf 3154255887) (lf 138552827412566) (lf 3154255887) (lf 3154255887)) (lf 129205167038635) (lf 8929206032956583854226) (lf 1958111)) (node (lf 47830836387863) (lf 8855234388183685070992) (lf 1558295504352788506) (lf 3211609)) (node (lf 86322065875085) (lf 103916399599773) (lf 1013431976714764448) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 16643981366) (lf 11208417415) (lf 11208417415)) (lf 352291) (lf 15906480331) (lf 134706483716307)) (node (node (lf 783713206245908614) (lf 1876070) (lf 783713206245908614) (lf 783713206245908614)) (lf 11611234445) (lf 1761367) (lf 3522833)) (node (lf 84122774184073) (lf 1548469) (lf 68725987057755) (lf 3359083)) (node (lf 1302559) (lf 1441187618913386528) (lf 6913024071) (lf 13087506460))) (node (node (node (lf 900812294652559497) (lf 119859653066816) (lf 900812294652559497) (lf 900812294652559497)) (lf 1876149) (lf 6510223433) (lf 139104933028021)) (node (node (lf 7674638247921714299016) (lf 136355548954736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131403519221903) (lf 53332287348809) (lf 3359023)) (node (lf 50029725442067) (lf 136352328220840) (lf 121510733389981) (lf 3375485)) (node (lf 999886538786652302) (lf 1679561) (lf 1630361895557480490) (lf 10603749406))) (node (node (node (lf 1155085) (lf 1597542) (lf 1155085) (lf 1155085)) (lf 1450153) (lf 1080978823225868432) (lf 8121131097)) (node (lf 14161207443) (lf 132503030849709) (lf 136903762043033) (lf 3547567)) (node (lf 120407194820755) (lf 1548349) (lf 15101321431) (lf 9664225296)) (node (lf 53328528777233) (lf 5973352521) (lf 68726792478797) (lf 12886237248)))) (node (node (node (node (lf 1105927) (lf 12885426230) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 129207314768011) (lf 1974385)) (node (node (lf 3154239495) (lf 14630568026) (lf 3154239495) (lf 3154239495)) (lf 129204361715851) (lf 7852466261) (lf 3227907)) (node (lf 47832447049751) (lf 133603213615283) (lf 121510733439131) (lf 3473755)) (node (lf 121508719730843) (lf 139101174472885) (lf 1859683) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (lf 1466531) (lf 14027432077) (lf 134156727894226)) (node (node (lf 82209907429036952849072136) (lf 16241279077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906250925) (lf 122610110881991) (lf 3359007)) (node (lf 10805780629) (lf 16443220149) (lf 68725718605853) (lf 3309933)) (node (lf 1288047087694561294) (lf 106115489988768) (lf 66528037642343) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 12885737536) (lf 2885902347) (lf 2885902347)) (lf 56628540203047) (lf 62128917192781) (lf 9298276040562678857908)) (node (lf 1204243) (lf 1071953480082866318) (lf 66526963769417) (lf 3522863)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 139103322218701) (lf 3506557)) (node (lf 35736342749213) (lf 1876173) (lf 130307900334283) (lf 123155906297886))) (node (node (node (lf 9887797121271134789642) (lf 16107724912) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1908905) (lf 63228026216531) (lf 136905574121688)) (node (lf 7748434236364146507923) (lf 106114751783057) (lf 136904298930377) (lf 3260741)) (node (lf 120409073868947) (lf 68723570860077) (lf 14967038111) (lf 123154966773776)) (node (lf 53330676293657) (lf 13490512009) (lf 139104396091627) (lf 14631067738))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954589) (lf 14564270217) (lf 130307900154029)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 58827831894059) (lf 118211795902611) (lf 1711436585126035516)) (node (lf 99516339658901) (lf 132503030833297) (lf 9150593986187708924056) (lf 3359055)) (node (lf 8043618172539944263818) (lf 68723839311901) (lf 1585320401323032608) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 15033172022) (lf 9597689991) (lf 9597689991)) (lf 123708011454609) (lf 1679437) (lf 132507057856721)) (node (node (lf 96216999387271) (lf 15369764960) (lf 96216999387271) (lf 96216999387271)) (lf 1417261) (lf 14295916693) (lf 3514795)) (node (lf 118207768879239) (lf 1482805) (lf 999920078253867162) (lf 3375457)) (node (lf 121508719730837) (lf 139100905906333) (lf 958565) (lf 136349643374616))) (node (node (node (lf 110512261111943) (lf 128655343566906) (lf 110512261111943) (lf 110512261111943)) (lf 1417379) (lf 5436432399) (lf 112434528969722038816768052)) (node (node (lf 114909770817679) (lf 16107044966) (lf 114909770817679) (lf 114909770817679)) (lf 1433647) (lf 8191327264458147414166) (lf 3178789)) (node (lf 10805780617) (lf 16711688373) (lf 123709890978005) (lf 3482023)) (node (lf 87421577519247) (lf 1663171) (lf 136904835670185) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 92370185240710) (lf 132505178579089) (lf 942183)) (node (lf 5570453523) (lf 35737416622121) (lf 136903762043093) (lf 3522875)) (node (lf 120407194837147) (lf 103916399648923) (lf 9298167940976811344076) (lf 86871082516496)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 1071986469458690250) (lf 136350046027806)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 6107537483) (lf 8855504637150434525356)) (node (node (lf 1140973575) (lf 131955757547606) (lf 1140973575) (lf 1140973575)) (lf 96218878664843) (lf 133605092909203) (lf 139104597409980)) (node (lf 954862087519273109) (lf 132504104607889) (lf 1558296054712647754) (lf 3539279)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 123710025212113) (lf 86871619387416))) (node (node (node (lf 10134610055) (lf 15704342582) (lf 10134610055) (lf 10134610055)) (lf 8265006124671624741008) (lf 6241755149) (lf 1085498367650955440)) (node (node (lf 711647915559436422) (lf 136354475212896) (lf 711647915559436422) (lf 711647915559436422)) (lf 7315365933) (lf 16443482325) (lf 3326221)) (node (lf 963853893275631750) (lf 12685058227) (lf 1810525) (lf 3514795)) (node (lf 8117414157133615939724) (lf 1581121) (lf 2007269) (lf 10469425180))) (node (node (node (lf 756688309946753158) (lf 12885450816) (lf 756688309946753158) (lf 756688309946753158)) (lf 1876137) (lf 183623408467982) (lf 139104664576213)) (node (node (lf 114910844690577) (lf 131957099724906) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899384334) (lf 999917328870719638) (lf 3326245)) (node (lf 1269787) (lf 16711688345) (lf 139103053766869) (lf 3252619)) (node (lf 999887088878043286) (lf 1646787) (lf 59930564976683) (lf 10603642910))) (node (node (node (lf 13624369291) (lf 15033983072) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 132506252353681) (lf 843831)) (node (lf 14161191059) (lf 62126769446929) (lf 123709622509721) (lf 3473729)) (node (lf 120407060603019) (lf 103366643826842) (lf 9298154428528259072156) (lf 9664118800)) (node (lf 35736342732825) (lf 5436416071) (lf 1071985919098699946) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 11677777966) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 99740291233316286277107722) (lf 16175194287)) (node (node (lf 2080497675) (lf 123159932829786) (lf 2080497675) (lf 2080497675)) (lf 129204227498123) (lf 1744981) (lf 1949918)) (node (lf 47832447000599) (lf 1466419) (lf 122610379350227) (lf 3277145)) (node (lf 121506572230805) (lf 139100906021037) (lf 1013431976714698912) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 16912449590) (lf 13355901063) (lf 13355901063)) (lf 417827) (lf 13758980237) (lf 134706483716275)) (node (node (lf 783713206178758790) (lf 15705350250) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906218155) (lf 5973401671) (lf 3244315)) (node (lf 10268893333) (lf 1482901) (lf 53332555816989) (lf 3391851)) (node (lf 17044242358287) (lf 175926222913568) (lf 6913024039) (lf 117658213859356))) (node (node (node (lf 1006739467) (lf 123158187999296) (lf 1006739467) (lf 1006739467)) (lf 1026919682631073954) (lf 7584096337) (lf 9298276040563618513076)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131403384971431) (lf 66526963769431) (lf 3408175)) (node (lf 50031738724379) (lf 136351522816152) (lf 139103053766813) (lf 3391869)) (node (lf 1318945) (lf 1745097) (lf 131407546245347) (lf 13087522846))) (node (node (node (lf 15944059559947) (lf 15704342595) (lf 15944059559947) (lf 15944059559947)) (lf 11879653513) (lf 1080987069898653840) (lf 136905641238745)) (node (lf 12013756563) (lf 106114751783081) (lf 136904298930389) (lf 3178821)) (node (lf 102815008776331) (lf 35738222026781) (lf 15101321375) (lf 13087408144)) (node (lf 53330676293661) (lf 14027399367) (lf 68727060930637) (lf 1597603)))) (node (node (node (node (lf 1543626759) (lf 548918) (lf 1543626759) (lf 1543626759)) (lf 123708011454621) (lf 1053962173263995074) (lf 1657386792527921232)) (node (node (lf 3154370575) (lf 128657491050586) (lf 3154370575) (lf 3154370575)) (lf 129205167022219) (lf 7852433429) (lf 3293443)) (node (lf 87421443301523) (lf 133602810945683) (lf 121510733373595) (lf 3490139)) (node (lf 103914654638229) (lf 106115557073053) (lf 1053967672365564066) (lf 15369175064))) (node (node (node (lf 40133852274697) (lf 119859250413626) (lf 40133852274697) (lf 40133852274697)) (lf 1859747) (lf 15906611405) (lf 134156727894194)) (node (node (lf 79724190736521) (lf 16242221170) (lf 79724190736521) (lf 79724190736521)) (lf 12684992653) (lf 122610110881943) (lf 3408159)) (node (lf 119307817394325) (lf 3691405351) (lf 68725987057749) (lf 3285391)) (node (lf 1288046537603203086) (lf 581699) (lf 108807751456828358694338600) (lf 15369207836))) (node (node (node (lf 9597722763) (lf 128655746220096) (lf 9597722763) (lf 9597722763)) (lf 56628003266567) (lf 62128917192777) (lf 991347)) (node (lf 1543675923) (lf 1071953480082833550) (lf 53332287234073) (lf 3162419)) (node (lf 85231410240267290920763402) (lf 1414163272303001626) (lf 123709890863261) (lf 3539325)) (node (lf 53328528793629) (lf 1876181) (lf 130307900334251) (lf 15369224222))) (node (node (node (lf 86321394720907) (lf 16241942642) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 63228026183699) (lf 2072701)) (node (lf 15944596496403) (lf 132504104607919) (lf 123709622395033) (lf 3293509)) (node (lf 120409073868939) (lf 68723570860061) (lf 1008928926708973726) (lf 9664503824)) (node (lf 53330676293649) (lf 14564335817) (lf 132507057873101) (lf 15033720928))))) (node (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (lf 88521357598865) (lf 15638012041) (lf 139104396091597)) (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831861259) (lf 133605361361107) (lf 139104664395965)) (node (lf 117108525703317) (lf 106114751733905) (lf 1794139) (lf 3408207)) (node (lf 8043618172539877081226) (lf 106115557187765) (lf 1585320401054597152) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 827446) (lf 10134560903) (lf 10134560903)) (lf 8264866511433774596240) (lf 6241755211) (lf 1085498367919587536)) (node (node (lf 96217938927759) (lf 15033221216) (lf 96217938927759) (lf 96217938927759)) (lf 3288703019) (lf 14832836821) (lf 3547567)) (node (lf 118208171532435) (lf 7852171315) (lf 999920078253801626) (lf 3408225)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 1876195) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 131953878499386) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 183623811153990) (lf 139104933028083)) (node (node (lf 114908697043081) (lf 16241279078) (lf 114908697043081) (lf 114908697043081)) (lf 26941189349391) (lf 999917878962176150) (lf 3195173)) (node (lf 14563942553) (lf 16711590041) (lf 123709890977997) (lf 3506545)) (node (lf 122606218076311) (lf 1728707) (lf 1117024664621449384) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 132506252353737) (lf 942167)) (node (lf 10134659219) (lf 35737416622097) (lf 119311441764505) (lf 3350935)) (node (lf 102814874558611) (lf 103916399583387) (lf 8265136760400524181660) (lf 9663963152)) (node (lf 53328528793617) (lf 118210990497927) (lf 1071986469458690218) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 11677384750) (lf 1204363) (lf 1204363)) (lf 123705863954577) (lf 7181393995) (lf 9298226494919463764140)) (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 133605361344659) (lf 139104597278908)) (node (lf 1237015) (lf 7084346957107568115856) (lf 1558296054712647706) (lf 3162451)) (node (lf 103914654638235) (lf 103916399665309) (lf 123709890896033) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 16107044918) (lf 11208351879) (lf 11208351879)) (lf 8265006124671490523280) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 783705509597364358) (lf 138553498501216) (lf 783705509597364358) (lf 783705509597364358)) (lf 11879686315) (lf 14832803989) (lf 3457297)) (node (lf 963857191810515078) (lf 12148170901) (lf 53332555817045) (lf 3539297)) (node (lf 8117414155484147122316) (lf 175926223011888) (lf 7047274567) (lf 102265050841116))) (node (node (node (lf 900812294115631238) (lf 13087801408) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482925) (lf 1712209) (lf 139104664576181)) (node (node (lf 6493974569610265067656) (lf 136355146301546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 1777753) (lf 3211559)) (node (lf 32437673631771) (lf 16711491737) (lf 121510733455517) (lf 3187075)) (node (lf 999887088878043278) (lf 1679555) (lf 1630362445917470794) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 1384615) (lf 1080987069898653896) (lf 712759)) (node (lf 10403111059) (lf 106114751783085) (lf 136903762043081) (lf 3506497)) (node (lf 120409073885339) (lf 103366643761306) (lf 9298167940976408625308) (lf 102264245534736)) (node (lf 53328528777241) (lf 5973286983) (lf 1941613) (lf 12483584058)))) (node (node (node (node (lf 1597587) (lf 131953073193006) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 129207314784459) (lf 16040943791)) (node (node (lf 3154239499) (lf 14630559834) (lf 3154239499) (lf 3154239499)) (lf 102816082649227) (lf 5973385299) (lf 3162371)) (node (lf 30238650327059) (lf 32439284441139) (lf 122610379350171) (lf 3359067)) (node (lf 103914386186381) (lf 139100906021021) (lf 1013431976446263456) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 105565599039546) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 14832771277) (lf 134706483585203)) (node (node (lf 44533509398541) (lf 16107044965) (lf 44533509398541) (lf 44533509398541)) (lf 12685025453) (lf 122610110882003) (lf 3490077)) (node (lf 10805780631) (lf 2007221) (lf 51133398294557) (lf 3457387)) (node (lf 1288047087694594070) (lf 12953559201) (lf 6912794663) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 12885729344) (lf 1812062219) (lf 1812062219)) (lf 1368103) (lf 6510223377) (lf 9150688575524852891828)) (node (node (lf 7674638256168252850312) (lf 136355683172466) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 792729753094504590) (lf 66526963769429) (lf 3457327)) (node (lf 50029859659795) (lf 1531963) (lf 139103322218709) (lf 3416479)) (node (lf 18144022470681) (lf 1876169) (lf 131407546245323) (lf 117658348077086))) (node (node (node (lf 24740957921293) (lf 15705071722) (lf 24740957921293) (lf 24740957921293)) (lf 15637815465) (lf 1080987069898621072) (lf 16712114409)) (node (lf 14161240211) (lf 97318524493969) (lf 123709622493337) (lf 3195205)) (node (lf 120407194820747) (lf 68723839311931) (lf 14967070935) (lf 117657408552976)) (node (lf 35736342700049) (lf 14564270279) (lf 68727060930605) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 1597494) (lf 4764852231) (lf 4764852231)) (lf 106113677861009) (lf 981896882577490058) (lf 1657386792527921200)) (node (node (lf 87420906365067) (lf 131956025983066) (lf 87420906365067) (lf 87420906365067)) (lf 6862972516324592599178) (lf 14564368595) (lf 3326211)) (node (lf 118207768879251) (lf 133603213598867) (lf 122610245066955) (lf 3539291)) (node (lf 103914654638221) (lf 139101174472877) (lf 1089996469384528034) (lf 10201382936))) (node (node (node (lf 84122371432583) (lf 123157785346106) (lf 84122371432583) (lf 84122371432583)) (lf 434221) (lf 14832738445) (lf 134156727763122)) (node (node (lf 114908697059469) (lf 16644874360) (lf 114908697059469) (lf 114908697059469)) (lf 15906349229) (lf 122609976631495) (lf 3473695)) (node (lf 10268876937) (lf 3691405335) (lf 68725987057741) (lf 3375473)) (node (lf 88521357615255) (lf 614467) (lf 136905372803273) (lf 10469818396))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 88859811120682653817520134) (lf 62128917192721) (lf 991335)) (node (lf 1812127763) (lf 1071952929991475342) (lf 66526963769369) (lf 3359035)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 139103322218653) (lf 3383707)) (node (lf 18144022437905) (lf 1026937276964864194) (lf 130307900137643) (lf 10604036126))) (node (node (node (lf 95117487743115) (lf 16644595832) (lf 95117487743115) (lf 95117487743115)) (lf 1400875) (lf 102158438002440724053245970) (lf 1711436585663037532)) (node (lf 29139004497941) (lf 132503030849681) (lf 136904298930329) (lf 3342661)) (node (lf 6862900449933387776138) (lf 35738221977629) (lf 1843297) (lf 15369109520)) (node (lf 88521357631641) (lf 15638077641) (lf 132507057873069) (lf 835619))))) (node (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 8560262142083443769480) (lf 139104396091565)) (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 90067113590792198824411146) (lf 133605361377491) (lf 139104127525053)) (node (lf 954862087250813074) (lf 132504104607913) (lf 51133398278171) (lf 3457359)) (node (lf 1286173) (lf 106115557187757) (lf 12986944727638820388896) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 1876022) (lf 11208302727) (lf 11208302727)) (lf 8265006124671624773784) (lf 7315529805) (lf 1085498367919587504)) (node (node (lf 96217938911371) (lf 128657893703776) (lf 96217938911371) (lf 96217938911371)) (lf 4094009387) (lf 16443449557) (lf 3383707)) (node (lf 118208171532423) (lf 7852236853) (lf 990912328639266970) (lf 3473761)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 1908965) (lf 86871887822876))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 183623811153934) (lf 136905641320661)) (node (node (lf 114909770817677) (lf 16643981414) (lf 114909770817677) (lf 114909770817677)) (lf 1360113478899417126) (lf 972895731106496662) (lf 3227941)) (node (lf 14563877001) (lf 12953395353) (lf 139103322218715) (lf 3539313)) (node (lf 720663361889681550) (lf 1859779) (lf 1080992018976014504) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 3288670247) (lf 123709085524113) (lf 942135)) (node (lf 10403094675) (lf 62126769446959) (lf 123709622509769) (lf 3375425)) (node (lf 120407060603027) (lf 102816351084699) (lf 9298167940976811344028) (lf 10939924496)) (node (lf 53330676293663) (lf 109964519030918) (lf 1071986469458493610) (lf 442403)))) (node (node (node (node (lf 1335435) (lf 105564793733166) (lf 1335435) (lf 1335435)) (lf 123708011454623) (lf 6107521035) (lf 9298240007367613317292)) (node (node (lf 2080514063) (lf 136353804124246) (lf 2080514063) (lf 2080514063)) (lf 102815948431499) (lf 8043744303020015894674) (lf 139104060407996)) (node (lf 30238650343447) (lf 8855301943827497320616) (lf 1558296054712582170) (lf 3178841)) (node (lf 121506840682651) (lf 139100906021045) (lf 1013431976714764496) (lf 10200989720))) (node (node (node (lf 13355835527) (lf 16241279030) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 14832738507) (lf 1990771)) (node (node (lf 783713206245908618) (lf 835685) (lf 783713206245908618) (lf 783713206245908618)) (lf 12684992683) (lf 9003002018649834406036) (lf 3490065)) (node (lf 1253401) (lf 16443154611) (lf 53332555817037) (lf 3211625)) (node (lf 8117414157133615890572) (lf 175926223011872) (lf 7047274535) (lf 105563585773596))) (node (node (node (lf 900812294652502150) (lf 117660629778496) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876141) (lf 6510223437) (lf 139104933028053)) (node (node (lf 7674566190327676371080) (lf 138554169589866) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131403519221931) (lf 53332287348821) (lf 3309867)) (node (lf 50029859676187) (lf 105565197238424) (lf 139103053766861) (lf 3219847)) (node (lf 999887088878010510) (lf 1745091) (lf 1630362445917274154) (lf 105563719991326))) (node (node (node (lf 7453250302387237781643) (lf 835651) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749927) (lf 1008921229187940496) (lf 2039929)) (node (lf 12013723795) (lf 97318524526737) (lf 119311441666201) (lf 3522881)) (node (lf 102815008776339) (lf 102816283967642) (lf 15101321435) (lf 105562780467216)) (node (lf 35736342732817) (lf 7047028807) (lf 68727060930667) (lf 12885426211)))) (node (node (node (node (lf 873787397950750854) (lf 12482723894) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677893777) (lf 120410282221707) (lf 131957436268718)) (node (node (lf 2080497671) (lf 15369715802) (lf 2080497671) (lf 2080497671)) (lf 129205167055019) (lf 6241853525) (lf 3187075)) (node (lf 30238650327047) (lf 92487031301390908245950482) (lf 121510733439179) (lf 3391835)) (node (lf 121506572230797) (lf 106115557138589) (lf 1013430876934635680) (lf 119856968712216))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400995) (lf 15906513101) (lf 133605898215603)) (node (node (lf 82209907429036952849072140) (lf 16108003440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686285) (lf 119311441748119) (lf 3522845)) (node (lf 14563877015) (lf 12685058197) (lf 51133398229021) (lf 3244397)) (node (lf 1288047087694594062) (lf 12953460897) (lf 1908841) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 15369502784) (lf 5033287691) (lf 5033287691)) (lf 56628003282983) (lf 7583965201) (lf 9298262528114529304756)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1071953480082866342) (lf 53332287332377) (lf 3506479)) (node (lf 50029859659787) (lf 33539064422427) (lf 123709890928797) (lf 3473789)) (node (lf 18144022470673) (lf 1745101) (lf 131407546245291) (lf 119857371365406))) (node (node (node (lf 9887797121270329483274) (lf 16107044931) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1384585) (lf 1728595) (lf 16712114393)) (node (lf 14161436819) (lf 132503030849705) (lf 136903762026649) (lf 3227973)) (node (lf 120409073901723) (lf 68723570860085) (lf 14967070879) (lf 119856431841296)) (node (lf 53328528744465) (lf 15638012103) (lf 110016382146554406048989228) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 14362001462) (lf 2617434119) (lf 2617434119)) (lf 123705863905425) (lf 1053954476615417994) (lf 1657386792527724592)) (node (node (lf 96216999387275) (lf 136354072559706) (lf 96216999387275) (lf 96216999387275)) (lf 8633859947400709554314) (lf 14832804051) (lf 3350935)) (node (lf 87421443301511) (lf 837768498751226002) (lf 120410684874907) (lf 3244381)) (node (lf 121508719763613) (lf 139101174472861) (lf 860261) (lf 128653061865496))) (node (node (node (lf 110510650499207) (lf 15369453626) (lf 110510650499207) (lf 110510650499207)) (lf 10773348927599370633250) (lf 15906480269) (lf 133605831098546)) (node (node (lf 97316511015049) (lf 16913309820) (lf 97316511015049) (lf 97316511015049)) (lf 15906218125) (lf 122609976631447) (lf 3490079)) (node (lf 119307280490633) (lf 3691307031) (lf 68725987057693) (lf 3408241)) (node (lf 88521357615247) (lf 680003) (lf 136905372803241) (lf 128653330300956))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 96218610196615) (lf 132506252353741) (lf 991319)) (node (lf 3422740499) (lf 1450033) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 139103053717661) (lf 83572547584016)) (node (lf 35736342749209) (lf 1630279) (lf 131407411962059) (lf 128653464518686))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 120410953392339) (lf 1711436585663037500)) (node (lf 46731190542357) (lf 106114751766673) (lf 136903761928345) (lf 3342663)) (node (lf 8043492070650799079562) (lf 68723839311925) (lf 1585320401323098192) (lf 9664512016)) (node (lf 88521357631633) (lf 14027399305) (lf 139104127639757) (lf 1335398))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204246cc4870981 0x203a408c77905d2 0x1dba407c2e905d6 0x1da6407876905ce) (w 0xf72407c4530889 0x1d7435c48db87f6 0x6d446fc6e711bb 0x238e3ae86e691c3)) (q (w 0x6d2472c8df0761 0x1a9437748e782b2 0x1bb2474c3b30ddf 0x23ae35f83b30d46) (w 0xf72476c14b06d5 0x1d7436848ef89de 0x23ce0f3858491e3 0x23d644c81591081))) (q (q (w 0x6e447bc8dd0e45 0x1b763ae86dc91f3 0x23ee461845d0efd 0x148247ec8e30da1) (w 0x10b446d48ff890e 0x240e3ae873c9203 0x1b02482c44107b9 0x1cac35746c18d4a)) (q (w 0x241e13e836c8d5f 0x1b440db82c90296 0x1cf235cc6a70d72 0xb9c1d946d191e2) (w 0x1b543a186bc9213 0x11740fb85849217 0x243e09184c8921b 0x244632e865f1111)))) (q (q (q (w 0x24444638669111d 0x24560ac81b69227 0x1984414491783ce 0x19ac46349198cba) (w 0xb22463c9191062 0x78c3bc491b8506 0x7f43d9491d83ce 0x137444087950a66)) (q (w 0x74c2c2858309a6 0x247e37383b289a7 0x248611c831d002d 0x1b6a491c65d1131) (w 0x8fc18b86c30e9a 0x1b6e1ba83ac862f 0x1322492c3350cb1 0xf9a493c3f307f6))) (q (q (w 0x242c0db492987e6 0x24b61b888ec9257 0x24be0f0810f0371 0x1a2a498c329063d) (w 0x1b9a499c2af0566 0xebc1ac89358dba 0x189249bc1e706ea 0x127448049398bf2)) (q (w 0x149429185910b26 0x191431e493b8ade 0xec446f81b8927b 0x25061a08252927f) (w 0x1c924a1c4fb0b29 0x73a4a2c7530eaa 0x4840e549478242 0x72c090881e9293))))) (q (q (q (q (w 0x1fa405380169297 0x5224a6c80d103a 0x1ca24a7c12109de 0x254e37689518e56) (w 0x255e1d889558b06 0x22f2383c7430e0d 0x11942ca49598696 0x1c26395870892b7)) (q (w 0xb2c224895d8dae 0x258647b858292bf 0x258e3a987550dd1 0x25960b3816b002d) (w 0x1c8c4b3c75d0e29 0x25ae35186e092d3 0x1aec4b6c7550dbd 0x25ae4b5871a92df))) (q (q (w 0x20e43f689651075 0x21a43fc801692cb 0x5b40b281690ff3 0x259c3a8486992ca) (w 0x202c43f801692cb 0x21343f8801690ff 0x1fec43580168fe3 0x20e43f680168ff7)) (q (w 0xf2434f86fc8fdb 0x15541ee48398d96 0xae41dc486b8ab2 0x25ce1ce868f12e3) (w 0x23ba4a0c3471281 0x254c1d848ef89ca 0x1b5635086d492eb 0x6024bbc6eb0596)))) (q (q (q (w 0x5f20c0c183001a 0x14820bec011002a 0xd6a0c1c3c3078a 0x16ac34449798626) (w 0x19b440c497b8b52 0x1f524bfc84f12fb 0x5a4c0c7cb0cda 0x1b624c1c81d0fd2)) (q (w 0xbb41dc46d98d4a 0x20ca4c3c39d130b 0x153c1ee49898cda 0x26363aa87529317) (w 0x2502351c6a30d7d 0xe1c1c588bf1016 0x221c3fa82528d7f 0x263e37983c88feb))) (q (q (w 0x264611b823906d1 0x264e2d485ab0d15 0x94a4a0c9911282 0x2504405c8bf1016) (w 0x244a4a0c341068e 0x1f8a4c8c4eb09fa 0x1b2a4cac7cb0cc2 0xb7234fc23f0d3e)) (q (w 0x29c0e646cb80c6 0x266608d81ca932f 0xe2c1b5499b82de 0xdac0348368933b) (w 0x26864788722933f 0x20743f4899b002d 0x5bc3fc47e9902e 0x7424d1c17702e6)))))) (q (q (q (q (q (w 0x132a4d2c173014e 0x179a4d3c3c1078a 0x198442f49a9852e 0x198445549ab9032) (w 0x191431d49ad9046 0x26c64bb83b0935f 0x1c8c4d9c75d0e05 0x1c5a4dbc449136b)) (q (w 0x191433c49b98eaa 0x26f638386bc9377 0xc041dc49bf8892 0xdd41b987c49383) (w 0x271647581b89387 0x1a4414a86cb06d9 0x12b40c981088d97 0xcb408449c781ce))) (q (q (w 0x27262a881a6865b 0x272e3db814f1125 0x27362d285ab0c71 0x273e165890b0371) (w 0x13124e8c9290c55 0x22324e9c4e50906 0x1ef2446c6690cc6 0x275642087dd029a)) (q (w 0x275e1fd84010c55 0x224a4ecc6a10e81 0x276e3db88ad0a72 0x277615782bd0bcd) (w 0x277e2d484370c1d 0xd723aec75d0e61 0xd4a4f0c37b0506 0xeca4f1c247049a)))) (q (q (q (w 0x19406649e585ca 0x10dc30649e780be 0x92c13c862b0c4e 0x4840fe81ca93d3) (w 0x91c126835093d7 0x27be138830c93db 0x130a4f8c26d04c1 0xeba4f9c3c1078a)) (q (w 0x96444c49f592c6 0x9e420349f79042 0x27ee2d4860c93f3 0xd6a4fec6e7075d) (w 0x1a524ffc3af126a 0xc3618a018e9a 0x2843bb4a03847e 0xb32502c1771346))) (q (q (w 0x23f41d84a078506 0xb941ba8a098592 0x1a5c34a80029417 0x1a5e39885ce8d2b) (w 0x1a5a398c98d0e7d 0xab415046978d4e 0x1b7c3aa86d2941b 0x1b7e49a835c8da7)) (q (w 0x148a130c23504c1 0xdc44834a0f82ee 0x1a9635286e2920f 0x1672371c5ed0d05) (w 0x1d422cec23b0b4a 0x1ac2f54a118dba 0x19c2f54a1380d2 0x240c3814a1580ca))))) (q (q (q (q (w 0x1a8437547038c42 0x240e25585648d43 0x1a22350c6a10e81 0x1940e647418bf2) (w 0x152c4c54a1780d2 0x262e07881ca8a97 0x1cd250cc51906d9 0xad416c4a1b8e86)) (q (w 0x9ac16c4a1d855e 0x1cce3aa8732943f 0x1a3a368c6d10591 0xf142944a218956) (w 0x1d343864a238786 0x1d34380470d8de6 0x1d3610781ca8e03 0x1a32201c40301ad))) (q (q (w 0xb943c14a258716 0xb0c1738815902a 0x20563b48814944f 0x14a2514c5ef0d05) (w 0x17bc30f4a2b890e 0x28be2a283dc945b 0x28c601880350995 0xf72519c4a507b9)) (q (w 0x139c1ee4a35894e 0x13e41ee4a3789c2 0x28ee24f83dc9473 0x195e33c83350cad) (w 0x19e251ec543145d 0x29062db8a3f8c82 0x171a521c329069d 0x25c2522c67904f2)))) (q (q (q (w 0x5a4b8c9df057a 0xee23c6c7930f1a 0x1d4434149df8662 0x280437946a78d4e) (w 0x166a379c3c90006 0xce432c4a018c2a 0x127c2c84a478d0a 0x90400b4a49898a)) (q (w 0xee413883528483 0x293623283dc9497 0x293e33c85ab0cad 0x1642528c09d0399) (w 0x1404529c595086a 0xdb2280c3d107ae 0x20e411f4a55870e 0x164c1fd85909073))) (q (q (w 0x2966253868894af 0x73252dc2591111 0x166a52ec09d041a 0x1241ee459b8b4a) (w 0x25d42c040498496 0x159c1eb856892eb 0x15a622e85848acf 0x13123a2c72b0e89)) (q (w 0x23bc4874a5f890e 0x29862558638921f 0x19e2531c4850a46 0x19e22e1c5c309da) (w 0xfd4262427984f2 0x10f40684a658996 0xbe416c4a67886a 0x14a4217852294d3))))))) (q (q (q (q (q (q (w 0x29b63aa86ba94d7 0x164a537c96f036d 0x1bca538c22308c2 0x27f2539c40b081e) (w 0xd7253ac1d90706 0x13a42624a7792de 0x1484035841e94f3 0xe0c1d74a7b8a46)) (q (w 0xcbc31a865494fb 0x164410c847094ff 0x2a061eb83d30b1e 0x1c52306c43b0c19) (w 0x13a353c50b0d4e 0x20ca541c02907f2 0x29b438b4a8586ea 0x56428788e70e2f))) (q (q (w 0x13ec27a83dc94db 0x28e62798a38950f 0x143a22fc45f1499 0x1832526c40d029e) (w 0x2a2631586250572 0x142c39a87430e31 0xda239ac40d0ba2 0x1612545c32f0672)) (q (w 0x23c22a81b711ee 0x2a3e0a681b4951b 0x2a463af81d70f11 0x35c0698023009d) (w 0x2a56298850e9527 0x160250fca1f05b9 0x73a54bc50d12d2 0x1d143944a99840a)))) (q (q (q (w 0x1d16229861e8e53 0x160a54dc1630399 0x8140e34a9d88a6 0x26d42224a9f813a) (w 0x186a551c5851543 0x19ac4064aa588a6 0x2aa62288584954f 0xf22555c7250b01)) (q (w 0x11342c146fd8dfa 0x2abe4a2867c955b 0x6d2558c3e70981 0x1bbc53e4ab391ee) (w 0x131255bc72d156b 0x1602019c4c10066 0xdec1ad4ab7956e 0x2ac60198ab09573))) (q (q (w 0x2912553caa71025 0x13a42c74abb89d2 0x2afe4b48582957b 0x15fa560c6110d25) (w 0x1bdc1e44ac388a6 0x1d543928ac28def 0x191434447538ea6 0x2b0e2748ab08eab)) (q (w 0x33a562c15906bd 0x15142904ac7807a 0x5642874ac9882a 0x1bee37d83c89597) (w 0x18e431f832f0cb1 0x2b3e1078a52959b 0x160a568c4630c51 0x23c569c447136a))))) (q (q (q (q (w 0x2b5e22a81e515ab 0xf2256cc3290c79 0x26dc2c2470d8e1a 0x1c6e395871a95b7) (w 0x1c5256ec17b0a51 0x238e1d7871591c6 0x2ac2257c105095d 0x1b420e4adf89c2)) (q (w 0x1a22570c5e50bc6 0x12942ca4ae38aaa 0xe241b54ae58b26 0xf844074ae782c2) (w 0xd84157829c95d3 0x2bb604781b695d7 0x26fe04789bf036d 0xcb22cec3c70b39))) (q (q (w 0x8ec2cd432d81d2 0x123e1e2848e8b37 0xc8232ac5ab0ca9 0xf1424843218472) (w 0xa7611b829c8923 0xa7a150c2370541 0xf0c20e429f846e 0x98e11a8262883b)) (q (w 0x194a1f3c3c107cd 0x8e418f46538b56 0x24962d58924863f 0x182a32cc5ab0cb1) (w 0xf0c20f460b8b52 0x106e1e1841a883f 0x2402210c3c30841 0x169c2e249018786)))) (q (q (q (w 0x171e2d385c68b8b 0x24c2307c5a90c1d 0x15d451549318472 0x20561d588149457) (w 0x28324f8c23513e1 0x8ec5004a0d846e 0x29fe2d58a7e9403 0x2b3a523c4ab148d)) (q (w 0x15c455e4acf8ae6 0x2bae11c8aea957b 0x104a1f1c3bb07c5 0x167c2dd4413877a) (w 0x190e2d186428b77 0x11f22fbc5a10bed 0x8c4143447d877e 0x976117825c850f))) (q (q (w 0x29724e9c11d13a5 0xf044944a5d8ae6 0x1afe35f89409253 0x2a0218bc233062d) (w 0xef453949418aae 0x27461e089d094e7 0xa34dc69b0005 0x1a64001469d8d3a)) (q (w 0x1a66361823e8007 0x8fa361c6c5047d 0x1b2411f46c58d8e 0x1b1e37a83c8847f) (w 0x1ab21e4c6f90791 0x1cac35a46ad8e86 0x1ac637886b08d6b 0x1aa235bc6f10d6d)))))) (q (q (q (q (q (w 0x1d3c36146a98e9e 0x1b1e3a786c68d87 0x1b12001c74b0005 0x1d2c37b46c58e96) (w 0xf2639d83c88d93 0x1bea34dc7210d35 0x1b9435546f18e42 0x1a76372869c8d57)) (q (w 0x5a11ac235002d 0x8ec00b4245848a 0x8de11b80168477 0x5a11cc239002d) (w 0x1f2400b42438486 0x1bd63ff80168dcb 0x5a37bc807002d 0x1ea400b46f9900a))) (q (q (w 0x1c8640480168df7 0x5a395c801002d 0x2412940178ece 0x3e00782528013) (w 0x94a009c01304a5 0xf1c2cd42538fe6 0x1d0e2d28a008e77 0x291a3a5c4a114fd)) (q (w 0xf1c11d474f8b56 0x94e43682528477 0x1bd2372c7d30dc9 0x21ec37b46f590e2) (w 0x1be643c86f88def 0x1c8237dc7b10df5 0x21d4395472190fa 0x5e3b980168e57)))) (q (q (q (w 0x1c123b3c1e51519 0x54c55c47059372 0x3c00482388f53 0x1fce20685108f93) (w 0x18a23ffc373075d 0x103453648018876 0x201e034829e900b 0xdbc1b582af053d)) (q (w 0x21b600680f51013 0x21ee340892d0a19 0x173a496c6ef0761 0x1c5c0db4a0186ae) (w 0x298624f8a60948f 0x29fe31d84a10c7d 0x112c540c9bd036d 0x18ac15c89fa951b))) (q (q (w 0x1c5c2884ab98c4a 0x1a3415e860a95df 0xe0434f4ae395c6 0x1a0c4b2850e8703) (w 0x1a7e1bd853902a6 0x2932578c39b0771 0x276430f4af38a72 0x2bde078848e95eb)) (q (w 0x18fa57cc0f7091d 0xcdc08345998b32 0x72c0d381ab01ca 0x118410c859281cb) (w 0x19414f4afb8ab6 0x29be537835c95fb 0xc4c57fc4770c79 0x2a2e13e8a8a9603))))) (q (q (q (q (w 0x23c540ca81088d 0x23c22b8a809607 0xc4c23b8598960b 0x17bc206869e8b33) (w 0x121c2168520960f 0x2c262a2856f157a 0x2c2e16f83710771 0xeba586c98d0d01)) (q (w 0x25942864b0f8dde 0x258e4b186809623 0x1a9a589cb0d0d75 0x2b0a353c5ef081a) (w 0x2c443404ac38ae2 0x112a58ac1531623 0x10342854b178e0e 0x2c6e46f83ae9633))) (q (q (w 0x183a58ec3950d19 0x4342644b1f8566 0x2c8e01682349643 0x1ce62fb86f10e71) (w 0x2840e742ab8556 0x2c9e1048946964b 0x2ca618083870771 0x1312595c5ef0c35)) (q (w 0x1a843104b2d88ee 0x14e42864b2f8766 0xce43474b31829e 0x2cd616f83b89667) (w 0x11f259bc42f0bc5 0x11dc58c447d8e1a 0x2ce62bc86928e1b 0x131259dc9510afd)))) (q (q (q (w 0xf7259ec5790242 0x142a59fc55f0ac2 0x1bbc3854b4188ee 0x12042574b43875e) (w 0x129452c44af8c96 0x2d160fc83ae94b3 0x19f25a3c98d0cf9 0xe7c1dc4b498bde)) (q (w 0x130407884909697 0x1cdc2fb4b4d8992 0x1cde23b850c8bef 0x18925a7c30b0771) (w 0x189a5a8c3f707e6 0x13225a9c62907fa 0xc2c3154b558242 0x252e2bc894a96af))) (q (q (w 0x2d6632584810c71 0x15025adc64d0c75 0x178a2a0c6c90e3e 0x104a364c5fb082a) (w 0x15e224844500ae 0x24e2209c433019d 0x25142c0471f8c22 0x16025aec6811273)) (q (w 0x1cb25afc3af12a6 0x28aa587c375161e 0x1024223416b82d6 0x43436081b496c3) (w 0x2d961c5836c96c7 0xc825b3c3390cb1 0x2da61b7836d0656 0x6d25a8cb510981)))))))) (q (q (q (q (q (q (q (w 0x100438f4b6b92c2 0x24841b74b6d87f6 0x17e45b68b5096df 0x18c43454b518c22) (w 0x2dce0b4836c96e3 0x2dc45704b758536 0x2dc622f859295c3 0x183a436c0f710d9)) (q (w 0x2dde2f585e30522 0x2de61c3829106d9 0x15c45b884e10b21 0xf4c1f98b4c96f7) (w 0x1aec4dc8b3096fb 0x15442a683dc96ff 0x17ac21d8b1e8a9b 0x1c044c74b1f8bc6))) (q (q (w 0x2514341405780ae 0x1c0629f837b0b06 0xf724a2c6050d11 0x138c1ee498f8b7a) (w 0x133c2bf4b8189da 0x13dc1ee44cf8a76 0x12ac32b4b8389fe 0x129421a88da970b)) (q (w 0xf4c2de865691b7 0x2e262ff83dc970f 0xec25c5c375075d 0xe3c3464b8d86ea) (w 0x3cc1904b8f8ca2 0xff432b4b9186da 0x290430d465787a6 0x263439389d90cfa)))) (q (q (q (w 0x9c43134a418e4a 0x2e4e2fc86110b7e 0x143a5cac37512e9 0x11343144b9792d2) (w 0x27d64fa86809733 0x1d525cdc48d0c7d 0xdd44714b9d8a96 0x2e7e30b869291c7)) (q (w 0x6d25d0c7290b05 0x10c42904ba3821e 0x153c3aa4ba58876 0x2ea608684ca974f) (w 0x121c2ba8ba51701 0x2eb61fb8ab09757 0x2caa5d7c4b51581 0xc6431e4b2b88a6))) (q (q (w 0x2eac5d34bb18c92 0x1fc0664ba79702 0x1a2c1ca85649757 0x1a2a5d9c6450eaa) (w 0x18143aa4bb58c0e 0x2ede242854b07ba 0x2be631c8af90c75 0x27d20d9c1b30a19)) (q (w 0xacc14e4bb983a6 0x2ef6300868a9777 0x15925dfc3fd0cf1 0x52c0db4bc187a6) (w 0x2f1608c81b89787 0x190e37887490c85 0x1afa3a4c42f1465 0x1afe1c583b905fe))))) (q (q (q (q (w 0xc9e19384990c85 0x12045e3c6470c71 0x1a0c193867c9793 0x12340bc8528864f) (w 0x123624584c482f3 0x17e45b68a5907b9 0x2db6474872c94b3 0xc7a5e5c2710c55)) (q (w 0x8041dc4bcd8656 0x2f4618e836e979f 0x56428787170375 0xc6e18d863c97a7) (w 0x18ea51dc42f1475 0x12742484bd58626 0x2f661eb860a97af 0x11742b487290c41))) (q (q (w 0x2d564778b548ad3 0xd725edc92106d5 0x43c536496b92d6 0x164c27c886a97bb) (w 0x19343464bdf8b2a 0x2f8e5238af297c3 0x18825f2c2b90d15 0x54c2864be788a6)) (q (w 0x2fae4a88a9c97d3 0xc601880f10469 0x742078c2970b35 0x196c418459b824e) (w 0x2e562988b9497db 0x2ada5f7c15d1305 0xa5c1b74ab78a7e 0x14c44aa8b8c97e3)))) (q (q (q (w 0x2fd61bd868297e7 0x2fba5fbc40d0a1d 0x19a44144bef82be 0x2fee14d836e97f3) (w 0xb225fec6a11459 0x135441c4bff91fa 0xb8417186989073 0xdd436f8b8c8d33)) (q (w 0x5540ab869a9803 0x156c2ab83dc9807 0xb84171823e980b 0x301e195836e847f) (w 0x3c4c14c0986da 0xdb2605c8270026 0x246054c0d82da 0x129c24e86389817))) (q (q (w 0x304605182da981f 0xdb2609c2fd05b1 0xb945f94c15852e 0x2e5c2bf4c1783f6) (w 0xbc416c4c1982b2 0x307624e848e9837 0xb72517c4a5145d 0xb6a506c2db141a)) (q (w 0x80c0e64c1f85fa 0x2bda610c57302c2 0x10342e84af7893a 0x16044b4850a9847) (w 0x309e18c8368984b 0x30a60b9816f1305 0x17ac2f284310839 0x302e4138c0a9857)))))) (q (q (q (q (q (w 0xdaa616c2ff15e1 0x9cc5414c2f863a 0x302a541c0cf01a6 0x6ba618c39b072e) (w 0x2a4a073c1ab01ce 0x30ce06b827b080a 0x2e6a137c26f04c5 0x2e6e40e89831242)) (q (w 0x30d618c86490c75 0x30de0e7802f0991 0x30e61b680f306d1 0x302a61dc7230b01) (w 0x30fe1a08c3d868e 0x142620c14f036d 0xec2621c14704ee 0x7c43d34c4586e2))) (q (q (w 0x27845088a28988f 0x2e1433c4c4986f6 0x130401884c8970b 0x3bc01582388063) (w 0x28b414186d09897 0x3136216846e8da3 0xad4627c32b0751 0x314e09387fa98a3)) (q (w 0xc7a62ac0ef0471 0x315e31f8639065e 0x131462cc3f507cd 0x121c31f4c5b8996) (w 0x18e4197863e98bb 0xc7c31f4c5f890e 0x2da2630c48718be 0x2ff45c64b69852a)))) (q (q (q (w 0x8d416e4bfd85d6 0xacc3134c63846e 0x49c09287f898cb 0x31a60fc879698cf) (w 0xdb41b783850641 0x1b4e369835898d7 0x2eee2f58bbb0bc5 0x1e32636c1250395)) (q (w 0x280a637c795024a 0x161a12bc25b04ae 0x15922c3ca2d0e52 0x31c6346868b0876) (w 0xb1a639c63b06c6 0xfdc26448fd91fa 0xbc62c4c758802 0x183a63bc4cb098a))) (q (q (w 0x1b4c1664c79857a 0x31ee1728b8c8da7 0x31f6002800d0255 0x280a63fc5e71135) (w 0x1892039c07300ea 0xd8418f40758b7a 0x1a2c217832b0bd2 0x17a2501c5ff0d12)) (q (w 0x1a24345851706c2 0x28663438a189903 0x14962f586910a49 0x17562ea851d0d25) (w 0x286434683630a49 0x1a4c289868c8a4b 0x175429285d706c2 0x2e0457c89311902))))) (q (q (q (q (w 0x18e407b8a03078a 0x144e60786450c76 0x2be45d984eb069d 0xc7c3458c810716) (w 0x144c128824b0b52 0x18e407b8a03181e 0x1a2a289c6450c76 0x169c3e486010726)) (q (w 0x9e433c89310652 0x18e41e280f70a26 0x17aa289c6450c76 0x230a218c5e50862) (w 0x175e44585258cd2 0x280e048809b0ec5 0x216450cc66b1031 0x208c33588a49903))) (q (q (w 0x32161f084489907 0x230a643c4570c41 0x1de2644c82d0cd6 0xb9c4e24c8b88ae) (w 0xb9c08c893e991b 0x1edc42988830706 0x22a43ec8823115a 0x32465fc881e991f)) (q (w 0x214c3e781e50edd 0x325633588b09927 0x325e334866b103d 0x3266444866d1051) (w 0x18e42438c9b992e 0x72c50281ce993b 0x1e5c48681e10fae 0x5840e5490d83a6)))) (q (q (q (w 0x1e943e281e10fca 0x74c48685310a66 0x2436229857f0b0a 0xca45bc83490f91) (w 0xb9c0fc83b2940b 0x52c5028819193f 0x1c8c37789670a1a 0x20cc298890d0e5a)) (q (w 0x20b440688230f1e 0x328649888271042 0x52c5028c9f10b1 0x1c8c37789670a1a) (w 0x1e74298890d0e5a 0x204c45888c31192 0x32843358899114a 0x12dc25a86930c2a))) (q (q (w 0x327457c84e909e2 0x11dc1e285131262 0x133431d863901ee 0x14fc2c04813981e) (w 0x327e08789c4993b 0x1f241ee827113ad 0x17ac61a82910b52 0x1b2428e89310bc6)) (q (w 0x2b0430884b515f2 0x3dc1e28c0f1026 0x179228ec63b0c72 0x1072364c6110bfa) (w 0x17ac409c36d00d6 0xf7424285e5057a 0xca43e482910862 0x18ec07b893104f2))))))) (q (q (q (q (q (q (w 0x147433c85a7078a 0x24746494ca18c72 0x222a651c1d301ae 0x276430e882d178a) (w 0xecc37386eb11ba 0x18e42ea8af8978b 0x214c3b48be68bab 0x20544e24be790ba)) (q (w 0x6e435e89d917ce 0x19ac3ee4ca59946 0x280c6528ca78f96 0x175424388129953) (w 0x179415e8ca107a6 0x24c414884310bd6 0x169c13c83290f92 0xf1407b851d0cf2))) (q (q (w 0x32922eac63b0c72 0x18c1a580d11406 0x2a9c08682430252 0x232433588329943) (w 0x230c47d861a9957 0x208a47dc66b114a 0x276447d882d154a 0x280c0e981b70d7a)) (q (w 0x5fc08380d1035e 0x3284002890f0056 0x329c2b1814b154e 0x16540c7856a91f7) (w 0xca447d4ca18b1e 0x5cc093823891f7 0xaf41b68ca111f6 0x2a9a47dc9310bda)))) (q (q (q (w 0x34455e81211952 0xe1c033856b069e 0x17a4160841d0722 0x18542db851311f6) (w 0x10141fb83d307a2 0x31d4086848707fa 0x24c414886c9148a 0x3dc13c83290f92)) (q (w 0x169c31d8639078a 0x1754348851d0cf2 0xad440985e891f7 0x1072409c2910572) (w 0x23ec15f85e900c2 0x29141e884871026 0x1f2449882910d92 0xf1407b82790652))) (q (q (w 0x19e42d3863b0c72 0x147c1b648138a3a 0xa4415f82bb0bd2 0x114c3b4870291f7) (w 0x1f843ee87d915d2 0x3445018ca50faa 0x2ba2652c10d0056 0x1f843ee87cf1686)) (q (w 0x4644274ae98faa 0x1b041d781b91032 0x114c2234b438dde 0x32b65a1870b1953) (w 0x32be46183e10895 0x2d0c3858cad1116 0x2240e98c8f15d2 0x2ba665280370292))))) (q (q (q (q (w 0x2f9a5a1cca9195d 0x26cc377873d075e 0x32a44454be78e16 0x112a5a1cbe71686) (w 0x229444183e117ce 0x22405081d31686 0x2ba408f80370292 0xe4415a8aa7065a)) (q (w 0x163c11c834f06e2 0x145c20c8a0506da 0xa442db84090a3e 0xf142d383290f92) (w 0xcb64f880f71262 0x1f943e78a7d0f4d 0x1d1c37786c1036e 0x1e9a28bc525154a))) (q (q (w 0x147e65187cf03e6 0x213c3ea82e71789 0x145e28f85171116 0x145c3ec8ca3191d) (w 0x147e33488828a2f 0x6dc22483e10fa9 0x1d1c39e86c11366 0x147c2eb8453154a)) (q (w 0x145c1dc8c9903a6 0x34450143e1954e 0x163c55383e10112 0x52c28c817702da) (w 0x17b415e82b906da 0x2be447d832d0bd2 0xfdc20283fd1026 0x1a4430a8a4507a6)))) (q (q (q (w 0x1f2414886c90baa 0x24c419485b70b4e 0x144c28e82790cf2 0x18ec31c80f7078a) (w 0x179463c836c865b 0x26c3e743e18862 0xa1c34d86ce8a2f 0xbcc1768008850f)) (q (w 0x3c00487ec8a3b 0x5dc1b7451f907e 0x47c05481ce8a4b 0x175e13182d48bab) (w 0x143c364c705088d 0x8dc11a82d68d9f 0x204e129800f0012 0xb6416b80631645))) (q (q (w 0x147e009851e91f7 0x23ea502c17306d9 0x4c4094ae99872 0x2ba6574836c9027) (w 0x127c2484af98512 0x3c3724b238a32 0x1f6c00987db0012 0x3c00987f09687)) (q (w 0x23ea5e2c8570012 0xb5a5f3c61305e2 0x10dc4fd4c798c26 0x1fc24fdc6270c56) (w 0xdaa647c16f02e6 0xda264cc36f055e 0x9b416b4ca38662 0x8145924ca584e2)))))) (q (q (q (q (q (w 0x32be24f848e995b 0x107e2948a6b083d 0x522510ca210ca9 0x28741b640418082) (w 0xca46514cb18512 0x9c413682d49947 0x194e51086529967 0x288629885330f89)) (q (w 0x20f40b9816f0ff5 0x2e865d08620996b 0x18ea65bc4530b09 0xf5c2374cb98e86) (w 0x227c26e87969977 0x32fe22f862a997b 0x132401b84ed1885 0x131433b86389887))) (q (q (w 0x20f429987ac9983 0x33164d984469987 0xb5c054826d04c5 0x10342224cc785b2) (w 0x332e20684469993 0x6ba666c15d18d9 0x10e62ad85930872 0x175a667c48b18b5)) (q (w 0x5bc6364cd19966 0xbbc3e44c6d8af2 0x742669c8b30f02 0x15e466ac1270152) (w 0x8dc244841e99af 0x15e40bb8a2319ae 0x1c6266bc297052a 0x2c5e28583df162e)))) (q (q (q (w 0xd0c66cc3490011 0x337622a858499b7 0xdb266fc6151855 0x14fc4504ce182ee) (w 0xdb2510ca210f6a 0x338e0b981cd00ca 0x15aa672c6110e75 0xdaa673c59114a6)) (q (w 0x1a2a625c1cd1896 0x338c6254ce98c8a 0x1b8e4c686e29897 0x182a167c2cf1945) (w 0xbcc1294ce38876 0x33b613682da99d7 0x17aa66fc29719bd 0x190457f4cef852e))) (q (q (w 0x15dc4c5841e95ff 0xf4c2b5498b801a 0x28844ed4cf187a2 0x28866788a5693b7) (w 0x1a32679c5ef0fbd 0x4a2671c68b19c6 0x304267ac4c50066 0x28c16a4c1184be)) (q (w 0xf7267bc2f504be 0x11b267cc46108ce 0x188e21b83fd0c46 0x10d4435854b0ac9) (w 0x32ea67dc4ab167e 0xf4423a4cbb87a6 0xae416b447388e6 0x167223ac6910566))))) (q (q (q (q (w 0x11c0a44cfd8c66 0x30361ca8c0c99ff 0x1d062fc8b330e81 0x2cce3458cfb0d1d) (w 0x163a67dc2710c59 0xcc43464d0188be 0xf72328c6511a07 0x5b42914d0588d2)) (q (w 0x2d3400383e69a0f 0xe843464d098922 0x343629887d69a17 0x1a3a687c95d0595) (w 0xf5c2384d118a56 0x10344674d1387a6 0x2eb65d684c09a2b 0x1a4a68bc06505ad))) (q (q (w 0xf9c2644d198c2a 0x34761ff804c9a37 0xb6a68fc3e7098d 0x2a1c4ad4d179a2e) (w 0xd0c5a14d2187a2 0x7ec5054d238692 0x34962df89fa9417 0x1caa5d1c1d51745)) (q (w 0x22cc66d800f0026 0x3152693c3490686 0x34a61b5836d052a 0x1f624a5c94b103d) (w 0x247648e876303f6 0x302a695c4531059 0x24ea696c2ff060a 0x28dc2ca493b8a92)))) (q (q (q (w 0x117c67c83109a5f 0x34c604d81b88623 0x260a517c4e7145d 0x1d0a699c11b023e) (w 0x12dc57b4743878e 0x2bde07a8b22896f 0x2362306c5a90c19 0x18544d448d98aea)) (q (w 0x247648e8c929353 0x28ea3a4c3c30e91 0x15e45934a3b878a 0x2a6e2bb8a9a9647) (w 0x32b23e4c0130f91 0x13942574b27823e 0x2df61fd8b7c895f 0x243a5c3c3d5170d))) (q (q (w 0x60c53d490f8016 0x2b364e68acc94f7 0x190a23ec3bf08f9 0xf145db46438b46) (w 0x2d562bc8b54976f 0x31da143c231050d 0x5c44c54c938056 0x262e1238d2482e3)) (q (w 0x334a12bc22f04ad 0x14058487590ea 0x1b420e40af815e 0x2b22058c5e30bca) (w 0x94c3e44ac98ade 0x12be2af84ae8f93 0x3c25b4c00d16d1 0xf1457040f18016))))))))) (q (q (q (q (q (q (q (q (w 0x182e159860a95c3 0x18ea28fc83f0a3d 0x27d241fca7f0cb2 0x17e44164cad8706) (w 0x349622a878699a7 0xa8269ac4550ec1 0xa8616b8d170566 0x2c269bc42d0839)) (q (w 0x34ee1ec8d398b52 0x16a43134d3d8b4a 0x2ac16d4d3f8b4e 0x26345144d419a2e) (w 0x7b43d74d438e4a 0x1d362b9874c9a8b 0x17b42f184091951 0x29c0af81cc9a8f))) (q (q (w 0x352e2bb86929a93 0x35362f284310c1d 0x3c6a7c01318c5 0xbb417982530a3a) (w 0x3c00987209aa3 0x5fa390c8bd0012 0x3b40944d5381da 0x2cc44b286809aab)) (q (w 0x3566202804e9aaf 0xdaa6adc0ed06d5 0x15c43494807900e 0x357e303868e9abb) (w 0x35863a8896715e5 0xda26b1c5750d25 0x156c51b4d658566 0x3c009823a9acf)))) (q (q (q (w 0x8d26b4c5a50012 0x14e444f42358026 0x1ac0bf4d6b8f86 0x33d26b6cc3906da) (w 0xf345bb4d6f8c6a 0x1ca5bbc3c70786 0x62c0c480fb01fa 0x3ee243863880e7)) (q (w 0x2a7207ec4870065 0x106456e4d439a86 0x28a43988a2c9ae3 0x35ce05182dc8e63) (w 0x28ca329c6530d15 0x131426589a707ea 0x194c5ec865487eb 0xad468b465399c6))) (q (q (w 0x353415c85e48cab 0x143457f86809467 0x1a40368a2a95ff 0x12c40938c6e97b3) (w 0x35de4bb83ac9aeb 0x1e6c00780130f19 0x18f26bcc79b0012 0x24395486d90da)) (q (w 0x35ee4598013001e 0x35f60098009046d 0x20bc6bfc6631051 0x360e0a687b49b03) (w 0x1efa6c2c1b7122a 0xd641ad8283029a 0x361e6c286bb12da 0x11226c4c40d1125))))) (q (q (q (q (w 0x5646c14d8b8b6a 0x1bdc3338c0a9b07 0x26bc00780130012 0x181c6b485a90f92) (w 0xda237bc3490686 0x19ac37a4d8d8716 0xd0c1a48c0b1b1f 0x364e3358c0a9b23)) (q (w 0x1a2a6cac3430692 0x36544584d978716 0xd241a18d910012 0x364464a800e9b23) (w 0x32561a183491816 0x4c6c8cd931161 0xd0c1a48c951b2b 0x90c1318d16992b))) (q (q (w 0x366e3098aa69b33 0x367633286691189 0x23126cfcd8f1305 0x36046d0c6670cd6) (w 0x46408787949b47 0xe746748da29b4b 0x222237bc6f7192a 0x19ac3ce4c958cd6)) (q (w 0x36a633588989b4f 0x36ae40b82831055 0x1fea6d6c43508dd 0x36be00780130012) (w 0x36c60f881ed0ebd 0x6bc0d4805d0109 0x235433388309b67 0x196c330882e91ab)))) (q (q (q (w 0x5643d348d591aa 0x53c3d64db582a6 0x1e3c088881e9b6f 0x332c4154da59b4a) (w 0x7740f087789b73 0xb2448589149b77 0x36fe00780169b7b 0xb226d7c8a31b5d)) (q (w 0x2437a49a19342 0x22c46e0c00f0026 0xb244ae84469b87 0x37160468dbc92bb) (w 0x121c53583f50a45 0x100446c4dc78aea 0xfec46c440187ee 0x1d245d64dc987e6))) (q (q (w 0x148c5118a2b0802 0x23e26e5c4870aea 0x373654e88f98136 0xee26e7c09b0895) (w 0x31542624dd18416 0x2d6e18c8b5a9ba7 0xec26eac02b0395 0x77c1d74dd785ce)) (q (w 0x16bc13485ba9bb3 0x16ee04d89ce84d3 0x273e172808d1389 0x1361ff80c10099) (w 0x376e2d585a70cf1 0x1da6513876910b9 0xee2187c271061d 0xf3c5664a2785f2)))))) (q (q (q (q (q (w 0x355a6eec3c7078a 0x13126abc3830a72 0x2946094ddf81de 0x378617f83b89827) (w 0x143a4a1c2091285 0x2340db4de392d6 0x83c0e64de582b2 0xa0c6e24de78ae6)) (q (w 0x37a63778b449b8b 0x72a1c0c37f0701 0x114c5164c4b9896 0x14f429d86fc9bd7) (w 0x2f563208bd49bdb 0x37aa26cc4d91551 0x2aa61d886eb13b2 0x7326f5c07b0349))) (q (q (w 0xa6416c4def814a 0x37ce29885829be3 0xf8e34e86ff07c5 0x294237fcd471549) (w 0x136439c4d4782be 0x1bb44c689510cfe 0x19c45af467f8dd2 0x8046254b5f93ea)) (q (w 0x207a6fac38902c2 0x1b142fb4c95992a 0x16442ab8cf88bef 0x1b1657d8a870b2a) (w 0x71a6fbc2eb190d 0x123a6fcc11b02ba 0x98a6fdc63f14fe 0x1904588426b84d6)))) (q (q (q (w 0x1ce41934b1188ee 0x29a613e8a689bfb 0x2bfe4c689b915fd 0x2a726ffc6130d25) (w 0x11746f94e018e46 0x380e67c85949be7 0x4aa702c1170d29 0xfc4379412b8152)) (q (w 0x14c24d80db0036 0x16042c186810852 0x62c0c481b7036a 0x1ad435189510ea2) (w 0x14fc1ad86e10dba 0x2daa00dc37b029a 0x3442029c1590a62 0x254430f85830bda))) (q (q (w 0x36e37586ed13b2 0x16420a6c2b70349 0x1c5c5264429950e 0x152a35acaed0937) (w 0xb413746f396a6 0xb5c016826284df 0x23743738dd89a23 0x38262998be89c0f)) (q (w 0x32fa705c56f0a45 0x13cc2c84e0d8b7a 0x13d467c44f396e2 0x1a32707c5910b26) (w 0x2ab43144e118c8a 0x1cb43608aec955b 0xcec1ac4e138b06 0x26c504433b858e))))) (q (q (q (q (w 0x23c436e833a9c2b 0xcec37386da8677 0x10ec1ee433b86ea 0x381236dc62913ae) (w 0x14c434049d7822a 0x385e16f82c89c0b 0x165270cca3912b5 0x156c51c4e1b9472)) (q (w 0xc7a70ec5930b2a 0x18443144e1f81ee 0x1f52711c5f91c43 0x129436d4e259b4a) (w 0xb940468d768db7 0x389e43585909aef 0x38a6298815915fd 0x38a2715c40d1bc5))) (q (q (w 0x2b2a714c15912f2 0xbf43144e2d881a 0x1b1c38884de9c5f 0xab415c85e68d8f) (w 0xdd41738aa88e23 0x18ac304898e9553 0x118c68246098c52 0x2ab2682c609131f)) (q (w 0xa0c1ac4aad8bda 0x8f4192873906b3 0x1a0421384990c86 0xfc436e898d0d06) (w 0x2fcc5ca86e70dd2 0x8f629883750762 0x26344a88aad0d05 0xebc39cc6e90dda)))) (q (q (q (w 0xc2418187f4955b 0x38c603f80d2972b 0x1a2a719c5311539 0x2cca71ac3350662) (w 0x14ac54e4b3396a6 0x2d865b085e69c6f 0x245271cc09b1229 0x38e271dc09b1636)) (q (w 0x28e42c84e3d91ba 0x39062d782ca9c7f 0x383a721c46710d5 0x117c70e4e0f843e) (w 0x1fc0d74e458aae 0xec448382c89c8f 0x241e39686ef0db2 0xdb439683711259))) (q (q (w 0xa545b9492d8b0a 0x392615881ac96e7 0xdac1b782af0751 0x6e448582cc9c97) (w 0x1a6e34d823e9217 0xaf4726c2b306d9 0x394657f86ba9c9f 0x20b2729c8df036d)) (q (w 0xdb272acc0b0b7e 0x23449f4e499c92 0x180e30185e69caf 0x22404d8cb1154d) (w 0x35ce14b8d729cb3 0xcb2586c6411619 0x2fe272dc6350c6e 0xa443014e5d8cda))))))) (q (q (q (q (q (q (w 0x395e1728e568c07 0x1e0e22a84530f05 0x397e0cf818f06d5 0x398614482ef05b1) (w 0x3232731c09b0f95 0x254c2694c8d8136 0x3694089878a89a7 0x44469841138962)) (q (w 0x94c0078d7c8223 0x2e3c70883209afb 0x39961ca8165031e 0xa7c0d685ff0109) (w 0xc84159800d0202 0x1f22733ce110d1e 0x39a66ed8345069a 0x26bc735c2791ad1))) (q (q (w 0x3c0bf4e6d8c8a 0xe3c6d74e6f8026 0xc243e44e718726 0x1bbc4f24e738606) (w 0x23442fc88cc9ceb 0x35961c98d649cef 0xdaa73cc9cd1175 0x5b45c78e679cce)) (q (w 0x8a46068553072a 0x9341598b909cf7 0x201e40383689723 0x1a442df83090c4d) (w 0x35a46be85e49cfb 0xe4c7264e7f8d22 0x26864d085829c9b 0x3a0617280911411)))) (q (q (q (w 0xab43278b330c11 0xe4c726836d176a 0xe4c6af4b338d22 0x145659985151abf) (w 0x149c03685dd053d 0xdac347874b1c9a 0x154c1ca816d0d1a 0x2bd435e4527981a)) (q (w 0x114c06d89088bbb 0x170431540db85ce 0x1d1617387448e97 0xf641ed856512f5) (w 0x1d143948a9c95eb 0x2a743948aa4981b 0x3a0e17385169c9b 0x17aa5d0c4531741))) (q (q (w 0x30e46b683210c66 0x1dda742c69106d2 0x3252743c7870a62 0xb944ab4e898aea) (w 0x1ecc4ed838308aa 0x220c42788910eea 0x255e11485790aee 0x1f3a5cacb950c51)) (q (w 0x1bbc36083b3036e 0x1e0c3b485830e5a 0x1822745caa71406 0xe0400586fd0926) (w 0x5c2268451089e 0x1dc43b2877b0f0e 0xebc2c182df05c6 0x1b9c39183b313ca))))) (q (q (q (q (w 0x2792249c24f0d22 0x1d8c3b2c45512aa 0x124e24988dd036e 0x1dbc0db845512c1) (w 0x59474584930f9e 0x2a9c501814b02d2 0x1e0c3b489a08927 0x36b43144771954e)) (q (w 0xac40d6877116a6 0x393c1b6827d055a 0x280c1c886910926 0x34343f24493954e) (w 0x109442a83c88ef7 0x137c22389e50e26 0xfb424b87070dce 0x1d9c35e88dd0776))) (q (q (w 0xeee22a81b7137e 0x1dec1dd814b1c91 0x19bc249852b1d0e 0xeee5538a030722) (w 0x124c158852b0359 0xe441dd816d06da 0x23c419f82ca8777 0x27944e784938dce)) (q (w 0x214c411877905ca 0x7f450183bb0fb2 0x2a9c72e81d3025e 0x39740e989570272) (w 0x393c5ca43bb954e 0x2a740a5844d1116 0x23744a881b70b06 0x26c53e86e70dda)))) (q (q (q (w 0x22443ea87b30a7e 0x25561268691109e 0x254454a84430b05 0x29f437386ed12ce) (w 0x26c3f287d70f4e 0xe0c46944438a2e 0x18c0bf49a18f82 0xacc15f8c3901a2)) (q (w 0xb7c22689a10c52 0x24241d9858306e2 0x1a443738723075e 0x23740db8ca696a7) (w 0x37f25a9c14b16a6 0x160424a840b08a2 0x2cc454a8583153a 0x26343918667149a))) (q (q (w 0x6dc35d88dd1372 0x1f3c42887af1032 0x2d4c42a884b10c2 0xa8c337814b0886) (w 0x137c22885828547 0x1bb4387849912a2 0x2adc53e869513ea 0x1f5c3d381510706)) (q (w 0x110c3f287c70fa2 0x1a4472c8099012a 0x268416f8b98812b 0xebc48483b30b06) (w 0x26634886e70e46 0x5463e0814f1139 0x110e54e89531211 0x3dc11c828f00dd)))))) (q (q (q (q (q (w 0xf7c2638037078a 0x30c22384490812 0x18a4130844d018e 0x393c12386910606) (w 0x1f840a881b68187 0x23744d984430186 0x393c33780950132 0x25542ba82a31c96)) (q (w 0x25612681d3154e 0x1c8c0618a9d10b9 0x310435e88dd0e0e 0x1f3c42885170f5e) (w 0x276c1518e4b012a 0x2a9c0e989550aea 0x394c53e4095849a 0x1edc2ba89cb0136))) (q (q (w 0x220c45687d910a6 0xeec1088205012a 0x4bc0a281350286 0x2565538e5d03a6) (w 0x1dac04cc66b0efd 0x1f246be836e8187 0x5163358858818f 0x35f41b4818d06dd)) (q (w 0x376c1a2834d0f92 0x7f404a857b09e2 0x14ec1f686c6831b 0x11242c18585084a) (w 0x39d4385872d088e 0x213c448877508aa 0x6342ba8863110a 0x19bc72e81d3025e)))) (q (q (q (w 0x320c55381fd1406 0x2a9c72e81d312ae 0x39bc3e48e4a831b 0x13c46ed8345069a) (w 0x8441028e890af6 0x25672e8095031a 0x1cb41b686c11785 0x1e0c3b8858304fa)) (q (w 0xa8e3308784831b 0x39d415143bb88aa 0xeee1dd85830e5a 0x20e234ac923113d) (w 0x231a363c37d089e 0x39ec2bd4095812a 0x14cc48385828e1f 0x15dc0e087b31102))) (q (q (w 0x244172870f03fa 0x74c427877508aa 0x70604a8aa71cba 0x1daa04cc7650131) (w 0x264553470f8eca 0x2f1204ccaa70e1e 0x1034599885b1726 0x26cc0db84470296)) (q (w 0x160c39687230d82 0x1dbc426818d08aa 0x376c04c87cf10a2 0x22e204ccaa71406) (w 0x137c38983c90cce 0xef4212849707da 0x1cb422384490b0a 0x63622a8e750e16))))) (q (q (q (q (w 0x1dc61ca8e6706d9 0x20e61b4834d1af9 0x1a3c3b88e651aca 0x8a41ca80990a56) (w 0x15e42ba83451bb6 0x2540e981c109e2 0x26ac1dd870e8133 0x22542a041c1954e)) (q (w 0x10343308e768777 0x109424b83ed0776 0x11242c28745077a 0x1c2c3968747088e) (w 0x17b433d84551cea 0xa8e295868f0546 0x1d1c6dc874519a5 0x39d41dec5ed0e16))) (q (q (w 0xa8c3b5882108aa 0x7044d5852b0d1e 0x280c0c383950a4e 0x70655381d30452) (w 0x223c22a84d313c9 0x15e42bb884f0eea 0x39740e980990382 0x2666418095154e)) (q (w 0x1fd20e0c6b90dcd 0x21941a2834d0a2a 0x296c16542a3910e 0xdc41d886e711e2) (w 0xa8c44582e701b6 0x207c2bd87d50136 0x3a1434542a3909e 0x20e2212c6010522)))) (q (q (q (w 0x125e27883451cd2 0x26c0db85330935 0x1f840a8889d1196 0x118c2b244d38f82) (w 0xc0c32785158c52 0x1a446af8bb50c0e 0x150624d8c408a4f 0x145c428885b0a66)) (q (w 0x134c06d87af0f9e 0x2bd424b84250a4e 0xdba212c3450aea 0xd34269cd7d1cde) (w 0xd1421283931cd2 0xa8c2ba84f115ea 0xa8e102821103a6 0x125c29389091151))) (q (q (w 0x6dc46e86e71146 0x10963ec85751396 0x26c212834d1ce1 0xa8c44188530fb2) (w 0xa8e102821103a6 0x31020e0c1c10765 0x1602212c7ab11d6 0xebc26c85830d8e)) (q (w 0x1b9c39182e105c6 0x6dc29988dd0382 0x227440188b511a2 0x26c3e0887702a2) (w 0x357c2558514892f 0x14563488bb50c0e 0x1a3c34584631205 0x1f0a231c5f91c46)))))))) (q (q (q (q (q (q (q (w 0xc0c28a45278cc2 0xb2454587208a2b 0x118c34582df0612 0x1b5452688cd1cee) (w 0x310435d86bd1372 0x145404d889f0a66 0x15d455385270cc2 0xc243268c0a8c9f)) (q (w 0x20ac2fc84630d16 0x1aec41789b9149a 0x20c42998c410cb6 0x145432788210f56) (w 0x15d404d80db092e 0x118e4d58995154e 0x14242f685cb18fd 0x32a43a28a9d0812))) (q (q (w 0x26cc4ec8951036e 0x1bac376827d11ba 0xb9c1d88a090dce 0x310224bc09b0d22) (w 0x1f0c44f85159636 0x14543d545cb8136 0x26c2e586611042 0x118c1b889ab132a)) (q (w 0x244c4d68aa70aea 0x26410882050546 0x39740e98aa7012a 0x2662958582812b) (w 0xb32151c3710381 0x1974452425584aa 0x145632e885888c7 0x305a2e5c6c11881)))) (q (q (q (w 0x193e3b5883308aa 0x1ae612c8d0f1909 0x147a186c2750619 0x38441a282790746) (w 0x14c40c688490c8a 0x20ec09787650a56 0x12c427888170cde 0x198440b46c78aea)) (q (w 0x1db4363870f908e 0x15e41148a0303a6 0x22741ba84968d8f 0xcfc6bb44979142) (w 0x208445083751cae 0x237437389e48ee3 0x1dc63b887759c72 0x9e43eac7c91cd9))) (q (q (w 0x63470886450746 0x376c33787650a56 0x1c1c1de8b60831b 0x1af4360882b04fa) (w 0x208471c8dc51b7a 0x11543b88345031a 0x30c097869105ca 0x15e450185750962)) (q (w 0xeea0c6caa709e2 0x19c447943bb89aa 0x14ec29e89510cfe 0x2d7c376827f0506) (w 0xdd463d8a0b0c32 0x225422a88a1092e 0x10ac1dd427f90ce 0x2dc26c858311e6))))) (q (q (q (q (w 0x237435687230777 0xef643384550d7a 0x115435789510775 0xd5c16443bb90ce) (w 0xeec37686d70762 0x9fc33d83bd036e 0x9fe3ba82e5113e 0xd5e4b683751c51)) (q (w 0x1e141ddc65d0efd 0x74c363818d04fe 0x2545538a030aea 0x326c2bc8229030e) (w 0x224c3ba8778831b 0x2a9c0e9818d107a 0x63664d8575012a 0xeca114c66b1081))) (q (q (w 0x29d44248e2305be 0x2a74421844d108a 0x1b9c3918a4d0b06 0x310435d88dd1372) (w 0x20ec3d6809b1986 0xec4162835c84ff 0x1ef2162c6ed0dc2 0x1ffc1dec7ab0cd6)) (q (w 0x26c6c288dd0dce 0x1eaa215c575154e 0x10ac13f44978a4e 0x15d404a8aa703a6) (w 0x9fe0c682111936 0x1edc71c83731635 0x84413f883d1126 0x25455381d3031a)))) (q (q (q (w 0x329a0c6cc9b0aea 0x326c0c6827f8af2 0x1c4c28a84de831b 0xfb429683c98792) (w 0x212c42a87670b06 0x111c2058455137e 0x74c097876f08aa 0x15e43e788530962)) (q (w 0xf221f6c57510a2 0x160c2c08451092a 0x102c299884b10aa 0x1ebc2998e091596) (w 0x1c1c39183ed0422 0x1aec35e88dd1372 0x145c428891502b2 0x63442988350f9e))) (q (q (w 0x326c25885790aea 0x4bc0e98095154e 0x63613e82cc812b 0xaaa1e4c1e70849) (w 0xaae33e8681084e 0xfb61b48d651af9 0x264c1f68b910f91 0x38c21f6ce110d1e)) (q (w 0x1fc0d5440b8606 0x14003817e884b 0xebc48489a0884f 0x134e3e484d28857) (w 0xe441b682b10349 0xfb65c783ec89ab 0x136600480131b7d 0x31e1c78393018d)))))) (q (q (q (q (q (w 0x137e00280070309 0x33fa28ac159102d 0x39c2b08b3f1706 0x1fc1d1824f0202) (w 0x149e04081a68a2f 0x1892296c3a30849 0xc363488629061a 0xe8608183a10351)) (q (w 0x271229dc07b0199 0x19fe1d984938926 0xa8a357c09b03ce 0x112a151c09b03ce) (w 0x55424c845114e6 0x1a042c185b504b6 0x254441481b70596 0x237447889b3131a))) (q (q (w 0x25d437386e90dda 0x208429882a30762 0x79c35788250fce 0x70212dcaa70136) (w 0x208441983c9072a 0x26c2ba81e70d5e 0x706553857504b6 0x15d412dcda91041)) (q (w 0x1a6a1e4cc9b0547 0x17da34dc8af10de 0x1bf419384951632 0x16042c1844f08a2) (w 0x23744dc898d0e46 0x275a2fbc5310d76 0x17dc0dc81b702ae 0x200c43b83810d32)))) (q (q (q (w 0xb9c04d81e7116a 0x1a661bf82e305c2 0x17b4457886f064d 0x113422784510c52) (w 0x263439185810b06 0x1b1e34886bb11ba 0x45c0ab87fd0d35 0x1b1c0dc81b7022a)) (q (w 0x79c33586670d32 0xdfc04d853105be 0x20946bf85f6822b 0x395208bc81b0fce) (w 0x1134415862b0522 0x1c242258449081a 0x8413e82cd0dae 0x300c1b68345003e))) (q (q (w 0x45c0dc81b70296 0x206c4168381047e 0xdfc08a88250fce 0xb7c0f3869106e2) (w 0x26c17182e105ce 0x5441c887c88043 0x9e41a2836d06de 0x23c4166827d0e72)) (q (w 0xebc4fa86e70c82 0x6e40db833f0296 0x376c0f386911636 0x45617382df0136) (w 0x8408a8aad1059 0x15d40f386910a62 0x8617382df09e2 0x393c2df83451b81))))) (q (q (q (q (w 0x376c34886290c56 0x1f141c8880a822b 0x388c46440c7818e 0x143c226840d1182) (w 0x1c8c35d89b90b06 0x16fc1f6411791ba 0x17f468a42e19192 0x11346e083ed088e)) (q (w 0x18ac3138345069a 0x13c46ed869105c2 0x11340a5811485c3 0xb842958583022e) (w 0x1c1c278866b1186 0xdfe46e87230d7a 0xfb613c8bb51815 0xd141f686451b01))) (q (q (w 0xdfc41985f7905a 0x113404c437f89e2 0x2544461811505c2 0xcfc16686d70e12) (w 0x9f42788aa70cd6 0xd346e0411586da 0xc8433180150a2e 0xd141f68645105e)) (q (w 0x20cc416876b0f56 0x4340a5836b022a 0xdfc0dc81b71882 0x2a9c04d84f11bb6) (w 0x31040a580c6822b 0xebc37388dd036e 0x4541b88345069a 0x376c0f383c90042)))) (q (q (q (w 0xb9c16f809b09e2 0x25464d81c105ca 0x141f34021954e 0x231a04ac41d098e) (w 0xb32010c9190042 0x2322063c231045e 0x456335884106ea 0x45608a8a85102d)) (q (w 0x384429581171185 0x56471c88c50cf6 0x199c16f82e71082 0x79c55386af0cd6) (w 0x17da08bc11506e2 0x13c408a811701b6 0x326c01082a303ce 0x36e4638371154e))) (q (q (w 0x2a9c3358e3b1081 0x38ec40b411583ce 0xa8c0f380db022a 0x865538c9b0042) (w 0x36e30083a319d1 0x229a010c0211905 0x1acc0ad41159b12 0x20b2001c0e10006)) (q (w 0x26244484117953a 0x7063488c2a82b7 0xb860f981fb0ec1 0xc864468d9d1111) (w 0xdfe34885fb15a1 0xe8e25284ad0291 0x69a1e4c31906d5 0x4c37d43ed91b6))))))) (q (q (q (q (q (q (w 0x1be228bc00f0012 0x17de00780090026 0x1a6646785311135 0x1a6e1d382bb034d) (w 0x18ec357c0f71261 0x387c31d46b38c72 0x1cec31c46c78c72 0x14ac2f68c0c8dc3)) (q (w 0x8413f8c9a8e13 0x1c4e15e85e48043 0x1f22010c0211901 0x76c3d747398726) (w 0x1dc61418ac48ecb 0x29323bac5330f5d 0x259433e481f8a66 0x211e0b487f09073))) (q (q (w 0x9d4427c2ad1af9 0x21de3338d7e90c7 0x1c72440cbf70fbd 0x207c0ed88838b96) (w 0x2c12442c09b103f 0x1e02443c40d029e 0x222e42187df1bca 0x22361ce83991ad1)) (q (w 0xd1c61f86610e41 0x2584620488f8682 0x7943b048b98a66 0xe6467148c583b6) (w 0xd2c46348d1849a 0xc043e4880691d7 0x23ac01048f3860e 0x240e10e83b88043)))) (q (q (q (w 0x1fd2483c3390c75 0x28b23fac4d30aea 0x220c57949238e8e 0x231462387629107) (w 0x1b4e14186d2918b 0x18a24a9c6f7118d 0xd2c44746e38dc6 0x70469d8d7c911f)) (q (w 0x1eda4aacd690d22 0x222c44d495783ae 0x26261c38de09117 0x267e1b5899f02fd) (w 0x1e863d081f910b9 0x26860f381e10f21 0x26fe4108e39102d 0x275e0f381f90f15))) (q (q (w 0x1fe24f2cda70f1d 0x282e009800f0012 0x29360f081db0f11 0x29343c581ed0f4d) (w 0x17de45b85f6949b 0x1d7a505c8971415 0x160c22a878509ba 0xbfc6e84a5b8b02)) (q (w 0x29d66be8d8c94e7 0x1d82542c77d09b1 0x2a2e6d8878903ee 0x2ab66bc81ed0a2d) (w 0x235a562c39d14e5 0x3492568c7a509ba 0x2bce2c285810a62 0x2b4652d853115a1))))) (q (q (q (q (w 0x2c6617f830b0bed 0x3102568cad115e5 0x1e2a579c7c50136 0x1d7a58dc1e503ee) (w 0x2c6e58d876303c2 0x2ab46bc81ed0f75 0x6dc38b8bf6955b 0x41a5a9c14b1667)) (q (w 0x2d860d281ab095a 0x2e3e17f83010f05 0x26ba5a7c217169d 0x303c5664b918f92) (w 0xafc20e85e89727 0x33725cac2b10106 0x296c5688e87197a 0xe6c1db814c94b7))) (q (q (w 0x21240ac88a0829b 0x2b4621a8562876f 0x38125ccc2171859 0xa0c4674bc586e2) (w 0x11546624c039092 0x2411a4c0d8e46 0x338a11ac00f04a6 0xe745de4be597ca)) (q (w 0x305e6da835a977b 0x7943be834109b1 0x1b040868d3089b3 0x1eb40a7883a9857) (w 0x26cc6c582ca985b 0x1cf63a3873d0db2 0x1e72623c2e9190e 0x38aa3d1c7a30cba)))) (q (q (q (w 0xba42b44c7f9b6a 0x2a3c47387b48ad3 0x24ae49582c8990f 0x38aa28bc7bb0a2d) (w 0x28a444e4cbd8506 0x1ef433487b29987 0x1c062f787008f67 0x324a50bca170539)) (q (w 0xffc0274cc5890e 0x2702669c0cd01a6 0x2443c249c18736 0x9ee13d8d5899bb) (w 0x3f2026c0230099 0xb0c3b440fd8aea 0x34360908d748ed3 0x2c62687c5a71b95))) (q (q (w 0x15cc4a14b19860a 0x304e3098c129287 0x351a69dc1fd1bf1 0x3bc6ad4d4783fe) (w 0x34861e58d209ab3 0x195a571c55515c5 0xc74436465787aa 0x356e1e98e0c90db)) (q (w 0x273a362c2110d89 0x75c44349cf83c6 0x6e0ed801a910f 0x3412304c24f0c11) (w 0x91c6cc4d05849e 0x1ce0f480729aeb 0x81c4a3c579128d 0x36061008a9a9aef)))))) (q (q (q (q (q (w 0x35ca690c3d51a41 0x192c5714d738c2a 0xfee1fd86568c97 0x1b6a32bc3cb1ab5) (w 0xc0c68246db9a7e 0x2ade0f98ab695c7 0x111a45cc1db1171 0xacc6be4d0588aa)) (q (w 0x29d63e48a749a7f 0x101a6adc2c30c2d 0x174c39d4d8b87be 0xa7e156829e9b33) (w 0x18e26d3c5ef114d 0xa0c4954da9878a 0x36c66a387fa9b5b 0x1f12539c38714e5))) (q (q (w 0x7743b04dbf82a6 0x37160eb8c409b83 0x1e1c45087c5011a 0x2a443c54dcb8fca) (w 0x2a440ea8dc09523 0x164427a8b709b83 0x379622b8c8496e3 0x2a4a368c4570da1)) (q (w 0x3532201c5950806 0x54c44c4df9857a 0x2ddc5744dfd8f7a 0x1f625bbc615052e) (w 0x2316462877912ae 0x26124abc5310b01 0x127c55849858736 0x38360ea87b69c13)))) (q (q (q (w 0x1dfa70fc1dd0f09 0x2c82711c8c305d2 0x259c5984b2187be 0x38c624385229c57) (w 0x259c1ad8b0117d1 0x37242ca4e3b8dba 0x2ac2510c4e71442 0x39262438ac9146e)) (q (w 0x2bfa368c2e90da1 0x28dc5244e538a72 0x292623089a719f2 0x3102596c4cd1659) (w 0x20ec3d6876d011a 0x1b34000825c9caf 0x611986c3062e 0x35a42d487c90c75))) (q (q (w 0x1d8a119cbbd0d16 0x370454887a703d2 0x2a744b48bf684bb 0x1ef218bc1530a66) (w 0x1f32345c7dd151e 0x38e43ec46c39cae 0x25a61448d7c8d9b 0x3532548c09f1be1)) (q (w 0x275c3e74dc1846e 0x7dc3b74df19342 0xb1c74182cc9caf 0x3976102899a9cb3) (w 0x381254cc0a51531 0x8b249cc5311272 0x8446f54e65814a 0x1ebc0b288469bd7))))) (q (q (q (q (w 0x211e64787cf03b6 0x24b603287831259 0x282613e83711411 0x1e9a647c36f06d6) (w 0x1bea733c17302d2 0xec2734c16f02c2 0x395c3c848fd91fa 0x1d963b287ce9caf)) (q (w 0x56428689671c01 0x39b610881a49c03 0x2142737c23706dd 0x79c3d347758eea) (w 0x1f723b2c76503e6 0x1974738c85903ce 0x5940f386e49ceb 0x257a73bc765108e))) (q (q (w 0x316a4afc5ad0b5e 0x1c8c08689670e6e 0x1cde2298a9d16d6 0x3322548c6151521) (w 0x34a288c5110e0a 0xdd45af47058422 0xf9a741c5311cf7 0x1a1c3794e8587f2)) (q (w 0x216473d88c88de7 0x101a73dc70f0cba 0x36ca744c5c10092 0x3d431f4e8b8456) (w 0x12945584e8d81e6 0x7ec0fc875e9d1f 0x5cc0f98e689d23 0x5a473b4847908e)))) (q (q (q (w 0x29842b14e778eca 0x1ebc0f8876e9d27 0x9c44b442e185c2 0x2aea4b4c2db05ba) (w 0x41c0d64e958c8e 0x3a66245863e9d2f 0x52220bc4170a41 0xf042604e9b8946)) (q (w 0xfec2384e9d878a 0x169c2d486249d3f 0x3a8630686288b4f 0x29ea751c3f707cd) (w 0xb9c30e4417882e 0x1a5e13e86968c3b 0xf72089c1131c49 0x13a427388bd10fa))) (q (q (w 0x3a962748e9c9c4b 0x1b425a3c5ef168d 0x5dc62546d18122 0x3aa60f7875e9d4f) (w 0x1d82592c1271649 0x1232755c1eb03ea 0x3aa43c4448d824a 0x37061218dc09d53)) (q (w 0x1cc2756c2831d01 0xf94261473185d6 0x370611d8dc09d5f 0x18ac20382730095) (w 0x9ce1c18a288097 0x19e4758c64113e9 0x9e4521863a9d67 0x944125834e9487)))))))))) (q (q (q (q (q (q (w 0x211413988489d6b 0x1642139c7ad1086 0x12045614eb78412 0x3aee10785909d73) (w 0x1be60b781730df1 0x130275ecc050b21 0x2c2c5164ebf87e6 0x1cc61c187309d83)) (q (w 0x21e645b887907b9 0xf1c1e2801518ad 0x3b0e0b98a5c916f 0x422762c6350659) (w 0x2c2084c1490666 0x3aac7544ec78bf2 0x1eac624882c9d53 0x2282624c8331056))) (q (q (w 0x2282764c8cf17ee 0x10bc20d4dbf9b7e 0x8a611488169d97 0x1434661ccc31135) (w 0x3b364c689b91d92 0x1322150c2a10c51 0x226a767c02f0056 0x1b9c14188dd1c72)) (q (w 0x2182600c3b11802 0x1ebc428885b160e 0x221c3c34b0790ba 0x78c0ec87609da3) (w 0x3b5633088cc9da7 0x1c5c76bc1590a19 0x1a5476dc8e71db3 0x13040868477132a)))) (q (q (q (w 0x30141fb8c750b7a 0x74c2c685a71512 0x1b245fb458d8a56 0x1df40ac840d011e) (w 0x11ac44b87db1166 0x16522d3c44d08be 0x155c29585a70b1a 0x1bbc5c68c808b1b)) (q (w 0x1b26206850b0e3a 0x216c3c0845517e5 0x3b3c1f34edd914e 0x1b263648edc9dbf) (w 0x3372568ccbb15a1 0x1b6448d80910776 0xeee206850b0e3a 0x1a5266eced51055))) (q (q (w 0x3a821ddccdd0776 0x1f62750c9c10616 0x229c3cc8d8917ba 0x36ec3ec4bdd9046) (w 0x230258dcb1b0f32 0x216a6ddc82b0cd6 0x214276ac8a703ce 0x7ec4284edd83ce)) (q (w 0x7ec3c04ee18eee 0x2b2c4b28a289dc7 0x229c6c487d906ea 0x3b9642988a91126) (w 0x1f7a76ecedd0fad 0x29a45534ee79daa 0x245471c85cf0112 0x2c143608a1b0ef2))))) (q (q (q (q (w 0x2b2c0ac871d0e32 0x229c6c487d90bde 0x34a534c8a91126 0x2c2c5144ee985f2) (w 0x1e440ea87ce9617 0x77c3c44eeb8f5e 0x54c1bd8de29ddb 0x3202778c40d1ddf)) (q (w 0x2142779c9e503f2 0x2db42c04c6998d2 0x28a42f78a0096db 0x2fdc2068b8b10ba) (w 0x1d744b3872d0dde 0x1604392898d0e46 0x21441ba8cc29deb 0x2cee59d87589def))) (q (q (w 0x1d4e44e87531ded 0x1bbc77a8b8b10b5 0x28a277bc5810e5a 0x79c3f084531676) (w 0x114c60c4b3b86ea 0x103459d885d0f9e 0x15f43a98ef71dce 0x2576048895c8ea7)) (q (w 0x2cee1b88b350b0d 0x1f8260ccec11985 0x2fda716c89d1c5a 0x1d744b3840d1402) (w 0x2084047892e9403 0x1cb436082170eee 0x2c2e5858a2c9d83 0x1c9c39289d9131a)))) (q (q (q (w 0x1eb46b082729dcf 0x2132139c8491086 0x19844c14d6183be 0x3014101895a9def) (w 0x2b3c704856a9df3 0x1d82704ccf10ae2 0x10341418eef1d02 0x83466e8efb86ea)) (q (w 0x29845538ce703a6 0x14ac3498ce50c26 0x83474087769dfb 0x2a9c673828303a6) (w 0x3bfe672861314c2 0x3c062ca846b0eed 0x3bf444d8eff0d25 0x366c3494efd86ea))) (q (q (w 0x1ebc77882831b37 0x14ac77e885110b6 0x2fa438a8c7a9dfb 0x1c5677d87bf0f02) (w 0x216c3d782831de1 0xdd474047158e2a 0x226c42887770506 0x2ac423b87151df7)) (q (w 0x3ae467381d3041a 0x37fc553852b1dfa 0x378a38accf10ae2 0x36fc601840d1386) (w 0x1c5446788a110c2 0x15c46ff8aa70a56 0x16cc458471586aa 0xc4c39a80910da6)))))) (q (q (q (q (w 0xa0c23b83750efa 0x376c42b846b107e 0x225c45988bf139a 0x3be42ca82510b4a) (w 0x2a9c29587150406 0x22f22d9c5711bfe 0x3be44588ddb0cba 0x2b042b885b31c12)) (q (w 0xa0c63f45b38ae2 0x38e41898e508da7 0x1efc04d81d91b0e 0xdd46da86d30fbe) (w 0x16cc29585711b36 0x1cd63698d9a8e2b 0x1c5442d87af06f6 0x1c5629585b30ae2))) (q (q (w 0x26c4f0896f1b09 0x7646cd877d9b06 0x1f5c44d88510f6a 0x1c562d985710e2a) (w 0x16c4133833f0001 0x246c0dd844b059a 0x1e9c3b885d10136 0x1a943838a1b0f72)) (q (w 0xddc1bc86d90d82 0x1b4c38e87191dde 0x36d42068bf70506 0x1e9a000c62f19ba) (w 0x1a944458e3913c2 0x11dc286871d0d82 0x339c0e982231562 0xd546da80011d72)))) (q (q (q (w 0x37fc553852b19e2 0x62d985710e2a 0x1df40e981d71e01 0x43eb889b0f6a) (w 0x16cc2b88dff154e 0x15c44e187348003 0xee20ddc52b119e 0x372c1b882df0446)) (q (w 0x2a9c369809b1236 0x1b040dd88611bfe 0x36fc5fb871d0db2 0x446788a10fca) (w 0x2b042d985710a56 0x5643b140018ae2 0x10341ba8de31d02 0x1c5c56541bb8506))) (q (q (w 0x10340dd87cf122a 0xdd41728c008377 0x1f7c42d878102b2 0x6ee77d8a030376) (w 0x300c3c382e51b79 0x6ec45087e510c2 0x74c10d82191406 0x169c3098595154e)) (q (w 0x15c41aa852b0b1a 0x43c47042678aae 0x169469c43799bb2 0x169e4bc8afe8b1b) (w 0x15c42d98ac104cd 0x18002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,41875611089513646519732341033422831675),(1,1683603422718953213516427619811334),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,2535548817783202240660741470543901),(16,123160269013145),(24,67103352950434546278785162),(25,999917878962176135),(32,65289410570967669760229511),(36,7822338328240803946633),(37,40047821160975727666214591715507044486),(38,114910240563337),(41,309514329630138465305336471574),(43,55497419007053436558229601451265015874),(57,3166841946425577600608726120151796729356886022),(58,9187564047075276095689),(74,539807147055730809612118065302),(76,1585388571379499040),(87,95668115996815),(88,8781713157805590659276),(97,1179664),(99,166029410197518),(109,9335174031210683146397),(114,4503239689706928515274841466798220),(115,8117414157133615882380),(120,1022419931495751815),(125,1099011914909573335),(126,1094495120471548039),(132,534854175943384603354314457224),(136,10551929449170115747865),(137,963857191876878359),(138,1053965472737525835),(139,12987588745134581661728),(149,64683988425964372960100495),(162,12885426231),(166,7121240444704224657556),(168,8855419025868774957083),(173,16913186940),(181,8966104026352293486731),(184,1053962720066658451),(188,8966117539350199099539),(190,878304192523108507),(192,981886983952629915),(193,122060556427459),(198,1360181098864492558),(217,104575478007447634317598735),(221,38884340917419118315274874190911889440),(224,8670987650769452613770),(276,1523770),(281,626471413319574983329378107560),(282,1026919682631073959),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,11419319741546961422224856298497859665496098856992),(287,122105197422654854925770786),(288,873791246241448070),(289,873793445264703622),(290,873797843311214726),(297,107214464712872),(298,1360178899841269774),(299,2089335797133173826439968242941962),(301,1785946),(302,711654513233231905),(304,11678318759),(305,11275657350),(308,1621361843598065703),(309,11879637126),(311,15637733519),(313,41875550224941885589340250843793276959),(316,136905573990569),(317,128103306305670),(319,14967037982),(323,163425616307353245215308726278),(334,837765199746654346),(335,1053939631262097546),(336,596759038655833440422230089894),(337,14967038042),(341,517249969260297448407461202620828797698114),(354,1059696320886729280101571313679),(359,1076463127426900143),(368,864776900026572833),(390,596758433787095266784433242256),(391,1080969475564880044),(392,4624946526731039330177480918401192),(395,34156102444244243623182365),(397,1099011913835520147),(399,102266662445202),(400,1982678),(403,517249969341432039186687935647780430217282),(406,1121530463943221474),(413,37781330205429361757511722),(427,1032515439619671655611617468447),(428,11585037196439035723823),(444,19647258425742143007178777),(447,8892389112049741201553),(448,123617277192009961460531234),(464,76472675473257231524511897),(465,8154420235271450837128),(475,9298140900131283918875),(477,5030617003535770068774339136061487),(478,1277980),(484,1094478076094881946),(496,623994324130717185555184304282),(497,2069018727022511956627962493747206),(499,13423403142),(502,4624926718783162843926515575586956),(506,68916963067816319242567830),(509,1135044011537080521),(512,1094502817254269129),(513,4564091869069705184797558127599756),(517,72845455256526777952116878),(521,62871706699349633019265160),(523,8634076146574324023435),(525,128657491853515),(526,119860459298954),(527,8634076146023963771018),(528,128657491845258),(530,66497856833787026402918545),(531,981871590655615111),(532,564568668182832001053346758809),(533,96723363809133160428855328),(536,1071985919098724522),(540,68010268631032906560807060),(545,4169401060404110942240),(559,8892357587952331268290),(561,15033376864),(569,131956429430928),(570,1067475718978773158),(574,282280555275775397087943393298),(582,8966117537701803843731),(583,981902380739747986),(584,1089990970819895442),(585,794777152295140920940162179086),(587,16644276252),(589,10588913034053053308957),(599,9335146994218279608473),(603,119861331779735),(615,12987070831177098764368),(617,564566551271195428713596698780),(618,6899861494274374975636),(620,477896845173195353846318374943),(623,981886983952621703),(633,616566985757479887895810031776),(640,74961702850856956909060248),(648,32342123351451900437905434),(649,1139547611231772898),(650,837719562094108699),(651,810742502202245148),(654,8412584591307564245127),(655,837768498281513018),(658,986391134678106271),(659,66498483964537087903039633),(662,76472675437228434505547921),(669,53198639728292136364368008),(672,32342160285446053338259470),(677,9335079443522806939842),(678,8412710713539151020189),(691,1135030266232520860),(692,34155991763778151293124625),(707,2535581007247682056356713288040480),(710,1071985919300157644),(716,133597307232307),(717,8191322730068435910791),(718,1982691),(723,8458542304514273427586987711750170),(733,1771099121151472033814),(737,1121530462063894697),(738,136355549880488),(739,131957033337000),(741,15975290212992829071374),(746,8191142586633432539271),(747,6494042137350315819142),(750,1292595222710714416),(763,1080962878159519856),(769,8781708637711678005421),(772,616566986126356214876518875309),(773,1080994218401956011),(774,1135037413930541228),(775,1135039063399170220),(782,13577312604388730609711),(785,130307766091985),(801,297140974714950986839901093940),(805,76473524289237686672859340),(807,623965304708415998803279527983),(808,139104932823221),(809,626472622208523650349258932396),(810,8781501455634198216843),(811,75264524673636264870224048),(812,1135043461982617780),(831,19647073926784454924427278),(837,86444025976190899132301334),(842,16644784218),(843,1860080661596823626),(844,9298212975316300472413),(845,41875144472763757057525538908229812372),(846,15089733908562725388294),(847,4612172457219889520669),(848,3023169),(849,3514655),(850,3547451),(851,37783101309053563839332412),(852,3219725),(853,3350797),(854,3481873),(855,14161494195),(856,3547409),(857,134156727894202),(858,264946977058374068947021676561),(859,3547421),(860,31133049948863736691679246),(863,76471679376098848704438396),(864,3547423),(865,5801308944722386652897029327806496),(866,68917073752772812697968785),(867,1099011914909302964),(868,318541517716459587860921323810240384598048),(869,8228094636420488282251),(870,708169408146739459364267352096),(871,3394610781114079592462),(872,4612194984013112664081),(873,391236204469162750377305006127),(874,3481903),(876,3547439),(877,72846562277375322143342768),(878,3383611),(879,1445688469694529562),(880,134156727959762),(881,1032514839326225955247297888316),(882,711649014735487006),(887,3547457),(888,14942313105852063088706),(889,5132046388762307148335130596581552),(890,80273610948710),(891,139104932995265),(892,8855279415932480438384),(893,702641815480746012),(894,15052993570294320398402),(895,7464753750029814604696945645330446),(896,309519165923789306921090285597),(897,1508768004556062768),(898,62870636581023926715531404),(899,3481935),(900,71637008782007446792429600),(902,1558361476728324187),(903,16644522042),(904,1071985917487882413),(905,8781708649255677567146),(909,3514715),(911,1139543212648366288),(912,1116991675178483832),(916,3023201),(917,1053922586415644778),(920,309519165923766788923356061713),(921,3416427),(923,36890437932898286844190553024254697498),(924,76472970657206052846985384),(925,1917155),(926,13614161041142954975246),(928,1139543212648267957),(929,16040878255),(930,13577312604388260847663),(932,1026942225639629000),(933,8892402614602017669289),(934,1013416029702013078),(935,136355885326525),(937,39881586497194622075494848099743629371),(938,1139547611231781084),(942,3383659),(946,864778000343506977),(947,436897544447148049),(948,1080969473349263407),(952,94904624852840169098043423),(954,8043645193034236928064),(957,9298140884736309698590),(961,131951059804241),(966,684627416971264024),(976,8855301930079440609313),(977,16644243480),(980,11585118278274758623261),(985,14362574876),(996,1026919683100868776),(1002,626472924476817989062301679784),(1012,549693740342247169280119881782),(1014,837749804301860922),(1016,864771402066083904),(1017,1558304301049856026),(1018,4624941567414025805824533147648086),(1020,981864992377716826),(1021,1008886590141939808),(1023,1441187618846146589),(1024,8892402621749313249456),(1026,32342160285460896812359702),(1027,8633923006042299809964),(1028,8633918497494601515146),(1029,1135006073687965820),(1031,1504264404458881094),(1032,8264925050529462878257),(1033,71939498793112749145948328),(1034,1080959577744744497),(1039,3948040130967558660110),(1052,1562817797959811164),(1055,9298276039463032750258),(1059,58035339139943329654644769),(1063,1026919682966642856),(1073,1049464069583937707),(1076,707150362641645626),(1077,9335079445721964413122),(1078,9003105611335123452051),(1082,4746529559774594979481672800354320),(1083,115),(1084,1080980472493310064),(1085,7708172360418669915138071471022162),(1087,1134987379708313724),(1088,104580717184511244448808986),(1089,37782879876034095910985742),(1090,3948040130968632418333),(1091,4169446095848346984465),(1094,1139535513248047272),(1095,12953419929),(1115,16309051578),(1116,3579078221848289452046),(1122,1008893188419747873),(1123,248),(1128,9335151511563211907253),(1130,2031858),(1132,1094495120471548102),(1133,1026942225639678146),(1134,3383583),(1135,2629919),(1137,1562817794536857632),(1138,1292568831210160160),(1139,10551947470165694996502),(1140,238048629882912),(1141,1581209),(1142,103366643826715),(1143,8412692696941886718105),(1144,3383599),(1145,4888640139334331138165801559138478),(1146,981886980193509403),(1147,2892063),(1148,1589796509132775446),(1149,71938244396500788295458962),(1150,19647258394225192691089440),(1151,8966117539901095993546),(1152,1026940026280878283),(1153,869298093987930257),(1154,4787213233618450788608549353701516),(1155,1094498966950027442),(1156,1441214007527989280),(1157,14206428078128464511811598),(1158,58491143531467689428359097886580678744),(1159,68916963040788673358667911),(1160,1753209),(1161,2031830),(1162,10551947470165694996494),(1163,86441775180659589822799886),(1164,121),(1166,1008911880251637793),(1167,226503757791264),(1168,8965991420966902775942),(1169,15938549891768062181424),(1170,138555110105300),(1171,999917328803635350),(1172,14027382918),(1173,14508844018487257410519054),(1174,326702146072350046251266867404610161999904),(1175,10551974489564368805902),(1176,12483715218),(1177,139104596893867),(1178,2629947),(1179,37782510824073876090470431),(1180,37783211944481459865616416),(1181,68917073739262014017216666),(1182,1139547611231568050),(1183,19647258394216945615552526),(1184,8855450587357031080093),(1185,1013424278857834649),(1186,1139544862318362829),(1187,968361891486441614),(1188,8191322730618527367321),(1189,5903674260600472125494),(1190,5866722219609307922478),(1191,64987179116067311202762888),(1192,3514721),(1193,16980517057),(1194,71032620132100024831377546),(1195,12987070831177367224352),(1196,125907034644600),(1197,8892344075504450085024),(1198,2951812344557387202577),(1199,3874280170224311721998),(1200,1292586425543950368),(1201,1445724207648047164),(1202,3121499),(1203,3383643),(1204,71939498824640145560748174),(1205,1562782060006162458),(1206,3416379),(1208,9298240007366338158752),(1209,1139531664957218976),(1210,29319845722916825407553568),(1211,1445681871819423758),(1212,1414228693312036890),(1213,16980418780),(1214,12885614656),(1215,14362869824),(1216,14362591262),(1217,80273610948662),(1218,869290946961080477),(1219,1139516820342284448),(1220,869297544030847121),(1221,76171514199768713148104873),(1222,3416445),(1223,8892357580805304238225),(1224,15101272217),(1225,16980418748),(1226,16644292638),(1227,8191142586633432547467),(1228,8191075032088930623635),(1229,8191196629828960985235),(1230,1139516821147631770),(1231,65893393987040002270527634),(1232,864774697848676383),(1233,842260551895662682),(1234,8191196638075298168971),(1235,122060220686486),(1236,1062978718233223343),(1237,16644571200),(1238,16644833376),(1239,1139547611231699122),(1240,19647258394225192422604814),(1241,3383631),(1242,2892111),(1243,194069171585038),(1244,3416411),(1245,1139547611231748312),(1246,2744607),(1247,86446239720561344015237151),(1248,1085473624679514269),(1249,1134992872366907451),(1250,2398292919958622093326),(1251,121508115734677),(1252,66196252509633430609363084),(1253,8265123215508995563547),(1254,16309330130),(1255,292759816382890001),(1256,8892402627796022984838),(1257,999917329071677587),(1258,837756402579324955),(1259,711652310518341665),(1260,3481969),(1261,1135030266030686301),(1262,1071985917487980717),(1263,106115020226720),(1265,16644415640),(1266,1245208),(1267,6494024117452704669832),(1268,76171219038350531997565097),(1269,8191322730068637335705),(1270,16644571309),(1271,864788446912544912),(1272,1425575),(1273,999917878962053270),(1274,4612208486566060326944),(1275,119852807610407),(1276,7969930299079226892424),(1277,76171219038350535755694252),(1278,226503757889568),(1279,2398346977998832664602),(1280,124825575853866127322488891),(1281,86871082655759),(1282,846779545692659851),(1283,11142315338119445266446),(1284,57128054056024804384047118),(1285,981883686357368922),(1286,71939720181062681064751242),(1287,8191345281055680061599),(1288,3121467),(1289,1071985919098314891),(1290,1071985919098216587),(1291,67102245961128243788775583),(1292,12885745728),(1294,1071960626908471438),(1295,1071952929991499918),(1296,623995230345407997769086664860),(1297,122060489121946),(1298,1139544860908855483),(1299,869298093920878737),(1300,14020088508102268911676),(1301,1094495120404332698),(1302,13577366650333239574576),(1303,68917073748282960992985282),(1304,999917328870465671),(1305,76171182144862937689759914),(1306,9039931536143424225474),(1307,8412728726839155589314),(1308,9187505493132019597506),(1309,1026942225236975816),(1310,8412728729038447247554),(1311,136904768684149),(1312,874060931337305936670510252112),(1313,75264635376617605148704920),(1314,9187577558973133029576),(1315,1562766664964194318),(1316,564568668182809485801707192465),(1317,9150454358654194024600),(1318,711654513232846881),(1319,9298280542513307254996),(1320,8191075032088930558091),(1321,1013431976446238880),(1322,869297544030929050),(1323,1013431976714641568),(1324,76473450479740094625972418),(1325,871585959134110364018242494496),(1326,1013397337668722827),(1327,8966117539351138853014),(1328,133605831188693),(1329,8966135555399117086874),(1330,999917328870744214),(1331,8154384215269987958920),(1332,2676413411521446186661704210911734863613091872),(1333,999919527894032538),(1334,27808651491856696322809878),(1335,18136064199188913963876366),(1336,8302034753246612430993),(1337,869297544030838929),(1338,76472970675220451356410024),(1339,1292566082363932698),(1340,9187491980683735875734),(1341,8634076146574324023500),(1342,1441220604597633053),(1343,133605831123122),(1344,2951812335760220307470),(1345,62871485144761566481203340),(1346,810742502202146832),(1347,8412728726838417309849),(1348,623994626362167588914137374928),(1349,702645114417979425),(1350,2730433392477196206094),(1351,10551803340134145040406),(1352,1058442681200550027),(1353,515043509127709532471063355532),(1354,12765709902292852490266),(1355,29319845736440270149648410),(1356,8191142586083274047633),(1357,986376289995956366),(1358,1585329197751697440),(1359,5866758253904959512715),(1360,194069171617862),(1361,3579064711052293357600),(1362,1657386792527921249),(1363,1425454),(1364,309519165923789298674753200160),(1365,1873550777474809888),(1366,54408008319310178454085665),(1367,1589839395724034140),(1368,8191327264458147430594),(1369,1589788262728417302),(1370,1950127362490499101),(1371,563003285641371677),(1372,76171219038350535755956428),(1373,75264635363107906382389448),(1374,1121520017039089872),(1375,1562802403186180128),(1376,16175161566),(1377,9187491976835109552322),(1378,1139516820207952017),(1379,62870046267194771252543623),(1380,1058469622188753101),(1381,12765561280205473407007),(1382,9298276039463033012434),(1383,1013428677173059743),(1384,9298167940976811319440),(1385,3579082725450802528270),(1386,29319845686892974311727121),(1387,436899746356125713),(1388,134156727763125),(1389,3579064711052024610830),(1390,8191340772507713495179),(1391,68010268676082650085654722),(1392,5132051340522759500811255714250940),(1393,75264524673627466696597649),(1394,1013431976244936864),(1395,869297544366383261),(1396,71938244450550581296488618),(1397,851278747542053002),(1398,1288047087694594065),(1399,1292583126337929242),(1400,869291496716894365),(1401,708177870553815886262413033503),(1402,1139536614840287388),(1403,133055739748507),(1404,71938244450550581296488621),(1405,1013431975707648145),(1406,1053937981860438159),(1407,1032515441575152628765896966170),(1408,134156726722611),(1409,2951812335760220307473),(1410,4169297444625050714129),(1411,623994323983066653078063677499),(1412,9187573047126564462797),(1413,7708226831593123118503808989888592),(1414,1878135743177261116),(1415,1589839392301080608),(1416,74054491540395679445123098),(1417,1292601820317450300),(1418,309520072064724675183499501597),(1419,7342218522535402225678),(1420,869293696008462448),(1421,1008893188151312417),(1422,1139544860908806301),(1423,76171182144862937690120394),(1424,999917878961037335),(1425,1013428124329910414),(1426,8191322730618527293575),(1427,999886538719502471),(1428,1085473625619144864),(1429,13577366650333239771233),(1430,999917324843294803),(1431,4169432579004432777248),(1432,12765709898993713274909),(1433,32342160285446053338234894),(1434,106115489857585),(1435,8781713157805590683853),(1436,15973671071),(1437,262724574358461199358865329435243954282528),(1438,972895731106177177),(1439,9335079443521531822237),(1440,1558361475721683018),(1441,810742502202261534),(1442,1441205211435073561),(1443,15385147571206445949020),(1444,14020088509751939129436),(1445,1139516820409286813),(1446,73148203422957272563351750),(1447,1085473625686122641),(1448,76473450479736795956920521),(1449,46849823527679850008797198),(1450,68916704736828746720600217),(1451,8892402627796627103889),(1452,1139544311555875029),(1453,1139544311555645621),(1454,37783211944482009621430304),(1455,37783396411922745173442592),(1456,465519862336850895076083253388),(1457,1950141653927059482),(1458,1139516821147566234),(1459,1135043461982617789),(1460,1089973925906169995),(1461,29319845686869884500394006),(1462,3579082729848245190688),(1463,73449401720555920811966598),(1464,596756016009306079610210091161),(1465,846779546028187787),(1466,1058449279075721355),(1467,76171182131326297667141807),(1468,1058452027854921882),(1469,72846193360509896198996128),(1470,8929224050653896777929),(1471,10588994098295986184221),(1472,9187505488733838868674),(1473,9187505488733100589209),(1474,76171514204269013838307544),(1475,9298280542513911234761),(1476,76473302905787504613982402),(1477,1441220604597854240),(1478,11806479192865622065184),(1479,869292046472192081),(1480,626472924476817994559859818664),(1481,9298276039463033053394),(1482,71032730812560617791135882),(1483,1589821252104175642),(1484,106114483200145),(1485,73450582456301171074187318),(1486,626472924476854024459007885506),(1487,131957100626094),(1488,4169432588352093552672),(1489,10551785325185745502233),(1490,1067475172176052429),(1491,626472924476817990714052501698),(1492,999917328870719511),(1493,53199119357155448965939336),(1494,8597182656227613229250),(1495,1085496717376938195),(1496,1121529911972421813),(1497,5132066197314388150353245138157755),(1498,1139544862318100653),(1499,626472924476876542457144828104),(1500,5940414605465745891388),(1501,71939757254709658328088714),(1502,1139544861915488429),(1503,1121530462131069129),(1504,8265136760399987286172),(1505,1288114707726852110),(1506,14020376745076094410843),(1507,1121529913046376658),(1508,1121529913046393045),(1509,1085498367650955433),(1510,103916332540050),(1511,869298093987979421),(1512,1094477525197996179),(1513,27808651491856696255627278),(1514,133605830336563),(1515,1089990971155439762),(1516,1094495120404078731),(1517,73449401725068866288173190),(1518,38884462676249622563154492961480728608),(1519,626472923923402159352547131552),(1520,1139544311153000629),(1521,309517351944471313702795296782),(1522,9335151511563211866289),(1523,72844938756707061037490322),(1524,12765561280206010277917),(1525,1932106369059225632),(1526,16643940406),(1527,716158662817660982),(1528,1058448728716075162),(1529,309514329630138468605683433504),(1530,14020088505352482938909),(1531,1558304301117038618),(1532,712758),(1533,1058448728715903115),(1534,309519165923712737481087778833),(1535,1445681871819456526),(1537,9298212957725321977899),(1538,8412728729037172129949),(1539,851283146058317978),(1540,102816485294234),(1541,98967590600758),(1542,1589823999741927438),(1543,133605831155925),(1544,8781442908838773792903),(1545,1085463728873529489),(1546,1058449279075868826),(1547,94906506713487256108621874),(1548,34714767550435430527016377876169237282150339526736),(1549,8892402596458196713614),(1550,981904030141407378),(1551,8892402596457726746766),(1552,1013412731167154318),(1553,1630361895557619754),(1554,29319845736440270149992480),(1555,1094478076094881962),(1556,842260551895662646),(1557,1950141654933700639),(1558,8043618171433854951451),(1559,1094478076094660755),(1560,869298643206905910),(1561,70427603630808318149271692),(1562,1121529913046163637),(1563,67103352950413653208907911),(1564,103366643761299),(1565,1855536378965327904),(1566,869293695672983606),(1567,106114416058422),(1568,10551947455322220896270),(1569,5050869701673777107024439084695687),(1570,1441255788969852960),(1571,34155991790795351010713614),(1572,5111761502066994175337067939487770),(1573,67102541172092063523791002),(1574,1008921229120831632),(1575,9298023808193931870364),(1576,9298023808193931911324),(1577,67707778714526292569571424),(1578,873796744135131270),(1579,1094498968359354514),(1580,14564253830),(1581,999917328870326406),(1582,1094498968963571890),(1583,1094498968963571893),(1584,8966135553749580988562),(1585,71938244391981243870298246),(1586,8892402627794479456427),(1587,8043748777478558138458),(1588,8043645190835213647905),(1589,8929093429219252453522),(1590,968376734960574611),(1591,48060409819999336426815512),(1592,76473561110659443088392348),(1593,42041784876348427154792627861454028955),(1594,1049460773398061206),(1595,999917328870326415),(1596,1085464278964977830),(1597,96718677547955175890878481),(1598,117657945956491),(1600,1572928),(1601,1835104),(1602,1504258906229702670),(1603,86446239585456102966550550),(1604,1966192),(1605,1008885488952279121),(1606,4169256920474808737814),(1607,463043377573595008880301309966),(1608,1753142),(1609,999917328870269063),(1610,1753174),(1611,1753191),(1612,102816283992218),(1613,214),(1614,12987070831177165439005),(1615,19647073926776208520060942),(1616,5111724360241326109880550195560603),(1617,12550840490),(1618,130853629149353),(1619,1294366),(1620,1504264404458881038),(1621,2064508),(1622,4612208486566060097565),(1623,995415378779332754),(1624,8781492448434943377550),(1625,96218677321870),(1626,8264857502583775559738),(1627,1585329197751664672),(1628,9003105614084372316335),(1629,123159598211216),(1630,32342160285461448380243994),(1631,596759038582136557562832109744),(1632,75264598406566064974086294),(1633,940906974040123966614305194044),(1634,8966117539351071154311),(1635,1071953480082866335),(1636,1504261105521393734),(1637,1504261105521393678),(1638,8191322730618527391891),(1639,8966117537147685855366),(1640,792729753094307974),(1641,435805674616520401644369838214),(1642,8191322738864864575623),(1643,8080642281020750913695),(1644,9187505475537350262919),(1645,1121521664494239879),(1647,8670987648018593210506),(1648,986391685037899935),(1649,9335151511563211866284),(1650,16175194339),(1651,623989790068521253647527706780),(1652,1139547611231781052),(1653,7195099482442733838508),(1654,1071953480082858126),(1655,8781708649256550097071),(1656,1135028616763613340),(1657,8633787863964255625246),(1658,67103352950441140932509842),(1659,788223404620783751),(1660,8412728724089973784721),(1661,1085497268139327657),(1662,16443531443),(1663,65289410570967669760229521),(1664,596756016009306079611686912194),(1665,139104597278901),(1666,1504255606821888014),(1667,8191345281055680061597),(1668,599230082440865976838977642696),(1669,1139544860908757149),(1670,968361341193633816),(1671,1094502817254269082),(1672,8781442908838841090191),(1673,131955691233424),(1674,1135035757280059467),(1675,1071953480082833547),(1676,15772401839),(1677,8191327264457475932294),(1678,941344690761965702),(1679,7969961829224554872966),(1680,8892344075503443116185),(1681,1121502421631352862),(1682,1134986279256858705),(1683,1121524963029123178),(1684,58639839069350577686372486),(1685,131947905556534),(1686,869293696008462390),(1687,564568668182809485254904529056),(1688,1288055334098952214),(1689,716156463526002742),(1690,702640713217220636),(1691,119860794843274),(1693,716158662683549838),(1694,130857656164570),(1695,1067478468093370536),(1696,71937580309205586516508806),(1697,37783101309056312685330464),(1698,7084252339176946802713),(1699,999886538987937931),(1700,8191142586633432572043),(1701,15973703839),(1702,76171182144862937689718954),(1703,39549157744366023161490262293113553030),(1704,71939498851661743459262606),(1705,8043492070650799120522),(1706,711653963477475462),(1707,37783211917454912755327005),(1708,103366643605651),(1709,131957436268591),(1710,15973753047),(1711,1139543211641364653),(1712,878307482668359705),(1713,15973703895),(1714,1139541010403442861),(1715,68917073748281861346967709),(1716,124806650757288),(1717,9150566931049000927325),(1718,65893947393870761792094364),(1719,4969792058857104899104776041726098),(1720,8670969634171383144587),(1721,8670811983992216232071),(1722,71938244396500788496711814),(1723,968380033428299918),(1724,810742502202212376),(1725,1053941280395296874),(1726,1026919682631098536),(1727,942134),(1728,986394431937814670),(1729,981870484633411611),(1730,86446239585456102966550542),(1732,1008926170479853643),(1733,8560262142083443261511),(1734,1139516821147631786),(1735,80273610948663),(1736,125906162385064),(1737,98967590600807),(1738,98967590600851),(1739,1139544861982597307),(1740,16040960227),(1742,1982551),(1743,9799024774),(1744,1982519),(1745,242),(1746,117657944973335),(1747,8634085101539662078048),(1748,134156727894211),(1749,1053944571010342955),(1750,264937001834009812461609500686),(1751,1008905284121591904),(1752,554664238849610735929219137632),(1753,544755279439118145865691332752),(1754,711654509138894875),(1755,6862891406993494630427),(1756,12323478933583933390862),(1757,1917034),(1758,225322920576877649162462814222),(1760,623994324130717167960246534278),(1761,98967590600806),(1762,10551947454772330766350),(1763,8966144560948835467414),(1764,1094495120404390089),(1766,34155733486820580227538966),(1767,1504242962169978911),(1768,869298093987979409),(1769,549710667370013846312141799558),(1770,8191075032088930541703),(1771,11806425149670160719904),(1772,1441187618913247257),(1773,16711983320),(1774,138555110088899),(1775,8191327264458147258515),(1776,869298093786661009),(1777,27808651491857247890653210),(1778,12322934004626560786446),(1779,1013416029702013070),(1780,1950111969327939609),(1781,56825306493165181198278795),(1782,123315045737123898500644930),(1783,8191142586633432547473),(1784,864778000075071521),(1785,106390084321065885076029457),(1786,8191228173170173534365),(1787,1657386792259166225),(1788,623994324130726197704858771626),(1789,8966135553199758000274),(1790,981870487519322139),(1791,16175055023),(1792,279803768724232379097273335839),(1793,564568668182813991052883787921),(1794,14020088509750865256508),(1795,1292568831210020889),(1796,41875245956621063413584209753796763804),(1797,1013430877135978650),(1798,8264843959342521901081),(1799,68917073752787108832157841),(1800,1139547611231649980),(1801,29319845686869884500394001),(1802,19647258394225192691040287),(1803,1360184397399408654),(1804,5050916747325275241633680157327520),(1805,616563056637872157412197679264),(1806,616563056637872157411526312093),(1807,9150233644879191466009),(1808,1085497268340654256),(1809,1080943082251624495),(1810,8302012232500166361208),(1811,626466576952155204009168748704),(1812,8458542304514273450104985848602655),(1813,15237573604870793191453),(1814,856727050778152074438997934139),(1815,8892402629995650211985),(1816,8966117539901095993498),(1817,12987070839973862924320),(1818,16980476085),(1819,1585388572453380128),(1820,10551947470166701637663),(1821,8377239354492949303023205873852442),(1822,15237420464888927748127),(1823,616563056637872164009267445920),(1824,11142306355109513519118),(1825,76472970819354333076275345),(1826,5050916747325275241643025536123037),(1827,66497856833787026402869393),(1828,4929207434422893794534945136902338),(1829,76169411027718040785748122),(1830,4169450606599229636640),(1831,130304678666394),(1833,1032515441575152628214060523546),(1834,9187527986388124172342),(1835,7084234350619175419937),(1836,91280983642259673844105254),(1837,1121529913650340019),(1838,8191196629278802469009),(1839,995398333932773533),(1840,8781492448434943303822),(1841,86865042857999),(1842,554655172496277458115187900559),(1843,842258351797813276),(1844,6899798441129537486876),(1845,9187577551825501847724),(1846,56825306493165181198278796),(1847,58639802135318488211865734),(1848,864777996719628321),(1849,8892357563211104788625),(1850,864777997994696737),(1851,58035339135439730027274273),(1852,15369650290),(1853,623996740285035225920112918560),(1854,9187564045974891733137),(1855,71335294353921087464898728),(1856,2398346971401226027025),(1857,37783396411922195417620512),(1858,13355786374),(1859,9298140877039728304144),(1860,40047374898444427758836872034806734993),(1861,304929558669131933395574768967812839014544),(1862,133605830647955),(1863,67103537417883530785521858),(1864,684626314707607585),(1865,76171292771278136769462476),(1866,616567590663125065427240788168),(1867,4462655056206179551408873255616652),(1868,1094498968694833299),(1869,65289853522512868277403784),(1870,122060287959235),(1871,76171514204273410609610896),(1872,41875570517269519063728295760819888273),(1873,15637995654),(1874,1121520017173307587),(1875,67103463536317898333356191),(1876,702645114417717281),(1877,702640711069343769),(1878,32341164021669329054728209),(1879,67103352950441143818174599),(1880,9039467596652999049248),(1881,616564265231213465769741877280),(1882,15369502872),(1883,8302034753247350349977),(1884,75264598402058616921718978),(1885,8302034753247350628511),(1886,564568668182813984455814021277),(1887,8191327264458147504329),(1888,7160230390282779440569301728485401),(1889,1013412731167056011),(1890,9187573052624592330931),(1891,76473450493254742402875596),(1892,104581381609640741120475162),(1893,128657693294795),(1894,8458388799046729633384101302468634),(1895,999917878961627271),(1896,623965305704639281067288944669),(1897,702640711069343775),(1898,8634085138372831223839),(1899,12765561280206010277919),(1900,10588845479508283187231),(1901,27808651527885493341773846),(1902,8043645194133748531233),(1903,8191327264457476333711),(1904,8043645186437167136801),(1905,8633724803123037872161),(1906,39881586512057761819274137681552703547),(1907,874044004309795995606527475792),(1908,62871263851391074423652492),(1909,7084261378817700397089),(1910,5756068733877083168796),(1912,37782879880570133010530333),(1913,105563317608481),(1914,39880734405708729473938101234917924896),(1915,80273610948729),(1916,4888625283148235408682537603817629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a11ece830479 0x30a133c3d107a6 0x1dda2d9c6c905ca 0x11dc2d9889b1d5a) (w 0x159c29581ff1562 0x37fc553800104ce 0x142a364c3750af2 0xa0c1ac85d10b32)) (q (w 0x1d744b386dd081a 0x229c439823c86b3 0x263434085a306b2 0x18bc5c686e70dd2) (w 0x3b3c056423d86ea 0x168e2d98aa68b33 0x30cc76781211a35 0xb7c31685a301a6))) (q (q (w 0x37fc5538619047a 0x30dc3fc45a38af2 0x3a043bb8d4718ce 0x10f42d1889b0506) (w 0x158c23b84350876 0x2ce46728a611562 0x99c2b3852b0d92 0x37fc5538001091a)) (q (w 0x229a2d1c3750af2 0x290c46345b39dc6 0x1a040e586410242 0xd646f187510296) (w 0x17462bc840d0506 0x351c3cf8b270e55 0x174445385b303f2 0x159c2958b3919ca)))) (q (q (q (w 0x37fc5538001091a 0x168c0e983750af2 0xcee16f833a8b67 0x10f419d8edf01a5) (w 0x127c4108563086a 0xa0c0908b3d0992 0x224c44d8c691dc2 0x99c2d181d30b66)) (q (w 0x15e46ff8aa70002 0x24460685828677 0xcec64045a388aa 0x16ce09382368677) (w 0x3a443cc81f50ef1 0x73c0af85988ba3 0x2ce22ccc1210396 0x166219dc33b0c22))) (q (q (w 0x277a0fec57903fa 0x24c41dd883f05be 0xeee39d8355154e 0x5c20681f70b45) (w 0x35e45058d7b1b5e 0xd0c1a48009001e 0x270424681fd0776 0x2b046ff8aa70402)) (q (w 0x252461941fd8af2 0xc2c6e8862d0332 0xf6421a843d03fa 0x2ac453084770ac6) (w 0x2704560860d0e76 0x159c295833b0402 0x32ac2bc800104ce 0x184c0dd8aa683fb))))) (q (q (q (q (w 0xd5c08a8aca8377 0x1b9c3748ca712ce 0x96c48e8c81171a 0x158c21d862905be) (w 0x24740dd873b14c2 0x40fe8ad10a56 0xbf411e8aa6822b 0x10d421d862905be)) (q (w 0x14ac39d8a610ac6 0x6ee08a80010c32 0x1c6c36082c51229 0x8f60ac8ed70e3a) (w 0x1f7c1ac86e71715 0x2ac45538477047a 0x14ac0dd86910c26 0xdd400081fd04ce))) (q (q (w 0x2a9c1418e148377 0x24da11ec2df05fa 0x114424c8643064a 0x1d6c2c185810d02) (w 0x2e2a162c3750e5a 0x2a9c14182c50dde 0x10ec11e86290c26 0x29842b18423086a)) (q (w 0x1f5c44d8b5f0e76 0xdd40dd889310ce 0x40fe862f0a56 0x19c419341bb822a) (w 0xbf431485ed0cfa 0x113422784510c26 0x38e42c18581154e 0x259c36087230ea2)))) (q (q (q (w 0x216c0ac8bf70e3a 0x214442588530f9e 0x18bc29581bb10aa 0x6ee08a800103fa) (w 0x158a11ec0210d25 0x18a431e8435093e 0xbf418986410bda 0x2a9c1ad86810d06)) (q (w 0x259c14186a50ea2 0x10345fb8de30e3a 0xb162958ed502b2 0x10ec31482fd0479) (w 0x1cec5308563086a 0x45416287d91be2 0xdd400081fd0376 0x3b540ac8cbc822b))) (q (q (w 0x4543098aa7194e 0x7f40dd852b06ea 0x224a08acc810002 0x40dd81151dba) (w 0x1b8c392411583fa 0x11545f9858305be 0x6ee1ba87d90ec6 0x12ac35289790c79)) (q (w 0x1a0c2b1875b093e 0x8f629585ed0876 0x1b9c37486dd0b4d 0x18a416f8b8d058b) (w 0x2b440dd8159047a 0x2d0a0ddc3750a56 0x18ac31485bf0bfa 0x38f437343258c22)))))) (q (q (q (q (q (w 0xb7c17e8b8d154e 0xd6649a8b8a8677 0x12ac31e831306b6 0x18a421a8563093e) (w 0x329c0ac823d0676 0x45430881fd0376 0x329a08ac3750002 0x79c64141bb83fa)) (q (w 0x45600081150376 0x320211ec4551c25 0x10d44004115822a 0x45608a825a8677) (w 0x3b5a1ddc09b154d 0x348a2ccc15912d6 0x2d3c3b545a78602 0x85c75046719862))) (q (q (w 0x2bb455387790c26 0x2fdc38e86c11c72 0x1b260ac852b114e 0x1e04553809b1b59) (w 0x1b7616f830b05f6 0x11dc371ced91c71 0x1a443098ab1154e 0x1b2411e86dd0676)) (q (w 0x56413385670a56 0x136458d46c9886a 0xcec18383010616 0x136639d8a610ac6) (w 0x18ec324866b1b85 0x270424586711262 0x13643488ab10692 0x1b240e98c8303ca)))) (q (q (q (w 0x231c39d8a610ac6 0x99c2b383550376 0x6ee08a81fd0002 0x265226cc9df1b5d) (w 0x2e6465d46c983fa 0x158c1a18d23064a 0x159c36485a70676 0x6ec308811503fa)) (q (w 0x464141bb8002 0xc96335876a83fb 0x277a364c2170185 0x19ac3bf8dc30616) (w 0x19c61a489c10ce2 0x564295823d0d92 0x74c0f286708dbb 0x6ec46381fd0dba))) (q (q (w 0x600081150ace 0x45600380ef1a3d 0x85c316834b1865 0x10f421d84350616) (w 0x6000825a8377 0x7f619d873b1d25 0x24c2000c0011955 0x127c255863d022a)) (q (w 0xd6c5ea86808617 0x1c5623385948dbb 0x2a7238bc2030ae2 0x122c18f471b8e4a) (w 0x85c11e877e8e6b 0x2efc70e477783a6 0x1df62bc8abb0406 0x2e2c3dcc1d31c39))))) (q (q (q (q (w 0x37cc3b7480187fa 0x2d8242ac85d10a6 0x21ce2bc86491292 0x160c23ec45108f9) (w 0x1bb44b389510a16 0x3bd424c8b8b0dce 0x1a0c34085f1081a 0x1254227847c8933)) (q (w 0x259c4a8850b0b06 0x3bd424c87510eb2 0x37c1ad447d881a 0x1aec473847d0d4a) (w 0x5641ab81e70e3a 0x18bc45a87e11c5a 0x79c16283ae81bf 0x11f642d87df02b2))) (q (q (w 0x339c52281d31d61 0x376c2958cf1160e 0x12662068dba892b 0x1a043a889670a16) (w 0x12543be86410be3 0x1cec5308c5708ee 0x15c424680010a56 0x12561aa88c71bb6)) (q (w 0x1da45f48b8d0f5d 0x1d4455386ef12ce 0x74c10686150eb6 0x19046738b1f0d02) (w 0x3a5423b8a3b0c62 0x14ac6788ac3148a 0x231c6ed85710002 0x17c2f4488b892a)))) (q (q (q (w 0x183c0af840910e6 0x91c120850b074e 0x11dc318834f12ce 0x13045aa81270ea2) (w 0x19241f989270d02 0x80c3be85950c82 0x1254445855b180a 0x15c424680010a56)) (q (w 0x12561aa88c71bb6 0x1254445c3751901 0x1a943a886dc892b 0x56436ec71d12ce) (w 0x24c244bc7e11c5a 0x131431f88b381de 0x225a45fc571117b 0x1b7476b48978d4e))) (q (q (w 0x11dc44b87df02b2 0xd54295873b117e 0x19e236ec4950002 0x239a400cddb1002) (w 0x130408683f30f72 0x259c76b8477098a 0x1a043ad87510d82 0x2c4452247b98c82)) (q (w 0x14ac6788db51586 0x37dc3b148979bb6 0x27640ac82190fc2 0xff437582c51c3a) (w 0x376c33c88010b6e 0xfcc5dc8e1c858b 0x20066ed85710982 0x185455382e70759))))))) (q (q (q (q (q (q (w 0x142c3f08409163e 0x200423b86311dae 0x1d6c3a886ef12ce 0x14ac16286410d02) (w 0xb166ed8c050ae2 0x11dc70e81d31db5 0x31d45d683fd021a 0x19e21d6cddb0ae2)) (q (w 0xb143e783ad0f72 0x14ac36e8897180a 0x231c6ed85710002 0x20e45fb42c5892a) (w 0x222c16243ad8bde 0x7fc40a8b8c858b 0xabc50b449583a6 0x2c7c30a857910e6))) (q (q (w 0x125442a46dd8c62 0x185436e81d303fe 0x10346dd8b1f0bd2 0x2544286850b0296) (w 0x1d443ac86ef12ce 0x190431886810eb6 0x291423b83550a56 0xf6424688c70002)) (q (w 0x158c217843d0876 0x99c2bc8ab1093e 0x125644582c50ace 0x33242e685b11ce1) (w 0x29044d9875d153a 0x28a42f784530ea2 0x3b9423e840d01be 0x16bc31040df8962)))) (q (q (q (w 0x114c5538e5905ce 0x1f843ec861504fa 0x3b5c58f85e90fba 0x11f629584770c62) (w 0x9f41ae8159194d 0x11f455886910bce 0x1b64352896713b2 0x1d443ab843b085e)) (q (w 0x12ac34085630eb6 0x125406f82670c82 0x14ac00088c7058a 0x11f66ed8a4481bf) (w 0xb1413388c701be 0x25945fb40df8002 0x37c64042c59452 0xc2c67340df9116))) (q (q (w 0x17c36e449599e2 0x36ec30a85e9015a 0x52c204840d1bce 0x14ac4b3850d0a16) (w 0x83c2bc869306aa 0x17da2d7c63108ee 0x185c4c28d270bde 0x57c0a645cd8692)) (q (w 0x173430a83110486 0x1a0433e83710772 0x49c08385af0ea2 0x19041a4834b0982) (w 0x1df467c83f3124e 0x12542ab8343180a 0x14ac107859512e2 0x12346ed800106aa))))) (q (q (q (q (w 0x231c06f85790d26 0x36ec36e85e88b5f 0x1434285814b081a 0x11dc1aa852b12ce) (w 0x213c2f446dd8c62 0xdc41dc83490b9a 0x1b743a886810cfa 0x18c451d843b087a)) (q (w 0xc2c55886410ac6 0x99c100834308fa 0x123434985af0ace 0x41aa852b0af2) (w 0x16be46380df1bb6 0x1aec2e6c96d1c51 0x1a9419e87708dbb 0x2fdc5e9882d0e3a))) (q (q (w 0x26c0ac840d075a 0x7840878dcc8eaf 0x1ee667987e08ee3 0x56411e8bf70f01) (w 0x259c4c6867d0f72 0x1e0c2c187230e4a 0x1e060e9821714d2 0x17de6bd83ad0bed)) (q (w 0x18e431d83430e69 0x1f041d687be8f73 0x14ac6da889706f6 0x336c0a68af09003) (w 0x122c094810709be 0x165445f89270696 0x1924400821b180a 0x1cec53087b90c82)))) (q (q (q (w 0x231c06f8ddb06aa 0x5362b880010b5e 0x33c41fe821b1c39 0x15c46ed8abb0cf2) (w 0x1e2408787aa9003 0x11dc3d38edb102b 0x2ac41bd81d30442 0x14ac6788897092a)) (q (w 0x37c2b885af06aa 0x2d8224ac001118e 0x137c66d8b950736 0x122c3188129000a) (w 0xfcc493834b0982 0x125410d8c050b2a 0x15c40a688010c92 0x37c6ed800106aa))) (q (q (w 0x32220a6c5af118e 0x329c0ac8dbb075a 0x74c3718ca6892b 0x1b6470b83b88dc7) (w 0x166404d871d06e2 0x2a9c3718ca71dae 0x17a42f1827d0c2a 0x2ac423b8631092a)) (q (w 0x36ea24ac47d0c82 0x17dc4c28aa70eae 0x1e041a48ca702b2 0x1666348847d0c82) (w 0x17de1cd87110771 0x320c3bb823d0649 0xc9610b81d302b2 0x17dc73f46e38a56)))))) (q (q (q (q (q (w 0x166465386e30692 0x10ec21784950d22 0x11f418583dd0c92 0x16bc0a6856704ce) (w 0x376c00083550a56 0x2b1a000c8c701be 0x185455340df9d9e 0x6000825a829b)) (q (w 0xc2e0f38abf1595 0x231a000c0011955 0x764776449589d2 0x16be68c8aa68b33) (w 0x38122fbc4950001 0x1d4c77246e38ea2 0xd5c0f38aaa8ea7 0xd5e42f88ab0fc6))) (q (q (w 0x39ea3abcda71151 0xd5c2318e7506aa 0x118e30886da86af 0x14ac7798b0f0b01) (w 0x320c64084f1099a 0x1dde00085f7118e 0x370a3c0c3491b5d 0xd244e088399b26)) (q (w 0x21ce1a48a9290ab 0x9a403c86a90e5d 0x2dc207803b0bea 0x24405c861f0596) (w 0x1b6417485a30ad2 0x1c9c4ec872d0d62 0xee0fb84530afe 0x36ec2f78a011451)))) (q (q (q (w 0x15fc3918725131a 0x215403ccc8908a6 0x9a629582010686 0x103448a8d050ec5) (w 0x1c8c6dd86c11366 0x2a9c2c08a030e5a 0x14ac0dd8dff1636 0x1334295826900f2)) (q (w 0x320c25285630ace 0x263460c426989e2 0x15fc393872513b2 0xd0c42a889d08a6) (w 0x103e44d852b0402 0x2264553866b137d 0x3b0459d45699bfe 0x15a444e8cc308a6))) (q (q (w 0x1cb439286c1131a 0x103c3eb81e10b02 0x13c413487971136 0xd542958c83118e) (w 0x42fb8567099a 0x17dc64142698eee 0xd245cc8dc2881f 0x17d63bf85698686)) (q (w 0x19ac3b58d2d10e5 0x32244f2803b0bea 0x13c43378187099a 0x2a9c12d83430402) (w 0x1daa01dcd191582 0x43408784cb1506 0x1cdc02984771926 0x114c0f08767152e))))) (q (q (q (q (w 0x32244f28159064a 0x10f421a8ac1194e 0x96c29584cd09e2 0x103c211843d0076) (w 0x99c2b18435118e 0x425285f70ace 0xee3bb82690a56 0xd044c283471ad1)) (q (w 0xd5c34a42698426 0x140c566802104d2 0x159c2bc84cd0a56 0xec2c48267096a) (w 0x18e2134c001094a 0xd5e312873b0ce6 0x18e431e83291ad1 0x2c6c3208b990692))) (q (q (w 0x22a45348159075a 0x103e34888a70fb2 0x26341dc83711985 0x161c3928ec105be) (w 0x22740f084530b02 0x1e5c449889b0fae 0x1e420745878a56 0xd5c3a985670b0e)) (q (w 0x236c25285630876 0x133434884b5139a 0x15e413484f10a56 0x1e6000803b0b12) (w 0x25442c086cd1125 0x280c16486d70d46 0x2c6c16f82fb154e 0x133429581bb08c6)))) (q (q (q (w 0x224774876a86af 0x24543b3810f154e 0xc940ac80531c72 0x15fc39686c103c2) (w 0x329c4f2845304b6 0x1ddc1ab8c831912 0x13c403c85e704fa 0x1d2421d843d04d2)) (q (w 0x159c133856311b6 0x12d42c48579139a 0x1334295803b0d22 0x66558001094a) (w 0xee233821f0b29 0x378a03cc3e5121d 0x1f62134c15306e6 0x1d9442987b703b2))) (q (q (w 0x26ac0f389ac864b 0x4740a44357932a 0xf445e0440f8202 0x2f7c09a8a4288c7) (w 0x21ac1fe8c750e76 0x161e32286791bb6 0x2eb431d848b1261 0x191433c83550e76)) (q (w 0x38d22c4c001118e 0x144c1a786930ba6 0x31d45ef81350ba7 0x376c43585f787fa) (w 0x19be32282790cf2 0xcc430889dd0749 0x118c638847d1476 0x376c32283550cde)))))))) (q (q (q (q (q (q (q (w 0x322c59743a5893e 0x214a337c8531152 0x174a34ac5d11cae 0x3b6c3ec45d396aa) (w 0x110c2d746a39126 0x3b6c3e787e10b5f 0x16bc44e46a9821a 0x43435186a910a2)) (q (w 0x144c06d8d688b5f 0x16bc6418df1068a 0x16f41fb8c750ba6 0xe942ae8561167e) (w 0x14ac2c48bad08ee 0x191433c82791bb6 0x24f21d2c001118e 0x1aca2c4c4bf1166))) (q (q (w 0x231c32283550e76 0x28ec04a45af8002 0x38d473f89dd085e 0x118c23e85f919d2) (w 0x1a4432282791bb6 0x380465340958ae2 0x17b457045d39912 0x27641d78aa506e2)) (q (w 0x2a7439687270dde 0x320c2e98851113a 0x11dc32286790b6e 0x1a8e6f88c828ba7) (w 0x36c3ea83450ba6 0x2cfc2de83f7098e 0x16242d780950ac2 0xe9434885710af2)))) (q (q (q (w 0x19146ed867904f2 0x41aa852b118e 0xe96087890a812b 0x1c522c4c1d7002d) (w 0x45431f45d38446 0x1b3610b8a268d53 0x35a438acbbd0e75 0x191413c87b90686)) (q (w 0x41aa8095118e 0x1cbe273886a812b 0x1cde308858d14b1 0x16042bf84530f41) (w 0x36ec38686388ea7 0x2c04286470d8e76 0x1cb43528db5182e 0x1b823b2c72312ce))) (q (q (w 0x54c71d46e1896a 0x16046f4872c8ecf 0x14ac26687b503da 0x129463883711126) (w 0x1e5c27480010c8a 0x214404a88c709e2 0x1e861a48a0a8eef 0x54c0f58e3b13f9)) (q (w 0x13a43cc87b710a6 0x1ee61b884f10c8a 0x35a41958baf0c79 0x18442df85e313ba) (w 0x25d2195c6450e3e 0x1f043eac2e703f2 0x2a9c3b387890f5e 0x1c8c3b285791a32))))) (q (q (q (q (w 0x13343dc832b0ea6 0xcae1b884f10c8a 0x1d963228bbd0f01 0x2ab23c0c7670779) (w 0x1e0439185810692 0xcac5de83990eca 0x13c432284e9099a 0x10bc3bb832b86e2)) (q (w 0x31c42b284350876 0x42d78645094a 0x25446384e90a56 0x2ef41cc87a08ecb) (w 0x10ec217832b0eca 0x14ac2b28c71086a 0x432284e9094a 0xcae2d78095118e))) (q (q (w 0xe7c55387d510ad 0x264c43c861506e2 0x1cdc451858d0f36 0x16bc1958561167e) (w 0x231c27484f109da 0x404a84cd094a 0x15c475240018a56 0xf3c6ee8563012b)) (q (w 0x22dc000432b879a 0x53c35a400186aa 0x1f9424d8af28b1b 0x1d7a24dc7c5119e) (w 0x7ac0f7878d1d86 0x399c52e8eaa8b5f 0x6c42d787890df6 0x1e2c0f587a68b5f)))) (q (q (q (w 0x73c0508ea88d6b 0x31b42b885af024e 0x3bac2cc86b48b5f 0x15c424f8ade8b33) (w 0x142c55a871c8d6b 0x21243d68835081a 0x1d8239bc83b1086 0x2443b7878714fa)) (q (w 0x1c1c6dd840d0896 0x1c7438c83df0dde 0x52c0de850d0992 0x2a9c52186351c96) (w 0x15c46ff8209041a 0x30d423b81d309d2 0x2c8422541bd8e76 0x1c6436087071a62))) (q (q (w 0x26c206850b0e3a 0x74c0de8ca71b76 0x11dc2748eb919ce 0x15c46ff8aa71586) (w 0x2b0c23b873704b6 0x13a475c8ce703a6 0x15c4463852b0002 0x1b0a0deccf10ace)) (q (w 0x21243d687cd16fe 0x2cc43ef46c39076 0x1cde285840d0f7e 0x2d0c13e83870581) (w 0x18b412c85bf059a 0x169e2d387dd0f96 0x169c62088150371 0x1cdc38e86d90d82)))))) (q (q (q (q (q (w 0x96c39d8c350936 0x8845538a030d86 0x6f46ff8e090446 0x10f40e98ac308ee) (w 0x117c2b58ce70876 0x33c4000852b1d72 0x159c2748ddb0ae2 0x9cc3e641bd918e)) (q (w 0x115c3984221906a 0x1eb441a88450eda 0x1ba2139c8431092 0x17bc6dd449b961a) (w 0x32ac2d3c67d1912 0x52c28689670ea2 0x9ce10682731c96 0xad42ebc2470bad))) (q (q (w 0x18c03483690752 0x884725842702fe 0x13a423e864104e6 0x15c45cf8ac308ee) (w 0x13a423e86350c92 0x2142034cac30916 0x1a445087b5195a 0x14ac0e9847d0c82)) (q (w 0x231c2748cf10002 0x3a52034c1bd0ace 0x2f8a110c4e91bb6 0x54646587e102a2) (w 0x9ce4b387510b4d 0x3b443f245a78e6e 0x169c3e288cf11a6 0x2b0c320847704b6)))) (q (q (q (w 0x1a4567822308fa 0x6f4110856b19ce 0x13a42b88cf10a56 0x2b04034c567118e) (w 0x1daa0dec5670ae2 0x23f4110c77f04b2 0x32041de83831d02 0x2444bb45a78ed2)) (q (w 0x20cc3c382591212 0x169c43088c911a6 0x2a9c0e9820d0ed2 0x258c6eb45a78ace) (w 0x1cc66ab83830fc2 0x1cde14d817f1c95 0x1eb441a87311091 0x14ac2d387371076))) (q (q (w 0x2a9c13e81d30002 0xa4466d82368b4f 0x2b3c11186c30536 0x17a430a8aa70b4e) (w 0x192431a86310bc6 0x74c0de847d0c82 0x28ec2b58ce70876 0x2b0c35a84770916)) (q (w 0x231c2748ddb00d2 0x467885670ae2 0x6f6053806e80d3 0x168a2b3c5791bfd) (w 0xa243e445a7881a 0x397c1b686b58632 0x2b52398c18f033e 0x377c67a473788aa))))) (q (q (q (q (w 0x1d965b98bda8ec3 0xa3bbc5711bfd 0x142c5fb80550116 0x1c8c4d98967088e) (w 0xe20684550b06 0x1f7c3e887c70ec6 0xdb435a836a8117 0x216c2d3876e8d6b)) (q (w 0x1e1e49088088f03 0x13142648477162d 0x1ee62bc89ea8f43 0x1db40fd87370005) (w 0x158c41e833b05fa 0x20dc41a840d0eee 0x429587eb1086 0x1cec5308069030e))) (q (q (w 0x2ac63140038c26 0xbf40048013001e 0xf6419d82f705e2 0x30d42b885790ac6) (w 0x298430980031bfe 0x3092001c8c70e76 0x4114473788ee 0x30bc6b7836a8edb)) (q (w 0x328433c819f042a 0x117c77c85bd12b6 0x156c2748ddb180a 0x2f141b547778ae2) (w 0x2ac452186350c82 0x259c26687511956 0x36ec206850b184a 0x320a3e2c73b1906)))) (q (q (q (w 0x19cc31682df16da 0x11dc5588639099a 0x1fc23e2c73b0f8a 0x351c0e68c6d0142) (w 0x1f14429878103fe 0x99c001852b154e 0x1ddc2b1843b086a 0x5843dc873b14c2)) (q (w 0x15e4463876d00d2 0x31546a386948f03 0xe440938afd06de 0x74c0e68c4b0396) (w 0x15e40b087b90f02 0x231c3b687770006 0x1e06034873b14c2 0x1c742668c2b0f41))) (q (q (w 0x329c2858c250136 0x22c497876a8f8b 0x1cb473986c11406 0x19cc2c089e50c5a) (w 0x18fc31c84cd09e2 0x168c3e284771562 0x320c39d8dbb081a 0x13523e2caa70c5b)) (q (w 0x39cc3e481070456 0x2ccc0a58c8f063a 0xb7c6dd8ca70136 0x18a454485bf1902) (w 0x14ac3e286910042 0x99c61a81870002 0x158c21d843507b2 0x1a4463876d0eee))))))) (q (q (q (q (q (q (w 0x1e04553873b14c2 0x79c50c40038006 0x1f166418e71194e 0x231c3b687770006) (w 0x1e0439d8a6100d2 0x1e060b087b88007 0x7f2001c00304b5 0x37fc17d86130ae2)) (q (w 0x86c22f859483fb 0x18b23e3c57109d2 0x14ac6fa8aa71636 0x99c61a834b030e) (w 0x6ec21d843507b2 0x298411487770ac6 0x231c00081fd0e76 0xcea0ddc00300d2))) (q (q (w 0x6ec1ec869111e6 0xe2461a87770ac6 0x231c39d8a610452 0xc034800103fa) (w 0x6ee39883b88007 0x8ea001c00304b5 0x5840de41fd82ca 0x59411b8368837b)) (q (w 0x2dcc3b2862d9242 0x7f60b481fc8ecb 0x20ac46587710f3d 0x1d5e3ab88ac8eef) (w 0x1dde5fb87771101 0x1de42068c8b12b9 0x18b23cfc8a71152 0x1e1e3c3862d82d2)))) (q (q (q (w 0x1e64173809b193d 0x214c41188a90fb2 0x1f560878d308fa3 0x1f643cc81df0fa1) (w 0xcfc6dc47d190a6 0x22a4408879e867f 0xb3419f8d308f3f 0x1c8c36c86c11366)) (q (w 0x280c04585830e5a 0x85c3cf8783067f 0x17c18c8b6103a6 0xdb4617836b04fa) (w 0xe240c3862d0f0e 0x1e7a02fcaa70696 0x63c10b836d04fa 0x2c6c5a9462d8712))) (q (q (w 0x336c1568b9906da 0x1f6404d862d0772 0xe2429588a3114e 0x9f419f462d8696) (w 0x63c10b836d0f06 0xe240c3852b03a6 0x2c6c0db808a867f 0x28b4405408b9406)) (q (w 0x2c644c484531a4e 0x1c6436089d90116 0x9c416f87770e3a 0xa7c1b6408b8686) (w 0xcfc1dc808b0296 0x14ac02f80050c5a 0x2a9c1a58389030e 0x22e2bc8df480bf))))) (q (q (q (q (w 0x5842cd405f80be 0xa7e0b08cd4830f 0x9cc286433f8af2 0x190431a836b0296) (w 0xcc48784771486 0x376c39d876507ca 0x190423b85f084e7 0xff41f986790982)) (q (w 0x9cc1b8819f1c3a 0x376c602855b0a56 0x2e7c655857109d2 0x231c00082290ae2) (w 0x8da139c0690006 0x14743b2459b852a 0x86c34983b90c2e 0x13a46ed82730712))) (q (q (w 0xc1148c350ae2 0x1cec463800100d2 0x2ac431a847c84e7 0x6f614a81bc8be3) (w 0x67c4908c6d1cdd 0x58414f8765037a 0x1d4434b836c837b 0x10341d6867d0296)) (q (w 0x1c8c486429f8bde 0x1c3425b89671906 0x18b6266873b0c72 0x214a34bc12918b5) (w 0x24741528a9d0762 0x1a5c00c8cf7050e 0x16431f8bd10f92 0x11dc1df80e104fa)))) (q (q (q (w 0x1d744a886a70b9e 0x1d641b883910dde 0xa7c0a5875b0ea2 0x18b432083ad0cfa) (w 0x1cec2068c890bde 0x13c46dd8cab0586 0x39c2070c73b186a 0x332430d85830b5a)) (q (w 0x114c4ec87070e46 0x322438c89670bde 0x320c6dd840d0a16 0x3845588cab08ee) (w 0xf641338ecb037a 0x1cec5308563087a 0x231c000822904e6 0x38629580690006))) (q (q (w 0x18fc13e8ca50f91 0x1a9c3ae84770b9e 0x19f41b883910ea2 0x103464485ef053e) (w 0x19046dd873b186a 0x77c4fa41bd88fa 0x24e2152c8530fb2 0xa7c1b882a51be2)) (q (w 0x18e464489e50c82 0x133427884b51b76 0x1a442bc8cab037a 0x158c1ec826701c2) (w 0x8a4139873b14c2 0x1a400188c70002 0x2d1c39240e18a56 0x1f640ef8dd6837b)))))) (q (q (q (q (q (w 0x37c454e42a590a6 0x1d643778951054a 0xa7c33e83710eb6 0x12d4521429f8bde) (w 0x279414f86410c72 0x846558dbb1912 0x3845538b9f0af2 0x446382290a56)) (q (w 0x386001873b04e6 0x6ea14fc18f0771 0xe243b283490a3a 0x158c1ec80e100be) (w 0x41148c3504e6 0x1cec530800300d2 0x3572001c25b118e 0x26a202fc0030c2a))) (q (q (w 0x2a72070c43b085e 0x127c74741bb83ce 0x208c0dd87ca84e7 0xf6c2b141bb905a) (w 0x17f44f742a587b2 0x256c03a86570432 0xefe6ed861108be 0x130414d863506dd)) (q (w 0x72c01583f3015a 0x30843be8e1d0e2e 0x30142b8820302c2 0x33d228ec4e91bb6) (w 0x30bc1b585e11d8a 0x67c0c7821506da 0x186e2b8869309d2 0x3204316c9cf0185)))) (q (q (q (w 0x33e4493810d194e 0x155c2b8861b1c3a 0x2a9c2748ddb180a 0x376c60283bf0a3a) (w 0x17c2b8855709d2 0x1a400188c70eda 0x17a467e8368877f 0xc4420e82b9055a)) (q (w 0x2dd41dc8e1d1002 0xe2410d87c70692 0xc3b6805f077e 0x1a42ad85570ae2) (w 0x17e46384e91bb6 0xefe4dc898d10f5 0x19ac4528e710885 0xefc39281bb1912))) (q (q (w 0x3b3c0c38c811956 0x18c42f4829b046e 0x17c423b848b0c82 0x35621dfcab108fa) (w 0x7340e88237033e 0x320a0c3c161030e 0x8ec6a385d1125a 0x67c0e581cd024e)) (q (w 0x13341b68bd10bd2 0x2a74641451d82c2 0x16ca32bc1d30c37 0x254432b81cb18da) (w 0x61c04482c90dae 0xb9c28e827d0536 0x32040b08aa70a56 0x110c40c41879912))))) (q (q (q (q (w 0x322465389e50ee2 0x61c28ec7d11be2 0x2a9c29583bf09e2 0xefe0fc8442830f) (w 0x231c0348ac1030d 0x1db4070842f0876 0x17c13382730ac6 0xa4466c41878006)) (q (w 0x122c3248369046e 0x2b04558847d0be2 0xdb22d9c38916ea 0x11240a585b5031a) (w 0x1b6436089b3036e 0x78439687231052 0x27942bf809b0ee2 0x32246418453194e))) (q (q (w 0x16cc266818d8712 0x22c1a58ac1154e 0x14ac0c38d190eda 0xc13388c700d2) (w 0x1352045c05f054a 0xc743988d6917ce 0x29845d8863d04f2 0x2e0424f84ad0956)) (q (w 0xa9414b80e10ac6 0x2ec413c834e830f 0x23b2256c49f0956 0x35a4495838d0632) (w 0x189465385bf0136 0x180c16f827d086a 0x10bc19d85e30bce 0x37c425685630876)))) (q (q (q (w 0x39f46be45b39906 0x10ec5d8830d0bce 0x2e0446d84b50c06 0x2a9c2d986910e92) (w 0x99c03481870042 0x1a442bc8229054a 0xc463805f0116 0x12ac23e41878002)) (q (w 0x99c2b18b81061b 0x147455345b3854a 0x61c2d980e10042 0x231c000852b0452) (w 0x22c2bc805f0006 0xc1c1a18d688003 0x10bc19d85e30c06 0x63c4e041878876))) (q (q (w 0x2ec4735433b96f2 0x158c24f84ab14c2 0xc1c73f4187830e 0x12d436d843b1762) (w 0xcec0c38b8111b6 0x35a20c3c691054a 0x133423e86490692 0x178c3018aa7031a)) (q (w 0x16cc21d842f01c2 0x43b6834b030e 0x14ac04586910af2 0x17c13388c700d2) (w 0x216a000c25b0006 0x1652001c7af0a82 0x271202fc467041a 0x1d8a034c08f05d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f8a045c7a703de 0x1f2a070c8ab03ce 0x161a0c3c82303ce 0x39940e8418d89d2) (w 0x221c3ec42a58396 0x1edc45388a90ef2 0xc42843079126 0x1bbc65983af0112)) (q (w 0xc1c3a98ca70e5a 0x9dc06b4307864a 0xa941138271060e 0x133427884b70f92) (w 0xd841ec8435087a 0x159423e83710726 0x30d431c8c7118e6 0x1a4c39d8cb916b2))) (q (q (w 0x19143b6852b1bfe 0x4463818d08c6 0xc1e25284ac854b 0x26bc3e485bf19f5) (w 0xe4c21a8b9f0e76 0x31c42b28687071e 0x19143b68eb5060e 0xa9400088c7031a)) (q (w 0x26bc39c8c70854b 0x19143b6873b04e6 0xcee2318001118e 0xcea256cd691721) (w 0x13c46ed8279068a 0x231c322818d054a 0x1b8413c418d8002 0x31c41c783930fea)))) (q (q (q (w 0x15e432284b1060e 0x2ba2152c57115ea 0xe4c1448ce90572 0xd14010827909a6) (w 0x15e457a82a509e2 0x1db40c686910ae2 0x63600088c70c8a 0x21ac33c82790bed)) (q (w 0x144c2d2864509d2 0xa9600088c7031a 0xc1e42985d10cdd 0x2a2c4ba8ba110b9) (w 0xc1e2668769060e 0x2740df80a116dd 0x26c20dfc0d714ce 0x214c45282590ba2))) (q (q (w 0x1ca19dc7691046 0x1ebc3c8876f0d6e 0x25d439687ef1096 0x6419d8a8b0ea6) (w 0x5cc0e782410112 0x18f41b784b70296 0x31b43b484cd04ca 0x66183859f045a)) (q (w 0xcec54589751901 0x641b181cd0112 0xdc45538769045a 0x178413b81bf099a) (w 0x14ac560869304e2 0x159421e84351a32 0xe4c6b4827909e2 0x118c1398c71071e))))) (q (q (q (q (w 0x634289876d054a 0x6646380010c8a 0x1ce30885bf0c49 0x21443d785cb0f9d) (w 0xcec3a989750e5a 0x9dc06b87691406 0xc94113807304e2 0x9e426684f10032)) (q (w 0xe4c21a843d1ad2 0x15941b88687071e 0xa94231827318e2 0x1db42958d19154e) (w 0x231c0c685130c8a 0x12d449e40198002 0x179c3fa836104f2 0x1a1c1c78393085e))) (q (q (w 0x19142588c710aca 0x1ce2bc85710d22 0x11f426983931769 0x127c2528bb104f2) (w 0x15c42bc846300e6 0x63428985a50032 0x446386450eda 0x109c0948c748033)) (q (w 0x1ce2b8820f10d6 0xee4039846308f9 0x34fc5f28b651872 0x9e41a1834b0466) (w 0x264c21d8b810cf2 0x6437b838b1b2e 0x446386450eda 0x8e40b481a48033)))) (q (q (q (w 0x31d403c8133026a 0x1a44574802080e7 0x26bc521831d00e6 0x2f94305873b057e) (w 0x2e0433c85bd19c6 0x1ce32283951326 0x18042ed8ca31ad1 0x15742e180730a26)) (q (w 0x264c59f86450ac2 0xa7c5b24073872a 0xd0c1198d3f17ca 0x170c33c85bd00e6) (w 0x2ecc4c98b3f1702 0x15842af855d072a 0x1db446386450032 0x5477b40018002))) (q (q (w 0x191443e800b0022 0xf1c1e2832b0c72 0x3b4c04540018002 0x2ac41398d088033) (w 0x195436540738002 0x28f4039408b8d22 0x6364b48aa680e7 0x18141ee83c71b51)) (q (w 0x6fe4bd87550c8a 0x44e6d281130f95 0x18a2116c3010c11 0x9e2119c5fd0e22) (w 0x8c20342658c8e 0xdec4204273805e 0x1b4c3e6429f8f7a 0x1eb2152c7d70fbe)))))) (q (q (q (q (q (w 0xc1e41d88430a82 0xb62195c2631a81 0x36da137cc7904de 0x6e219dc1b511ce) (w 0x124c4844395811e 0x1122231c09b05ce 0xbac49f44939642 0x151c5be44b7811e)) (q (w 0x14762ed8ca489a7 0x150626b84db0df9 0xd3a2b1c6ef1bb1 0x237c5c54565866a) (w 0x113c29785828b0f 0x16ce4de8ca88a5f 0xeba2e5c6131835 0x16434e43818702))) (q (q (w 0xb2c16480dd003e 0x23744788d31036e 0x7fc0e5401f8136 0x3684417405982c2) (w 0x52446d80d681bb 0x65e0cb80ce8597 0x522064c0c9035d 0x2fea2f0c591138e)) (q (w 0x13ec2e945f182e6 0x69c09f80d68bef 0x164402f8c048c0b 0x1ec0af81a68c17) (w 0x185414b8a1e8cab 0x1a5e2298ada8caf 0x375a353ca870b2d 0x81c0e546d38706)))) (q (q (q (w 0x1b6e219841c8daf 0xa546588a1f001d 0x313c62885d68dc3 0x22404d818c8baf) (w 0xaec06b418d8d22 0x246a742bb856a 0x31942e5470d801e 0x33e42c945cb85e2)) (q (w 0x77c0884717841a 0x157410c85908223 0x83402f8e268e33 0x157410185908e63) (w 0x1d4e74e88648e73 0x389a3adcbad0cf1 0x2bbc48a476d92b6 0x1134223477782b2))) (q (q (w 0x1af429587070b1e 0x111e20681b71666 0x214c41e87ff0f6d 0x321c19d883a8efb) (w 0x1e644e583788677 0x2c23c3c8531046 0x2be23cfc5e3085a 0x1cc23e3c61305e2)) (q (w 0x77c1bc47318ae6 0x9d613a85c486f3 0x17163488d5105b5 0x1c4a3e8c03f01ad) (w 0x2e8a389c691051a 0x156c29347eb829e 0x1fd61c4836c8a4f 0x3923ffc34b1225))))) (q (q (q (q (w 0x30145b840e59a26 0xcd41a848019a42 0x103456b48098cee 0xfb2408c5311017) (w 0x4040d343ed817a 0x1f5c18b87de902b 0x1e9c3e687d90fc2 0x20d604d867e905f)) (q (w 0xa241c382ed15d1 0x15962b28678906f 0x2ffa162c5390589 0x212e17389090136) (w 0xea16ccd1105b1 0x383c435803b89f6 0x194c1a48d7c89f7 0xcbe1448ce3065e))) (q (q (w 0x123a329c2151001 0x123e24f851901ea 0x18446728907100d 0x1642400c319049a) (w 0x9c44274807947a 0x72a42dc3b910ab 0x34cc0e5487397de 0x31d46e38a4e90f3)) (q (w 0x1ed456587ac90f7 0x2684429487d8f4e 0x221e2438da29103 0x183615e86870c19) (w 0x214c3be83730dbd 0xb1a343c7b706aa 0x2dfc3f542c785ce 0x1a8635087448dbf)))) (q (q (q (w 0x35406b805b010d 0x11742ee81b68e8b 0x10b420945dd811a 0x10b63508dd68827) (w 0x11b2350c21119fd 0x80c52b446d9282 0x1fae194885a8efb 0x28120b2c1650349)) (q (w 0x63c0cb488b8536 0x32606580c8831f 0x35a065c39306d1 0x78c25b4197843a) (w 0x12de30a8cee843b 0x227244bc457188d 0x7843ce415182a2 0x220244dc7dd114a))) (q (q (w 0x22063cc87d903be 0x301457d82191c7d 0x22fe2bb8a0e9147 0x1f62250c4a10921) (w 0x26f46e7477b8ef6 0x322c45448cb9a62 0x33448e48df8f06 0x284c1f048e183a6)) (q (w 0x334a1f0c6910536 0x203ec00500fa 0x1e0a476c6911ac6 0x23f622688f38c52) (w 0x241e2c1845311a5 0x1ccc611490b8d02 0x376c70147338d76 0x1f8404d8150921b))))))) (q (q (q (q (q (q (w 0x11220a8c8d30f82 0x23c3b548d388ae 0x21f41bd88a0921f 0x25b44dc835b0a1e) (w 0x143e6c18d850d76 0x1f5c3d38e530fc9 0x1b9c37488dd036e 0x6dc72986ba90fb)) (q (w 0x1f3c3d7885110c2 0x213a43ec87d075e 0x184c315491b85ea 0x8140e5492b8b7e) (w 0x1dba496c1770242 0x643d787cf03ae 0x24d62708e248033 0x23fa49bc1731cd1))) (q (q (w 0x15e424648ff8aea 0x24e63228638891b 0x192a400c6131001 0x15cc02f464b87ae) (w 0x19560ff865480bf 0x1df249fc5771d4d 0x864293477d8ae6 0x24b62bb892c8a4f)) (q (w 0x3bc2018ce9d0061 0xf4403c49418a72 0x8ce308823280f3 0x1f24a4c1df193d) (w 0x3a74558407d848e 0x258e6ed8b8492bb 0x28824b2ce9d1759 0xf4c74a49698ae2)))) (q (q (q (w 0x8f60f2823c92d7 0x9ba2d7c1d30b5d 0x94c386426f8c26 0x1c5e2b987168e1b) (w 0x34ba08ac0f70229 0x15c4524496f8ae2 0x25d61e98e8892e3 0x182a150c6130541)) (q (w 0x5cc370460b83fe 0x11b61e9846c8dc3 0x3922039ce9d00e5 0x2f7444949778ae2) (w 0x177617485dc92f3 0x21ea197c297065d 0x24444b487b89da 0x1ce62b98738912f))) (q (q (w 0x25aa03cc3d500f1 0x78c03443d587b6 0xf6e3088ec680d3 0x182a234c46912e9) (w 0x29c370460b8ae6 0x11b61eb846c8dc3 0x21ea039c57100e5 0x23940db487b8d22)) (q (w 0x3f2472c08d05ca 0xd04004496b89e2 0x123c31e4975868e 0x25ee1c5836b144a) (w 0xe3e1c9838f1ad1 0x1a322d9c5b30371 0x40c42749a1871e 0x84406681af05ea))))) (q (q (q (q (w 0x20447781489353 0xd04109885a9357 0x26f610d85909363 0x244a4dfc3350d19) (w 0x163446649c18ae2 0x1f0c3c2889f1ad6 0x14d4378458d91ae 0x434445358a6e)) (q (w 0x14de2d585a91176 0x29d22d4c39917c1 0x3a2d5c38b1326 0x1a2634889551a7a) (w 0x33aa378c6690f39 0x114c380489f85da 0x36240ac8b028e03 0x14fc11e48bb9126))) (q (q (w 0x27543ee877f0f7a 0x1cc55e48cd9192 0x18c03e48d789d2 0x22ee45d877880fb) (w 0x1f32459c8b30c79 0x1dd40014955860e 0x1a02001c85110a6 0x6c1bd83150c86)) (q (w 0x208422784dd09ae 0x219c44a87970f6a 0x1efa18ac3f10fee 0xc542e6837b1666) (w 0x1c8c76485830b02 0x23744bc89b9131a 0x276c3178d850d76 0x38343cc43159b06)))) (q (q (q (w 0xc544aa43f1949a 0x13764ed831587e2 0x17b45538e2f0ec5 0x1a7c152844d08aa) (w 0x36d4206837b0d9e 0x1f7c3f287a70f9a 0x276c26e87d70fb2 0x1dc35586fc854b)) (q (w 0x62c140828501fe 0x195a03bc35d0312 0x189a07fccdf142a 0x291c28641898a3a) (w 0xdd436e89168503 0xf861f08cde850b 0x189226ec60f0161 0x17ec3cf862910c6))) (q (q (w 0x6a42cc451d8862 0x43c410460f83a6 0x2f2446346258f2e 0x1b2c1358ae88caf) (w 0x3b22135c2950d22 0x6ba34fc7e5076e 0x6060c2818100ba 0x9fa34dc69b0351)) (q (w 0x15e42ba8571062a 0x84e1098984862b 0x37c452683891495 0x19cc26346ab83a6) (w 0xe440d646738c72 0x2f0c1b646cb80fe 0xe4403f82b11636 0x52c0e981b68dbb)))))) (q (q (q (q (q (w 0xe4436e81ad035e 0x1bf67308aa68dbb 0x1e5e1c98d650d1d 0x1e9e0e981a71499) (w 0x36123dac1590fe5 0xeb23dfcd8314ee 0x210c42287ad029e 0x27fa3e6c83b1092)) (q (w 0x1f346c18b071386 0x1fce4ed8325105e 0x22023fbc3491be1 0x1bfa3fbc7f70692) (w 0x1c8c39389b313b2 0x189237fc691153a 0x1b040db81b90a12 0x178c2f68aa50e8e))) (q (q (w 0x14c41db45098812 0x14242d98a810c4a 0x1dec6448c8308a6 0x320c37f8c888a13) (w 0x15e42ba86910a12 0xa3416c45098ae2 0x1a443fb828d8d12 0x1bfc48d8a328dff)) (q (w 0x15c42bc85091636 0x15d41f086911a7a 0xa36348828c8e8f 0x178a421c6750659) (w 0x10fe348843f0866 0x178e34888551465 0x34f42f18ced0519 0x15d404488458d22)))) (q (q (q (w 0x1a4469e85e290ab 0x16b441445e38aea 0x32243608697125e 0x16143968ca713ca) (w 0x219e2298c8890c7 0x26da354c48b0d51 0x276c46685830b5a 0x41c0c280a3035a)) (q (w 0xf4421f86a91b82 0xe9c641886709ba 0xd341a487470dfe 0x353414c8677108a) (w 0x21542f1828d048e 0x15d434883e1116e 0x15e42b8865711da 0x212c3bd43e1865a))) (q (q (w 0x320c6408c890886 0x1fdc2ba85790ae2 0x9f42b885790692 0x8434882471a9a) (w 0x10fe1f08aa70ae2 0x110e65489b51539 0x276c13f84dd8136 0x41c3d381ad1912)) (q (w 0x23b42ba800709be 0x2a9c2b880210cae 0x218c28445ad8af2 0x280c58d8783099a) (w 0x13c6e080d10d52 0x10241e885ad0166 0x22dc5dd879f0162 0xa4c15882b31906))))) (q (q (q (q (w 0x1a4414882ad055e 0x15e455385710042 0x320a027c5750d12 0x9fc0e98c8909ba) (w 0x15940d683b913b6 0x1845c082bd020e 0x440068a130812 0x17ac21885e51466)) (q (w 0x10fc344804f0382 0x210c1f08021154e 0x15d469e865711da 0x13e46385710d22) (w 0x1c8c33e89071159 0x2ce35d88dd131a 0xa4e6c28c2d036d 0x160a1f0c713074d))) (q (q (w 0x36cc4ed827f11f2 0x43425f863f15d6 0x2bc115844d006e 0x11a420389f11be2) (w 0x2e0402183e51906 0x2c083834907ba 0x15c401088ed000e 0x195c0e08579154e)) (q (w 0x2c42fe86890b7e 0x13c3488d3d0a3a 0x7841d244318aea 0x1b943c682590136) (w 0x9664c187fb0dea 0xe96245831d0c7d 0x1cb401b86d904a9 0x1aac52d80af1406)))) (q (q (q (w 0x12d425f8c8308d2 0xf74566804307ca 0xe9412c800b0862 0x195c0e0829d04fa) (w 0x147405885fd0d12 0x842ba86911a7a 0x15e40278aa70ae2 0x9fc4e187be8087)) (q (w 0x3a2c6408a030d86 0xd2423483a70c1e 0x196423b84b5097a 0x1a2447686c718ae) (w 0x15e455380b10bfa 0x147400883dd1426 0x41c3488d3d009e 0x15c40108657001a))) (q (q (w 0x15d4021829b04fa 0x9fc6c18a808383 0x8ac1b7869b0d86 0x113446383491cb6) (w 0x11a45018b1b0096 0x23b423b84b5097a 0x41c5098579154e 0x17042b88021001a)) (q (w 0x1a2432b801107ba 0x34f428e80b10bfa 0x17ac204804f0aea 0x10c00286910382) (w 0x131c13889d08097 0x4a40258acd1702 0x4400683dd0b82 0x15e40108043000a)))))))) (q (q (q (q (q (q (w 0x17f434486570ae2 0x1a4469e851d0162 0xa4a021c575009e 0x276c13f858311ee) (w 0x22400384df16c2 0xb6c05580850456 0x11344c78c830532 0x1bfc1f08ca504da)) (q (w 0x19641a683491256 0x195c2b888b70d8e 0x10c07f82f70af2 0x147405885fd0d12) (w 0x1a442ba804f1a7a 0x12e20389048087 0x612027c677098d 0x4e40d6408580c6))) (q (q (w 0xa2c16e40b18356 0x10343bb40ff941a 0x1f944508849119e 0x1fc414287ec8273) (w 0x1fec43f87f90dca 0x32220c2c089013e 0x14c45d041c1965e 0x70442e885110c2)) (q (w 0x101c2db866f0f06 0x15e448e85751702 0x101a0e0c57108e6 0x7045668275096a) (w 0xae4239844107ba 0x39843e382df056e 0x23b42b8883715f2 0x9563488a1d049e)))) (q (q (q (w 0xae417784730095 0x1c92145c24f056e 0x1a1c4e185831d9a 0x20bc3e68d83160e) (w 0x113423989a913b6 0xacc15888e10096 0x91c14582d904fa 0x172a14cca1d049e)) (q (w 0xa642b2429b8d22 0x1ed43124299848e 0x1c8c6c1896716d6 0x9fc2c187cd1b76) (w 0xd2c5cc8c8313b6 0x11cc06681d30532 0xacc158804b089a 0x1a4414d828b05b2))) (q (q (w 0x15e42ba88ed0ae2 0x1a7a14cc24f048e 0x1c9c4b389d91656 0x160c6448dbb0e46) (w 0x30c405825a8537 0x96a14ecca71b76 0x23c09c82b38a62 0xa743bd8e8707c3)) (q (w 0x229c45d883c853b 0x19d414c44318fb2 0x190432c8477096a 0x108412a86c718ae) (w 0x2c013802d006a 0x9841318005000e 0x91c2ba80430cae 0xb634880fe804f))))) (q (q (q (q (w 0x22450180ff954e 0x1a44571829c84ab 0xacc65542639906 0x320c131829b0533) (w 0x15e402185710aea 0x195c3638659116e 0x3a8c33942638b6e 0x18fc62b800701de)) (q (w 0x1b1c32c826308ee 0x19dc32c42638cae 0x189214dc6570d8e 0x6dc0dc8a9d0a0e) (w 0x26cc65386c10e46 0x2e6412a84490e16 0x15e464485711906 0x17141dd41b98aea))) (q (q (w 0xa7613f83150112 0x15c41a781b913b6 0x6e612782470aea 0xb43f982110155) (w 0x6e4010834b0292 0xf7c1fc83f31572 0xa6c08a84c707a2 0x3a4003800d01de)) (q (w 0x11dc31f8c570626 0x10c2b885750d22 0x196432080270af2 0x45613186570d8e) (w 0x12f4055800d18ad 0x844239840704e6 0x50e2b885790286 0x1082042ce8d0109)))) (q (q (q (w 0x28c0c241b980ce 0x20c354844108e6 0x15c42bc857507a2 0x28c239427391da) (w 0x12f414584071aea 0x1a6c09e810118ae 0x1a4413983dd0286 0x13c445b824f11da)) (q (w 0x6e42bc808508ea 0x9c2b88021005a 0xd2c33a85750086 0x50e32b86c70cb2) (w 0xc4c6c189c310f9 0x20bc3f983070006 0x15d41a5814313b6 0x1b1c32c86410af2))) (q (q (w 0x8401680890cae 0x50e02180270ae2 0x2634391890b0ead 0x2ce35d88dd0166) (w 0xa4c044809b01fd 0x1f3458389c30166 0x2ce19289db105e 0xa84313844d04c5)) (q (w 0xa94010847505e2 0xc940598ae304aa 0x10c2b885750d22 0x190445b80270af2) (w 0x2ce32b86c70cb2 0x276c059834b0539 0x93c02185710aea 0x195c3638659004e)))))) (w 0x373424c86248167 0x32246418ca70886 0x15c42bc8b1b0aea 0x1ff))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(1,4746638510285632150885134487511054),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,864778000343892001),(13,2535548817783202240660741470543901),(15,1022662087549966119252370128927),(16,123160269013145),(19,623995230382305989514723958951),(22,70730388533078430749868174),(24,8191327264457341853834),(25,999917878962176135),(29,1013431975439179921),(32,65289410570967669760229511),(33,76171292811811633061617844),(36,7822338328240803946633),(37,2631803753350576706432392227539197707133485192),(38,114910240563337),(39,9187582048827656945814),(41,309514329630138465305336471574),(43,55497419007053436558229601451265015874),(44,8191196629279070929041),(47,1013428676904345745),(52,508942494101323793),(57,8412728729038246043848),(58,9187564047075276095689),(59,1925026923132544780176493977511391988094770153046390546448),(60,999917328266371207),(62,53199119357154349924098187),(66,73450582451797023033352335),(69,8228090126223656927371),(74,136904298913987),(76,1585388571379499040),(87,95668115996815),(88,8117414155484147163276),(89,5111768927291850666107917676421276),(97,1179664),(99,166029410197518),(100,66498631664601462463430801),(101,1139513522008727722),(109,9335174031210683146397),(110,1982578),(111,4503229787095079488876090271826055),(112,9150593953745940783137),(114,326707962783631576443001042354144099303564),(115,8117414157133615882380),(120,1022419931495751815),(125,1099011914909573335),(126,1094495120471548039),(127,4868357728220333687809579067760654),(132,534854175943384603354314457224),(136,10551929459066727030809),(137,117658348617751),(138,343045005741054694660145656670146519498784),(139,12987588745134581661728),(149,64683988425964372960100495),(156,5111746641951926574232986437550094),(161,343045006025015859170426332298043030970400),(162,12885426231),(166,16040943662),(168,5111761502069281868893113536602144),(173,16913186940),(178,56826413324833400558870668),(181,8966104026352293486731),(184,1053962720066658451),(188,8966117539350199099539),(190,878304192523108507),(192,4462669911486872350414054666436754),(193,122060556427459),(194,2810224686698311590716424001201316048520994950),(195,1008893182312103969),(196,596759038692835037500694454441),(198,68916999808162834923380751),(199,66800826086393288456257672),(203,62871263855890825760309384),(217,104575478007447634317598735),(221,106394327572135932083052598),(222,13023964329771623342172),(223,76473745663681218024734920),(224,188591534550613178693875055274166560832376407887773744),(254,1022419930287661190),(265,869290946961055897),(270,4169256927621567135761),(272,79167991635984),(276,1523770),(278,616566986126356214876519014573),(281,1085496716772851885),(282,1026919682631073959),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,436899743470403601),(287,122105197422654854925770786),(288,873791246241448070),(289,873793445264703622),(290,873797843311214726),(297,107214464712872),(298,579423342862969493654837788687),(299,2089335797133173826439968242941962),(300,554644895778192940835803619370),(301,1785946),(302,711654513233231905),(304,11678318759),(305,343045005883038991944864639330412271370272),(306,1121529912375287977),(307,1135030266232520905),(308,27808651491859996669722653),(309,67404772626995721823936646),(311,1085495615113519274),(314,136355549880497),(316,136905573990569),(317,128103306305670),(319,14967037982),(320,27808651527870649867649038),(322,601676641603635984366515249166),(323,163425616307353245215308726278),(326,71032620132100025099870376),(329,86446239720617418101612558),(332,138553095626845),(333,76171292771274288075849908),(335,837755300987322429),(337,14967038042),(341,517249969260297448407461202620828797698114),(349,7674696810111240904840),(354,37783101309053012002709530),(355,11142342363015744405542),(357,310374242490502703344517289643383903584392),(359,1076463127426900143),(364,1071953480082866344),(368,864776900026572833),(389,240188176272882659873069162527),(390,9187559534128457752776),(391,1080969475564880044),(392,4624946526731039330177480918401192),(395,34156102444244243623182365),(397,1099011913835520147),(399,102266662445202),(400,1982678),(402,1008911880251736097),(403,517249969341432039186687935647780430217282),(405,71937580309206686028136582),(406,1121530463943221474),(407,42041744304102182934816051328898687147),(413,86446239720617418101612566),(415,7932942221043364503687),(427,1117015865776390177),(428,1418702606461001760),(444,2398346975798534291481),(447,8892389112049741201553),(448,1012731670813146649328397598752),(455,1139535512979595432),(458,1288047087694561297),(464,76472675473257231524511897),(465,8154420235271450837128),(466,1094498968694907027),(470,37783212016547850265255962),(475,9298140900131283918875),(478,1277980),(479,4169401060404110942233),(484,1094478076094881946),(490,9187573055373304324309),(493,9335137998015014060236),(496,343043510197208535007191316538498335629329),(497,2069018727022511956627962493747206),(499,13423403142),(502,37887399680271670017446015595208384655),(504,8264852999535111446559),(506,68916963067816319242567830),(509,1135044011537080521),(512,1094502817254269129),(513,4564091869069705184797558127599756),(517,72845455256526777952116878),(519,65289927079803932852248712),(521,7564079388915934544008),(523,8634076146574324023435),(525,128657491853515),(526,119860459298954),(527,8634076146023963771018),(528,128657491845258),(530,66497856833787026402918545),(531,981871590655615111),(532,564568668182832001053346758809),(533,96723363809133160428855328),(534,34156139337718097458356256),(536,4746638510285410799007433988112416),(540,68010268631032906560807060),(545,4169401060404714799118),(547,4564091871485010826497096386035726),(559,8892357587952331268290),(561,4169256924873861890079),(566,8855437073259412725917),(569,131956429430928),(570,1067475718978773158),(574,1121530463741739208),(582,1094493471136538771),(583,121510397894811),(584,1089990970819895442),(585,100953497265085985509793806),(586,15101272279),(587,16644276252),(589,1445790178949693500),(592,1103514964244193426),(598,76473745663674068514472104),(599,9335146994218279608473),(603,1058470170803527855),(615,12987070831177098764368),(617,626470808192523857961066045641),(618,6899861494274374975636),(620,67706967134359789363265632),(623,981886983952621703),(633,616566985757479887895810031776),(637,76472970819354881825120401),(640,74961702850856956909060248),(647,2810190652146569483155411855225516885367054350),(648,32342123351451900437905434),(649,1139547611231772898),(650,837719562094108699),(651,810742502202245148),(654,596759038692817022555247976628),(655,837768498281513018),(658,986391134678106271),(659,8301958157414907936913),(662,76472675437228434505547921),(663,1585320401255899168),(666,122407429003680743806222365),(667,1139536614437609586),(669,53198639728292136364368008),(672,123314123386405014953541657),(677,9335079443522806939842),(678,8412710713539151020189),(689,1950094376806113305),(690,9187523502581048737944),(691,132505580986527),(692,1121502420624613478),(707,1292601816894627872),(708,44131105699797611298676765),(710,5111781309109910425963716134830111),(716,864778000343957537),(717,7158178969948368552070),(718,1982691),(721,3579082722150455705617),(723,32342344757422826727931921),(724,1139544311153041589),(725,9334921798841533825192),(727,557138004341023851702978617377),(729,34155733405747540530479118),(733,1771099121151472033814),(737,1121530462063894697),(739,131957033337000),(742,1032515439619671655611281924127),(744,1008889889078911009),(745,8302034751047320739985),(746,8191142586633432539271),(747,5111642646223656232253288860467334),(750,279807093454505574191325200401),(752,4564091871487704361947860422541448),(760,1058448728715944075),(762,1121502420624261136),(763,8302034742800446333073),(769,8781708637711678005421),(770,36558171682005433899783182154179158156),(772,616566986126356214876518875309),(773,68917073725751215067996305),(774,130307833176253),(781,1585390221720780832),(782,13577312604388730609711),(785,130307766091985),(786,981868287690530839),(790,648554083623624726),(801,297140974714950986839901093940),(805,9335147007963584798933),(807,623965304708415998803279527983),(808,139104932823221),(809,72846193360510994301034649),(810,8117283551094550700171),(811,133605831139541),(812,1135043461982617780),(824,9187564022331163779088),(825,616567590404861635698158518422),(831,19647073926784454924427278),(837,86444025976190899132301334),(842,1008911879848984609),(843,4169401058205423108110),(844,9298212975316300472413),(845,5111711971772808855189187672096916),(846,15089733908562725388294),(848,65289410557456870878118033),(849,1008911880251703329),(850,3547451),(851,564568668108990981562980106393),(854,3481873),(855,14161494195),(856,3547409),(857,134156727894202),(858,73450656103665879947215002),(859,3547421),(860,31133049948863736691679246),(863,76471679376098848704438396),(864,3547423),(866,68917073752772812697968785),(867,1099011914909302964),(868,106113677893648),(869,66497819940297229514997905),(870,869298093920854161),(871,3394610781114079592462),(872,4612194984013112664081),(873,96718677764131256539545629),(874,3481903),(875,8191223650876633850006),(876,3547439),(877,119860391682186),(878,389320250604028734516473659599556576534542),(879,37782289539703984942719001),(880,71939498824640145560690827),(881,15200680130468276559932),(882,711649014735487006),(887,3547457),(888,10201260056),(889,5132046388762307148335130596581552),(890,80273610948710),(891,139104932995265),(892,8855279415932480438384),(893,702641815480746012),(894,8781492447333552603182),(896,37783101309056310470508573),(897,1508768004556062768),(898,62870636581023926715531404),(899,3481935),(900,71637008782007446792429600),(902,71939498793112199188775054),(903,16644522042),(904,1071985917487882413),(906,1139544861378617517),(907,68917073743775511530954897),(908,9335065933273478963345),(909,1873559573903409184),(911,1139543212648366288),(912,1116991675178483832),(916,3023201),(917,1053922586415644778),(919,76472970819354333613318338),(920,76472970819351583290286225),(921,1292591923504832554),(922,8966086009753687195827),(923,63774416067403188022100000),(924,1139534415279677597),(925,1917155),(926,13614161041142954975246),(928,1139543212648267957),(929,16040878255),(930,515044718053547161499015979144),(932,1026942225639629000),(933,8892402614602017669289),(934,1013416029702013078),(935,136355885326525),(937,122060287795286),(938,1139547611231781084),(941,75264635282036515348824258),(942,3383659),(944,67103352950441142341845144),(946,73449401725068867697614982),(947,1022612225890252600466699935773),(948,1080969473349263407),(950,626470506071762930094734590112),(952,34155733486824979280683033),(954,8043645193034236928064),(957,9298167939323516395550),(958,1013430875927601309),(960,968376734893449369),(961,131951059804241),(963,4543799551109298011017162017472543),(966,684627416971264024),(971,1139531664554606765),(976,549710667369743574253500448782),(977,16644243480),(980,11585118278274758623261),(985,14362574876),(988,968361341596418201),(994,123158188507169),(995,8892204445222357557421),(996,1026919683100868776),(1000,62871559003799853403832455),(1002,10551785333982039891993),(1012,549693740342247169280119881782),(1013,8412584595705744941216),(1014,837749804301860922),(1016,864771402066083904),(1018,869297543829495962),(1019,9187487447943224688673),(1020,981864992377716826),(1021,1008886590141939808),(1023,14362878105),(1024,1094507216642728117),(1026,32342160285460896812359702),(1027,564568668182827504051192086688),(1028,134704738599080),(1031,1504264404458881094),(1032,4612167956919937654801),(1033,71939498793112749145948328),(1034,66496823744058005826723980),(1039,3948040130967558660110),(1050,2398324453953180532767),(1051,8781523983528879317165),(1052,12081004712),(1055,9298276039463032750258),(1059,58035339139943329654644769),(1063,1026919682966642856),(1069,8412584595705812050080),(1075,16106922065),(1076,707150362641645626),(1077,9335079445721964413122),(1078,9003105611335123452051),(1081,67101286662874168734826550),(1082,4746529559774594979481672800354320),(1083,115),(1084,67101286662872519668744246),(1085,41875732779020414893177585295531655318),(1087,1134987379708313724),(1089,37782879876034095910985742),(1090,3948040130968632418333),(1091,14698602707),(1093,1058449279075737739),(1094,1139535513248047272),(1095,12953419929),(1099,508963939410108433),(1101,1008893188150968353),(1103,878308042290372783),(1105,616563056637872153013479776401),(1113,1099011913835561111),(1115,16309051578),(1116,3579078221848289452046),(1118,73450582469827918042906810),(1119,990912328639144095),(1122,1008893188419747873),(1123,248),(1125,2730433400723600564246),(1128,9335151511563211907253),(1129,1504264402646474766),(1130,2031858),(1131,9187505493131885412552),(1132,1094495120471548102),(1133,1026942225639678146),(1134,3383583),(1135,131956428898385),(1137,1562817794536857632),(1138,19647258389713345988214801),(1139,10551947470165694996502),(1140,238048629882912),(1141,1581209),(1142,133605629862103),(1143,8412692696941886718105),(1144,3383599),(1145,71939794067118715984158801),(1146,981886980193509403),(1149,71938244396500788295458962),(1150,8781713125364493721681),(1151,1094495670428688586),(1152,1026940026280878283),(1153,869298093987930257),(1156,1441214007527989280),(1158,616562149832799962598647005329),(1159,79168461332495),(1160,1753209),(1161,2031830),(1162,10551947470165694996494),(1164,121),(1166,1008911880251637793),(1167,226503757791264),(1168,8965991420966902775942),(1169,15938549891768062181424),(1170,138555110105300),(1171,999917328803635350),(1172,14027382918),(1174,8080642281019677024401),(1175,10551974489564368805902),(1176,12483715218),(1177,139104596893867),(1178,1013429227600052344),(1179,842260551895662620),(1180,1139547611231699154),(1181,68917073739262014017216666),(1182,1139547611231568050),(1183,8080547705979137163423),(1184,4612167953619255377949),(1185,1013424278857834649),(1186,1139544862318362829),(1187,968361891486441614),(1188,2398324453952106733582),(1189,5903674260600472125494),(1190,5866722219609307922478),(1191,64987179116067311202762888),(1192,3514721),(1193,16980517057),(1195,12987070831177367224352),(1196,125907034644600),(1197,8892344075504450085024),(1198,999917878962176200),(1199,3874280170224311721998),(1200,1292586425543950368),(1201,9298280542513307295960),(1202,1049460773465284818),(1203,3383643),(1204,76171292766769587997114524),(1205,9187573043827760636039),(1206,3416379),(1207,68917073721255315042222240),(1208,68917073721255861844885649),(1209,1139531664957218976),(1210,1026926829456531591),(1211,601709891897325901003655545026),(1213,76473561196225635710099634),(1214,12885614656),(1215,14362869824),(1216,14362591262),(1217,80273610948662),(1218,869290946961080477),(1219,1139516820342284448),(1220,869297544030847121),(1221,76171514199768713148104873),(1222,3416445),(1223,8892357580805304238225),(1224,15101272217),(1225,16980418748),(1226,16644292638),(1227,8191142586633432547467),(1228,8191075032088930623635),(1229,8191196629828960985235),(1230,1139516821147631770),(1231,65893393987040002270527634),(1232,9335151504415446753448),(1233,842260551895662682),(1234,8191196638075298168971),(1235,122060220686486),(1237,310373245569466249669661114908320040329352),(1238,16644833376),(1239,1139547611231699122),(1240,8412584595705207955609),(1241,3383631),(1244,3416411),(1245,1139547611231748312),(1246,8302034753247350628509),(1247,139102986404021),(1248,16644841695),(1249,1134992872366907451),(1250,2398292919958622093326),(1252,66196252509633430609363084),(1255,292759816382890001),(1257,999917329071677587),(1259,711652310518341665),(1260,3481969),(1261,1135030266030686301),(1262,1071985917487980717),(1263,106115020226720),(1265,16644415640),(1266,1245208),(1267,6494024117452704669832),(1268,76171219038350531997565097),(1270,16644571309),(1273,999917878962053270),(1274,4612208486566060326944),(1275,119852807610407),(1276,7969930299079226892424),(1277,76171219038350535755694252),(1281,86871082655759),(1283,11142315338119445266446),(1284,57128054056024804384047118),(1288,3121467),(1295,1071952929991499918),(1297,122060489121946),(1298,1139544860908855483),(1299,869298093920878737),(1301,1094495120404332698),(1302,13577366650333239574576),(1303,68917073748282960992985282),(1304,999917328870465671),(1305,76171182144862937689759914),(1306,9039931536143424225474),(1307,8412728726839155589314),(1308,9187505493132019597506),(1310,8412728729038447247554),(1311,136904768684149),(1317,9150454358654194024600),(1318,711654513232846881),(1320,8191075032088930558091),(1321,1013431976446238880),(1322,869297544030929050),(1323,1013431976714641568),(1326,1013397337668722827),(1327,8966117539351138853014),(1328,133605831188693),(1329,8966135555399117086874),(1330,999917328870744214),(1333,999919527894032538),(1334,27808651491856696322809878),(1335,18136064199188913963876366),(1336,8302034753246612430993),(1337,869297544030838929),(1340,9187491980683735875734),(1341,8634076146574324023500),(1342,1441220604597633053),(1343,133605831123122),(1344,2951812335760220307470),(1346,810742502202146832),(1347,8412728726838417309849),(1350,2730433392477196206094),(1351,10551803340134145040406),(1352,1058442681200550027),(1354,12765709902292852490266),(1355,29319845736440270149648410),(1356,8191142586083274047633),(1357,986376289995956366),(1358,1585329197751697440),(1359,5866758253904959512715),(1360,194069171617862),(1361,3579064711052293357600),(1363,1425454),(1364,309519165923789298674753200160),(1366,54408008319310178454085665),(1367,1589839395724034140),(1369,1589788262728417302),(1371,563003285641371677),(1372,76171219038350535755956428),(1373,75264635363107906382389448),(1374,1121520017039089872),(1375,1562802403186180128),(1376,16175161566),(1378,1139516820207952017),(1380,1058469622188753101),(1382,9298276039463033012434),(1383,1013428677173059743),(1385,3579082725450802528270),(1387,436899746356125713),(1388,134156727763125),(1390,8191340772507713495179),(1393,75264524673627466696597649),(1394,1013431976244936864),(1395,869297544366383261),(1398,1288047087694594065),(1403,133055739748507),(1404,71938244450550581296488621),(1405,1013431975707648145),(1407,1032515441575152628765896966170),(1409,2951812335760220307473),(1410,4169297444625050714129),(1412,9187573047126564462797),(1413,7708226831593123118503808989888592),(1417,1292601820317450300),(1418,309520072064724675183499501597),(1421,1008893188151312417),(1422,1139544860908806301),(1425,1013428124329910414),(1426,8191322730618527293575),(1427,999886538719502471),(1428,1085473625619144864),(1430,999917324843294803),(1432,12765709898993713274909),(1433,32342160285446053338234894),(1434,106115489857585),(1435,8781713157805590683853),(1436,15973671071),(1438,972895731106177177),(1439,9335079443521531822237),(1440,1558361475721683018),(1441,810742502202261534),(1442,1441205211435073561),(1444,14020088509751939129436),(1445,1139516820409286813),(1446,73148203422957272563351750),(1447,1085473625686122641),(1448,76473450479736795956920521),(1451,8892402627796627103889),(1453,1139544311555645621),(1454,37783211944482009621430304),(1455,37783396411922745173442592),(1457,1950141653927059482),(1458,1139516821147566234),(1459,1135043461982617789),(1460,1089973925906169995),(1461,29319845686869884500394006),(1467,76171182131326297667141807),(1468,1058452027854921882),(1469,72846193360509896198996128),(1470,8929224050653896777929),(1472,9187505488733838868674),(1473,9187505488733100589209),(1475,9298280542513911234761),(1476,76473302905787504613982402),(1477,1441220604597854240),(1478,11806479192865622065184),(1479,869292046472192081),(1481,9298276039463033053394),(1483,1589821252104175642),(1484,106114483200145),(1485,73450582456301171074187318),(1486,626472924476854024459007885506),(1490,1067475172176052429),(1491,626472924476817990714052501698),(1492,999917328870719511),(1493,53199119357155448965939336),(1496,1121529911972421813),(1499,626472924476876542457144828104),(1503,1121530462131069129),(1507,1121529913046376658),(1508,1121529913046393045),(1509,1085498367650955433),(1510,103916332540050),(1511,869298093987979421),(1512,1094477525197996179),(1515,1089990971155439762),(1516,1094495120404078731),(1519,626472923923402159352547131552),(1525,1932106369059225632),(1526,16643940406),(1527,716158662817660982),(1528,1058448728716075162),(1529,309514329630138468605683433504),(1530,14020088505352482938909),(1531,1558304301117038618),(1532,712758),(1534,309519165923712737481087778833),(1537,9298212957725321977899),(1538,8412728729037172129949),(1539,851283146058317978),(1540,102816485294234),(1541,98967590600758),(1543,133605831155925),(1544,8781442908838773792903),(1545,1085463728873529489),(1546,1058449279075868826),(1550,981904030141407378),(1551,8892402596457726746766),(1554,29319845736440270149992480),(1555,1094478076094881962),(1556,842260551895662646),(1559,1094478076094660755),(1560,869298643206905910),(1562,1121529913046163637),(1565,1855536378965327904),(1566,869293695672983606),(1567,106114416058422),(1568,10551947455322220896270),(1569,5050869701673777107024439084695687),(1570,1441255788969852960),(1572,5111761502066994175337067939487770),(1574,1008921229120831632),(1576,9298023808193931911324),(1577,67707778714526292569571424),(1578,873796744135131270),(1579,1094498968359354514),(1580,14564253830),(1582,1094498968963571890),(1583,1094498968963571893),(1584,8966135553749580988562),(1589,8929093429219252453522),(1590,968376734960574611),(1591,48060409819999336426815512),(1592,76473561110659443088392348),(1593,42041784876348427154792627861454028955),(1595,999917328870326415),(1597,96718677547955175890878481),(1598,117657945956491),(1600,1572928),(1601,1835104),(1602,1504258906229702670),(1604,1966192),(1605,1008885488952279121),(1606,4169256920474808737814),(1608,1753142),(1610,1753174),(1611,1753191),(1612,102816283992218),(1613,214),(1614,12987070831177165439005),(1619,1294366),(1621,2064508),(1622,4612208486566060097565),(1623,995415378779332754),(1625,96218677321870),(1626,8264857502583775559738),(1627,1585329197751664672),(1628,9003105614084372316335),(1631,596759038582136557562832109744),(1632,75264598406566064974086294),(1634,8966117539351071154311),(1635,1071953480082866335),(1636,1504261105521393734),(1637,1504261105521393678),(1638,8191322730618527391891),(1639,8966117537147685855366),(1640,792729753094307974),(1642,8191322738864864575623),(1643,8080642281020750913695),(1645,1121521664494239879),(1648,986391685037899935),(1649,9335151511563211866284),(1650,16175194339),(1651,623989790068521253647527706780),(1652,1139547611231781052),(1654,1071953480082858126),(1658,67103352950441140932509842),(1659,788223404620783751),(1660,8412728724089973784721),(1661,1085497268139327657),(1664,596756016009306079611686912194),(1665,139104597278901),(1667,8191345281055680061597),(1669,1139544860908757149),(1670,968361341193633816),(1671,1094502817254269082),(1674,1135035757280059467),(1675,1071953480082833547),(1676,15772401839),(1678,941344690761965702),(1681,1121502421631352862),(1682,1134986279256858705),(1684,58639839069350577686372486),(1685,131947905556534),(1686,869293696008462390),(1688,1288055334098952214),(1689,716156463526002742),(1690,702640713217220636),(1691,119860794843274),(1693,716158662683549838),(1697,37783101309056312685330464),(1698,7084252339176946802713),(1699,999886538987937931),(1700,8191142586633432572043),(1701,15973703839),(1705,8043492070650799120522),(1706,711653963477475462),(1709,131957436268591),(1710,15973753047),(1711,1139543211641364653),(1712,878307482668359705),(1713,15973703895),(1715,68917073748281861346967709),(1716,124806650757288),(1718,65893947393870761792094364),(1720,8670969634171383144587),(1721,8670811983992216232071),(1722,71938244396500788496711814),(1723,968380033428299918),(1724,810742502202212376),(1726,1026919682631098536),(1727,942134),(1728,986394431937814670),(1729,981870484633411611),(1733,8560262142083443261511),(1734,1139516821147631786),(1735,80273610948663),(1736,125906162385064),(1738,98967590600851),(1740,16040960227),(1742,1982551),(1743,9799024774),(1749,1053944571010342955),(1751,1008905284121591904),(1752,554664238849610735929219137632),(1753,544755279439118145865691332752),(1754,711654509138894875),(1756,12323478933583933390862),(1757,1917034),(1758,225322920576877649162462814222),(1761,98967590600806),(1762,10551947454772330766350),(1763,8966144560948835467414),(1764,1094495120404390089),(1766,34155733486820580227538966),(1767,1504242962169978911),(1768,869298093987979409),(1769,549710667370013846312141799558),(1770,8191075032088930541703),(1771,11806425149670160719904),(1772,1441187618913247257),(1773,16711983320),(1774,138555110088899),(1776,869298093786661009),(1778,12322934004626560786446),(1779,1013416029702013070),(1781,56825306493165181198278795),(1782,123315045737123898500644930),(1783,8191142586633432547473),(1784,864778000075071521),(1785,106390084321065885076029457),(1787,1657386792259166225),(1788,623994324130726197704858771626),(1789,8966135553199758000274),(1790,981870487519322139),(1791,16175055023),(1794,14020088509750865256508),(1795,1292568831210020889),(1797,1013430877135978650),(1799,68917073752787108832157841),(1800,1139547611231649980),(1804,5050916747325275241633680157327520),(1805,616563056637872157412197679264),(1806,616563056637872157411526312093),(1807,9150233644879191466009),(1808,1085497268340654256),(1809,1080943082251624495),(1813,15237573604870793191453),(1816,8966117539901095993498),(1817,12987070839973862924320),(1819,1585388572453380128),(1820,10551947470166701637663),(1824,11142306355109513519118),(1825,76472970819354333076275345),(1826,5050916747325275241643025536123037),(1827,66497856833787026402869393),(1829,76169411027718040785748122),(1830,4169450606599229636640),(1831,130304678666394),(1833,1032515441575152628214060523546),(1834,9187527986388124172342),(1837,1121529913650340019),(1838,8191196629278802469009),(1840,8781492448434943303822),(1841,86865042857999),(1846,56825306493165181198278796),(1848,864777996719628321),(1849,8892357563211104788625),(1851,58035339135439730027274273),(1852,15369650290),(1858,13355786374),(1859,9298140877039728304144),(1862,133605830647955),(1867,4462655056206179551408873255616652),(1868,1094498968694833299),(1869,65289853522512868277403784),(1870,122060287959235),(1871,76171514204273410609610896),(1876,702645114417717281),(1879,67103352950441143818174599),(1881,616564265231213465769741877280),(1882,15369502872),(1883,8302034753247350349977),(1885,8302034753247350628511),(1886,564568668182813984455814021277),(1887,8191327264458147504329),(1895,999917878961627271),(1899,12765561280206010277919),(1907,874044004309795995606527475792),(1913,105563317608481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4542c18aaf0271 0x2c6c21882550c82 0x19641a580b31732 0x10c01386570d8e) (w 0x17b42ba85790ae2 0xc0422686750c4e 0x22dc34880ff045a 0x2cc5cc804304aa)) (q (w 0x195c36386590696 0xf8207fc579004e 0x320c7438455022a 0x10c2ba80ff0ef6) (w 0xd2c0598b991636 0x15e432b86c70cb2 0x1c74b40ff8ae2 0xb5c19580850562))) (q (q (w 0x3fc553802d05da 0x1a441a58b990736 0x15e402188ed0aea 0x1b1c32c8027048e) (w 0x2aa07fc0b30cae 0x1a6c0838007001a 0x3a431f41158456 0x614157848b035a)) (q (w 0xbbc03f80a305ae 0x21447685710d22 0x50a09cc5750af2 0x4e408a891d05e2) (w 0x9c0168575010a 0x195c05980ff0086 0x50e2bc857111da 0xb5c15782b10161)))) (q (q (q (w 0x21409c81150286 0x15e42ba8691005a 0x9c02188ed0ae2 0xb607f80b30cae) (w 0x2c608380e91d31 0xaf42b288fd04c5 0x315c0c084b5056a 0x8ac641869b1d1a)) (q (w 0x15e42ba8691123a 0x1b1c32c824711da 0x8405880ff0166 0x45632b8571005a) (w 0x320c644845304c5 0x171c1fe80cf03a6 0x315c25a856504f6 0x15e426f8e8d010a))) (q (q (w 0x8407f82470aea 0x19645718571005a 0x22dc34886570d8e 0x216059811500fe) (w 0x114c131829b0ac9 0x1a6c0e98c831912 0x2c408a8ae3010a 0x2cc07f802d0042)) (q (w 0x1a4445b86c70cb2 0x91c32b88ed0ae2 0x8ac3658226805b 0x26cc6dc8820810b) (w 0x27943918771031a 0x320c22980b38b06 0x8940058ae302a2 0x6b412c89db04fe))))) (q (q (q (q (w 0xac41478353154e 0x29541c3827d0512 0x15c434881d3010a 0x15e42ba804311da) (w 0xe94013824f048e 0x21632b80b1005a 0x93c52a838710b5 0x1e0c3e883dc81ff)) (q (w 0x2c22686290882 0x27dc0a787aa822b 0x1b0416681b7125e 0x2794396809b0db2) (w 0x320c21081150b06 0xab4158828f04b2 0x1ad41b68aa704fa 0xfc44ed824f048e))) (q (q (w 0x1bbc6ec8002822b 0x160c4f2872d0136 0x114c0a841398f0e 0x4e422686290287) (w 0xd843c382d9154e 0x3fc08a837118a2 0x13544ed827f07e2 0x1a4464c8e4f010a)) (q (w 0x15d402188ed0ae2 0xb41d282470af2 0x1e0a042c6570162 0xaf40bf862900fa) (w 0x3fe2268391056a 0x18241c18b5f0b19 0x1e0c69a8d250006 0x1134348807d1406)))) (q (q (q (w 0x15d44ed85791be2 0x231a001c0110ae2 0x11041ee814300ea 0x1ac02e80030572) (w 0x23b40bf827f0022 0x113412780430cae 0x15d401683a5010a 0xe2bc8df10d22)) (q (w 0x1fc15f82b711e5 0xee203ec44d035e 0xc5534115971e 0x1f40bf81150116) (w 0x23b42ba869101fe 0xb41d280270af2 0xe04286570162 0x329c4ed80b302a1))) (q (q (w 0xbb415b8aa7035e 0xe1c4c483b91636 0x96a03ec24f1652 0x15d45408dbb081a) (w 0x2a9c14482dc8167 0x1b3a07fc0891406 0x1f5c3ef877b081a 0x15d42b885790166)) (q (w 0x45604d8ca68167 0x22407f8e61154e 0xc03e8df10166 0x23b42b886911906) (w 0x9c2bc85750086 0x52c32b80b1005a 0x34544504003810a 0x3fc04d86fc80fb)))))) (q (q (q (q (q (w 0x4a433940b18112 0x2c1e283c10c56 0x231c0618ae30606 0x1a4422a84531912) (w 0x320c22683a50af2 0x2c405940ff8ae2 0xc0e98ca701fe 0x195c34880850296)) (q (w 0xb401385790086 0x12c0e082748007 0x2c22088ef07ba 0x2ac011802f08e6) (w 0xbb415b82ef05e2 0x108416c82dd05be 0x8423a808b0512 0x93c013802d0006))) (q (q (w 0x15c42bc8691048e 0x15d4021865711da 0x231c1a688388007 0x28c6cf40238006) (w 0x9e17a82db1a2e 0x27ea016c3091315 0x110c6448e550612 0x26c0f0840d0a62)) (q (w 0x1a443e588211066 0x279446385790aea 0xb4644402f9b76 0x26c087840d0b66) (w 0x19ac3ee88991136 0x231c4f28dbb005e 0xe942b88027154e 0x10c00180231072)))) (q (q (q (w 0x8e34885750af2 0x9e44c88111191 0x19ac41088111065 0x9e0618ca7004e) (w 0x15d402180231b76 0x8e2b88c830af2 0xc011826d1071 0x15e41a687f68047)) (q (w 0x6f454e402d8ae2 0x32ac6dd825b0a62 0x15d441c802d1912 0x2c6a016c5711906) (w 0xc24013402f8042 0x1a446dd88391316 0x15d42bc85711906 0x1b1c3208659005a))) (q (q (w 0x195c02180030046 0xf744c7874a8007 0xaf43e440238d22 0x9e4d78e110eaa) (w 0xf6a016c0e110bd 0x12d413c40438a3a 0x23b43228939004e 0x15d431780030a6e)) (q (w 0x441354003918e 0x6ba013c17f084e 0x2c0a025c1070456 0x1f6445487791916) (w 0x21644988a7081a 0x22e3bd8b031d0d 0x10340458b970b05 0x214447489228117))))) (q (q (q (q (w 0x247404588a1113a 0x21d434c823c8117 0xb7c18e808b0fbe 0xbbc48e80850f06) (w 0x13c402540859ad2 0x10741e883d708fa 0x214388802700d6 0x20dc3e382ef056e)) (q (w 0x15c42ba869115f2 0x15e418e8d69078e 0x23b400186331342 0x9e463836d0296) (w 0x18a42f3805d1a6d 0x12e18085fd0582 0xafc02e86db0bcd 0x12ec25c803680bb))) (q (q (w 0x2e6423e80af00a2 0x10746b6823b07a2 0xdb42bc857500d6 0x320a028c5710042) (w 0x96c06187231be6 0x1b7446e8c891956 0x109c0688a03194e 0x41c26381290056)) (q (w 0x101431183d307ee 0xee433c847d03a6 0x180c38885e71702 0xd3c025805d00a2) (w 0xf1c2ba869104c2 0xc7431b8d690b4a 0x84463836d1342 0x18cc0138aa70ae2)))) (q (q (q (w 0x1cec2bc88ed0006 0xa4439d40278006 0x9e0018d69004e 0xd3a025c73b0005) (w 0x3144025828d0042 0x268401383870722 0x23b42b885750c66 0x1962013c0031ad2)) (q (w 0xf5c31e83e7009e 0x10746a9848b07a2 0x2774213806b0476 0x1a4414883690722) (w 0x23b43cb85790aea 0xc6b480271932 0x13e2538658804f 0x9e00180270e75))) (q (q (w 0xbb4028c28d0e75 0x1762ba80031ad2 0x30c1bd8b990779 0x564298823d15fe) (w 0x8a448a86bb1956 0x329c04d825b1906 0x2a9c2ba85710af2 0x9c0018d6900ba)) (q (w 0x2e644c2802e810b 0xb64010402f83a6 0xee415786910117 0x15c401788c505fe) (w 0x35a404281d30af2 0xfc413f40ab8006 0x21401780ab0163 0xc6b485710af2))))))) (q (q (q (q (q (q (w 0x15c42bc80b0810b 0xbfc1dc82af0116 0x1a440e9802f118a 0xc6b485710af2) (w 0x17f454e8c88805f 0x1c8c1af827d0bce 0x1aec46e840912da 0x15e434882930a1e)) (q (w 0x15d46c1857113b6 0x15c464182290136 0x35a402e8aa70e76 0x9c04283130006) (w 0x1cea017c27f005e 0xafc041841d0bce 0xbc1cd81ad0562 0xc7c00680f301d2))) (q (q (w 0x23b42ba8691010a 0xbe01380031ad2 0xe7434786010e75 0xc6b488ed005e) (w 0x384415e8754805f 0x52c108842480bb 0x30c298823c810b 0x8a412d81591956)) (q (w 0x9c2ba8c83194e 0x1e62045c5710af2 0x43c02940ab9292 0x35a417780508163) (w 0x14600185750116 0x96c11482851901 0x329c6418cab0136 0x9c2ba8051154e)))) (q (q (q (w 0x9e2bc8571005e 0x35a4476805d118d 0x3042013c0270006 0x231a017c2f50d22) (w 0x1a4416b85db0eaa 0x9c17a800311da 0x186a028c02704da 0x2ddc14988dd0e46)) (q (w 0x22e4ed83a9064a 0x2ce14b81fd17a1 0xa14029810f1031 0x8a4655825b13ca) (w 0x15e42b886a310ce 0x20447740e18aea 0x11410880e7081e 0x2cc1d38c8301c2))) (q (q (w 0x15c42bc85750116 0x90412385a511da 0x2a4400183c7005e 0x146028802705ea) (w 0x1a44028808919d9 0x103a028c02705ea 0x144644408b8422 0x18ac2ed826e80a3)) (q (w 0x103a059c6911c42 0x138c13240e191de 0xdfc01188c701cf 0xc1e385a500a2) (w 0x15e4653802705ea 0x39c2e18b888047 0xf1c47686450eaa 0x231c01380030b4a))))) (q (q (q (q (w 0x1bbc6228c1480a3 0x8f439682290296 0x23c2988df3050a 0x32240618c8305d6) (w 0x1446408cab04b6 0x15c42bc891d0aea 0x622011c02304fe 0xbdc00186910b7e)) (q (w 0x8e01188c7004e 0x18b2074c271004d 0xfcc31884c7021a 0x17ec5c083dd04f2) (w 0x3a43158627131e 0xf1c3488ca71902 0x8c55380030b4a 0x9c07385bf0af2))) (q (q (w 0xb9c6444003918e 0x25243d240e79902 0x2ac41140e99066 0x23a439681ba8157) (w 0x2ac41a88210a62 0x329c64080e701d2 0x15e42b885750d46 0x2a9c0288579022a)) (q (w 0xc2b880230042 0xd2446340038096 0x26aa001c003004e 0xe343b281af007a) (w 0x15c4010825111da 0x8e10880030206 0x9e00188ed0ca1 0x231a025c5711905)))) (q (q (q (w 0x11dc59840518c92 0x3a61a188c681cf 0xd1446340ff8006 0xc6a09cc003022b) (w 0x18920a1c0030916 0x259c19d82930366 0xebc4cf86e711ba 0xc9431e84770662)) (q (w 0x4e413f80ff0af2 0x276c00186490286 0x15c42ba88c7004e 0x21220a8c0030652) (w 0x5fe4e187ad0706 0xdc40bf8319133d 0x9c2bc857502a2 0xc46386490286))) (q (q (w 0x1b7c23b8ad88287 0x21443c887af10c2 0x9c0a186491032 0x15d409c827f118e) (w 0x342a013c0ff0006 0xca400141398c9a 0x5460c081a88287 0xa0404d80f1154d)) (q (w 0x2ec423b8c3504b6 0xdac0a583690532 0xdac4638c3503fa 0x4e40a18ca7071a) (w 0xc025802711da 0x2ca078c5750af2 0x3b5c11440b385fa 0x30c0598c8882ff)))))) (q (q (q (q (q (w 0x8a471c8aa70e76 0x160c54e844d08aa 0x1c744b386c10e46 0x18ec31e847702fe) (w 0x15e40258143194e 0x96c001805101e2 0x14c465540518aea 0x4e402580510546)) (q (w 0x12e4768003004e 0x18f2028c3450005 0x2ce0018143066a 0x122c011833102a1) (w 0x1446ee80b3097e 0x74c48e86a30206 0x3fc01381390096 0x23b42b885790aea))) (q (q (w 0x8e6ff80038006 0x1edc42981ef0ef1 0x10640b5402785c2 0x146252830c8097) (w 0x3154076823b0c7d 0xcc20c84c50a46 0x2ce00188ff090e 0x3c601e82050291)) (q (w 0x3fe07a80f31279 0x16042c284511bd9 0x50e5c088c68273 0x1cec0598151882a) (w 0x52c1ad831318ba 0x21c445888ff0a46 0x3f20b5c4870aea 0x3bc11c88c71702)))) (q (q (q (w 0x28ac6e38a6b0832 0x1cec189835b0296 0x1a0432086390c7a 0x15d4243816b0a56) (w 0x26344b688711162 0x5fe0b6893a82d7 0x60670e84671145 0x2eaa0b2c10102c9)) (q (w 0xd72051c0a3007a 0x11b20c2c6831422 0x25bc51b8cf908d6 0x295c51a418995f6) (w 0x1ca0c6c55d0e32 0x26543ed898109d2 0x16e43818c848353 0x1f4c2c486fa835b))) (q (q (w 0x6ce0058011002a 0x1e6c42b891912b1 0x1f6c3dd81d503b2 0x1a4427d41b98aba) (w 0xbe41a3881304a6 0x6ee5138399130e 0x35406b809f010d 0x1e4c6bc8cf904ee)) (q (w 0xbe44c383990376 0x15642aa855d144e 0x33e44b7897e810f 0x7640ea8087109a) (w 0x21e0dc85590aaa 0x1ec467c896f192d 0x15542ae80870f7a 0x2602043c1b90ab2))))) (q (q (q (q (w 0x21c3e98cf912de 0x21e2ac85550372 0x2d0c54281d70a2d 0x261c1a3809f8682) (w 0x1574043825d0032 0x6404f825c810f 0x45be896e813f 0x21ac2a385590ae2)) (q (w 0x1ae43bf41b9849e 0x6b43e141bb8ed6 0x1f8a0dec7c10f7a 0x75c3ee87e1035a) (w 0x6ee50181bb037a 0x115c3e081d70fc1 0x2cd40dd41bd8186 0xd2c0dc8c95037a))) (q (q (w 0x2a9c1a3809f073a 0x157412e81b30032 0x15c43a94087810e 0x15cc75b409f90ca) (w 0x16dc01c8d8a8373 0x1c1c6fb80b911a6 0xbac22b89d90d5a 0x2e619981488073)) (q (w 0x3672009c2710025 0x36d43d641bb8c7a 0x6f66c1883b029e 0x12618280490e89) (w 0x326a0e0c64504f1 0x199464a41fd8ae2 0x1ec40ec884c844b 0x94e696876a8457)))) (q (q (q (w 0x1daa12ac39f1495 0x208212cc81903c6 0x70425642638a2a 0x9ae19a8d0284cb) (w 0x333a136ca2b0001 0x2e1a137c0070006 0xcc425642738c5e 0x9d670881c11bb6)) (q (w 0x374a13dc15906f1 0xf3c0018a7f181e 0xc349427f8902 0x1e640f98790850b) (w 0x7ac3db428b8f12 0xa3e2ba8cc4851b 0x28f2148c92117e1 0x17413a42938076))) (q (q (w 0x17e459b83da8533 0xe141e4429b8c22 0xa861c28c26853b 0x25ec15083490f91) (w 0x14467c42a18c8a 0x7bc3ce877f0076 0x1864458887103d6 0x17c3bf40518b16)) (q (w 0xa8e04d80910fba 0x4340a5887b1ac5 0x44469881b71112 0x87c106879d0fba) (w 0x1bac46e80390efe 0x16540e986d30dce 0xa8c3de88c90ade 0xe645888711472)))))))) (q (q (q (q (q (q (q (w 0xff4369849b0cf1 0x150c295803900a2 0x1ef42a388c90706 0x28f42a28a390a92) (w 0x3aca01cc8b110e2 0x230c4ad85bd03a6 0x1ef451c83830072 0x15242a28a3d1192)) (q (w 0x22c4438856f0a8e 0x9c46e140398a56 0x32fc55c85fd00a3 0xf4c22f83d100ea) (w 0x19e432488711162 0x44627c8b870b7a 0x15423c847b07c5 0x11145fb850b003a))) (q (q (w 0x10344d989671996 0x15612c87ca803b 0x11bc62684350a41 0x72212ccdc9090e) (w 0x6aa151c0a1023e 0x3403d8107066e 0x15dc6ea8a9a854b 0x12740a442ad82c6)) (q (w 0x23241c187bc8563 0xaee15d83a68567 0x20c160843b0355 0xac625182b08357) (w 0x15c46ed89710b29 0xafe0ec87ba857b 0x16444b881a910ae 0x640e9803b0b2a)))) (q (q (q (w 0xc942cc84eb0ae2 0x215c15f87da8583 0x1fc40ec86fa857f 0x15bc01d8806859b) (w 0xb6e0fe84fa85af 0x2a5a16ecb930065 0x37e42f242e193b6 0x2f343a7863c85db)) (q (w 0x57c04e81c885e3 0xa1614280dc85ef 0xa5460342f98cce 0x1b5a17ecd290dc2) (w 0x2af446f43078242 0x8c06e4309889a 0x27942788b3c8047 0x19ac0ed81ed0fba))) (q (q (w 0xc56463866d192a 0x18ac37a82b90025 0x1cec672804b00ea 0x19e419a80fd117a) (w 0xc2a685bd09da 0x4e24388711162 0x229418cc4e90b29 0xc33581d3062a)) (q (w 0x199c06e866d192a 0x151c088431b918e 0x44643888b1147a 0xf441e98b510ad9) (w 0x1cec672811112ba 0x4c2438003117a 0xa7c0b587248223 0x229446485810657))))) (q (q (q (q (w 0x44426684e9174e 0xd5400987bd0636 0x231c33588711162 0x19b464a84870a56) (w 0x2572009c66701ba 0x121c00988db1b92 0x3743368c950006 0x19ac43888b10cce)) (q (w 0x3743368c950002 0x22cc26240138cce 0x44600184810c8e 0x1d6c315864900a1) (w 0x146438800312ca 0x190a18dc5bf1795 0x25442c084d709b6 0x2d1421189f50dda))) (q (q (w 0xdd41ee89e51de6 0x19e442c85bd068a 0x370c19186490686 0x120412d85310636) (w 0x22c43308051090e 0x2af4452887110de 0xa64464866d192a 0x231c009866701ba)) (q (w 0xdd437140518cd6 0xd24285885912ce 0x96c6e18531081a 0x11dc24386410c92) (w 0x33946dd88bd0d66 0xa6446480510c22 0xd5433380dd0006 0x19b464a8abd114a)))) (q (q (q (w 0x14633588c70026 0x74c0fb86711de5 0x10344a08c250f7a 0x11dc243825b0a62) (w 0x232427889e5099a 0x199c06e84e3037e 0x19b464a84ed0026 0x2a9c141866b118e)) (q (w 0x6fe3088dbb0c26 0x315c31f80ef04dd 0x325467281bf04df 0xd5433380dd0cda) (w 0x3bcc2fa87bc837f 0x6fc17c431b83ee 0x19b464a8abd114a 0xbe633588c70026))) (q (q (w 0x19c43de405180a2 0xc8e0fb8ef303da 0x138c0df822d1de5 0x2af4452887109e2) (w 0x231c009866d192a 0x2792116c0510cd6 0x74c463866b0646 0xbdc76786f48647)) (q (w 0x7cc3bf87bd0816 0x4841a5885903f6 0xc335848d0646 0x199c06e866d192a) (w 0x39c219dc1d3118e 0xcec1aec89b0696 0x325455e88a5045a 0x19ac46380130cda)))))) (q (q (q (q (q (w 0xcf4345422d80a2 0x21bc3de801b0b0e 0x19ac3ee87fd115e 0xc0c03f87048037) (w 0x2bb40db877f0112 0x216400d87dd0b0e 0x174464822d11d6 0x229433380dd00a2)) (q (w 0x4c3368c95157a 0x96a00dc66b118e 0x6c0a581591c62 0x3254001866b0fba) (w 0x4c33380dd0cda 0x52c3dc8dfc8037 0xc0c471850c8607 0x297c23b825b0a62))) (q (q (w 0x216400d8121167a 0x229400184f111d6 0x23243368c95157a 0x231c009805100ba) (w 0x8b4335866701ba 0x9341d5834e8037 0xc0e00d8051048e 0x17d43de829f00ed)) (q (w 0x160c29784db08aa 0x1adc35287230b02 0x36ec5fb871d12ce 0x14c418188591582) (w 0x22bc43783550006 0x19b464a8abd114a 0x4c028805d1192 0x19ac33380dd118e)))) (q (q (q (w 0x1de00d89e5045a 0xbe413780b30e75 0x3743368c95090e 0x19ac43883550cce) (w 0xe6c5e742f98026 0x216418080771bfa 0x19ac17c825b0606 0x1024119407780a2)) (q (w 0x43c4028a6d1b76 0x96c29880770fba 0x8b400d89e505f2 0x2294028805d1192) (w 0x3743368c95157a 0x19ac00988c70cce 0x146240895c8037 0xc274845f08ca))) (q (q (w 0xf4c271805080ef 0x3afc4ae40518006 0x8ce1a58858845b 0x231c33581fb0646) (w 0x10345608dba85f3 0x160c39189670a16 0x14c4116847705f2 0x4c00182991192)) (q (w 0x30c03b88a5089a 0x3744638051131e 0x6c3368c950cce 0x4e33588711162) (w 0xc00981bf0d25 0x21c400d8077114a 0x374463866b1162 0x4e3368c950cce))))) (q (q (q (q (w 0x263c009825904b5 0x21c400d807700a2 0xc33588c71162 0x199c06e866d192a) (w 0x236c48085208027 0xcac2bf401b845a 0x232447f852b0aa2 0x13345c08ba7082a)) (q (w 0x19ac22988711162 0x9bc39d80131912 0x3741aa88c7090e 0x1de3368c950cce) (w 0x9b454e84091541 0x123408e81671136 0x26ec2b6804b0dea 0x25941ef852b07a2))) (q (q (w 0x236407e80b312ba 0x114c39d807714be 0x32241aa800304de 0x121c43888c70026) (w 0x199c06e866d192a 0x231c028866b114a 0x199c06e866d192a 0x1aec107868a80ef)) (q (w 0xa7c656816b10b2 0x14ac2a481d30f7a 0x6c46480b30b2a 0x43432086450e76) (w 0xf5453c88b3117a 0xc243807709d2 0x199c06e866d192a 0x22c4463801306aa)))) (q (q (q (w 0x2c5200dc66b10e2 0xd543de829f0a72 0x216403487dc80ef 0x190403b89bd0efa) (w 0x249c1fe810d0cf2 0x232412d80131912 0xc11684770532 0x455e8cf90186)) (q (w 0x231c02888710036 0x19b464a866701ba 0x9ea034c66b1162 0x21643ee89e506ea) (w 0x1dc4de8203042a 0x11dc0348abb0c82 0xc55e8591045a 0x232412d88b10026))) (q (q (w 0x325400d80010532 0x231c33380dd0cda 0x1ee477940698cd6 0x25442868a9d0296) (w 0x1a043a8875912ce 0x3254335885906ea 0x14c40098c890cda 0x2a720b3c01b04b6)) (q (w 0x3b5c4b3872306ba 0x5ae45285310fba 0xd2c15b8107035d 0x8045e783491b86) (w 0x59e3208166837f 0x6fc1a4839b1b85 0x32240b5848d02ce 0x2324028825b0026))))))) (q (q (q (q (q (q (w 0x325400d80010532 0x19ac03488a50cda 0x231c33380dd0c92 0x21641b881be82cf) (w 0x1bbc4c68b8b1c0a 0x7dc54e872d0e4a 0x279408386550186 0x32242468b3d0dea)) (q (w 0x229429880510026 0xa64464825b00d2 0x1904335801b0002 0x11dc01988c70c92) (w 0x19b464a800302ce 0x14a083c66701ba 0x43408387dd06ba 0xc0b38477098a))) (q (q (w 0x414c88c904b6 0x3743368c950036 0x229422988c70cce 0x19ac0098c8900d2) (w 0x1d6418a8bea820f 0xa7c03b868108ee 0xd5432081070f7a 0x229429880131912)) (q (w 0xa64464825b00d2 0x19b464a801b0002 0x19ac463866701ba 0x7cc11989e480ef) (w 0x1d9c3918a9d03da 0x37433587bd053e 0x4c64483550cce 0x6c12d8531118e)))) (q (q (q (w 0x226c24581be820f 0x370c1a589650736 0xc1a182790cf2 0x2c9c37a416780a2) (w 0x1234090877f05ee 0x21647388ef303f6 0x41c00181d302ce 0x232403488a500ee)) (q (w 0x325400d80010532 0x231c33380dd0cda 0x6fc3ee41678cd6 0xe6c23b848b1dae) (w 0x9e433c8dc312ca 0x259c5c588590686 0x2a7439687230dde 0x14c403b810702ce))) (q (q (w 0xa644648069114a 0x96c0098c890006 0x14400d80010cd6 0x325433380dd118e) (w 0x1c405b40698cda 0x177c71180910882 0xcb43498aa71b32 0x11cc5858dbb1a32)) (q (w 0x41c2b485f50402 0x199c06e80010006 0x1ac443888b11702 0x1c944c6872713b2) (w 0x2e2c42c80b10fba 0x14c42bf872d0dde 0x114c266801b04b6 0x13a445280131912))))) (q (q (q (q (w 0x231c03484f113ca 0x19dc335866d192a 0xc6a038c8c700d2 0x19ac27488a503da) (w 0x325446384f113ca 0xcc439a40778cda 0x1cec058c9390c76 0x1d5470886450bfe)) (q (w 0x2e0403b80711956 0x19b464a800100d2 0x231c1aa866701ba 0x6c33588711162) (w 0x384432280b08037 0x1c61068dee80d3 0x80403bc5791999 0x2de10c81888163))) (q (q (w 0x18541768a3316ed 0x29c451c4107852e 0xe245a741678b22 0x151470c8a3c82d7) (w 0x18120c4c56f09e6 0x14ac56941bf8422 0x8ce29485230812 0x102439180990a41)) (q (w 0x52c0db8a8111ba 0xd8c34740998466 0x96627487a28467 0x163c68084810459) (w 0x372451e426f8ae2 0x124467a427b8002 0x1d0c07d8000853f 0x23c249839485db)))) (q (q (q (w 0x3a7c269847085f3 0x1aca180c4350ae2 0xd0c32282650e2a 0x15e437887948607) (w 0x1e5218ac79913ae 0x1dc3c6431b8cda 0x1e3c18d8d47164a 0xa2c18a89d703a6)) (q (w 0xa2e2e887990756 0x4465c0811107b9 0x37218ac51301b9 0x173406e431b98ba) (w 0x123c31a8a248647 0xf1c1e184b68657 0x20842d3880c865b 0xcee415876b1046))) (q (q (w 0xcf6499864513c5 0x1f8c3c281e51155 0x24e4322871486bb 0x91c12683530656) (w 0x1ffc19e836914aa 0xa82195c38b0642 0x33a467185130bb6 0xcac1c589930c8a)) (q (w 0xa8648983210dee 0x7f43b6872f16f5 0x31f401580ac8643 0x2792195c74d1bce) (w 0x31dc0e8433d821e 0x13f420143798af2 0x20821bfc90d19f2 0x25043d543859282)))))) (q (q (q (q (q (w 0xe7631f80dc8733 0x88c5ef8e4302cd 0x193446843a983fa 0x42008a3c8777) (w 0xf060008754877b 0x15dc20f80f70a49 0xf0e5e880dc81ef 0x13ac16b80011c1d)) (q (w 0x1f4c4c082d78ae2 0xb5c3d943c983a6 0x74c1e481d90f62 0xc942cc8019057e) (w 0x15c43a982d68793 0x213416b897e879f 0x6415f81d30792 0xf3a15fc3250b32))) (q (q (w 0xa2c3c843c98962 0xbd4177870c8517 0x77c3af43cf8d22 0x78c3c543d18ec6) (w 0x8821e8c3d103ea 0x121c06e42218122 0xf8631d80dc87b7 0x3721f1c63901b9)) (q (w 0x248406e43f78c7a 0x100e31880dc8803 0x372202c62f0921 0x120406e440b8c8a) (w 0x107624280dc882b 0x372210c48b01b9 0x191c06e44238c6a 0xc7618e80dc884b)))) (q (q (q (w 0x1672218ca2b01b9 0x298c06e443b8c5e 0x110656680dc887f 0x372221c75501b9) (w 0x2c2406e44498c96 0x11963178b4c88a3 0x372234c4af01b9 0x2f2406e446d94c2)) (q (w 0x11c646c80dc88df 0xfea239cba701b9 0x18bc5be43fb8c5e 0x11e65db80dc88eb) (w 0x3720bcc17901b9 0x318406e447b981e 0x121662f80dc8903 0x31aa243cc3501b9))) (q (q (w 0x18bc5b4448b8c5e 0x124e63980dc8923 0x258a24ccb9b01b9 0x330406e449b8c5e) (w 0x129e3178af6893b 0x372256cc2f01b9 0x32e406e44af935e 0x12de41f80dc896b)) (q (w 0x37207ec0fd01b9 0x33a406e40fb81f6 0x12ee6ee80dc8973 0x37225ecc5701b9) (w 0x2e7406e44bf97b2 0x134e68780dc898f 0x37226acdc901b9 0x2d6c06e44db9b8e))))) (q (q (q (q (w 0x137e43680dc89bb 0x372271ce1101b9 0x2bfc06e44f99bf6 0x141e31788d489f7) (w 0x372284c97701b9 0xf5406e450b92d2 0x143e3178e9e87ab 0x372289ce8d01b9)) (q (w 0x23fc06e40018002 0x36e06d80dc8a2b 0x37228ec8b701b9 0x396c06e448d891a) (w 0x149649c80dc8a43 0x372294c9bb01b9 0x18bc197452f9002 0x159672980dc865f))) (q (q (w 0x3722b4c62f17ad 0x18bc250457f92d6 0x16165e380dc8943 0x37202ec05d01b9) (w 0x3fc06e427584ea 0x99613280dc81ff 0x372059c0b301b9 0x16a406e426d84da)) (q (w 0x7060e080dc8b0f 0x372001c00301b9 0xe9406e404b8096 0x1a603480dc874b) (w 0x37214ec29d01b9 0xa6406e42f185e2 0xa4614880dc8533 0x37213fc27f01b9)))) (q (q (q (w 0xb7406e458994be 0x14602880dc85bb 0x372147c28f01b9 0x18bc14f426f84de) (w 0xbb617680dc853f 0xc0213dc27b01b9 0xc0c06e43018c5e 0x44608880dc8607)) (q (w 0x3721ddc3bb01b9 0xf0406e43bd877a 0xb5e16b80dc8783 0x37215fc2bf01b9) (w 0xa4c70740dd8792 0xf260fe85908527 0x1322108c2111391 0xb8412d458b8af2))) (q (q (w 0x108c065823485c3 0x1d0c26e84930a6e 0x320c170841505a6 0x73c0e9814b067e) (w 0x133412f80a9024e 0x1c518856908ee 0xd40188cd502ee 0xc424a80050af2)) (q (w 0xc62bc8005006a 0x96c6dd840d0a21 0x11dc264803587be 0x231c53c84e90612) (w 0x52c10688770002 0x184c0548127039e 0x15e466a81770c2a 0x52c01a8c428197))))))))) (q (q (q (q (q (q (q (q (w 0x5dc30a80a9024e 0x237c018857919aa 0xd623b80cb0c26 0x49c01a88770939) (w 0xd646387430af2 0x12bc25086770065 0xeb2106c00719c6 0x36ec65584b50c82)) (q (w 0x276c43b825b1912 0xd9410686150c26 0x1d0c0a5800b0512 0x22106c6150c26) (w 0xda467b82ef0662 0x5dc19f820d05aa 0x3ad4065803119aa 0x231c05481cf0416))) (q (q (w 0x15e409380351532 0xbbc16780088197 0x32c1b382d519ee 0x2a640188cd51d6a) (w 0x49c0e780350416 0xc659c85790152 0x8ec17d8d8d020d 0x5bc0b988fb0472)) (q (w 0xd619682970c2a 0x1694370843b0521 0xd46048615065a 0x2b0408340a9852e) (w 0xa5c01a8b650152 0x27a201ac0310af2 0x140c74e40a9848e 0x100413f840b0796)))) (q (q (q (w 0x1cec671820f040e 0xa2414a87eb065e 0x2d941c58993133a 0x159c01a80310af2) (w 0x12b42cd836c8197 0x122c24880f6820f 0x9ea07bc03519ae 0x3a742c885950a1e)) (q (w 0x1c42748acf1bb6 0x367a038c579041e 0x15e44cb820798da 0xfbc664420d8062) (w 0x1c8c72689b3003a 0x20ac41985830bde 0x1f9c4118821105a 0x276c33186671036))) (q (q (w 0x8040e9803501ee 0x1c4106820b11be 0x762b380cb118e 0x7401883b5020d) (w 0x19ac438401d841a 0x7600e8071903a 0x7401886671851 0x121c25d82448197)) (q (w 0x334207bc23b0776 0x269c1ce81c306ce 0x3dc11d83c5113e 0x5cc06585791bfe) (w 0xc401a801d02de 0x190429c83ac81ef 0x8e46c683e110fe 0x37fc37c80f70b36))))) (q (q (q (q (w 0x268c11d872b0196 0x52c0b78173126e 0xc42bc8035003a 0x5bc6c78c28803b) (w 0x107a01ac1730062 0xcdc08540cb87b6 0x3e409d84a90336 0xc742568421098a)) (q (w 0x3de2bc812518da 0xc433586670dea 0x21dc07b40f9806a 0xc407c8983006a) (w 0x175c34282ec81f3 0x22fc73c819f05fa 0x4400e803107b6 0x15e44cb89a5014e))) (q (q (w 0xa541b6836f0922 0x3a083c03501f2 0x106c1ec810b9966 0x175c0ce839100de) (w 0x30244cb80a7003a 0xa541b6836f020e 0xc401a80f91a32 0x14dc085401d8af2)) (q (w 0x29c0838c090922 0xa541b6801d0726 0x36c200ec03501f2 0x34cc4394031964a) (w 0xe7c7238c3e806b 0x1dac5388818814f 0x1daa07cc1e903d6 0x83c49f410785b6)))) (q (q (q (w 0xdec1c188171032 0x892085c81d06e2 0x206209dc50709d2 0x7840f3878f0696) (w 0xd246188dd08337 0x7840fc87cb1032 0x11840ee876a833b 0x164451b84eb04b2)) (q (w 0x70e0e9881d104e 0x29c1ee8133124d 0x209c234868f086e 0x66c283839f103a) (w 0x20643d5878f0ed6 0x61c0ed81e103ca 0x74c3e581c31046 0xfcc23280008387))) (q (q (w 0x1eac2a9855f167e 0x207446d882303b6 0x21a0f3c7cb104e 0x74c0f3832105b6) (w 0x422043c827103a 0xffc4a784c301d6 0x1ce4435855507e6 0x1322075c12111b6)) (q (w 0x209c40e88db07e6 0x35dc40c41e78242 0xe8c0f98277009a 0x79c59f83dd0f56) (w 0x21c09080eb1046 0x10d4413881d03a6 0x1eac0f68822810f 0x20744138b3f10d6)))))) (q (q (q (q (q (w 0x2c46a3898281d7 0x244c058c579164a 0x34b4106c34303cf 0x1dac3d5839f0772) (w 0x7dc0f687cb1032 0x8960e981e103f2 0xea402f872f1225 0x75440c876b0f96)) (q (w 0x15743d581eb03d2 0x1e3c07582251046 0x30fa02fc81d104e 0x41c41140eb958a) (w 0x209c0f981ef020f 0x75c0834225903a 0x41e40e882703b6 0x7c4411855912dd))) (q (q (w 0x3ac2bc876b010e 0x206408387cb1922 0x74c40e8827044a 0x1974414408780be) (w 0xd2c123c831046b 0x17c0fd881904b3 0x21c3d5855d1046 0xbdc03c898284bf)) (q (w 0x15e409084ef0116 0x4044c1408b808e 0x34ca13fc2f70d42 0x2cfc13f82979a8e) (w 0x1a8213fc81d104e 0x9fc151811f0326 0x9fe413881d167e 0xb3e15180a1031d)))) (q (q (q (w 0x33c169c07b1a65 0x27443c42d58392 0x236c1678bef05aa 0x207459f804704fe) (w 0xb4c0e3427f904e 0x20c20c7c18f019e 0x3341e7865f068a 0x209c0e38d3300f6)) (q (w 0x71435042cf814a 0x63c46d82cf0326 0x325413f8021014a 0x2cfc023855d0116) (w 0x30fa045c827103a 0x22c0c388191732 0x1eac2ae825f0ed6 0x17e0e9805f010e))) (q (q (w 0x1fc0cb81c31225 0x29c61f8d2d027a 0x66c36680210682 0x1f2c0c38819073e) (w 0xb6c411805f03a6 0x260a043c81d104e 0x2740508bef102a 0x2fba045c1cd017a)) (q (w 0x2022045c08b164e 0x34cc078868d04e2 0x1ec5f78191032a 0x3ac06a80cf05aa) (w 0x28401a408b8116 0x302a01ac08b013a 0x1145f7852d0742 0x14ec699408b807a))))) (q (q (q (q (w 0x2941d081c7079e 0xf3c5d58c0a814f 0x2fbc017826b104e 0xd401080a5014e) (w 0x17c0e980870116 0xd640e882705b6 0x41c40c80eb0f95 0xd601a87ab044a)) (q (w 0x1cc45388a371225 0x1f2c41181fd0752 0x7ac0ea81ed1032 0x17c40e88270f56) (w 0x34b2043c0350f1e 0x22e1cf8dd1137e 0x208c0fe8181048d 0x209c045881903f2))) (q (q (w 0x1e3c02f81d3103a 0x1a32045c087006a 0x7f457d839f031a 0x7840ef88231032) (w 0x1e3c043808b0f96 0x74c40e8827006a 0x50421c403580be 0x208c1e481fd150e)) (q (w 0x7740f2839f0f1e 0x207441387cb00aa 0xd43b5805f03a6 0xcd40a08254810f) (w 0x26f434684390cee 0x25cc61f408b873e 0x22a05ec78f014f 0x2f40fb882303fa)))) (q (q (q (w 0xd43b5805f03a6 0x26f451a868c8117 0x3561cf81fd14ae 0x35441181f70179) (w 0x74c40e88270116 0x22e01a876b00be 0x208c3c789910e71 0x22c40c81fb03ea)) (q (w 0x21e01a876b010e 0x2062045c1ad1051 0x7a40f7878f014e 0xd43b580870f56) (w 0x1e3a01ac1d300be 0x15cc56780f91322 0x11844c8859680bf 0x7540eb878f0ed6))) (q (q (w 0x1eac0e9805f0f96 0x21e1a18d2c80bf 0x1eac0f688eb0f1d 0x17e02f80a79046) (w 0x16440b384e11225 0x7b441185730e2e 0x207441388eb0f1e 0x6e205ec7ab03a6)) (q (w 0x7c43c78823150e 0x209c05e876b03d2 0x17e02f87ab103a 0x208c3b581fd1c1d) (w 0x7540ed81d70f1e 0x2074413805f0f96 0x2cf43ff405f8f56 0x17dc54383dd093e))))))) (q (q (q (q (q (q (w 0x2f62b98827103a 0x17c05e8991159d 0x21c28040bd814e 0x1514567813b0002) (w 0x15cc05e81d300be 0xd241bf4087814e 0x4ec0008501010e 0xf5c2a2843d159e)) (q (w 0x17c0e9881d104e 0x21e05e80a70ae6 0x119c67c846b0619 0x20744138e1b1472) (w 0x21c053857300be 0x9ec48940d583a6 0x209c2b58ae50cb6 0x15cc02f8035103a))) (q (q (w 0x3544188087014e 0x119c02440eb83a6 0xd4c0758a3d0a86 0x209c4ef80d513c6) (w 0x29c02f81d3103a 0x34b2024c087017a 0x244a024c04901d2 0x7a43c7834b1646)) (q (w 0x1eac05380490ed6 0x15cc4c88594810f 0x1243b581e90f1e 0x2f60e987ab014e) (w 0x1dac0f487ff0f1d 0x252a06ac7ab0092 0x35425881210bc2 0x236c1a3804d0682)))) (q (q (q (w 0x7a43c78087017a 0x209c2b980490ed6 0x1eac02f81d3103a 0xd2c5f64049814e) (w 0x74c40e882705ae 0x1e3c0eb876b1936 0x1f2c3d580a703aa 0x11f412340498092)) (q (w 0x12942558ae508d6 0x20742b98e0f0076 0x208c0e981d90f96 0x7bc3b5882703e6) (w 0x12440c81eb0f1e 0x2644673403b8f56 0x15cc14981d30076 0x1dac40e81f31046))) (q (q (w 0x7ac3c7882703de 0x12440c81d90f96 0x244a01dc0350f56 0x2844c140499706) (w 0xac4c1404d813a 0x21e03180ed00bf 0x29e418865b04d9 0x34b461882cb035d)) (q (w 0x20744138341068e 0x50409b803b03a6 0x33c4c7830e817b 0x40d340d5819a) (w 0x354026815d0422 0x20644f681871532 0x20c4040865b017a 0x13ac27284f111de))))) (q (q (q (q (w 0xec0e9881d104e 0xaea074c141026e 0x72473683ed0662 0x50409b805902ba) (w 0x3d407983f681d7 0x149c09d892501e3 0x209c07581870302 0xec01a81d3103a)) (q (w 0x3e61eb88190282 0x41e13883311815 0x156c4f680d7035e 0x2074413818119f2) (w 0x4f61eb803b03a6 0x35446d82b50191 0x2a6402680cd019e 0xf5c07c813d030e))) (q (q (w 0xec0e9881d104e 0x32640c8141026e 0x61c075804d039d 0x207441380c9150e) (w 0x4dc01d803503a6 0x20402440c99032 0xec40e88270192 0x1fc05e404981d2)) (q (w 0x12601d8049187e 0x4040c882a31305 0x1240e98d330292 0x61a05ec03b00f6) (w 0x30fc40c80bd0d8a 0xec40e882700fe 0x5a402f80cc817b 0xcc460583a704e2)))) (q (q (q (w 0x27b40d381af01da 0x207441381810aae 0x17e01d803503a6 0xeac02f8297030d) (w 0x17e09980bd0076 0x30c406680870349 0x74c1a083471a5a 0x35a043c1330076)) (q (w 0x33e473689ed020e 0x260c0c380ed0302 0x74c40e88271a66 0x206402f81330076) (w 0x29a064c0bd010e 0x61c09681a70302 0x3404e806700c6 0x2074413802b0192))) (q (q (w 0x2064099803b03a6 0x352015c0bd010e 0x2fbc6a48e6d056a 0x33e40c38d33023e) (w 0x17c01580cd019e 0x209c09980871032 0x2f401d81d3103a 0x33e40e781868057)) (q (w 0x2f440e8827019e 0x74c0158149020a 0x35a02fc03b0092 0x60467c835104e2) (w 0xeac02f804d030e 0x2e405e881d104e 0xac0a48101020a 0x17e01d804903a6)))))) (q (q (q (q (q (w 0x3341a58ecf1225 0x2e402f88191a5a 0x1240e9802b017a 0xf744938910810f) (w 0x260c03280630356 0x30c406b80cd010e 0xd1c61f8d2d1062 0x40402f88190696)) (q (w 0xac0a480b9020a 0x20744138049017a 0x6aa015c03b03a6 0x4041ee898300ca) (w 0x207441381a5020a 0xd42024c03b03a6 0xec12680491862 0x40c1988e6c8093))) (q (q (w 0x12601d80491816 0x3d40a384c51225 0x124031898301da 0x2fc022803d008e) (w 0x2662024c02b0176 0x20640c3804d17de 0xec0e980490696 0x260a024c02b007a)) (q (w 0x6bc0318b6701e2 0x4fc28381bf09ea 0x1240c08c050b2e 0x209c06080bf0176) (w 0xec01a81d3103a 0x126015803d008e 0x209c01d881d0d89 0x20406286a680bf)))) (q (q (q (w 0x34a023c047180a 0x302c1ee82b5086a 0xfdc1788339084a 0x21e5e6881d104e) (w 0x20640c38bef0399 0xf401d81d31862 0x17c024802b008a 0x4c46f58d32814f)) (q (w 0xec0e98bef0392 0x29c024802b007a 0x30fc17f89028057 0xac0c38819014e) (w 0x10a4411402b80be 0x20c5e787cb03ca 0x30fc1cd81af056e 0xec0e9881d104e))) (q (q (w 0x6e2024c02b0ed6 0x1540fd88231322 0xac3b580491032 0xffc4a78c908093) (w 0x7ec4118c051286 0x2074413881900aa 0xac3b5803b03a6 0x252a024c2590092)) (q (w 0x20c202fc15f17f2 0x13f42268c950116 0x6e42c9882d09d6 0x7ec17288230ca6) (w 0x72c0c982591032 0x244699881d104e 0x1dac0e985d5101a 0x12408089830056))))) (q (q (q (q (w 0xec0e9805f0076 0x56420486ce80bf 0xdb4057881700de 0x302c4d888210426) (w 0x68c0d081930a92 0x74c1e483470a56 0x15448780490206 0x208c329882d08ae)) (q (w 0xec02f87cb03ca 0xac3b58827103a 0x1f2c0f288231322 0x1be015876b00be) (w 0x84c0578261006d 0xffc61f8133068e 0xf242ca8c0507e6 0x794411805503a6))) (q (q (w 0x209c40e805f0f96 0x1bc4c1802b0ed6 0xde01d80490202 0x208c01b84eb1921) (w 0x1dac02f87cb03ca 0x261461e402b8056 0xde01d81d30682 0x32bc0d28665010d)) (q (w 0x195403d82fd04ce 0x209c5f78983153e 0x15dc34881d3103a 0x34ec01a8579192a) (w 0x208c0fd876b014a 0x8401b8819030e 0x12601d81030056 0x20241948c1d0375)))) (q (q (q (w 0x12401e811f0292 0x32542bb81d30206 0x1dac0528d3b0af2 0x20640c3882303f6) (w 0xec0158021006e 0xf3c0518d748093 0x207441380490e1a 0x29469d869103a6)) (q (w 0x61c41181fb0ed6 0xac01080371032 0x279c4c140498076 0x1140178a1f05ea) (w 0x1dac0528d3b0092 0xdc40c81fb030e 0xec0e988230042 0x3242010c02b0d22))) (q (q (w 0x8601580210ae2 0x244a015c31307ed 0x244a017c181016e 0x13a464840378302) (w 0xfec75e4049918e 0x10ec2f2405583fa 0x17e02a85950d22 0x16442a48001192d)) (q (w 0x207402f882903fa 0x302c15c8827109e 0xd401d804904e2 0xff451f405f83a6) (w 0x14ac602898d1692 0x7f451685910e7e 0x94c40c406f889a 0x843c781df03ba)))))))) (q (q (q (q (q (w 0x17c037882a8107 0x15cc2ca82df1066 0x20c3e581d3006a 0x124413881d0076) (w 0xd4722882c806b 0x74c40e88270b22 0x1f2c2b980490076 0x419540358106)) (q (w 0x30c40cc865b05e6 0x15240fa88191496 0x182c2c888310ed6 0x20c3e58573006a) (w 0xec0e9881d104e 0xd602480210f1e 0x152432d80011225 0x20c401d81d30b22))) (q (q (w 0x30c202fc0491382 0x7d440c8bcf0692 0x2074413860b0ed6 0x1be010878f0076) (w 0x2e64041c3491815 0x77c0ee88190ed6 0xd402f806f0f96 0x843c7803b0092)) (q (w 0x34b40ce81e6806b 0x7843e581f70ed6 0x208c0fc881903a6 0xec010878f006a) (w 0x1261cb8bce806b 0x1dac411813b0c15 0x77c0fa81f90f96 0x1e3c01d881d104e)))) (q (q (q (w 0xd0c5f6406f8042 0x1be01a806f1032 0x1f2c1a181d303cd 0x1dac01d803503c2) (w 0x1e3c0fc881903ee 0xd2043c8230042 0x22e0e9803b041a 0x1bc40e84b50d25)) (q (w 0xcd419480870ae6 0x25bc489406f806a 0x36cc2ab806f0622 0xd0c19984390116) (w 0x74c40e8827072e 0xd412682490076 0x1daa037c0870ae6 0xbe40c81f5005e))) (q (q (w 0x74c40e882700de 0x15cc010878f0076 0x209c017406f810e 0x1e3c01d81d3103a) (w 0x12404385730042 0xbe01a803b00de 0x17a01dc1631275 0x1f2c0ef88190686)) (q (w 0x1e3c01a8087005e 0x86401b40218042 0x209c40e81fd016e 0x845c58818805f) (w 0xde101803a806b 0xee46384e91935 0xec2c880011921 0x209c101881d006e))))) (q (q (q (w 0x1ce402a40378ae6 0x231c70e80370276 0x207441385730406 0x23744d982f8806f) (w 0x15c47228b7a8093 0x17e2a4800080ab 0x209c64d84e904de 0x26441e4406f903a)) (q (w 0x21dc02f8c9a810f 0x17c6484087810e 0x3794414408b90ee 0xe5404786bd0e0e) (w 0xf242748c950226 0x8441688c70116 0xbc3b580370f96 0x15464d4087810e))) (q (q (w 0x231c0438827103a 0x21dc03788c680ab 0x21e20588c680df 0x231c2748049123d) (w 0xdc3e580210ae2 0x15410d881905d6 0x1dac037882d08ae 0x1c3a017cc9b005e)) (q (w 0x21c07d40138026 0x19b464a8667006f 0x4c0008d5e8093 0x4e3368c950cce) (w 0x199c30380490782 0x24c66d192a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666362994),(1,14967038066),(4,1026919682631073927),(7,1026919682631073931),(9,9335169526510403297335),(11,657604719695413264),(12,864778000343892001),(13,483383),(14,118210050777247),(15,1022662087549966119252370128927),(16,442401),(17,132505580986482),(19,1008911880117420065),(21,134154512384051),(22,9150593972440189042721),(23,15100780598),(24,4543809461581083362354806909968480),(25,999917878962176135),(26,1441257442263916598),(27,1139534965237276786),(28,75263934301259756441444399),(29,1843417),(32,65289410570967669760229511),(33,626470506440742850864405495988),(35,4624946521289065194346043797512329),(36,1139543212043903031),(37,8670956121169920614514),(38,716152614832693302),(39,1135043461982658740),(40,136903627808882),(41,309514329630138465305336471574),(43,55497419007053436558229601451265015874),(44,8191196629279070929041),(46,1139547609687761010),(47,1013431426622922866),(52,76473745587108479151587442),(56,195),(57,8412728729038246043848),(58,9187564047075276095689),(59,968361891486474387),(60,999917328266371207),(62,1135035763588563019),(65,1121502422168338486),(66,66497856833785376866967579),(74,136904298913987),(76,549711573879402147107005784078),(79,123709555236950),(84,9298244511517398925481),(85,67705454140998943064186894),(88,64986883968162132118347830),(89,71032509456158976296632434),(91,68917073752784360053121169),(92,7969808679346279465096),(97,1179664),(99,166029410197518),(101,70730351788231059991249010),(109,9335174026808475754610),(110,564568667961448529978687889522),(111,4503229787095079488876090271826055),(112,4624921765511848427887129443590280),(114,326707962783631576443001042354144099303564),(115,12766097227253968789533),(123,7932942212246935855218),(125,1099002568590942322),(126,986407080079450226),(127,1139547605325471858),(132,534854175943384603354314457224),(133,68010157743368240183558173),(136,616563056268856206745996312690),(137,117658348617751),(138,1482905),(139,12987588745134581661728),(149,64683988425964372960100495),(156,1010265462141132823407404531744),(161,1026940026482163906),(162,12885426231),(166,16040943662),(168,71032804604064705405345986),(173,16913186940),(178,56826413324833400894414988),(181,1085473625619013777),(184,1053962720066658451),(188,8191340768108660023410),(190,878304192523108507),(191,68917073739262015829180573),(192,616563056637872149712663191697),(193,122060556427459),(194,37782916774041237999403034),(196,75264524628598618926366880),(212,1013431425616298014),(217,878288799226003489),(220,1013430876934234265),(222,8043618172539943247899),(224,1139547609419292786),(259,7932942212797027139718),(270,4169256927621567135761),(272,79167991635983),(276,1523770),(277,878307490922766367),(278,999917878962176209),(281,9335115471767922434203),(282,991286),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,436899743470403601),(287,122105197422654854925770786),(288,873791246241448070),(289,873793445264703622),(290,873797843311214726),(291,2031670),(298,76473708544979550105477272),(299,2089335797133173826439968242941962),(301,1785946),(302,711654513233231905),(305,981886976972283931),(306,76473745596113477034147954),(308,27808651491859996669722653),(309,16980345013),(310,995413728706117746),(311,596756016009297070213341659250),(313,9298280541962477576307),(314,9335174018565024350322),(316,136905573990569),(317,68917073748280761432686706),(320,27808651527870649867649038),(322,15973671026),(323,163425616307353245215308726278),(325,1008911879848075288),(326,8264843959344669401113),(327,986406525491798130),(328,581890458266250536891381235826),(329,68917073752786559076343953),(332,1139547609688113266),(333,9335137998015014084826),(334,869297544567668850),(335,4503234739157726573907808967868531),(336,139102583791803),(338,4462655047742850250367179798225035),(341,517249969260297448407461202620828797698114),(342,986376289995956359),(344,7859263322892843270280),(345,1134992874849968189),(350,75263934278739563174346897),(351,864778000343646241),(352,7932964729695451136033),(354,37783101309053012002709530),(355,11142342363015744405542),(358,58034195383254618657267743),(363,564568667924460466239094005874),(364,1071953480082866344),(365,9335079445720152088721),(366,623996741539576004203577925746),(384,616566683415326501548720259187),(385,76473745596113477906677874),(387,8191322748760469225625),(388,9187559533578634264657),(389,240188176272882659873069162527),(394,1139547610694828146),(395,34156102444244243623182365),(396,9187491980683735859360),(397,1017933926738837618),(398,102816350888050),(399,102266662445202),(401,1032479775902164654429017956383),(402,1008911880251736097),(403,517249969341432039186687935647780430217282),(413,579423646275020509530112311328),(414,83566574952471),(427,1117015865776390177),(428,1418702606461001760),(430,9150593953747551846433),(444,968389379277144214),(448,1012731670813146649328397598752),(450,65891069336933316755275805),(455,1139535512979595432),(460,47152719132924157069017130),(462,124258908258418),(466,1017931725836279922),(475,9298140900131283918875),(477,9335133493863415980146),(478,70428341721281187605397618),(479,4169401060404110942233),(481,842266599142613106),(484,123709823844512),(488,711652313672458273),(490,9187559536327413899378),(493,120410953375858),(496,134155586650226),(497,134155586912370),(499,13423403142),(504,8264852999535111446559),(506,68916963067816319242567830),(507,134154512908402),(512,7158178972145177116786),(513,134705409843314),(514,981901281160478835),(517,139104933027954),(519,65289927079803932852248712),(521,7564079388915934544008),(522,118211795902578),(523,8634076146574324023435),(526,120410819158130),(528,118211661160562),(529,134704335839346),(530,136905641074802),(531,981871590655615111),(533,96723363809133160428855328),(534,34156139337718097458356256),(536,986406529451376754),(541,1859699),(543,8338928240844812271730),(544,9298276030116244635762),(545,1139547610761887858),(547,4564091871485010826497096386035726),(548,9335133493865563725938),(552,9187491979034468393074),(559,8892357587952331268290),(561,4169256924873861890079),(566,124259646742642),(567,1121520566459342962),(568,986407080079966322),(569,626472923923375135006473601138),(570,8191336271657335070835),(572,626472924403031014418811519090),(573,124259378307186),(574,1121530463741739208),(576,8338914727845094899826),(578,1017933926738862194),(579,1121520564580032626),(582,972895727683526770),(583,121510397894811),(586,15101272279),(587,16644276252),(588,68312389324379838768627766),(589,9298280537015010918515),(595,121510196109427),(599,1139547610090455154),(603,9298276030114096889970),(604,1139547610761625714),(606,1017928976990093426),(607,986406527370879090),(611,626472924218563573680977756274),(615,12987070831177098764368),(617,1049459124130234482),(618,986406529921523826),(620,67706967134359789363265632),(621,8412701704137785655410),(623,9003065053099081228402),(625,1139547609687883890),(633,616566985757479887895810031776),(636,8338910223695174844530),(637,1032495794575179479632694444058),(643,2031731),(644,581900735537868002764162351218),(645,76170628638939238846660722),(649,124255217016946),(650,990912328974811250),(651,810742502202245148),(654,13087752306),(655,837768498281513018),(656,1121525513992953970),(658,1139547610090717298),(660,1139547610493419634),(663,1085498914386649202),(666,122407429003680743806222365),(672,123314123386405014953541657),(677,9335079443522806939842),(678,8412710713539151020189),(689,1950094376806113305),(690,1032495794575179479080858001434),(703,9187464955233519591538),(706,1121520566325100658),(707,1139531664957284466),(708,8191340775807120490610),(709,972895730300870806),(716,864778000343957537),(721,3579082722150455705617),(723,32342344757422826727931921),(725,9334921798841533825192),(727,557138004341023851702978617377),(733,1771099121151472033814),(745,8302034751047320739985),(750,279807093454505574191325200401),(760,1058448728715944075),(774,130307833176253),(782,13577312604388730609711),(807,623965304708415998803279527983),(812,1135043461982617780),(831,19647073926784454924427278),(842,1008911879848984609),(843,4169401058205423108110),(846,15089733908562725388294),(849,1008911880251703329),(850,3547451),(855,14161494195),(859,3547421),(860,31133049948863736691679246),(863,76471679376098848704438396),(864,3547423),(868,106113677893648),(870,869298093920854161),(872,4612194984013112664081),(874,3481903),(876,3547439),(882,711649014735487006),(887,3547457),(889,5132046388762307148335130596581552),(890,80273610948710),(891,139104932995265),(896,37783101309056310470508573),(899,3481935),(900,71637008782007446792429600),(909,1873559573903409184),(911,1139543212648366288),(912,1116991675178483832),(916,3023201),(919,76472970819354333613318338),(920,76472970819351583290286225),(921,1292591923504832554),(923,63774416067403188022100000),(925,1917155),(926,13614161041142954975246),(928,1139543212648267957),(929,16040878255),(932,1026942225639629000),(937,122060287795286),(941,75264635282036515348824258),(942,3383659),(944,67103352950441142341845144),(948,1080969473349263407),(952,34155733486824979280683033),(954,8043645193034236928064),(960,968376734893449369),(976,549710667369743574253500448782),(980,11585118278274758623261),(988,968361341596418201),(994,123158188507169),(996,1026919683100868776),(1002,10551785333982039891993),(1012,549693740342247169280119881782),(1013,8412584595705744941216),(1014,837749804301860922),(1016,864771402066083904),(1018,869297543829495962),(1019,9187487447943224688673),(1020,981864992377716826),(1021,1008886590141939808),(1031,1504264404458881094),(1032,4612167956919937654801),(1039,3948040130967558660110),(1059,58035339139943329654644769),(1076,707150362641645626),(1083,115),(1087,1134987379708313724),(1089,37782879876034095910985742),(1090,3948040130968632418333),(1091,14698602707),(1093,1058449279075737739),(1094,1139535513248047272),(1095,12953419929),(1099,508963939410108433),(1116,3579078221848289452046),(1119,990912328639144095),(1123,248),(1125,2730433400723600564246),(1129,1504264402646474766),(1131,9187505493131885412552),(1133,1026942225639678146),(1134,3383583),(1135,131956428898385),(1137,1562817794536857632),(1138,19647258389713345988214801),(1139,10551947470165694996502),(1143,8412692696941886718105),(1144,3383599),(1146,981886980193509403),(1152,1026940026280878283),(1153,869298093987930257),(1156,1441214007527989280),(1159,79168461332495),(1161,2031830),(1162,10551947470165694996494),(1164,121),(1166,1008911880251637793),(1167,226503757791264),(1171,999917328803635350),(1172,14027382918),(1174,8080642281019677024401),(1176,12483715218),(1178,1013429227600052344),(1186,1139544862318362829),(1187,968361891486441614),(1190,5866722219609307922478),(1192,3514721),(1193,16980517057),(1195,12987070831177367224352),(1199,3874280170224311721998),(1200,1292586425543950368),(1202,1049460773465284818),(1203,3383643),(1206,3416379),(1209,1139531664957218976),(1210,1026926829456531591),(1214,12885614656),(1217,80273610948662),(1220,869297544030847121),(1222,3416445),(1229,8191196629828960985235),(1235,122060220686486),(1238,16644833376),(1241,3383631),(1244,3416411),(1246,8302034753247350628509),(1250,2398292919958622093326),(1255,292759816382890001),(1257,999917329071677587),(1260,3481969),(1261,1135030266030686301),(1263,106115020226720),(1266,1245208),(1273,999917878962053270),(1274,4612208486566060326944),(1276,7969930299079226892424),(1283,11142315338119445266446),(1284,57128054056024804384047118),(1297,122060489121946),(1302,13577366650333239574576),(1303,68917073748282960992985282),(1304,999917328870465671),(1307,8412728726839155589314),(1318,711654513232846881),(1320,8191075032088930558091),(1321,1013431976446238880),(1322,869297544030929050),(1326,1013397337668722827),(1330,999917328870744214),(1333,999919527894032538),(1335,18136064199188913963876366),(1336,8302034753246612430993),(1337,869297544030838929),(1340,9187491980683735875734),(1341,8634076146574324023500),(1342,1441220604597633053),(1344,2951812335760220307470),(1346,810742502202146832),(1350,2730433392477196206094),(1351,10551803340134145040406),(1354,12765709902292852490266),(1358,1585329197751697440),(1360,194069171617862),(1361,3579064711052293357600),(1363,1425454),(1364,309519165923789298674753200160),(1366,54408008319310178454085665),(1369,1589788262728417302),(1371,563003285641371677),(1373,75264635363107906382389448),(1374,1121520017039089872),(1375,1562802403186180128),(1376,16175161566),(1378,1139516820207952017),(1380,1058469622188753101),(1387,436899746356125713),(1390,8191340772507713495179),(1395,869297544366383261),(1410,4169297444625050714129),(1417,1292601820317450300),(1421,1008893188151312417),(1422,1139544860908806301),(1425,1013428124329910414),(1426,8191322730618527293575),(1427,999886538719502471),(1430,999917324843294803),(1433,32342160285446053338234894),(1438,972895731106177177),(1440,1558361475721683018),(1441,810742502202261534),(1445,1139516820409286813),(1451,8892402627796627103889),(1454,37783211944482009621430304),(1457,1950141653927059482),(1458,1139516821147566234),(1461,29319845686869884500394006),(1468,1058452027854921882),(1469,72846193360509896198996128),(1472,9187505488733838868674),(1473,9187505488733100589209),(1478,11806479192865622065184),(1484,106114483200145),(1490,1067475172176052429),(1492,999917328870719511),(1503,1121530462131069129),(1529,309514329630138468605683433504),(1530,14020088505352482938909),(1531,1558304301117038618),(1534,309519165923712737481087778833),(1537,9298212957725321977899),(1538,8412728729037172129949),(1541,98967590600758),(1545,1085463728873529489),(1550,981904030141407378),(1551,8892402596457726746766),(1554,29319845736440270149992480),(1556,842260551895662646),(1560,869298643206905910),(1565,1855536378965327904),(1568,10551947455322220896270),(1572,5111761502066994175337067939487770),(1577,67707778714526292569571424),(1578,873796744135131270),(1580,14564253830),(1590,968376734960574611),(1591,48060409819999336426815512),(1592,76473561110659443088392348),(1597,96718677547955175890878481),(1598,117657945956491),(1600,1572928),(1601,1835104),(1604,1966192),(1606,4169256920474808737814),(1610,1753174),(1611,1753191),(1613,214),(1614,12987070831177165439005),(1619,1294366),(1621,2064508),(1622,4612208486566060097565),(1623,995415378779332754),(1626,8264857502583775559738),(1627,1585329197751664672),(1631,596759038582136557562832109744),(1635,1071953480082866335),(1637,1504261105521393678),(1645,1121521664494239879),(1648,986391685037899935),(1649,9335151511563211866284),(1650,16175194339),(1651,623989790068521253647527706780),(1658,67103352950441140932509842),(1660,8412728724089973784721),(1661,1085497268139327657),(1664,596756016009306079611686912194),(1667,8191345281055680061597),(1670,968361341193633816),(1676,15772401839),(1678,941344690761965702),(1681,1121502421631352862),(1685,131947905556534),(1686,869293696008462390),(1688,1288055334098952214),(1691,119860794843274),(1697,37783101309056312685330464),(1698,7084252339176946802713),(1699,999886538987937931),(1701,15973703839),(1706,711653963477475462),(1709,131957436268591),(1710,15973753047),(1712,878307482668359705),(1715,68917073748281861346967709),(1720,8670969634171383144587),(1721,8670811983992216232071),(1724,810742502202212376),(1726,1026919682631098536),(1727,942134),(1728,986394431937814670),(1736,125906162385064),(1738,98967590600851),(1740,16040960227),(1743,9799024774),(1749,1053944571010342955),(1751,1008905284121591904),(1757,1917034),(1758,225322920576877649162462814222),(1761,98967590600806),(1762,10551947454772330766350),(1766,34155733486820580227538966),(1767,1504242962169978911),(1771,11806425149670160719904),(1776,869298093786661009),(1785,106390084321065885076029457),(1791,16175055023),(1795,1292568831210020889),(1797,1013430877135978650),(1805,616563056637872157412197679264),(1807,9150233644879191466009),(1808,1085497268340654256),(1813,15237573604870793191453),(1817,12987070839973862924320),(1819,1585388572453380128),(1820,10551947470166701637663),(1824,11142306355109513519118),(1826,5050916747325275241643025536123037),(1829,76169411027718040785748122),(1838,8191196629278802469009),(1841,86865042857999),(1848,864777996719628321),(1849,8892357563211104788625),(1851,58035339135439730027274273),(1858,13355786374),(1869,65289853522512868277403784),(1870,122060287959235),(1876,702645114417717281),(1879,67103352950441143818174599),(1885,8302034753247350628511),(1895,999917878961627271),(1907,874044004309795995606527475792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c009800100b9 0x1bca009c66d192a 0x93c02e84b9056a 0x339400988c70c0e) (w 0x4e3338049078e 0x3252024c01501c1 0x2c943f840558cda 0x1be2bc80771a8e)) (q (w 0x82043c12518a5 0x7e4146408b8cce 0x23c6a28852811f 0x29343ec408f8516) (w 0x2a140f885168147 0x29e33d86be814b 0xc6c28980ef09b5 0x20740a140af8902))) (q (q (w 0xc1ed8a6b104e 0x1dac73980d08177 0x209c2298455105a 0x2f45508582817b) (w 0x27d440c40bf8042 0x4d467a820f0216 0x1eac41984411c36 0x2fc411802f0a8e)) (q (w 0xf7c1fc806700c2 0x2ec07e84711306 0xf74295840909aa 0x10fc291843114d6) (w 0xf6c001881d0042 0xc7407d8641090a 0x209c39d80af0636 0x2e941198a6a80c3)))) (q (q (q (w 0x13a451b84410a8a 0x11ec18d83db0006 0x20cc5598c9c8177 0x1eac0a587cb006e) (w 0x846838523117e 0xf6c00184cb021a 0x11c405d8823099a 0xde40e8827015e)) (q (w 0x3f44c18d7100c1 0x207426d8a6b1702 0xc6c18e83db0006 0x89a030c827015e) (w 0x243c06780d11a5a 0x43404484cb0052 0x1f2c01081b5036e 0x1604391817711ba))) (q (q (w 0x10f407e857f099a 0x5ec2b68499086a 0x1104030814b02da 0x12141ed80030042) (w 0x14ac2be8827015e 0x2d8c1fa40bf88da 0x2fc2c0854f0e5a 0x3f426680bb1046)) (q (w 0x5ec0bb84990f96 0xf6c001881d0042 0x2fe2958827015e 0x2fa030c061048d) (w 0x2a8a030c0610296 0xf744118433017a 0x133423d80bb1202 0xa3c07e83e50052))))) (q (q (q (q (w 0x10240bd83df0932 0x18428a8523006e 0x8418d8485015e 0xf6c0018827103a) (w 0x20740a8873a806f 0x1454030c037104e 0x31642c440bb81fa 0x2ec4c180ed0996)) (q (w 0xc28a852300d6 0x1904015406b87b6 0x205c1bd8b5d06b6 0x1cea015c8330042) (w 0x398c487880d1ae6 0x1f2c01083df0d2e 0x1f2c5188b6b1752 0x5e40bd81770476))) (q (q (w 0x1eac136814b0056 0xc2a6854b0e92 0x114c295803707b6 0x208c65b872d0d4a) (w 0x2074413806b145e 0x91a05dc021099a 0x2ee41680bb09da 0x2f601b8ce51a95)) (q (w 0x15442a7802b0f55 0x1f2c0da810d07ea 0xf6c001814b017a 0x160439686a50d82) (w 0x20744138a2f1046 0x1ac29584cd0042 0x2d5c01a88328057 0x2b5c3d5876b0aa6)))) (q (q (q (w 0xd62958021151e 0x102401a8d4b0f95 0x134c26d8431021a 0x1bbc46d88170056) (w 0x208c2c0872d0d82 0x8440e8827145e 0x3394035852b099a 0x2032015c0370176)) (q (w 0x28c43b58e63183e 0x8ec11e81b7051e 0x9b40bc8add0296 0xac6a587cb00c2) (w 0xf6c00180bb19ca 0x160439686c1006e 0x20744138a2f1046 0x1ac29584cd0042))) (q (q (w 0x1c7c08b88228057 0x1c8c5fa88330a8e 0x17b435d88dd131a 0x1f2c3d585e7151e) (w 0x5d402584bf102e 0x146c07689831ae2 0x3f4035852b0042 0x8b44b28589021a)) (q (w 0xd61ed80030056 0x25c049869d0a81 0x11142258581089e 0x1af446e87070e46) (w 0x2a7426b82aa80c3 0x1c8c3a885830b02 0x231c03a882c8177 0x20cc05d89b3101e)))))) (q (q (q (q (q (w 0x205c54787ab0aa6 0x184698880d0522 0x8440d87e7104a 0x4341ef806b0a56) (w 0xf9c1f4822d0b92 0x3642ec840908e2 0x4943e5811d0f1e 0xfdc32080370476)) (q (w 0xd4218841918aa 0x3f40018589103a 0x2c4a030c3db0056 0xa4440b8a8f06f6) (w 0x1eac41988cb101a 0x184411802f0a8e 0x4941fb87cb0c82 0x102420c823b18aa))) (q (q (w 0x207401080350862 0x1ac295803707b6 0x43423883df01fa 0x1cec001802b0b12) (w 0x234c3b54035806e 0x1af441187070526 0x33d47318a8f1b9a 0x5d440b87ab0f96)) (q (w 0x3b44c18d710096 0x203439d85df04da 0xd46728743105a 0x11c42c483df021a) (w 0x1ac295802b01fa 0x8400183db006e 0x325c015c827103a 0x15e459240359052)))) (q (q (q (w 0x12e2758b3c806f 0x944127824b1b21 0x5f42a4818280c3 0x1d600d822880d7) (w 0x2ee51687291be5 0x2ea05ec8871935 0x96c0618cab08ba 0x2ee6418c891b76)) (q (w 0x208440b80531065 0x14e3e580211046 0x2da05fc4050001 0x1841ee40b780c2) (w 0x31603088ee8183 0x117a064c061146d 0x18455d40cd80c2 0x3e030800e81a3))) (q (q (w 0x2e02004c0610011 0x1845bd40d380c2 0x35e030847281ab 0x153206cc06108f1) (w 0x1845c140e180c2 0x3ae03087c881d3 0x3402076c06119f1 0x18466d40ef80c2)) (q (w 0x3d60308cbe81e3 0x136a07cc061098d 0x1846be410180c2 0x41e03085088207) (w 0x359a085c0610e5d 0x184602411780c2 0x4b60308730823f 0xb6a039c06100e5))))) (q (q (q (q (w 0x18446b413180c2 0x4de03089748267 0x5fa09dc06104c9 0x1840c0413d80c2) (w 0x10e0308042827f 0x6220a0c0610fd5 0x184279414380c2 0x5460308302828f)) (q (w 0xef20aec06104dd 0x18416b415f80c2 0x446030811082c7 0x386a06ec06101b9) (w 0x18413d416780c2 0x5d60308e4482db 0x122023c061008d 0x184057404980c2))) (q (q (w 0x1860308a2e815f 0x16120bcc66b10dd 0x2514069417d883a 0x5fe000840b0532) (w 0x606274800102b9 0x29ea0bcc1791035 0x55c0db41838ada 0x3b455e40938126)) (q (w 0x2de2b880b682af 0xc2bd4187879a 0x77c70387d48313 0x49c092887e831b) (w 0x6461578102831f 0x1e443b781dd0f9d 0x35843c9419387a2 0x29c406441958fa6)))) (q (q (q (w 0x2cc56480c8832f 0xa6c3a0419987b6 0x9dc20740438086 0x32a0cdc4eb042a) (w 0x5b42c840cb8aea 0x68e08e84c4833b 0x15a0d2c179064d 0x5e4143405782f2)) (q (w 0x6b60bc82568357 0x7a0d7c1790a81 0x5e429a401f82f2 0x4e60bc8138836f) (w 0x5e6275819d0b29 0xfc20cec57114f1 0x6c40de41bb8362 0x6fe2ba8588837b))) (q (q (w 0x3aea051c1bb0145 0x211c73b41bb8ae6 0x2fe05f8cae8387 0x17720a3c175028d) (w 0x2ff43b5417583ca 0x20ac40c88171066 0x2bc64d41c5905a 0xf6c29141c790ee)) (q (w 0x75e1d280ae8393 0x2a320ecc03d0825 0x224203ec07d076e 0x8e46486690046) (w 0x77639e895f0c41 0x2b9c1c4814106d9 0x114c04c414182c2 0x3a7427581288133))))))) (q (q (q (q (q (q (w 0x2452001c003134e 0x288a0efc53112c2 0x622035c56f00d6 0x15c42ba857910ee) (w 0x48c01e80b88313 0x13c432d802c8173 0x29cc1a18aac805b 0x1fd20f2c3490f5a)) (q (w 0x2e64081851f02c2 0xd240f681e50686 0x6c01041e5918e 0x7960fb80c303ca) (w 0x2c6c5268b991a45 0x15f40f088c703ca 0x9ac12a41e193ca 0x1dc0c4803083cb))) (q (q (w 0x79e0f08c828063 0x31b465a8a510ff5 0x7ae01b818906aa 0x624096810b032d) (w 0x12c449a809e8217 0x8404fc661079a 0x199c02f412d83ce 0x4b4045816c83db)) (q (w 0x6ec0e981890b2a 0x4b60f3849503ce 0x1362039c5d300e5 0x79e0f081d31732) (w 0x4b40f087f71359 0x199c00141e783ce 0x79c05b800b002a 0x269a001c12d0042)))) (q (q (q (w 0x2dc00580150252 0xd0c4d640158312 0xc1417f80151b5e 0xe09681e10006) (w 0x125a00ac0730b21 0x62400a407383aa 0x3240d48a70802b 0x7863e9818909ce)) (q (w 0x7842c885d30351 0x28c03981a98312 0xc4f281d3025a 0x6240cb859080e7) (w 0x1654333816c832f 0x1ec40cb818909d2 0x6a40ea802100e6 0x279400180a303a6))) (q (q (w 0x7b40104003825a 0x4b40018b1b04ba 0x198470f87e280e7 0x2c6c039859109d2) (w 0x6244f2812d0006 0x17a001c02103a6 0x1654039c11f08ea 0x62427585910a92)) (q (w 0x28e0c484eb1d3a 0x22c096c18902f1 0x74c00180a30366 0x28c33380dc8147) (w 0x840e9800309d6 0x37648180028147 0xc06e839b111d 0x5e6447800281bb))))) (q (q (q (q (w 0x36ba06ec0dd05fe 0x65e28b8b4303b6 0x6240848e9b0989 0x65c0e98de08353) (w 0x3740518003068e 0x65e1a381968367 0x65a0eac0750041 0x37400181d5070e)) (q (w 0xa06ec1b30146 0x37606e8115822a 0x1020cbc66106b9 0x65a020c4ef0246) (w 0x37400180210696 0xa3c00040a38146 0x1d0c05740dd815a 0x18c00080dd02ee))) (q (q (w 0x62418381d3128e 0x37605182850006 0x320c1688b4b0149 0x2b2052c1d3068e) (w 0x25cc2c380a5026e 0xa144d3812d01ba 0x74c4a380630242 0xc0c480a3060e)) (q (w 0x3761a38d94814b 0x29601086670149 0xc7c33384af118d 0x29c56280dd0476) (w 0x841a080a5006e 0xc1c0e9894700c6 0x29600181890146 0x29e11d8239096d)))) (q (q (q (w 0x251c76784f1118d 0x13c1fb40dd8312 0x1084079848d09e2 0x18c06e81790486) (w 0x29418381d3128e 0xc0518121134e 0x8433381150312 0x6242788ece8007)) (q (w 0x7ec452404f918e 0x73a031c8590efe 0x49c0e98189009e 0x5842d78c80809f) (w 0x62401b81cb0d2a 0x13c093800303a6 0x28e25381ca809f 0x3aa43b781e90f5d))) (q (q (w 0x13e02781d4814b 0x13ac06481870325 0xc15f80fd0016 0x76406240dd809e) (w 0x145406e86a3123a 0x13c005800303a6 0x1a8a062c28f01fa 0x31408b80e109de)) (q (w 0x2c00182bf01fa 0x1e407040c5809e 0xc0c486a3064a 0x165206ec04f0016) (w 0x74c0c480dd00c2 0x61c06440618016 0x166406ec1930016 0x74c030859709d6)))))) (q (q (q (q (q (w 0x312030c04f0006 0x13c03086a3005a 0xf944fc402d8006 0x20403f80c10012) (w 0x3b3c06740098016 0x524082800900ff 0x48c01e802d0172 0x1843518325123a)) (q (w 0x13c00181d30312 0x74c0c480de805b 0x165c03c811e80c3 0x74c0c48061123a) (w 0x186027800b0006 0x165c08f803f00fd 0x62403086a30326 0x13c005800303a6))) (q (q (w 0x101c14f815e80c3 0x155c08f83e5007e 0x62435181930b2e 0x2c003800303a6) (w 0x102016c02d009e 0x2c2cb811f0342 0x5240828008807f 0xfc48e803d0172)) (q (w 0x74c030802d0246 0x6a2004c04f0006 0x166400c8123007a 0x1c00181d30012) (w 0x39c44524009809e 0xc2788356805b 0xfe027800909d6 0x166435180dd0011)))) (q (q (q (w 0x260278003007e 0x64275811f0b21 0x74c0c48193123a 0xffc027800b0006) (w 0x1384264403f8012 0xfc01e86a301da 0xc0c48029004a 0x96004804f0016)) (q (w 0x138401985070829 0x16640c9813f01da 0x2c00181d30312 0x3aba004c009009e) (w 0x16442a4811f017e 0x2c0038189020a 0x2427581230292 0x13ac0d4802503a6))) (q (q (w 0x1c0e980090246 0x19ac0104007804a 0x2e00187c48013 0x1642003c04f000e) (w 0x960c480c900e6 0x269c02581f518dd 0xf14008884d0ee6 0x1c00181890962)) (q (w 0xc05289e48053 0x62406a80e48067 0x9141a8403d8f72 0x2cf41588483008a) (w 0xaf4003800301da 0x62427589f303a6 0x28c025403f8242 0x13ac01f85970002))))) (q (q (q (q (w 0xfe0e981890242 0x1662020cc13154d 0x4405b4045816e 0x13e04582be8097) (w 0x74c207819b1a39 0x1fc2030c4eb000e 0x1ce372801703c6 0x132a03cc4f10531)) (q (w 0x1140c9407f8312 0x69a022c6a3032a 0x62418c40a3854a 0x62474e8046814b) (w 0x3a74122404789d6 0x20402380490173 0x13ac00381d30312 0x59405c40478016))) (q (q (w 0x74c0c4838d008e 0x2c27581d5000e 0x12611587d2808f 0x124122811d0581) (w 0x11e0038003008e 0x74c4e980ed0b29 0x13ac0c484b10ea6 0x1c8432d84b68093)) (q (w 0x8ec11c82cd027e 0x4c402482430dca 0x74c0c484b10ea6 0x2c27580070006) (w 0x1241204047808e 0x62425880470ea6 0x11e00584eb000e 0x6403980610b29)))) (q (q (q (w 0x74c0c484eb008e 0x11400580070006 0x45c05140458006 0x11e03d801109c2) (w 0x165c0d384a301d9 0x15242ab80be8093 0x1ec0238cf50092 0x4bc2cc819302d2)) (q (w 0x2c0ea81d30312 0xc022800d0022 0x2c0258044801b 0x92023c003009e) (w 0x13ac2ca8a53027a 0x279402380190312 0x114008800b001a 0x2e00181d303aa))) (q (q (w 0x199c052805f0079 0x73402d8011118e 0x8452e81210066 0x6240ea81730396) (w 0x35e2006c00b03a6 0x90412181f51646 0xa400b80ad048a 0x2c63687f1003a)) (q (w 0x1c00181d303aa 0x754496803e8023 0x2dc2d740178016 0x2c63687f1002e) (w 0x1c00181d303aa 0x74c6368983013e 0x4400581d5000e 0x70c0e5400d801a)))))))) (q (q (q (q (q (q (q (w 0x23c013812103d6 0x1c00181d30312 0x1e00681d50016 0x1a5401881f900dd) (w 0x3400387810516 0x74c00181d50016 0x49c0ff82068007 0x1e0c48d4700b2)) (q (w 0x1dc3f6801b1305 0x6246a381ff006e 0x17fc2214007800e 0x361448aa68017) (w 0x326a008c2010281 0xc4c2b240178312 0x20ac380882c8033 0xd2012c8170f56))) (q (q (w 0x17fc07c40298232 0xb2018c4ff01d2 0x5c6ff402d8cd2 0xf600b8d188067) (w 0x160a01fc0171581 0x4e2022c44f0a7a 0x5c3494047835e 0xf601e8aa68093)) (q (w 0x12e11c823b0635 0x13e11782c71005 0x8e202cc53304d1 0x16e00b839d082e) (w 0x255a02fc0170131 0x26e4391850d165a 0x5c29886bb11ba 0xf6c532810680c3)))) (q (q (q (w 0x26c03e406f802e 0x1de000807880e7 0x1cc71c85b10e65 0x233c0118aa71806) (w 0x16f408840239192 0x1844710862b0bf6 0x1034298830a80e7 0x1ee17381dc80f3)) (q (w 0x1f600580d30531 0xdd429883230e35 0x403e8c891956 0x96c114851d1936) (w 0x2064638877007e 0x8c20688e31529 0x1a411481591b76 0x96c64d873b0002))) (q (q (w 0x32ac69580788047 0x4034801b1b76 0x326c01182290e76 0x231c040887704b6) (w 0x13b413940239906 0x20633b80fc80f3 0xf6c20580d70eb5 0x10ec0e3408f802e)) (q (w 0x108409440998046 0x27e00b84c90982 0x152051cc310d99 0x71a02ac0210006) (w 0x34b41dc40ad8e76 0xdc446382170686 0x31240ba81850ed6 0xa0c41985310bde))))) (q (q (q (q (w 0x20844118aa71b76 0x2e641680ad04c6 0x14942578421063d 0xeec4638c9b0183) (w 0x1d443b873b0172 0x1eac051890e8173 0x2454463837b0692 0x20cc1318c9b00c2)) (q (w 0x2b441080b91906 0x208464185311a86 0x20b46dd8833015a 0x1c8c0d2895680c3) (w 0x237422d8459131a 0x4340da80530d76 0x20cc29885ef00c2 0x20946418dbb0362))) (q (q (w 0x2b41318821105a 0x14e48c88290cc6 0x326c02983bb0181 0x1cec4148663118e) (w 0x3464029c05500ea 0x1f46554061802e 0x34ac731800103be 0x231c410881d0362)) (q (w 0x208c43b8c9b0056 0x184553805300ea 0x186019805380aa 0x1d439d81c704c5) (w 0x38c20881ac8147 0x1b541af8a95140e 0xaa41bb896d1372 0xa0453786bb0d7a)))) (q (q (q (w 0x14c473189151b7a 0x71c37b88211066 0x20a441280a3118e 0x184553828300ea) (w 0x14c0d8873b1b76 0x320c00b80531582 0x32aa029c22900aa 0x5440ce89b901ce)) (q (w 0x186463803b0d76 0x1ac014806f1929 0x38e2014c10d0362 0x14c68c8aa700c2) (w 0x20843d58c9b002e 0x21dc0148075005e 0xa61148053021a 0x18643b80750069))) (q (q (w 0xdec29c852109f5 0x32ac3d5822d0d76 0x98c000858f11ce 0xec12d8151005e) (w 0x21dc463801b1936 0x8a4029802900c2 0xba00dc055002e 0x52014c05300ea)) (q (w 0x560298c9b0076 0x2084487803b088d 0x54035c0751056 0x14c0308029037a) (w 0x5602a80170036 0x540e9822300d5 0x14c0308029037a 0x149200ac0170036)))))) (q (q (q (q (q (w 0x68a00dc4af0d5e 0x331a014c0170912 0xee2029c2fb0c26 0xbec02989df0322) (w 0x1ae1a381e480a7 0x366425c83491119 0x5c00dc6930036 0x5c00d88c680df)) (q (w 0xba40488e408037 0x643d440a3912e 0x2c43d5815306f6 0x1b6435280a30ed6) (w 0x34643968725154e 0x20842988c9b153a 0x20a400d8833006a 0x208c40b882d10ee))) (q (q (w 0x5c03a80150f96 0x302a00cc0171582 0x25cc18b849700d6 0x325401580011042) (w 0xeec03788310cbe 0x208c4168dbb102e 0x134368876a8037 0x5c46c082ad129a)) (q (w 0x14c47738a9c80d7 0x20cc012806b1042 0x205c4168d2b0036 0x36ec00a87cb1046) (w 0xe62035c9530037 0x2a9c19d8dab0162 0x231c1a480531936 0x20cc05688210a62)))) (q (q (q (w 0x36ec43b801b00d6 0x1f2c40b88230032 0x165200cc01500ea 0x5c2c7401b802e) (w 0x1ae00b892680a7 0x72a037c01703a1 0x5c0e640b1802e 0x30600b899a8173)) (q (w 0x29aa062c0170fd1 0x5c56e40c9802e 0x34e00b8cf4819f 0x3ba06ac017164d) (w 0x5c67340d7802e 0x37e00b8d7081bb 0x3972070c017082d 0x5c3b040e3802e))) (q (q (w 0x39e00b87a081cb 0x1d6a076c017088d 0x5c4de40ef802e 0x3e600b822c81e7) (w 0x59a082c01705b9 0x5c0a34111802e 0x45e00b8182822b 0xb6200bc0170391)) (q (w 0x2a9c30982fb0152 0x542054c27d0506 0x13a408583c90602 0x2561078095014a) (w 0x66408385490a15 0x13a400081ba820f 0x2c409580b88217 0xf8433b81bb091e))))) (q (q (q (q (w 0x185c0b88931097a 0x83c39d8d4b015e 0x2c604480b8815f 0x2a9a08cc295154d) (w 0xb0c26f411d8e86 0xce0198aa6823f 0x325200ec01d154d 0x1d411a41238006)) (q (w 0x20b417481dc8257 0x4ac41886f71052 0x208c01e84550122 0x8400c820b0ed6) (w 0x1d441580150f96 0x20b405188288257 0x1cb436c803d007e 0x14fc01084550b06))) (q (q (w 0x1eac411812b1066 0x64105876b0402 0x20ac00a87cb0042 0x1724056412b80ea) (w 0x2afc5fb412d8256 0x4b441081530a66 0x1eac3b5812b08aa 0x208c00c82010416)) (q (w 0x1d440b80210f96 0x25464b4019802a 0x20a400c80150f96 0x35fa04ac075118e) (w 0x41c64b412b80ea 0x326a083c829103a 0x25409581070216 0x5403a87cb041e)))) (q (q (q (w 0x41e01f88c70032 0x2bc41081530589 0x205c1bd86630696 0x254419802f0f56) (w 0x20a4083882b105a 0x231c03a80150f96 0x2a41c240958032 0x25437b81431066)) (q (w 0x205c46381071056 0x83c01787ab103a 0x6400a80750f96 0x66003877e802b) (w 0x4ea04ac46b0efd 0x2054c0db068a 0x2a03ec07d011e 0x2e05480e90ac2))) (q (q (w 0xa2054c20518f9 0x38dc221402989e2 0x10b437685ed12a2 0x1c2425c40af9bae) (w 0x2be057837109c6 0x71206dc08f02fd 0x20b400a876b08ba 0x32bc14c40e980ea)) (q (w 0x2643e54107983a 0x4ae03a80151032 0x20643e580350045 0x4ae0958075002a) (w 0x20cc07480070049 0x1a2012c12b00ea 0x440e807d0e76 0x94034c0750056))))))) (q (q (q (q (q (q (w 0x326c43b88c7007a 0x2fcc0578832804b 0xac1738821118e 0x5440c88171a56) (w 0x356c02440e980ea 0x9443b80e88257 0x25f2096c91301d3 0x4be0748c95002a)) (q (w 0x133c26884b300ad 0x1bb42f98951196e 0xdd45c689b3085a 0x22bc5548bf3123e) (w 0x2bc334815b1082 0x4b409782e708a6 0x9443b80e9192a 0x1d44118075105a))) (q (q (w 0x15e27e8298804b 0x3a61ea800102ad 0x2b2096c76b1936 0xc240e240ad807a) (w 0x326c000806901d2 0x1d400a881d007a 0x231c0568877004a 0x1ae03583e680d3)) (q (w 0x18446380a30259 0x375c37388f10cc6 0xbc41487ab06e6 0x206440b881d105a) (w 0x1a40128075002a 0x1a607c8abc804b 0x92056c4e907b6 0xcc012c0750042)))) (q (q (q (w 0x8c04c8034825b 0x1d400a881900ea 0x326c10f81628047 0x151c2de849a8133) (w 0x11fc06680d70266 0x1a206bc4e9004a 0x216427480d70072 0x31ec04a4039802a)) (q (w 0x10c03c88c90266 0x237446086e70c22 0x226447a8e3901da 0x26c42c88410072) (w 0x9400a843b0cc6 0xac000403989d2 0x1d4274803902ba 0x8c0968025118e))) (q (q (w 0x8e03a87cb1936 0x8a01cc045008d 0x45401640438116 0x74c0918043057e) (w 0x9400a88c70046 0x36c003864e8047 0x231c43b8023004a 0x208c40b80151032)) (q (w 0x4b403a80611042 0x1134039402d9936 0x1c945c6858305be 0x1ea418985650dd2) (w 0x326c06d883306b2 0xdcc43b88c7004a 0x14cc01080151032 0x18441081531046))))) (q (q (q (q (w 0x1d401687ab102e 0x160c05a876a8087 0x1c8c02083b10316 0x9f46d586ef0d6e) (w 0x2fdc02c871d12ce 0x54c021882b081a 0xdcc03088210a66 0x94411802d0f56)) (q (w 0x205c00a88190046 0x326a00ac0750042 0x54011c8770302 0x560308025118e) (w 0x2072012c1070a49 0xd5400ac01500ea 0xd0c1a485aa805b 0x100400a4041802a))) (q (q (w 0x1160bd80148087 0x52023c1770029 0xd9c00a405982e6 0x1a61b1801480c3) (w 0x52039c1610029 0xe2400a407582de 0x22e1b6801480f3 0x5204ac36b0029)) (q (w 0x3400a40b586de 0x35e08c8014801b 0x52076c38b0029 0xc7400a4115870e) (w 0x4b61b080148233 0x52097c3910029 0xb443440c18182 0x31601680c48263)))) (q (q (q (w 0x52099cb790029 0xf0c00a41379852 0x33e06780148273 0x5209ec4870029) (w 0xb40d5413f96ca 0x50e67080148283 0x52016c02d1969 0x37c00a414794aa)) (q (w 0x47e08f801481bf 0x520a4c9890029 0x392c00a40e381c6 0x54e3c0801482a3) (w 0x52008c0110029 0x14bc00a41578be2 0x56e445801482b3 0x520b0c38f0029))) (q (q (w 0x2c7400a4163874a 0x59e0b5801482cb 0x520b4c29d0029 0x70c00a416b8542) (w 0x3de07b801482df 0x32a00ac01d0029 0x338a00ec31b00c2 0x18620584af025a)) (q (w 0x1cec06b801d1935 0x29a00ec877007a 0xf6c0eb8485020a 0x326c04788c6814f) (w 0x11b4070408f90ee 0x3ec1ed80a70cb2 0xd3407540a7890a 0x140948117025e)))))) (q (q (q (q (q (w 0x22c06581010192 0x204021400587b6 0x29c0be8005008a 0x75c18d80fb090a) (w 0x7443b803d0e76 0x10200ecc9b011e 0x1dd2020c13f001a 0x1034612872d0ac6)) (q (w 0x36ec12d89e5196e 0x9d40b28371099a 0x1dc00084e300ba 0x46423b81071912) (w 0x21dc257840b0a4a 0x104653803d0e76 0x138a020c01d118e 0x3fc03481070002))) (q (q (w 0x10443b84af0a4a 0x231c00e803d0e76 0x55415381408083 0x332c54a85cf012e) (w 0x26cc4b3875d0126 0x350c39687230d82 0x17bc20685310b06 0x36ec655825b08a6)) (q (w 0x104653803d1912 0xcc6418055003a 0xb60b7802c803b 0xf6019800d00c1) (w 0x7400ac0151935 0x150c20e8e0a803b 0x20cc1c183b08083 0x17640c802f0f56)))) (q (q (q (w 0x5a400683490205 0x9e421180d2801b 0x51c0758c9b0076 0xd2c0068139016a) (w 0x74463887702d2 0x44c27481be801b 0x13a407e4061821a 0xec05e80d280d3)) (q (w 0x474289834b1936 0x34463801d0092 0x1ac04f408190ee 0x2af407984271aaa) (w 0x20464d803b0002 0x231c00688770696 0x4d4072400d803a 0x40418d816d0222))) (q (q (w 0x2b4274845107b6 0x12408e8c9b00d7 0x20600e88c710ee 0x326a047c0ad1935) (w 0x14641ce804300d2 0x21dc024811d011e 0x204022801d118e 0xa6409c80be80d3)) (q (w 0xcc01e85250892 0xf6024811d029a 0x2162040cbbf01a1 0xcf433580c3043a) (w 0x5441b8802f042a 0x3e40408423012a 0x322407483c9157a 0x109423e408f8002))))) (q (q (q (q (w 0x340478c9a8127 0x12408e813d0066 0x231c43b8069007a 0x30a006cca7003a) (w 0x96c074840d160a 0x52c6448c9b1b76 0x1a401d800d194e 0x21dc0198049029a)) (q (w 0x5402a801d118e 0x562988c3a801b 0x7641088830f55 0xce118804f0fdd) (w 0x3201ec37d075d 0xb8c1c0404f8256 0x1b9c39180698072 0x26cc2668014811f))) (q (q (w 0x26c2068dcf01ce 0x168430e88b4802b 0x2a405c40978b3e 0x3a04ec09d00de) (w 0x1941a1808b022a 0x2e2007c0b90692 0xda032c20b0142 0x1f464d40378416)) (q (w 0x27a045c8c710ee 0xe2029c0531252 0x32ac64189e5003e 0x1bb44a886e705ce) (w 0xcc04b8ca71212 0x1b9c37588f113b2 0x340458c811212 0x20ca00fcc890d46)))) (q (q (q (w 0x2094411878f00d2 0x2794457808e8067 0xcc3358cab1906 0x1b543738723018e) (w 0x271469886bd11ba 0xfc00f40338136 0xbc53e87aa803f 0x57c07a40399066)) (q (w 0x322416f861102ba 0x21dc0068c8d138a 0x1eac71586e680d3 0xbc01c825b08ee) (w 0x43419e8061033a 0x326c01d805100d2 0x3404d88c71956 0x7c640808b10ee))) (q (q (w 0x2aa00fc055194e 0x36c64482e7015e 0x231c006809b10ee 0xca01ccc810d46) (w 0x23c2dd4033821e 0x34c446588dd0b6a 0x133439b807e8077 0x43400a80e707be)) (q (w 0x96c298840d0076 0x1f9c412802b1052 0x32ac64189e50066 0x21dc006809b1b76) (w 0x3204351801f0072 0x231a00acca71936 0x342318c8901b6 0xf411f403390ee))))))))) (q (q (q (q (q (q (q (w 0xfac37381b70766 0x2a045468b3311ba 0x1eac206814f1882 0x20ac015802f1042) (w 0x26c01987e7104a 0x7c640800d10ee 0x2dc1594033802a 0x19ac0c689cf0186)) (q (w 0x7201cc00d067a 0x20ac419802b005e 0x21dc006809b0072 0x7c4f280331902) (w 0x329c02a8c9b002a 0x37c0938d9e802b 0x11c1ed80f70202 0x63c29883be803b))) (q (q (w 0x49c04387f91a1a 0x38cc12d401f824a 0x1bb44a88c831956 0x7c0ad83711bae) (w 0x224504401f8006 0x340378095016a 0xc1bc85210067 0x346408c8905ce)) (q (w 0x279201cc877002a 0x1cc4ed8c83077e 0x3204006801f0072 0x5400e807d1912) (w 0x7e4638c9b10ee 0x45c0a1819f0171 0x32c064806d00ce 0x11c1ed8431002e)))) (q (q (q (w 0x7e00f804e802f 0xf8a00cc0190565 0x1b9c32089671682 0x168c00c83af13ea) (w 0x96c335840d0a62 0x21dc0068dbb1956 0x2d0407740198006 0x1b9c266864112ce)) (q (w 0xc53e8ab7195a 0x1dac00387ab0a62 0x208420685310b46 0x3400c882b1066) (w 0x5c001804919ca 0x21dc01f80db00a2 0x320400a8c9b1906 0x12fc0654007803e))) (q (q (w 0x231a00cc0470286 0x7464d4007800e 0xb2200fc01510ee 0x17a413e82c70442) (w 0x187c0ab85ed1a6e 0x23c44ec85210806 0x1b9c375808101f2 0x24241738abd0612)) (q (w 0x13a464480e90002 0x34003803f1902 0x326c00f8877002a 0x356c00fc8c700aa) (w 0xd3a01cc049001a 0x64269860d19f6 0x1240ac8047015a 0x10401c80cd1936))))) (q (q (q (q (w 0x21dc00a8047003e 0x60200ac8c7000e 0x8c01c401990ee 0x1e4638015000e) (w 0x1f74452809b00bd 0x1f44634015801a 0x7e003887702d6 0x12400689531ab5)) (q (w 0x58a00fc01f000e 0x34c6aa826d0bbe 0xf6c0df80fd0166 0x19ac00a402390ee) (w 0x21dc1ed803f1912 0x320c2988770802b 0x7c0068cab04b6 0x329c00a803f1912))) (q (q (w 0x1b241dc401593ca 0x1eac16f82e900f2 0x208469588b903ba 0x398c414802b1046) (w 0x322400680150f96 0x326c43b8007007e 0x109c09980f0802b 0x8c00080f300a6)) (q (w 0x1c00a8d5d09d2 0x5664d88c710ee 0xf6c07d867701a5 0x59c3de402382c6) (w 0x19ac40888830186 0x8c655825b1906 0x21dc0248d5b003e 0x36ec006809b0e76)))) (q (q (q (w 0xe664d8007002a 0x1246ad80230031 0x326c39d800d10ee 0xe600a80390047) (w 0x220c06181670f55 0xd4410403b9022 0x8c411403b8076 0x398c419882b0076)) (q (w 0x1246ad801f0072 0x540068877000e 0x1dfa00ac8c7194e 0x1bd429f80650b46) (w 0x370a00fc7bd1192 0x19ac09981690692 0x244469402390ee 0x49c03f80c307be))) (q (q (w 0x143437a8477006e 0x8c0a5805900ea 0x2a7439189b312ce 0x276c3358c8304b6) (w 0x3403e801d1912 0x1c01f80150022 0x8e4638c9b10ee 0x3b420580fb18e1)) (q (w 0x21dc00b403988de 0x30c105800e802f 0x96c20685a3003e 0x276c0b18dbb0cd6) (w 0x1cec01c846f002e 0x21dc00380150022 0x30a007c023001a 0x1bd420680370b46)))))) (q (q (q (q (q (w 0x3c02c866b04b6 0x276c0b1800d1b76 0x1cec01c846f002e 0x1c00a80110046) (w 0x231c64d8c8310ee 0x2940b681ba801f 0x326c107887709d2 0x5400788c7000e)) (q (w 0xd241a18c0a801f 0x28c061820b0292 0x1cb436c8829001a 0x14cc01f882d153a) (w 0x443d5802b1042 0x5400788c710ee 0x5240414017800e 0x169c3b5401f8416))) (q (q (w 0x14cc006813d003e 0x1eac411802b1042 0x1cec46388770022 0x208c00a80171b76) (w 0x4664d800f000e 0xac46388770215 0x540088877001e 0x1e02a8c9b000e)) (q (w 0x4ec0b086010971 0x1c43b83450382 0x21dc18a8031001f 0xf4c0494011800e) (w 0xa406f804a802b 0x21dc003857f07b6 0x118c0a240179936 0x1ea00fcc89001a)))) (q (q (q (w 0x206473188291a56 0x346448c83003e 0xc52011c03f194e 0x3222007c877001e) (w 0x326c00c800d08c6 0x666408023002e 0x37400d846b0029 0xe0c472876b043e)) (q (w 0x20cc01787ab029e 0x3c64080191042 0x21dc00684fd002e 0x329c4638023000e) (w 0x1c43b800a802b 0x5602a80148017 0x149409d84ff01b1 0x21dc09e80070026))) (q (q (w 0x33c217856c802f 0xa418d804300b6 0x5f4003857f07b6 0x12fc002401990ee) (w 0xc6c00c81310086 0x1414003857f0052 0x21dc39d817d027a 0x1cec02780171936)) (q (w 0x16f42944005802a 0x21dc29280d909fe 0x1401a4017800e 0x1dc012400590ee) (w 0x1c43b84af0232 0x4642788c1c8047 0x4c25785250276 0x4e43b813d000e))))) (q (q (q (q (w 0xa600688850f79 0x204459980850185 0x21dc00680010136 0x4bc12d8531000e) (w 0x19ac6e180290003 0x36ec641825b1956 0x21dc09e8007069a 0x5439d801f0026)) (q (w 0x1eaa009cc9b000a 0x347318001103e 0xd346058c9b1042 0x1cec09e80231066) (w 0x1400988231056 0x329c43b8015000e 0x15a000c7c5118e 0x1aa002c00710ee))) (q (q (w 0x151c0114013808a 0x5439d88c7000a 0x21dc04c40058002 0x10a00fc001000e) (w 0x1c2bf831b0026 0x1cec0008c9b10ee 0x23746e24013802a 0xbc02e87ab0dce)) (q (w 0x96c04682e50cfe 0x7c64080130186 0x231c00680050002 0x2e2000c055194e) (w 0x3543368137009a 0x582002c0070182 0xc5427b8c71069a 0x1c0058011001e)))) (q (q (q (w 0x1246ad88770816 0x114c35c400b801a 0x2e437a80c50112 0x354102800d013a) (w 0x3e64a800701c6 0x11c021823b09f1 0x1fea008c87700b2 0x231a007c09d001e)) (q (w 0x46c11b400b8016 0x10c0038033016a 0x3a14084401390ee 0x54c27880510b16) (w 0x35410288770242 0x4a00ac00701c6 0x35400a8011013a 0x3224173800701c6))) (q (q (w 0x4600680011902 0x160c39686ef0855 0x1c0008153001a 0x54c00e89db1906) (w 0x2c43b8001000e 0x4446f8c9b1902 0x1464a4011918e 0x231c0038205002a)) (q (w 0x6405d40058002 0x326c39d800702a6 0x1da4008800b0002 0x2e463800d000a) (w 0xb400380d5001d 0x3546448c8105ce 0x74c0608003001a 0xe00080070016))))))) (q (q (q (w 0x237c35c80730161 0xc0318769004e 0x2c0e981230042 0x92001c001001a) (w 0xa005c877002e 0x47c005400f807e 0x21dc00680db0816 0x36ec2d3825a8017)) (q (w 0x6fc4ed8c830186 0x1c090815309e2 0x2c43b800d000a 0x4001800f0e76) (w 0x18a001c8c71936 0xe00280030012 0x6e400d816d1935 0x1c104887709fa))) (q (w 0x646380010006 0x231c000834b000d 0xe2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h91 h92 h95 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z806,(R u98 Z1839 98),Z2788⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,Z1032,Z2093,(R (R Z3200 u61 61) u64 64)⟩,⟨Z486,Z1223,Z2273,Z3661⟩,⟨Z667,Z1515,(R (R Z2458 u47 47) u64 64),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4040 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z822,(R Z1904 u103 103),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z331,Z4132,Z331,Z331⟩,Z1074,(R u98 Z2151 98),Z3335⟩,⟨Z545,(R Z1285 u91 91),(R Z2323 u125 125),Z3756⟩,⟨Z715,Z1545,(R u34 (R u18 Z2560 18) 34),Z3936⟩⟩,⟨⟨⟨Z176,(R Z4059 u115 115),Z176,Z176⟩,(R u82 Z901 82),Z1955,Z2965⟩,⟨⟨Z386,(R Z4153 u115 115),Z386,Z386⟩,Z1126,(R Z2217 u123 123),Z3467⟩,⟨(R u92 Z607 92),(R u92 Z1432 92),Z2354,Z3829⟩,⟨Z754,(R u98 (R u65 Z1689 65) 98),Z2692,Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z965 u91 91) u115 115),Z2052,(R u63 (R u59 Z3025 59) 63)⟩,⟨(R u1 Z424 1),Z1184,Z2250,Z3595⟩,⟨Z647,Z1478,Z2375,Z3896⟩,⟨Z784,(R u39 Z1763 39),Z2739,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,Z1852,Z2795⟩,⟨⟨Z300,(R Z4118 u115 115),Z300,Z300⟩,Z1051,Z2103,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1227,Z2285,Z3686⟩,⟨Z694,Z1529,Z2462,Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4044 u91 91) u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z827,(R u34 Z1918 34),(R Z2909 u128 128)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,(R u18 Z1087 18),(R u98 Z2158 98),Z3373⟩,⟨(R Z559 u91 91),(R u92 (R u82 Z1316 82) 92),(R Z2328 u125 125),Z3762⟩,⟨Z720,Z1552,(R u98 (R u82 Z2586 82) 98),Z3942⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,(R u82 Z907 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2995⟩,⟨⟨Z395,(R Z4157 u115 115),Z395,Z395⟩,(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3495⟩,⟨Z613,(R u92 Z1438 92),Z2359,Z3848⟩,⟨Z772,(R u34 (R Z1729 u2 2) 34),Z2700,Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z974 18),Z2056,(R u63 (R u59 Z3035 59) 63)⟩,⟨(R u65 Z440 65),Z1192,Z2255,Z3615⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),Z2379,Z3900⟩,⟨Z788,Z1799,(R Z2751 u125 125),(R Z3984 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4025,(R u65 Z30 65),(R u65 Z30 65)⟩,Z814,Z1872,(R u127 Z2834 127)⟩,⟨⟨(R u39 Z310 39),Z4123,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1058,Z2115,(R u127 Z3260 127)⟩,⟨Z519,Z1231,(R (R Z2302 u47 47) u61 61),Z3726⟩,⟨Z702,Z1534,(R Z2484 u128 128),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z2946⟩,⟨⟨(R Z351 u103 103),(R Z4142 u115 115),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1108 82),Z2170,Z3399⟩,⟨Z593,(R u92 (R u82 Z1325 82) 92),Z2332,Z3801⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),(R u59 Z2608 59),Z3948⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4069,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z914 82),(R u39 Z2016 39),Z3004⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,Z1165,Z2228,Z3536⟩,⟨Z625,(R u92 (R Z1442 u91 91) 92),Z2364,Z3873⟩,⟨(R Z776 u95 95),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3967⟩⟩,⟨⟨⟨Z247,(R Z4092 u115 115),Z247,Z247⟩,(R u92 (R u82 Z1007 82) 92),(R Z2060 u103 103),(R u59 Z3074 59)⟩,⟨(R u65 Z447 65),Z1212,Z2259,Z3620⟩,⟨Z657,Z1500,(R u127 Z2414 127),Z3904⟩,⟨Z792,(R u34 Z1810 34),Z2761,Z3988⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4035 u91 91),Z88,Z88⟩,Z818,Z1898,Z2859⟩,⟨⟨(R u39 Z319 39),(R Z4127 u115 115),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1065,(R u34 Z2131 34),Z3321⟩,⟨Z531,Z1268,Z2309,Z3738⟩,⟨Z707,Z1539,Z2488,Z3931⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z378,Z4147,Z378,Z378⟩,(R u82 Z1115 82),Z2201,Z3460⟩,⟨(R u92 Z603 92),(R u82 Z1332 82),Z2339,Z3816⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2652,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4073 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,Z935,Z2025,Z3017⟩,⟨Z406,(R Z1179 u95 95),Z2240,Z3543⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),Z2369,Z3878⟩,⟨Z780,(R u98 Z1740 98),Z2732,Z3972⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4096,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u92 (R u82 Z1011 82) 92),Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨Z455,Z1216,Z2266,Z3637⟩,⟨Z663,Z1509,(R u127 Z2427 127),Z3909⟩,⟨Z796,(R u98 Z1829 98),Z2781,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z807,(R u98 Z1840 98),Z2789⟩,⟨⟨Z293,Z4115,Z293,Z293⟩,Z1038,Z2094,(R (R Z3201 u61 61) u64 64)⟩,⟨Z497,Z1224,Z2275,Z3680⟩,⟨Z668,Z1516,(R (R Z2459 u47 47) u64 64),Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4041 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,Z823,Z1905,Z2897⟩,⟨⟨Z332,Z4134,Z332,Z332⟩,Z1076,(R u98 Z2152 98),Z3337⟩,⟨Z547,Z1288,(R Z2325 u125 125),Z3758⟩,⟨Z716,Z1546,(R u34 (R u18 Z2561 18) 34),Z3938⟩⟩,⟨⟨⟨Z177,Z4060,Z177,Z177⟩,(R u82 Z902 82),(R u39 Z1962 39),Z2989⟩,⟨⟨Z388,(R Z4154 u115 115),Z388,Z388⟩,Z1129,Z2218,Z3488⟩,⟨(R u92 Z608 92),(R u92 Z1433 92),Z2356,Z3830⟩,⟨Z761,(R u98 (R u65 Z1692 65) 98),Z2693,Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z967 u91 91) u115 115),Z2053,(R u63 (R u59 Z3029 59) 63)⟩,⟨(R u1 Z426 1),Z1187,Z2252,Z3596⟩,⟨Z648,Z1479,Z2376,Z3897⟩,⟨Z785,Z1770,(R Z2747 u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,(R u39 Z1854 39),Z2802⟩,⟨⟨(R u39 Z307 39),Z4120,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1052,Z2106,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z511 u66 66),Z1228,(R (R Z2297 u47 47) u61 61),Z3688⟩,⟨Z695,Z1530,Z2463,Z3919⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4045 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z828,(R u34 Z1923 34),(R Z2910 u128 128)⟩,⟨⟨(R Z348 u103 103),Z4139,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3380⟩,⟨(R Z562 u91 91),(R u82 Z1319 82),Z2329,Z3763⟩,⟨Z721,Z1606,(R u98 (R u82 Z2587 82) 98),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4065,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z909 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2997⟩,⟨⟨Z399,Z4158,Z399,Z399⟩,(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3496⟩,⟨Z618,(R u92 Z1439 92),Z2361,Z3854⟩,⟨(R Z773 u95 95),(R u98 Z1730 98),Z2710,(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4086,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),Z2057,(R u63 (R u59 Z3036 59) 63)⟩,⟨(R u65 Z441 65),Z1202,Z2256,Z3617⟩,⟨Z653,(R (R Z1496 u95 95) u125 125),Z2380,(R Z3901 u91 91)⟩,⟨Z789,(R u34 Z1800 34),(R Z2752 u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,Z1877,(R u127 Z2841 127)⟩,⟨⟨(R u39 Z315 39),Z4124,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1059,Z2117,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z522,Z1235,Z2303,Z3729⟩,⟨Z704,Z1535,(R Z2485 u128 128),Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4049 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z2947⟩,⟨⟨(R Z352 u103 103),Z4144,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1109 82),(R u59 Z2178 59),Z3445⟩,⟨(R u92 Z594 92),(R u92 (R u82 Z1328 82) 92),Z2333,Z3803⟩,⟨Z735,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u59 Z2609 59),Z3950⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4070,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z2019 39),Z3013⟩,⟨⟨Z403,Z4164,Z403,Z403⟩,Z1168,Z2229,Z3538⟩,⟨Z628,(R u92 (R Z1444 u91 91) 92),Z2365,Z3874⟩,⟨Z777,(R u98 Z1736 98),Z2727,Z3968⟩⟩,⟨⟨⟨Z249,Z4093,Z249,Z249⟩,(R u82 Z1008 82),(R Z2061 u103 103),Z3111⟩,⟨(R u65 Z449 65),Z1213,Z2261,Z3632⟩,⟨Z658,Z1503,(R u127 Z2418 127),Z3905⟩,⟨Z793,(R u98 Z1826 98),Z2767,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4036 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,Z819,(R Z1899 u103 103),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u39 Z320 39),Z4128,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1069,(R u34 Z2137 34),Z3325⟩,⟨Z539,Z1271,Z2311,Z3739⟩,⟨Z709,Z1540,(R Z2537 u115 115),Z3933⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z380,Z4148,Z380,Z380⟩,(R u82 Z1119 82),Z2203,Z3462⟩,⟨Z604,(R u59 Z1356 59),Z2341,Z3823⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2671,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4074,(R u65 Z221 65),(R u65 Z221 65)⟩,Z936,Z2028,(R u63 (R u59 Z3019 59) 63)⟩,⟨(R u1 Z408 1),(R Z1180 u95 95),Z2241,Z3553⟩,⟨Z639,(R (R Z1470 u31 31) u61 61),Z2370,Z3879⟩,⟨Z781,(R u98 Z1742 98),Z2733,Z3974⟩⟩,⟨⟨⟨Z275,Z4098,Z275,Z275⟩,(R u82 Z1012 82),Z2083,Z3177⟩,⟨Z460,Z1217,Z2267,Z3639⟩,⟨Z664,Z1510,(R Z2430 u103 103),Z3910⟩,⟨Z797,(R u98 Z1836 98),Z2782,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4010,(R u65 Z24 65),(R u65 Z24 65)⟩,Z808,(R u98 Z1841 98),Z2793⟩,⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1043,Z2096,Z3222⟩,⟨Z498,Z1225,Z2276,Z3682⟩,⟨Z670,Z1527,(R (R Z2460 u47 47) u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z825,(R u34 Z1910 34),(R Z2906 u128 128)⟩,⟨⟨Z334,(R Z4135 u115 115),Z334,Z334⟩,(R u18 Z1077 18),(R u98 Z2154 98),Z3339⟩,⟨Z551,(R u18 Z1297 18),(R Z2326 u125 125),Z3759⟩,⟨Z718,Z1547,(R u98 (R u82 Z2577 82) 98),Z3939⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,(R u82 Z903 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2992⟩,⟨⟨Z392,(R Z4155 u115 115),Z392,Z392⟩,Z1132,(R Z2219 u123 123),Z3489⟩,⟨(R u92 Z610 92),(R u92 Z1436 92),Z2357,Z3831⟩,⟨Z763,(R u98 (R u65 Z1694 65) 98),(R Z2695 u115 115),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,Z2054,(R u63 (R u59 Z3030 59) 63)⟩,⟨(R u65 Z434 65),Z1190,Z2253,Z3613⟩,⟨Z650,Z1481,Z2377,Z3898⟩,⟨Z786,Z1781,(R Z2748 u125 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4017 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z812,(R u39 Z1866 39),Z2804⟩,⟨⟨Z308,Z4121,Z308,Z308⟩,Z1053,Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,Z1229,(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z700,Z1532,Z2476,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4046 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z829,(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨(R Z349 u103 103),Z4140,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1103 82),(R u98 Z2161 98),Z3395⟩,⟨(R Z564 u91 91),(R u82 Z1322 82),Z2330,Z3764⟩,⟨Z722,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u59 Z2602 59),Z3945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4066,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z910 82),Z2011,Z2998⟩,⟨⟨Z400,Z4160,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),Z2223,Z3500⟩,⟨Z621,(R u92 Z1440 92),Z2362,Z3866⟩,⟨(R Z774 u95 95),(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u92 (R u82 Z998 82) 92),(R Z2058 u103 103),(R u63 (R u59 Z3037 59) 63)⟩,⟨(R u65 Z443 65),Z1210,Z2257,Z3618⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),Z2381,Z3902⟩,⟨Z790,(R u34 Z1801 34),Z2753,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,Z1886,(R u127 Z2847 127)⟩,⟨⟨(R u39 Z316 39),Z4125,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1063,(R u34 Z2119 34),Z3317⟩,⟨Z524,Z1236,Z2306,Z3733⟩,⟨Z705,Z1536,(R Z2486 u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z2948⟩,⟨⟨Z369,Z4145,Z369,Z369⟩,(R u82 Z1113 82),Z2197,Z3456⟩,⟨(R u92 Z597 92),(R u92 (R u82 Z1329 82) 92),Z2336,Z3806⟩,⟨(R (R Z747 u31 31) u47 47),(R u92 Z1644 92),(R u59 Z2614 59),Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4071,(R u1 Z205 1),(R u1 Z205 1)⟩,Z917,(R u39 Z2020 39),Z3015⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,(R Z1176 u95 95),Z2235,Z3540⟩,⟨Z631,Z1447,Z2367,Z3875⟩,⟨Z778,(R u98 Z1737 98),Z2729,Z3970⟩⟩,⟨⟨⟨Z261,Z4094,Z261,Z261⟩,(R u82 Z1009 82),(R Z2062 u103 103),(R u92 Z3112 92)⟩,⟨(R u65 Z450 65),Z1214,Z2262,Z3633⟩,⟨Z659,Z1504,(R u127 Z2420 127),Z3907⟩,⟨Z794,(R u98 Z1827 98),Z2768,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4037 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,Z820,(R Z1900 u103 103),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z328,Z4129,Z328,Z328⟩,Z1070,(R u98 Z2145 98),Z3327⟩,⟨Z542,Z1280,Z2313,Z3741⟩,⟨Z711,Z1541,(R Z2538 u115 115),(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u18 Z894 18),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z383,Z4150,Z383,Z383⟩,(R u82 Z1120 82),Z2207,Z3464⟩,⟨(R u92 Z605 92),(R u59 Z1357 59),Z2343,Z3826⟩,⟨Z751,(R u34 (R u1 Z1666 1) 34),Z2690,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,Z941,Z2031,(R u63 (R u59 Z3023 59) 63)⟩,⟨(R u1 Z417 1),(R Z1181 u95 95),Z2242,Z3589⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),Z2371,Z3881⟩,⟨Z782,(R u98 (R Z1745 u66 66) 98),Z2736,(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z276,Z4100,Z276,Z276⟩,Z1023,Z2088,(R (R Z3198 u61 61) u64 64)⟩,⟨Z471,Z1218,Z2268,Z3641⟩,⟨Z665,Z1512,Z2435,Z3911⟩,⟨Z804,(R u98 Z1837 98),Z2783,(R Z4005 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1850,Z2794⟩,⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1044,Z2102,Z3223⟩,⟨(R Z509 u66 66),Z1226,Z2283,Z3684⟩,⟨Z671,Z1528,(R Z2461 u64 64),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4043 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,Z826,(R u34 Z1917 34),(R Z2907 u128 128)⟩,⟨⟨Z340,Z4136,Z340,Z340⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3341⟩,⟨Z556,(R u18 Z1306 18),(R Z2327 u125 125),Z3761⟩,⟨Z719,Z1548,(R u98 (R u82 Z2583 82) 98),Z3940⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,(R u82 Z906 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2994⟩,⟨⟨Z394,(R Z4156 u115 115),Z394,Z394⟩,(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3491⟩,⟨(R u92 Z611 92),(R u92 Z1437 92),Z2358,Z3832⟩,⟨(R Z771 u95 95),(R u98 (R u65 Z1695 65) 98),(R Z2696 u115 115),Z3961⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z971 18),Z2055,(R u63 (R u59 Z3031 59) 63)⟩,⟨(R u65 Z437 65),Z1191,Z2254,Z3614⟩,⟨Z651,Z1490,Z2378,Z3899⟩,⟨Z787,(R (R Z1795 u103 103) u115 115),(R Z2750 u125 125),(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4019,(R u65 Z29 65),(R u65 Z29 65)⟩,Z813,(R u39 Z1867 39),Z2805⟩,⟨⟨(R u39 Z309 39),Z4122,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1057,Z2112,(R (R Z3227 u125 125) u128 128)⟩,⟨Z518,Z1230,(R (R Z2300 u47 47) u61 61),Z3725⟩,⟨Z701,Z1533,(R Z2482 u128 128),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z2912⟩,⟨⟨(R Z350 u103 103),(R Z4141 u115 115),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1107 82),Z2166,Z3397⟩,⟨Z565,(R u82 Z1323 82),Z2331,Z3794⟩,⟨Z723,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u59 Z2603 59),Z3946⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4068,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z912 82),(R u39 Z2013 39),Z3003⟩,⟨⟨Z401,Z4161,Z401,Z401⟩,Z1159,Z2224,Z3524⟩,⟨Z622,(R u92 (R Z1441 u91 91) 92),Z2363,Z3868⟩,⟨(R Z775 u95 95),(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61),Z3966⟩⟩,⟨⟨⟨Z244,(R Z4091 u115 115),Z244,Z244⟩,(R u82 Z1000 82),(R Z2059 u103 103),Z3071⟩,⟨(R u65 Z446 65),Z1211,Z2258,Z3619⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),(R u127 Z2411 127),Z3903⟩,⟨Z791,(R u34 Z1802 34),Z2755,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4034 u91 91),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z817,Z1887,(R (R Z2855 u103 103) u115 115)⟩,⟨⟨(R u39 Z318 39),Z4126,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1064,(R u34 Z2128 34),Z3318⟩,⟨Z529,Z1259,Z2307,Z3735⟩,⟨Z706,Z1538,(R Z2487 u128 128),Z3930⟩⟩,⟨⟨⟨Z139,Z4051,Z139,Z139⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z2958⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,(R u82 Z1114 82),Z2200,Z3458⟩,⟨(R u92 Z601 92),(R u82 Z1331 82),Z2338,Z3813⟩,⟨(R (R Z748 u31 31) u47 47),(R u92 Z1649 92),Z2647,Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4072,(R u1 Z207 1),(R u1 Z207 1)⟩,Z924,(R u39 Z2021 39),Z3016⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,(R Z1177 u95 95),Z2236,Z3542⟩,⟨Z633,Z1455,Z2368,Z3877⟩,⟨Z779,(R u98 Z1739 98),Z2730,Z3971⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4095,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u92 (R u82 Z1010 82) 92),Z2064,(R u92 Z3113 92)⟩,⟨(R u65 Z452 65),Z1215,Z2265,Z3635⟩,⟨Z660,Z1507,(R u127 Z2424 127),Z3908⟩,⟨Z795,(R u98 Z1828 98),Z2776,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4039 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,Z821,(R Z1901 u103 103),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z329,Z4131,Z329,Z329⟩,Z1072,(R u98 Z2148 98),Z3328⟩,⟨Z543,(R Z1282 u91 91),Z2320,Z3745⟩,⟨Z713,Z1542,(R u34 (R u18 Z2557 18) 34),Z3935⟩⟩,⟨⟨⟨Z174,Z4058,Z174,Z174⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z385,Z4152,Z385,Z385⟩,(R u82 Z1121 82),Z2209,Z3465⟩,⟨Z606,(R u59 Z1361 59),Z2345,Z3827⟩,⟨Z752,(R u34 (R u1 Z1668 1) 34),Z2691,Z3956⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z949,Z2051,(R u63 (R u59 Z3024 59) 63)⟩,⟨(R u1 Z420 1),Z1182,Z2247,Z3591⟩,⟨Z646,(R (R Z1473 u31 31) u61 61),Z2374,Z3895⟩,⟨Z783,Z1746,Z2738,Z3976⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,Z1025,Z2091,(R (R Z3199 u61 61) u64 64)⟩,⟨Z472,Z1222,Z2269,Z3651⟩,⟨Z666,Z1513,(R (R Z2456 u47 47) u64 64),(R Z3912 u115 115)⟩,⟨Z805,(R u98 Z1838 98),Z2787,(R Z4006 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
