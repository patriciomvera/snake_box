import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416572945) (lf 1117012018962530456) (lf 95667712540696)) (node (lf 96217938911371) (lf 35737953542169) (lf 893005) (lf 96217938911371)) (node (lf 100615985488007) (lf 963883583378350214) (lf 3547567) (lf 100615985488007)) (node (lf 100617059360903) (lf 5436416017) (lf 3473761) (lf 100617059360903))) (node (node (lf 11208417415) (lf 106114751733905) (lf 14832738461) (lf 136349911810076)) (node (lf 11879456911) (lf 106115288703129) (lf 132506990739664) (lf 11879456911)) (node (lf 17044376608779) (lf 14027399305) (lf 3195173) (lf 17044376608779)) (node (lf 12416524455) (lf 1522263958689046546) (lf 3457387) (lf 12416524455))) (node (node (lf 11476770955) (lf 4094074901) (lf 1612345298024710182) (lf 113261912113206)) (node (lf 14161207443) (lf 103915929829532) (lf 2039929) (lf 14161207443)) (node (lf 10551960982613777367054) (lf 7315628109) (lf 3473719) (lf 10551960982613777367054)) (node (lf 4094042157) (lf 48934106488855) (lf 3424633) (lf 4094042157))) (node (node (lf 25840603766799) (lf 11437260579666835849238) (lf 136905372803303) (lf 131955220676686)) (node (lf 47832447000599) (lf 178126521466952) (lf 208914994790460) (lf 47832447000599)) (node (lf 105563720745112) (lf 114912858300559) (lf 3457359) (lf 105563720745112)) (node (lf 11142112669538808283150) (lf 8120901719) (lf 3506559) (lf 11142112669538808283150)))) (node (node (node (lf 9799024774) (lf 91882494649641645356941328) (lf 1728715) (lf 113259898847256)) (node (lf 113810124955783) (lf 66524816023577) (lf 132507057627309) (lf 113810124955783)) (node (lf 7895918115861830975622) (lf 5436416071) (lf 3277079) (lf 7895918115861830975622)) (node (lf 819750800968704134) (lf 114912858316945) (lf 3359079) (lf 819750800968704134))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 6376054863) (lf 117658348077086)) (node (lf 14027202705) (lf 136902151184537) (lf 7852417075) (lf 14027202705)) (node (lf 10671595675) (lf 8560262142083443769480) (lf 3457327) (lf 10671595675)) (node (lf 15637881001) (lf 117661972979858) (lf 3441009) (lf 15637881001))) (node (node (lf 11476885643) (lf 16443154611) (lf 15503769766) (lf 1572928)) (node (lf 15944596496403) (lf 4228309039) (lf 1693419988130136120) (lf 15944596496403)) (node (lf 87421510402190) (lf 15906513101) (lf 3375425) (lf 87421510402190)) (node (lf 11611234445) (lf 12617996332616565440534) (lf 3187075) (lf 11611234445))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 136905372803273) (lf 136353804124246)) (node (lf 30238650327047) (lf 14228750536) (lf 25636356158) (lf 30238650327047)) (node (lf 1417385) (lf 936862535504150670) (lf 3162451) (lf 1417385)) (node (lf 96768768688294) (lf 5973385241) (lf 86871082516496) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 106114751783081) (lf 120960373571738) (lf 136349643374616)) (node (lf 7600770206283894702214) (lf 101717107974297) (lf 62129454063665) (lf 7600770206283894702214)) (node (lf 10330573028832560988180) (lf 7047094345) (lf 3244315) (lf 10330573028832560988180)) (node (lf 3288670247) (lf 132505178579089) (lf 3506535) (lf 3288670247))) (node (node (lf 900812294652502150) (lf 3691405331) (lf 193520355475536) (lf 100067235512366)) (node (lf 1812127763) (lf 1548349) (lf 203416228479026) (lf 1812127763)) (node (lf 10671579275) (lf 13893214411) (lf 3211569) (lf 10671579275)) (node (lf 3154468875) (lf 14564368595) (lf 3539313) (lf 3154468875))) (node (node (lf 1155085) (lf 9002857885867424759956) (lf 62129454243881) (lf 1966192)) (node (lf 117110136348821) (lf 35738356260921) (lf 136905574121688) (lf 117110136348821)) (node (lf 10671562897) (lf 8707854109071898132620) (lf 3178821) (lf 10671562897)) (node (lf 15906250925) (lf 118211661586583) (lf 3416479) (lf 15906250925))) (node (node (lf 81604190059559036492267526) (lf 101167352037526) (lf 1117024664621220008) (lf 81604190059559036492267526)) (node (lf 100615582834835) (lf 118211393167559) (lf 3227907) (lf 100615582834835)) (node (lf 1368103) (lf 1712209) (lf 3473751) (lf 1368103)) (node (lf 1450033) (lf 66526426767385) (lf 105562780467216) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 761933) (lf 113260167282716)) (node (lf 10035389090457605750796) (lf 136902151184567) (lf 1657386792259289136) (lf 10035389090457605750796)) (node (lf 14564139161) (lf 15638012103) (lf 3473695) (lf 14564139161)) (node (lf 3288670217) (lf 1080978823225868432) (lf 3309929) (lf 3288670217))) (node (node (lf 2885902347) (lf 1482805) (lf 1892455) (lf 131953073193006)) (node (lf 10134659219) (lf 4362575901) (lf 8121131061) (lf 10134659219)) (node (lf 1302559) (lf 5436448843) (lf 3326259) (lf 1302559)) (node (lf 11544125578) (lf 16443482325) (lf 3506547) (lf 11544125578))) (node (node (lf 1171471) (lf 34638441930791) (lf 66528037642281) (lf 131954281152576)) (node (lf 17044108140563) (lf 12953559225) (lf 136904768684216) (lf 17044108140563)) (node (lf 12953297049) (lf 12322848423588720623630) (lf 3211591) (lf 12953297049)) (node (lf 26941189349415) (lf 118211594469526) (lf 3383707) (lf 26941189349415))) (node (node (lf 113809185431687) (lf 35737953558569) (lf 199018181902378) (lf 113809185431687)) (node (lf 118209782161559) (lf 127008023109831) (lf 3350935) (lf 118209782161559)) (node (lf 100617059377319) (lf 5436465169) (lf 3318163) (lf 100617059377319)) (node (lf 62126769446959) (lf 136903762043033) (lf 131951059927056) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 1117012018962432152) (lf 100065759117336)) (node (lf 113810124955787) (lf 66524816023605) (lf 7315497005) (lf 113810124955787)) (node (lf 118208171532423) (lf 1035941177416278150) (lf 3383707) (lf 118208171532423)) (node (lf 127005875364007) (lf 7583965201) (lf 3490145) (lf 127005875364007))) (node (node (lf 13355901063) (lf 132504104607913) (lf 778327) (lf 100066161770526)) (node (lf 14026940559) (lf 136902151184565) (lf 132506990739632) (lf 14026940559)) (node (lf 1270030489893355530) (lf 15638143177) (lf 3309861) (lf 1270030489893355530)) (node (lf 15637749927) (lf 14430150867) (lf 3285391) (lf 15637749927))) (node (node (lf 10403045515) (lf 12416622771) (lf 128108608413863) (lf 117659958689846)) (node (lf 12013756563) (lf 4362592311) (lf 66527500640313) (lf 12013756563)) (node (lf 10671579287) (lf 14027432139) (lf 3522871) (lf 10671579287)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3449251) (lf 7315365933))) (node (node (lf 43432789811215) (lf 11437260579116744491030) (lf 132506789404873) (lf 136353267253326)) (node (lf 30238650327059) (lf 1679561) (lf 208914994659388) (lf 30238650327059)) (node (lf 105563720712336) (lf 114912858267791) (lf 3490127) (lf 105563720712336)) (node (lf 97318524510375) (lf 5973401625) (lf 3539327) (lf 97318524510375)))) (node (node (node (lf 1006706695) (lf 106114751783085) (lf 14161633435) (lf 117657945423896)) (node (lf 113811198697607) (lf 66524279021593) (lf 16108069036) (lf 113811198697607)) (node (lf 7896026205551422750854) (lf 5973286983) (lf 3424537) (lf 7896026205551422750854)) (node (lf 1035923583082487942) (lf 132505178595529) (lf 3408231) (lf 1035923583082487942))) (node (node (lf 40133852274697) (lf 8855301943827363070096) (lf 6376054815) (lf 126454441230366)) (node (lf 7674638247921714299016) (lf 7084382990303170461848) (lf 203417436569682) (lf 7674638247921714299016)) (node (lf 10537361555) (lf 1663051) (lf 3506479) (lf 10537361555)) (node (lf 15637749897) (lf 6241820755) (lf 3457393) (lf 15637749897))) (node (node (lf 13624369291) (lf 12685090997) (lf 1908841) (lf 1687630)) (node (lf 46731190542357) (lf 4228309023) (lf 1693419987324829752) (lf 46731190542357)) (node (lf 10671595673) (lf 14027432077) (lf 3440961) (lf 10671595673)) (node (lf 15906218155) (lf 119311441748167) (lf 3219847) (lf 15906218155))) (node (node (lf 25840603750407) (lf 828762948696850582) (lf 136905372803241) (lf 131956831289446)) (node (lf 47830836371463) (lf 1630279) (lf 3162371) (lf 47830836371463)) (node (lf 1482921) (lf 114363102478478) (lf 3277139) (lf 1482921)) (node (lf 96768768688270) (lf 8120901705) (lf 95667175669776) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 1810525) (lf 86871887822876)) (node (lf 7600842263877932630150) (lf 136901614297269) (lf 1657386792527921232) (lf 7600842263877932630150)) (node (lf 10330573028832560988168) (lf 7047159881) (lf 3326235) (lf 10330573028832560988168)) (node (lf 3825541159) (lf 132505178546321) (lf 3539303) (lf 3825541159))) (node (node (lf 1138699) (lf 1378131176279400466) (lf 193520355442768) (lf 1425454)) (node (lf 3422773267) (lf 35738221977629) (lf 2007157) (lf 3422773267)) (node (lf 1286173) (lf 13758980235) (lf 3162419) (lf 1286173)) (node (lf 1342097980676988938) (lf 16443416787) (lf 3359091) (lf 1342097980676988938))) (node (node (lf 95117487743115) (lf 1499191) (lf 66527500755017) (lf 2031736)) (node (lf 954862087250813074) (lf 1441187619047702584) (lf 136905574121656) (lf 954862087250813074)) (node (lf 12953313433) (lf 1695823) (lf 3195205) (lf 12953313433)) (node (lf 12684992653) (lf 118761685926086) (lf 3441021) (lf 12684992653))) (node (node (lf 81605370723237347941498886) (lf 100617260679318) (lf 199018853187658) (lf 81605370723237347941498886)) (node (lf 100615985504407) (lf 127007486189767) (lf 3260675) (lf 100615985504407)) (node (lf 56628540153895) (lf 5436465229) (lf 3490135) (lf 56628540153895)) (node (lf 35737416622125) (lf 103972048106303450790821912) (lf 113259361976336) (lf 35737416622125)))) (node (node (node (lf 10134610055) (lf 106114751766673) (lf 6241755165) (lf 117658213859356)) (node (lf 10035389090457605750792) (lf 101717107875993) (lf 132507057856721) (lf 10035389090457605750792)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 3490079) (lf 7969822186296669536392)) (node (lf 7046832169) (lf 1728595) (lf 3342697) (lf 7046832169))) (node (node (lf 5033385995) (lf 4094074931) (lf 1612345848116297798) (lf 136351119769646)) (node (lf 12013707411) (lf 4094009373) (lf 136905641074869) (lf 12013707411)) (node (lf 17044242358287) (lf 6241755211) (lf 3359031) (lf 17044242358287)) (node (lf 1417261) (lf 16443416725) (lf 3252619) (lf 1417261))) (node (node (lf 17043571204107) (lf 30239992635415) (lf 13282160193960348811304) (lf 136352327729216)) (node (lf 17044108140551) (lf 12953559217) (lf 7852499005) (lf 17044108140551)) (node (lf 12953297041) (lf 12322848423588720590862) (lf 3342663) (lf 12953297041)) (node (lf 11142112670088899674150) (lf 1777753) (lf 3408255) (lf 11142112670088899674150))) (node (node (lf 96217938927759) (lf 35737953558553) (lf 1941613) (lf 96217938927759)) (node (lf 100615985488019) (lf 118211393151111) (lf 3449251) (lf 100615985488019)) (node (lf 127005338443943) (lf 7583965261) (lf 3375457) (lf 127005338443943)) (node (lf 62125695688721) (lf 136903762026649) (lf 136349106503696) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 1117012018828214424) (lf 1245208)) (node (lf 113811198697611) (lf 66524279119897) (lf 7584194637) (lf 113811198697611)) (node (lf 118209782210711) (lf 1035945575462789254) (lf 3244303) (lf 118209782210711)) (node (lf 127005338427527) (lf 101553901283135817486237712) (lf 3514795) (lf 127005338427527))) (node (node (lf 13356032135) (lf 132504104607889) (lf 778319) (lf 1294366)) (node (lf 114910844559501) (lf 106115288604825) (lf 132506990543024) (lf 114910844559501)) (node (lf 87421711769747) (lf 14564270217) (lf 3326245) (lf 87421711769747)) (node (lf 12416589993) (lf 118211795902611) (lf 3375473) (lf 12416589993))) (node (node (lf 11476787339) (lf 12685058227) (lf 15571148998) (lf 131953610063926)) (node (lf 14161240211) (lf 4362592303) (lf 1693419988130267224) (lf 14161240211)) (node (lf 10671579279) (lf 15906480331) (lf 3326265) (lf 10671579279)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3473785) (lf 11879686315))) (node (node (lf 43433863553039) (lf 101717107957911) (lf 136904835915977) (lf 126458199326806)) (node (lf 47830836371475) (lf 1745097) (lf 208914457788476) (lf 47830836371475)) (node (lf 105563586494608) (lf 113813078204559) (lf 3539279) (lf 105563586494608)) (node (lf 97318524477583) (lf 66526426882073) (lf 83572547584016) (lf 97318524477583)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 1728667) (lf 126454038577176)) (node (lf 113811198828687) (lf 94300641405253634983526424) (lf 15906472108) (lf 113811198828687)) (node (lf 1253401) (lf 7047028807) (lf 3490073) (lf 1253401)) (node (lf 1035927981128999046) (lf 114912858284177) (lf 3424615) (lf 1035927981128999046))) (node (node (lf 756688309946753158) (lf 1466419) (lf 6375989279) (lf 131951999451166)) (node (lf 1204243) (lf 9150418326558640242840) (lf 203417436569650) (lf 1204243)) (node (lf 10537361547) (lf 5302231115) (lf 3522863) (lf 10537361547)) (node (lf 1400875) (lf 7852433491) (lf 3482023) (lf 1400875))) (node (node (lf 13624500363) (lf 16443187381) (lf 66528037642343) (lf 1753174)) (node (lf 117108257235091) (lf 4228243487) (lf 136905641238745) (lf 117108257235091)) (node (lf 10671595665) (lf 15906611405) (lf 3522881) (lf 10671595665)) (node (lf 12685025453) (lf 119311441748119) (lf 3375485) (lf 12685025453))) (node (node (lf 43432789794823) (lf 101167352135846) (lf 1080992019110232232) (lf 136354877866086)) (node (lf 47832447049751) (lf 56630687948871) (lf 3187075) (lf 47832447049751)) (node (lf 1482925) (lf 114363102445710) (lf 3359063) (lf 1482925)) (node (lf 96768768655502) (lf 5973286937) (lf 100065222246416) (lf 96768768655502)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 761941) (lf 1277980)) (node (lf 7600842271574514024582) (lf 106115288719529) (lf 1657386792527921200) (lf 7600842271574514024582)) (node (lf 12416393367) (lf 14027399367) (lf 3359007) (lf 12416393367)) (node (lf 7046766631) (lf 1080978823360118984) (lf 3178857) (lf 7046766631))) (node (node (lf 1812062219) (lf 100617462112403) (lf 193520221225040) (lf 105564793733166)) (node (lf 5570256915) (lf 4362575925) (lf 991349) (lf 5570256915)) (node (lf 33537050976269) (lf 13893197963) (lf 3277107) (lf 33537050976269)) (node (lf 96218878664843) (lf 14832836821) (lf 3391859) (lf 96218878664843))) (node (node (lf 112709673787531) (lf 31339772796967) (lf 66527500754985) (lf 113262583201856)) (node (lf 954862087519248530) (lf 1441187619047702576) (lf 136905573990584) (lf 954862087519248530)) (node (lf 12953313425) (lf 43435743043599) (lf 3293509) (lf 12953313425)) (node (lf 15906349229) (lf 118761685926038) (lf 3506557) (lf 15906349229))) (node (node (lf 96216999387275) (lf 1515577) (lf 199018853187626) (lf 96216999387275)) (node (lf 118208171548823) (lf 113812943986823) (lf 3293443) (lf 118208171548823)) (node (lf 56628540203047) (lf 5436465225) (lf 3539287) (lf 56628540203047)) (node (lf 35737416622121) (lf 136903762043093) (lf 117657408552976) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 132504104607917) (lf 761885) (lf 126454307012636)) (node (lf 10035389090457605734408) (lf 136901614297257) (lf 132507057856689) (lf 10035389090457605734408)) (node (lf 1269787) (lf 14564335817) (lf 3522847) (lf 1269787)) (node (lf 7046897705) (lf 5839167571) (lf 3359083) (lf 7046897705))) (node (node (lf 5033517067) (lf 4094107701) (lf 1612345848116297766) (lf 1490998)) (node (lf 10403111059) (lf 106115557138589) (lf 16645005492) (lf 10403111059)) (node (lf 10551960982613777399830) (lf 6241787981) (lf 3408183) (lf 10551960982613777399830)) (node (lf 3288703019) (lf 9003002018649834406036) (lf 3375481) (lf 3288703019))) (node (node (lf 43431850270731) (lf 11437260579666835947542) (lf 13282196222757367775272) (lf 117661569302606)) (node (lf 30238650343447) (lf 12953526449) (lf 7315628093) (lf 30238650343447)) (node (lf 12953264273) (lf 12322848423038629232654) (lf 3359055) (lf 12953264273)) (node (lf 11142112670088899674126) (lf 5973401685) (lf 3441023) (lf 11142112670088899674126))) (node (node (lf 113810124972175) (lf 66524816023607) (lf 925805) (lf 113810124972175)) (node (lf 118208171532435) (lf 127007486173319) (lf 3482023) (lf 118208171532435)) (node (lf 100616656707719) (lf 5436448785) (lf 3408225) (lf 100616656707719)) (node (lf 35737416605713) (lf 136903761928345) (lf 85772107743256) (lf 35737416605713))))) (node (node (node (node (lf 1204363) (lf 91880723694654925561987088) (lf 1810643) (lf 105563317338136)) (node (lf 96217938911367) (lf 66524816023593) (lf 7584194605) (lf 96217938911367)) (node (lf 118209782145159) (lf 1646665) (lf 3522833) (lf 118209782145159)) (node (lf 127005875298439) (lf 132505178595533) (lf 3539297) (lf 127005875298439))) (node (node (lf 13745036271623) (lf 7084346957107568115856) (lf 778271) (lf 113260301500446)) (node (lf 14026940553) (lf 136902151184553) (lf 132506722107568) (lf 14026940553)) (node (lf 87421711769739) (lf 15638012041) (lf 3162411) (lf 87421711769739)) (node (lf 15637815465) (lf 14430134419) (lf 3408241) (lf 15637815465))) (node (node (lf 13624270987) (lf 12148170901) (lf 15571148966) (lf 136351656640566)) (node (lf 14161436819) (lf 4362592287) (lf 1693419988130267192) (lf 14161436819)) (node (lf 10671546511) (lf 14832771277) (lf 3350935) (lf 10671546511)) (node (lf 12684992683) (lf 12617996333166656798742) (lf 3506553) (lf 12684992683))) (node (node (lf 25840603750411) (lf 101717107859607) (lf 136904835915945) (lf 131955757547606)) (node (lf 47832446984211) (lf 1745101) (lf 778303) (lf 47832446984211)) (node (lf 160532187676712) (lf 114363102478534) (lf 3260753) (lf 160532187676712)) (node (lf 792729753094504590) (lf 8120901717) (lf 85771570872336) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 1663131) (lf 131951596797976)) (node (lf 6420178585566483398790) (lf 106115288719541) (lf 1974385) (lf 6420178585566483398790)) (node (lf 10330573011789929414664) (lf 5973352521) (lf 3522841) (lf 10330573011789929414664)) (node (lf 1035927981531652230) (lf 132505178595473) (lf 3457383) (lf 1035927981531652230))) (node (node (lf 900812294115631238) (lf 3691421747) (lf 193520355475544) (lf 136350046027806)) (node (lf 1812111379) (lf 9150449853405299277976) (lf 203417436438578) (lf 1812111379)) (node (lf 10671579283) (lf 5302214667) (lf 3178801) (lf 10671579283)) (node (lf 3154485291) (lf 6241853525) (lf 3506545) (lf 3154485291))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 62129454243913) (lf 1884262)) (node (lf 117110136316053) (lf 1581121) (lf 136904835801273) (lf 117110136316053)) (node (lf 12953313437) (lf 14832738445) (lf 3547567) (lf 12953313437)) (node (lf 11879686285) (lf 119311441649815) (lf 3391869) (lf 11879686285))) (node (node (lf 43433863667727) (lf 101167352135830) (lf 1117020816129196200) (lf 136355548954736)) (node (lf 84022336846697872777953286) (lf 12027664488512367419398) (lf 3195139) (lf 84022336846697872777953286)) (node (lf 12081004712) (lf 113813011087502) (lf 3424599) (lf 12081004712)) (node (lf 96218677297294) (lf 8120901657) (lf 1179664) (lf 96218677297294)))) (node (node (node (lf 11208302727) (lf 132504104607919) (lf 6241820701) (lf 105563585773596)) (node (lf 1187857) (lf 106115288719513) (lf 1657386792527724592) (lf 1187857)) (node (lf 14563877015) (lf 14564270279) (lf 3440927) (lf 14563877015)) (node (lf 3825606697) (lf 941365585509941392) (lf 3211625) (lf 3825606697))) (node (node (lf 5033287691) (lf 12081062034) (lf 843875) (lf 126455514972206)) (node (lf 5570453523) (lf 4362575917) (lf 8121131093) (lf 5570453523)) (node (lf 8117414155484147122316) (lf 113263389532298) (lf 3309875) (lf 8117414155484147122316)) (node (lf 11678351531) (lf 16443449557) (lf 3424627) (lf 11678351531))) (node (node (lf 918828892453732493) (lf 31339772796951) (lf 66528037642313) (lf 126456722931776)) (node (lf 1237015) (lf 1441187619047669808) (lf 1121530463204868280) (lf 1237015)) (node (lf 10537345169) (lf 12322848423588720623686) (lf 3342661) (lf 10537345169)) (node (lf 1433647) (lf 118761685827734) (lf 3359103) (lf 1433647))) (node (node (lf 113809185431691) (lf 35737953558581) (lf 199018852991018) (lf 113809185431691)) (node (lf 100615582834823) (lf 127008023060679) (lf 3326211) (lf 100615582834823)) (node (lf 56628540137479) (lf 7583965263) (lf 3211609) (lf 56628540137479)) (node (lf 35737416622097) (lf 136903762043081) (lf 126453501706256) (lf 35737416622097)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 14832803997) (lf 131951865233436)) (node (lf 114908697059465) (lf 136901614297241) (lf 132506789224625) (lf 114908697059465)) (node (lf 17044376608787) (lf 15638077641) (lf 3178789) (lf 17044376608787)) (node (lf 11879653543) (lf 5839151123) (lf 3391851) (lf 11879653543))) (node (node (lf 9597722763) (lf 7852204085) (lf 1612345848116068390) (lf 105565330604086)) (node (lf 12013723795) (lf 106115557073053) (lf 16443408564) (lf 12013723795)) (node (lf 10551960982613777399822) (lf 7315529805) (lf 3424567) (lf 10551960982613777399822)) (node (lf 4094009387) (lf 1761367) (lf 3408249) (lf 4094009387))) (node (node (lf 25839664226311) (lf 11437233557518980268054) (lf 13282196226605859799080) (lf 126457662455886)) (node (lf 47830836387863) (lf 106115490054320) (lf 208914994790492) (lf 47830836387863)) (node (lf 86871888822416) (lf 114912858300615) (lf 3440975) (lf 86871888822416)) (node (lf 11142112670088899641358) (lf 5973401673) (lf 3473791) (lf 11142112670088899641358))) (node (node (lf 113811198713999) (lf 66524279136281) (lf 7584194605) (lf 113811198713999)) (node (lf 118209782145171) (lf 127008023044231) (lf 3514795) (lf 118209782145171)) (node (lf 127005875314855) (lf 7583965257) (lf 3440993) (lf 127005875314855)) (node (lf 62126769446957) (lf 977398781112287384) (lf 86871619387416) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d60fd82050c69 0x18d42f581f90be1 0xddc21283568be3 0x19c618e82e88c6b) (w 0x19ce1b7831506d5 0x162233ac06103b9 0x176428a46778bb2 0x19e61f7860c8a2b)) (q (w 0x183a33dc5d90a91 0xdaa33ec66f07de 0x153233fc07f0712 0x19e4336454d8a02) (w 0x19e62e185c08cdb 0x170c2d4454b8a96 0x15fa2d4c4990b82 0x10cc2e0c5c10b86))) (q (q (w 0x10ca341c4c90d03 0x11342624685884e 0x1a2628a857a8d0f 0x175c274468b8282) (w 0x1a24342468d8a06 0x1a3e2ec85d68d13 0x10cc348c4e90af6 0x19ac1c185f68d27)) (q (w 0x18b41c185e88d2b 0x15542bc85228d2f 0x163a34cc2e102ce 0x1a6e220858f89fa) (w 0x16f2344c6890279 0x1a1c274868f8d1e 0x1a7e0d184708d3b 0xdb4350c3430ce1)))) (q (q (q (w 0x1a962ec85a48d47 0xe3417446a78bae 0x140428e43898712 0x76e0ba81da871b) (w 0x8141c185a90d0d 0x7e416b45a9889a 0x1aae2f084e88d53 0x147427485010bc5)) (q (w 0x14a42d685188a3b 0x1abe175836c8d5b 0x18f2358c3830865 0x23431246b38586) (w 0x1ad616282c70c66 0x18ca351c6a306dd 0xf8434946b7858a 0x126235cc64d0ca6))) (q (q (w 0xb5c21986bb8986 0x1af62a4857b0b4a 0x522299c5c90a65 0xd2425146bf820a) (w 0xc741eb46c1894e 0xbdc0c546c3862a 0x1a942c446c5804a 0x113421f84930b13)) (q (w 0xe1c17446c788fa 0x502364c3150606 0x128a365c2cb01ba 0x60c22346cd88c2) (w 0x173c2e8857c8d9f 0x140e28185cc8da3 0x1582369c5850b05 0x16142b145618b5a))))) (q (q (q (q (w 0x14fe27d853e8ac7 0x1b56095812d0011 0x13a236bc2f906cd 0x60c0f445dd8bba) (w 0x1b6e13a82608db3 0x9842a485d90a75 0x15be2e1856e8a77 0x16c22b6c5d90ad9)) (q (w 0x177a36ec4990a02 0x14a627485290b5a 0x140429646df83be 0x1b860da81ea8a03) (w 0x15ea371c18304e5 0x17442e746e58ada 0x146e27f851a8dcf 0x10c2374c3f909a9))) (q (q (w 0x7aa27fc4ff0b06 0x154417046eb811a 0x59c27c85248ddb 0x14961e8836e89f3) (w 0xf52377c4230c99 0x20c00446f1874e 0x1bd604081488de7 0xb7a37bc08d0291)) (q (w 0x17642ae46f9842e 0xd6c37ec57b0df7 0x13ec2c6843e8dff 0xd9c023808e89f7) (w 0x1b1c31b408f86da 0x189231bc63b0c72 0x1c0e3198701859a 0x134382c18303dd)))) (q (q (q (w 0x2141b6836b060a 0xb5433d85d68e0f 0x1c2615c867b89d2 0x352385c44d087d) (w 0x1ab40a040d5848e 0x129a356c2cd03be 0xe941ea470d8d92 0x128c18f846e8e1f)) (q (w 0x92411b4711894a 0x5e410881ec8e27 0x17862c285e08e2b 0x129a38bc51d0281) (w 0xe6238cc31d0646 0xdb41b7831d0686 0x13f627e85aa8e37 0xca61c584630651))) (q (q (w 0x16ae17282e70731 0xdb22cec5d90b39 0x5b4156471d85fa 0x170c2db471f82d2) (w 0x1c862ec85b28b6f 0x89a391c47b0945 0x1c842d24227834a 0x16d42e8853c8e4b)) (q (w 0x140e28185b28a7b 0x132a2d9c5c10869 0x1b9c2df47278b7a 0x1ca62e484ea8b7f) (w 0x1cae0b380010a3e 0x17ba0d8c1af0362 0x1cb6325862500fa 0x18ba397c3ef0991)))))) (q (q (q (q (q (w 0x17442da4731896a 0x12b439085bc8b6b 0x1cd619584728e67 0x2135c22d04d5) (w 0xc12275c4ed09d6 0xfbc21a44ed862a 0x169e37385a68e6f 0x12ba39cc02306d9)) (q (w 0x13b41b5473b896a 0x7140dc44ed86de 0x9ec13e86108e7b 0x1d0616082de8e7f) (w 0x5a40b587438446 0x1d1e1c582e88e8b 0x16cc397c27f0e5d 0x5d422045b387de))) (q (q (w 0x1d2e20e84de8e93 0x1d361c181fb0931 0x15723a7c44d0995 0x16b42d0455d8d4a) (w 0x71c0e681ea8b43 0x1a960cf81ea8b5b 0xea22cfc5d10b3d 0xa5416f47518766)) (q (w 0x1d561c5836c8ea7 0x222b4c5c90ad1 0x4bc00447578112 0x18e40fb85f88eb3) (w 0x1d760eb81f90eb7 0x13923adc5f10eb5 0x9fc32d475f88fa 0x22401081488cb7)))) (q (q (q (w 0x1d8e20681488ec3 0x16323b2c47d092d 0x684137458d8b86 0xbe41b747678316) (w 0x1dae021836a8ed3 0x1db6010802507b1 0xdaa3b7c3b505d1 0xbc41b34771811a)) (q (w 0x1dd60b6822a8ee7 0x128425281a708dd 0x1de617d83d88eef 0x134426c824d097d) (w 0x149629284108ef7 0x1df622584b309a1 0x134426a81a908d9 0x12642c4843e8eff))) (q (q (w 0x1e06046836e8b13 0x62a296c6dd0a59 0x1d9c13946dd8342 0x439485508ecf) (w 0xac013855185c2 0x44408980cb0192 0x1ca618b83008197 0x17b22d7c5850b5d)) (q (w 0x2aa318c63100c2 0x9ba1a7c347069e 0x1a3c2644783846a 0x1e1625a868f89d2) (w 0x44a3c3c691085d 0xb4a014c0290516 0xd3424647898572 0x1e3623e84728f17))))) (q (q (q (q (w 0x6600c831b0061 0x10ca18dc461094d 0x129a3c7c3c70dca 0x7443c547918896) (w 0x5ba3c9c4a70942 0x6140bd8009036a 0x128c24482e88f2b 0x1a0426547978e32)) (q (w 0xf62340c44d07de 0x1a940f7479985f2 0xdb400e808e8d4b 0x1dae025876a8f37) (w 0xd5a2c1c5af0b05 0x124a2d7c4330dfa 0xdd4219479d86ee 0x1e861f7842e8f3f))) (q (q (w 0xf1c27485e10ae5 0x17442be842e8bc3 0x176c27447a38b9e 0x1e9e20e87868f4b) (w 0x13a42e785d10bb5 0xb822e8c4df0b9f 0x9fc26545578aae 0x17642bd84308bb7)) (q (w 0x15ca2ebc4e90bae 0xb2c2f045738b0a 0x153c2a145d981da 0x13a412e85e30a87) (w 0xf4c01183d48bc3 0xdac00f83668f53 0x1ea418183d28f57 0x1eb61bb84308f53)))) (q (q (q (w 0x1ebe1b387ab0609 0x9b413780210315 0x1ece1c184308f63 0x13a23dac0ed0279) (w 0x30413746a78d4e 0x111c0d084d88f6f 0x5fc22347b988ce 0x137a3dec4670f77)) (q (w 0xc022d3c4930b4e 0x1efe2228447004a 0x112217ec2fd0891 0x134234fc4450d3e) (w 0x741b647c188c2 0x1f1614c82708f87 0xb823e3c1a308d9 0x43407745558aaa))) (q (q (w 0x1f2e2e084c48f93 0x10ec220819508bd 0x1bfe37f8432832b 0x18d212ec0ed04b9) (w 0xbe41e9463585da 0x1f3e23084a08f9b 0x4fa3e8c1710879 0xa6426a47d380c6)) (q (w 0x35605d80d48fab 0x1d5a3adc2cf0eb5 0x109c36547578106 0xca617983288d97) (w 0x1e3a3dac2cb0f69 0x10942d7478f8846 0x1a2621386888b5f 0x23ebc3830869))))))) (q (q (q (q (q (q (w 0x13dc00044f589ea 0x13be277800089ef 0x2278c4f10001 0x147c0b3400189e6) (w 0x147e290816689e7 0xb820b3c52302cd 0x178c27442e18aa6 0x13a62ef84e88a43)) (q (w 0x1432285c5c30a15 0x153c283450d8b0a 0x143e2a7850e8a0f 0x13ba291c5c90a4d) (w 0x172c28f44ef8b96 0xb862e582e08a3f 0x159a278c5bb09e1 0x168c00045278b46))) (q (q (w 0x13d62bc84f48003 0x144a2a7c5790aa9 0x151c29c45138a8e 0x15162a385448a73) (w 0x1ed227bc54709ed 0xc38345478856 0x155621585d88aa7 0x129a2b3c6ef0d71)) (q (w 0x12340e8816908de 0x16161a684a48af3 0x1a62187c30f0d31 0x1d9a2d1c45308aa) (w 0x15222ddc0050182 0x1a9c24b45c38d1a 0x172e19887ae8b93 0x128425381d10919)))) (q (q (q (w 0x177e15b84f88bb3 0xb5a2f1c6a70925 0x152c26546a78b86 0x147409e454b85ae) (w 0x172623e85c88d73 0x162a383c33106d5 0xa9c0b7458b8dce 0x11f426f47b58546)) (q (w 0x1f6e06b83d68fb3 0x223eec0e10789 0x12cc25547df803a 0x147c2cb845a8fc3) (w 0xf1c02c86ae8a3f 0x121c24286988d5f 0x1a6623e8492890f 0x16ea3f1c29909b1))) (q (q (w 0x67422d45bb818e 0xbdc23184448fcb 0x1fa617b84448fcf 0x1fae252831f0945) (w 0xf5a3f6c225094d 0xcec1ab47ef81f2 0x3427b47f1867a 0xd5e1ad8357006e)) (q (w 0x13223f9c345066d 0x1a4a3f2c4c50fca 0x2dc1d047f586ee 0x10ca3fbc4ad0956) (w 0xbac1eb47f986ee 0xd0419d84728ff7 0x1ff627c859a8677 0x1f623d1c7a309c5))))) (q (q (q (q (w 0x35408d47d9896a 0x112418c844681ab 0x1a2608e86888fff 0xf5a400c41d085d) (w 0x152416b42ff85fe 0x2016061826e9007 0x1762403c0df0e2d 0xba2404c2e308c6)) (q (w 0x134a20fc421083e 0xa6416f44218966 0x1b4636884e49017 0x111c22280250311) (w 0x9c41218236901b 0x4040c3880f84e6 0xbdc1fb83d69023 0x1a861d886a09027))) (q (q (w 0x3961cf80e50791 0xba240ac46905d1 0x111240bc3f707ea 0x11943f4481988ca) (w 0xbfe08382fe8fd3 0x206e22283170f7d 0xff61fe83fb05d1 0x1f0440ec3b90ef5)) (q (w 0xd1c338481f88c2 0x11a43bd4671876a 0xaa426c482185ca 0x9ae13a826a9047) (w 0x6ce27985230365 0x148e2ee85b70955 0x124a412c44b0889 0x160427e84df0efa)))) (q (q (q (w 0x12fa3bec57d0dce 0xa7426c4827849e 0x11b40b584be9053 0x1ee63dc880c9057) (w 0x1352416c31d1011 0xddc34c482f853e 0x20ce15a82d29063 0x62a41ac2f90889)) (q (w 0x1f7241bc46b08c2 0xa7c3dc47dd87c6 0x160c24b47b989b2 0x20ee25a84c49073) (w 0x10ba41ec4b509c5 0xb842ac45c18b82 0x7fc10184f8907f 0x11540b9843c83ff))) (q (q (w 0x2106076814088ab 0xb7c22581f10929 0xc641b3484389a6 0x211e1a284a0908b) (w 0x17623a3c3870e8d 0x2126174838b08d2 0x15e23b9c38b0ee5 0x211c2ec4345868a)) (q (w 0xd161a287768af3 0x10ca3bbc0f304dd 0x112c2ec484787c2 0xdac17583310876) (w 0xd94208484b86da 0x61c17e436587b2 0x1114191869e909b 0x1f2e3e584328d3f)))))) (q (q (q (q (q (w 0xb5a40cc2f31031 0x152421984cb0922 0x177434686d30cf2 0x160c24c44918d56) (w 0x9b2427c3830d62 0x11842224851845a 0x215615384d890a7 0x10ba42bc1f105bd)) (q (w 0x216620e86d18da2 0x134c42dc3b7097d 0x217e27e876490bb 0x20e435848618b02) (w 0x93c26948398706 0x219620e87a290c7 0x12de25c84b7090d 0x12e62be86e70fb1))) (q (q (w 0x116622c828b0995 0x115e1bf84570931 0x219e01080c10011 0x191a434c2fb07ad) (w 0x1bec1ad486b8512 0xbec205836e8df7 0xec4351486d8ef2 0x21be3bc82fb07ae)) (q (w 0x59a419c2831065 0x7aa438c1f303ea 0x2141b748738432 0x1a940c681ee90eb) (w 0x21e601281ee90ef 0x21ee0f6873d03dd 0x7b243ec1b903d1 0x2341b6487f8432)))) (q (q (q (w 0x220e2b687269103 0x100620082e50805 0x152a201c2c70d55 0x6322a5c1f9089a) (w 0x1e41b648858346 0x10c208488785f6 0xcd41b3836f0ce2 0x207640e84d09113)) (q (w 0x1dee3bd882b0efd 0x98226bc4b309ad 0x12cc13a84ab0a7a 0xf5a29ec4d109b2) (w 0x1892415c3d310ce 0x83c388488b884e 0x127c0f5488d82d2 0x139c29681de911f))) (q (q (w 0x22461a183968a5b 0x224e07e812f0291 0x2229dc53b05ad 0x8443d4895817e) (w 0x5a40dc48978006 0x21ec43b8899831a 0xf5a44dc8770092 0xc0a350c36d0d42)) (q (w 0xf641ea8303862e 0x1caa44fc3a7113b 0x109432548a1837e 0x22960c182709147) (w 0xe641d483470821 0x2a4223849f0b56 0xc54182818303da 0x2419a87810ee2))))) (q (q (q (q (w 0x52408280fb0202 0x229e44588a3011a 0x85c454c41f02c9 0xf4420883470732) (w 0x7b405486ef01ea 0x1dc418a808d0292 0x222c45183350f02 0x194c36386509157)) (q (w 0x1e2c40e84a30c9e 0x221420881b503c6 0xbe41e883cf10ee 0xdc4175808d0292) (w 0x5c419a87810ee2 0x222c45188ab0dde 0x224c00446c7914e 0x228c04686c70dde))) (q (q (w 0x2340a488971116 0x1e02363c8a31116 0x1bbc17d87790816 0x4c40978009112e) (w 0x222c451808d0d8e 0x63417c87808817 0x7b40f581a1009a 0x9ec29d46c7811a)) (q (w 0x11240d181888a77 0xec41eb4189888a 0x8da3bcc2fb0ef2 0x20761398271051e) (w 0x62244bc2f90891 0x4c43ac418985f2 0x68411b826e914f 0x22ae407818b02d6)))) (q (q (q (w 0x10d2456c8a71115 0x12aa21ac7650b06 0x7ec2f748af886e 0x50c43688ac9163) (w 0x217c2a041439116 0x5d41c184e704c2 0x17c41f82ee8a83 0x169c2968589090a)) (q (w 0x135426c84b30896 0xe0c1ed83ed07d2 0x5d42a08275086a 0xd4c1df86330706) (w 0x17c0fd863280bf 0x17ba02fc0d70816 0x7e429d443582aa 0x5d421a8649090b))) (q (q (w 0x102c02f863309ce 0x3d4302888b01ae 0xcd4004405f9116 0x17c20985250a5b) (w 0x50c0a4810301fa 0xd1c1cc405f9116 0xdbc1b582f10a77 0x121432481550a83)) (q (w 0x18ec19a81750a4a 0x102c27380090c22 0x3d407e80d7091e 0x222c0a181490206) (w 0x1504292458980be 0x3f424781550a5a 0x222c0a181490206 0x5d424286048a83)))))))) (q (q (q (q (q (q (q (w 0x16fc3a7448589ce 0x121430083ef0fb2 0x2419a85250826 0x16242a086490e7e) (w 0x3f407a810300be 0x102c445814901ae 0x50c35f863d0286 0x624327405f9116)) (q (w 0x524081840b0d7e 0x17e0a1888b00be 0xbe43b486a10f31 0xec41e586a2890b) (w 0x17e02f86508a83 0x1cdc13a84d50ca5 0x16442a186d304c2 0x193c21b84410b26))) (q (q (w 0x104c27386c90772 0x17c302837105d6 0x40c0c480f501ae 0xf3c445840b0d7e) (w 0x50c292836f06d6 0x50c44586bf0c7a 0x18cc0ba864e80bf 0x40c0c4805f0c7a)) (q (w 0x50c445840b0d7e 0x222c07e81030a5a 0x17e44581430292 0x3d6191831907ad) (w 0xc0a02fc05f1145 0x50e1ec83d5003e 0xc0e455801d101d 0x1122292c3db0ff5)))) (q (q (q (w 0x228a00fc01d003e 0x1626445805f0eae 0x7c40fd84a50ca1 0x11042c9850103be) (w 0x1cb41748437069a 0x16409c84e702ea 0x228c1a9888b00be 0xed4327840b0c66)) (q (w 0xbc4175814506ca 0xf5445183d906c6 0x17c0a38589074e 0x22a22c8c63d1116) (w 0x9c408c84050532 0xf541da82f10b22 0x5141d3836507b2 0x17c451807d028e))) (q (q (w 0xf5208cc5891116 0x4621d2c3a5076a 0x1cb208cc8a3112e 0x4e429586d30fae) (w 0xf541ed841306a6 0xd941d2870d0ca2 0x62c0d183d9033e 0x46400483a70f32)) (q (w 0x51c0a280890106 0x102c02f888b1146 0x17ac1c186368b13 0x1d6c328858903be) (w 0x134c16082df0c92 0x67c38684bf083e 0x8d40b481a10346 0xe9417582f10ece))))) (q (q (q (q (w 0xd941ec818f0316 0x5c400483a70f32 0x20c03e80890232 0x1640a281471146) (w 0x102c44584e700be 0x40407d800880bf 0x9b408088948233 0x16fc270418f84e2)) (q (w 0x17e02f86ee874b 0xdb217ac2f50ea9 0xe2e1c585d90632 0x1d02205c461088d) (w 0x62c0b58169033e 0x1626137826d0202 0xc122c8c0890e39 0x11f427045938632))) (q (q (w 0x176618b83048b7f 0x17ae032806f0bd1 0x17ac31380610be5 0x1806176835a8bd7) (w 0x157a31bc06f0e2d 0x82c0b744fb89f6 0xb24319455f8422 0x16e636985b88c77)) (q (w 0x7ac0f480430fbd 0x1b26165863c8d43 0x1bbe36481530c49 0x1b24312470d852e) (w 0x1cb639984c68e3b 0x11f422683a5098d 0x18941638648874b 0x2239bc70d0e67)))) (q (q (q (w 0xd242464741810e 0x19223a7c4a3094e 0x30c139470d8e1a 0x1d0604087408eab) (w 0x62a2e0c5c10991 0xc023abc01d011a 0x13fc2e343018ffe 0x171e35b870c89ff)) (q (w 0x10c42be86e71079 0xde427382b9083a 0x1ad40a447d78ca6 0x1f660a487368d6b) (w 0x185237fc3790dfd 0x1ec2f7814b0fae 0x171c35a864b0fb2 0x171e14f870d0e6e))) (q (q (w 0x18f235ac0870291 0x45438682c30b8e 0x171e359870c822b 0x1f5e1bc83830cc1) (w 0x229c2e3818103dd 0x4540a28737022a 0x1f6638686b70e6e 0x6043efc08703d9)) (q (w 0xa6c0b781c50d6e 0x1cdc38685c70522 0x1f6402487590fb2 0x20e208ac1150e6e) (w 0x17f22e3c4e703f6 0x1922386c62107de 0xe9c0a147378d6e 0x4140408009011a)))))) (q (q (q (q (q (w 0x11ba0a1c8a70d7e 0x139c37f40f581ea 0xf641ed82eb0dff 0x9cc06387d987aa) (w 0x192c08280590306 0x1afc03d85ef011a 0x1afc04080090286 0xcdc2084143914e)) (q (w 0x194c1f786fe866f 0x1fee302864b0bde 0x16406380090106 0x1d9c17c87fa907f) (w 0xf541eb82eb107e 0x1a0241fc059020a 0xd8c1ec485f8706 0x2425380c710db))) (q (q (w 0xc0a445c1050106 0x19444458093000e 0x1d9c07a864f10be 0x194c2f7810509ce) (w 0x1e6417587fa8ecf 0x116425b47fb87b2 0x15fc33c84c908b3 0x1c6432886b10b8e)) (q (w 0x1fec1d88405060e 0x18cc2f786530ece 0x55441f83db0c0a 0x1cdc14c829505ba) (w 0x229c35f80590286 0x41408a827509ce 0x12de00288108287 0xabc0c0824304e5)))) (q (q (q (w 0x1e5a157c1150e6e 0x1db441585c78762 0x194440e8003004a 0x5540b785ef10be) (w 0x3d4157828f05ba 0x14082827509ce 0x193c32981150c0a 0x1cda157c143096e)) (q (w 0xa540d281a10fbe 0x21ea157c143055e 0xa6439b8181010e 0x50e0a18003055e) (w 0x7b2157c6b30c91 0x50c3a082af05ba 0x1e5e003887a8ecf 0xf5444e84cf088d))) (q (q (w 0x1e5c04683a7000a 0x1db23b3c76701fa 0x6d400480210ec6 0xa8c449816f03d6) (w 0xabc16e8767054e 0xe9c3ec42a38286 0x2343a081470c96 0x5542f782a300b2)) (q (w 0x18f2151c143055e 0x50c15187678c76 0x7ac02c87d88547 0x1f6604081b88f2f) (w 0xc0dc47df8c76 0x7b23fdc1a1031a 0x45438f87fb0fbe 0x1caa3efc63d0c76))))) (q (q (q (q (w 0x32401384770906 0x4440148113065a 0x15ec287859d0196 0x35c1bc84330b0e) (w 0x12436381490c96 0x53c30a81b90066 0x6840c282ad0472 0x6b43ef87d903da)) (q (w 0x1c7c157827509ce 0xfbc0a1863d0c76 0x45430282a30ca6 0x3f41d38796804f) (w 0x7ac04687410c96 0x50c31e863b004e 0x115c22c872e804f 0x16042bf84fd0cf2))) (q (q (w 0x85c32886b11072 0xabc273802703e2 0xfbc0a1863d0c76 0x45430282a30ca6) (w 0x9e0a182af086a 0x16ca064c1030d69 0x32e20e8379096a 0x522081c18104e5)) (q (w 0x139c2e041438126 0xa8e17686fe8343 0xab600d802103d9 0x134c26a83230f8d) (w 0xb943e384d8865b 0x10d619684bf076e 0x65c11e833d061d 0x138426f84930382)))) (q (q (q (w 0xb9c1cb4197892a 0x115e2268494861f 0x22521c9c39305d1 0x9b413880850116) (w 0x11f42f1445983da 0xf8426c862e88ef 0xa64136448387b6 0x10dc34d84e88927)) (q (w 0x194c1f286048b67 0x1706012882a87cb 0x182a2f1c31f08e1 0x31c11b469b87de) (w 0x11b2363c2490d6b 0x19a238fc31f111e 0x9b234dc3e50d36 0x3fc00447418492))) (q (q (w 0x140e28184e08f2f 0x222c5c58b0879 0xf541378081018e 0x1f6608286bf0192) (w 0x8da3efc04503d1 0x1fee138826d017e 0x7b2408c0f90c51 0x68c0f647df8fbe)) (q (w 0x1c7c1b6481d834e 0xb8c1c5482b8b26 0x20fe235874e8717 0x1a6a445c2ed0f1d) (w 0x209a447c3db09b2 0x41c08148278772 0x1f4e21687d28207 0x2102072c42b01c9))))))) (q (q (q (q (q (q (w 0x109c201442b8856 0x109e0b4883e8807 0x152a2e5c2e30b95 0x10943fc454b858a) (w 0x1f7621187dc8ff3 0x1eb2215c2cb0855 0x1a9441547ad884a 0x13c428280729057)) (q (w 0x20fe0c0880e80e7 0x10dc21e48418e3a 0x9422188849127 0x12940ea816e9147) (w 0x216627388589153 0x22b62f383790c31 0x134459c1cb0371 0x7a43ef88b2916b))) (q (q (w 0x22e614782de916f 0x22ee14a828f02dd 0x10fa45ec2e30919 0x3ec3c148bf85da) (w 0xb7c122826e9183 0x1c42461c8bb02de 0x7ac0e585ad1016 0x23160f681830e2a)) (q (w 0x231e11b80050315 0x72c25283630891 0x2232464c18303d2 0x1b660ea81c70db2) (w 0x232e0c181790e21 0x11ba466c01b04e1 0x139c43248bd917a 0x233e0c1832c90cb)))) (q (q (q (w 0x9c2468c04d09d9 0x12435048d3919e 0x111c3ff847091ab 0x113444183c688e3) (w 0x222a441c4e705da 0x229c35f48d786ee 0x236e03f836c91b3 0x134a3fec7fd08b9)) (q (w 0x22417a48dd88c2 0x63c0c0800885eb 0x2386042800891bf 0x92413748e38116) (w 0xc0422448e589a6 0x1bdc07d88048603 0x522402c8df0232 0x16ac1ff48df81f6))) (q (q (w 0x23a6013826e91cf 0x5ba475c47b10b1 0xaf415f826d02f2 0x13fc26548ed85b2) (w 0x4dc22583710826 0x22dc0e484a3094a 0x9d445d826703d2 0x23b440586f90ca6)) (q (w 0x2fc05e821709ce 0x3fc32683e30172 0x193a0e4c0f10c0a 0x7b432581831116) (w 0x13fe1b880a3071e 0x99c37c82b110b1 0x222e10b84a508f6 0x22da476c2b10df1))))) (q (q (q (q (w 0x57c27f84a51116 0x85c1f181c90c2a 0x35c07f86050c9a 0x220e4c71d01e2) (w 0x85c15682670fbe 0x15ec17686fa89ff 0x107407c84310c9a 0x193c30a84e702be)) (q (w 0x28c04281830c96 0x2402c81e906e2 0x23140e382bf1152 0x85c156816d02d2) (w 0x1bee0e484ff0df2 0x1f52445c3270061 0xe4423782e907ea 0x1d3c44580ab063e))) (q (q (w 0x57c03a81eb0082 0x60c0bc82ad0212 0x23aa237c2170fbe 0x135432988cb07c2) (w 0x11bc07c81170c9a 0x5bc12782bd0c2a 0xab400487df02f2 0x13fc37c82b1042e)) (q (w 0x72638e86fb0392 0x230a237c38f02bd 0x1c740bc81c9042e 0xbb43a3864a89ff) (w 0x1f541fd83f90c9a 0x1b9c21f84e30966 0x10c42bd857d0cee 0x193c0b884e7083a)))) (q (q (q (w 0x112c0af83710306 0x22a425186150146 0x231436c81d5057e 0x1be415884ff02da) (w 0xfee38e8179042e 0x129c33b844b1125 0x1a0c26483710b7a 0x181432983ef096a)) (q (w 0xfec13a81150532 0x139c0b881830c9e 0x22321fdc71d042e 0x85c45d88c90396) (w 0x85c0f681e904e2 0x1c741fd8270887f 0x1442044e38392 0x72c25280a30122))) (q (q (w 0x72421f84e31176 0x1f7c0f681e90e3a 0xfec3e2821707f6 0x1d4a0e4c1c90e3a) (w 0x3e413743fb8446 0x138e40885fe887f 0x13fe1f7841d0341 0x13820e4c1c90e05)) (q (w 0x162e23e84370b16 0x12fa36cc18308e1 0x1c9424a46fb8766 0x1c9621b844d095a) (w 0x21120dfc1bf0365 0x131a3a9c46d063e 0x941b647c5889a 0x48408f84f69023)))))) (q (q (q (q (q (w 0x36e06d84f6823f 0x10ba090c4e70f65 0x8c13847b38972 0x21161e781089083) (w 0x1dba273c4e70f41 0x1dbe1ea83d9062e 0x2332081c1030f2d 0xc7426c4797803a)) (q (w 0x11342c5431f863e 0x7ec2f4458b896a 0x222e45e874e8f43 0x9b2454c0ff04dd) (w 0x1341b548bb8306 0x173c41e48bd808a 0x10dc226843c8b9f 0x217642e87e2907b))) (q (q (w 0x1362313c2ed0c4d 0x230e269885b90b6 0x12b2462c1051149 0x118440645038a06) (w 0x3b406e860a901b 0x23261f786528c17 0xc2e048cb8c0a 0x189406f864c8b83)) (q (w 0x37c32148cd8c0a 0x129a305c60b0c06 0x3b41304643871e 0x152e144854a91d7) (w 0x59a477c1f905a9 0x2152478c193047e 0x1bc356485588ce 0x23d6163862491e7)))) (q (q (q (w 0x27e190809f005d 0x17c63ae85f10cb1 0x21ca353c27d0d4d 0x10542a7475d80f6) (w 0x23e614482d291ef 0x155a2efc2b50bbd 0x138247dc419082a 0xfac3cf48fd8bbe)) (q (w 0x23de20c88f68f3f 0xbf247fc0f704e1 0x207423842fd830a 0x168423a481d888e) (w 0x240e04281ea9203 0x219a2dcc5b90959 0xcd41b54867866a 0x1dda483c077120b))) (q (q (w 0x35c38b4777822a 0x1b340e5874e9213 0x1c8e22587229217 0x186c20e83790bad) (w 0xe0c20e85d6921b 0x3a4275490f80be 0x91412186f89223 0xc9c19084a69227)) (q (w 0x19cc29d836a8643 0x1f4e28e87d28a77 0x117a48ac3830bad 0x117e21e8441061a) (w 0x129438c834d05d1 0x1c661128642869b 0x77a488c0e31221 0x182c314491783e2))))) (q (q (q (q (w 0xd361da834c9233 0xfce170857707e5 0x129425384891029 0xe4e1c883928aef) (w 0x23dc2cc48158aee 0x1f7c15688949237 0xab60c188a504da 0x247619682490869)) (q (w 0x21f248fc3710d25 0x3c4004487d8fbe 0x6a60d487ba9243 0x13e43ddc59b08bd) (w 0x914125826c9247 0x249e0bc87fa924b 0x10c41f083790cc5 0x14440914929885e))) (q (q (w 0x80416b451189e2 0x1442495c2790403 0x1b32496c06900da 0x17ea0e6c1d5039a) (w 0x24a6494842f07c2 0x107431088ad108d 0xc9c01748479252 0x17cc1bb85f8864f)) (q (w 0xf8433745f38fae 0x1f5e218842f0706 0x12e620e84b90241 0xffa494c0630e2d) (w 0x135426983b50646 0x1cfc4358602925f 0x1cfc32d860690d7 0x182c07085fe8cb7)))) (q (q (q (w 0x7e433d45ff877e 0x24c60ba86de8e7f 0x1e723f9c04d0fe5 0xe5a2c1c7ad0b06) (w 0x105c2ab479d868e 0x5fc3fd44178836 0x5c413a82708837 0x10fa499c1df05ae)) (q (w 0x136249ac275045a 0x170c354493788c2 0x24e62ef88fa8b87 0x1a9a49dc1a30ff5) (w 0xe742a8493d83f2 0x24fe0ea84a2873b 0x224a0e2c1c502dd 0x56430a494182ea))) (q (q (w 0x243648685f49287 0x193c32887c50ca5 0x1e863d0862c8f8b 0x35607c80d5087d) (w 0x25160b5816d0451 0x251e325806f0c49 0x57a458c8b10ca1 0x198a4a4c2df044a)) (q (w 0x17924a5c60907de 0x252c1bc85fb07de 0x18824a6c42f0862 0x107430c494f883a) (w 0x254e20e861e92a3 0x19f24aac46f0949 0x10bc218894b06ee 0x256649287fa92af))))))))) (q (q (q (q (q (q (q (q (w 0x177438b856f0d5d 0x116a357c69306e2 0xa421983111236 0x19e4285857b098a) (w 0x1840a085170a2a 0x37c38086ae8053 0x37c38086370c96 0x1c0431b864a81bf)) (q (w 0x37e1f180de8a17 0x9c41ec80251139 0x199c34d87f48a2f 0x8840af46af8cba) (w 0x5a40b582c105be 0x134c1fb846c8443 0x4da48dc2990faa 0x256e15f82df039e))) (q (q (w 0x86c05581d305bd 0x1ab415f885683a7 0x1112356c5eb02be 0xb7a266c3d3099a) (w 0x1b0242bc21d127e 0x101417483d70886 0x88249fc7e7043a 0x22c40ef422182b6)) (q (w 0x257615e816e9163 0x1a2a4afc69f07ad 0x23cc325468b80b2 0x57c15e88b891e7) (w 0x1f8a4b0c16d0452 0x258e2308853079e 0x75c4b086ad02dd 0x10441b886888d5b)))) (q (q (q (w 0x1a2c217468986a2 0x1543448413069e 0xf6c1e688170666 0x122c45c824f0faa) (w 0x1942199c0d702da 0x50428c84fd1062 0x2174225864b00de 0x1ab447981f10666)) (q (w 0x1fa401889630012 0x1ec4380864d1152 0x840b8829903ae 0x2222199c0d70926) (w 0x12fc00487d5079a 0x8404789610b56 0xcd403b8768869f 0x258c17c834f0012))) (q (q (w 0x84199864d1152 0x4340eb84930f62 0x1c5a199c29901be 0x14662fa834f80c2) (w 0x1a2621983790bdd 0x50428a857b0c96 0x89424f808f0bd6 0x41c1e784491236)) (q (w 0x1f5426983db0c9a 0x8dc12282491016 0xa6419980bf04d2 0x35c06f870103ae) (w 0x43431b894a8667 0x1ab606b850a8d17 0x17d425a80290f0d 0xa608686690d36))))) (q (q (q (q (w 0x25543f4c2bf12b9 0x23c24f849b05be 0x75c01482f9106a 0x35c06f810d0e02) (w 0x126e24784390042 0x754246833106cd 0x1c6425282df0886 0x1ab424d838f044a)) (q (w 0x102436b449b8666 0x20d434f83d30bc6 0x126c356864d05f2 0x37c0eb826d0f62) (w 0x225c014449b8666 0x1e142fd40298872 0x17ea356c14100c2 0x1ab21a7c3ef069e))) (q (q (w 0x35c38088c90a3a 0xda400c80aa8a3b 0x1dc029869306e2 0x5bc10d8009066a) (w 0x41c28588cb0e02 0xa3c28e864d01fe 0x37c086849b04ea 0x254a029c33301ae)) (q (w 0x86e4a8843306ee 0x15ec325868b0d11 0x1c042f581410a2a 0x4b4208449b81ae) (w 0xf4400483450a3b 0x104c1b8808f05e2 0xd3c05f842f0866 0xa428c81070d22)))) (q (q (q (w 0x123c4a482250936 0x37c086870103ae 0x249445c826501ae 0xa605f823704d2) (w 0x41c00489050a15 0x258432680a90142 0x8dc49288b90052 0xccc02980bf04d2)) (q (w 0x37c08681d701ae 0x24bc1dc84be8053 0x2ec063895b07b2 0x5bc11b84430186) (w 0x24744b0815f10ba 0x14e14c827104de 0x23e14c88e510b9 0x127c3cd85eb0dbd))) (q (q (w 0x91440581f1044a 0x20dc0028025046e 0x2860b8870103ae 0x122c40580a906a1) (w 0x2402a816d048a 0x10242038817046e 0x9bc1ec83d7018e 0x61c221864d0532)) (q (w 0x23c050891d00a6 0x75c14c826f04e2 0x22e40f886de80a7 0x5c41378701048a) (w 0x5ba02ac5eb04e2 0x62c1ec844310ae 0x8dc3268005074e 0x9bc06f81d700aa)))))) (q (q (q (q (q (w 0x20d202ac02904e2 0x2419a86d7093e 0xc0c4374265830e 0x22e432682650316) (w 0x9960eb8245046a 0x141d387990315 0x75c13282370c9a 0x128a199c26f04e2)) (q (w 0x7540c583d90886 0x19341608005018e 0x56c16f8245046e 0x9c41998055044a) (w 0x37c01481d704de 0xf5c1d8874680ab 0x8963cc82f90f36 0xcce334869b0f09))) (q (q (w 0x104219bc897066d 0x227407a84a706be 0xb9c0b7821d066e 0xf5418b8405076a) (w 0x1c06180c707b2 0xc5e4078273000a 0xe5c1ec8443094d 0x87449f82e70746)) (q (w 0x4340eb822502de 0x247c3f642258fce 0xf641ea844307b6 0x1c040b7893f0746) (w 0xa3c18b8225021a 0x171c1eb4225821a 0x5bc012876d043a 0xc5c112818b01ea)))) (q (q (q (w 0x15413a828f0666 0xa4029870103ae 0x74a02ac10d01be 0x1014173816f072a) (w 0xf641ea80190d8a 0x8dc00380c7012a 0x251c0ef401984de 0x86c21740958e02)) (q (w 0x7c404a852b0da6 0x9bc12282df02b6 0x2560eb828f12c2 0x74e2178785129d) (w 0x15446485f30d25 0x43406f802900a6 0x232404a421b8e02 0x9c40b881870032))) (q (q (w 0x14c02a81d70d5e 0x1c0408680df0052 0x74c1f7894e8033 0x9d40ad869112ae) (w 0xa402987010032 0x86c02a810d01be 0x25617c895e8033 0x14c02a864d0032)) (q (w 0x6608680df0052 0x9bc1388961118d 0x9d43c286528437 0x14c38088c90436) (w 0x15408680df0052 0x187210dc01903ae 0x194420e84b50d0e 0x194c21785dd0cf2))))) (q (q (q (q (w 0xf5c1ed815b0d22 0x75c138818b004a 0x1a4446581d2843b 0x86c10e827502b6) (w 0x14c02a864d0032 0x37c08687010052 0x1f3443386d68033 0xbe441a869f0bc6)) (q (w 0x2044455402988e2 0x106a029c80f0606 0x247c253405582d6 0x1c043fd81a301bf) (w 0x6414a822302d6 0x17bc35886508437 0x1c0411086ab0da6 0x6414a821b021a))) (q (q (w 0x22ac2dd83d48437 0x17ec030871701ae 0x5f40d1888f0fc6 0x1540b581d70ff6) (w 0x1c0411083db052a 0x6410d83ef052a 0x245c16f4019821a 0x17e425a86868437)) (q (w 0x15210ec5fb0d2a 0xbe41eb4221852a 0xcce3468726844b 0x217c2f74337889a) (w 0xd3e329864f0ca2 0x210a00cc0190c49 0x137c3af84b30562 0x16042be84fd0dce)))) (q (q (q (w 0xe5641c85ee86a3 0x101601183cf0e51 0x1852203c0190c09 0x56420dc787083a) (w 0x11c600c87010c0a 0x1f8a24dc0f10f05 0xe8c06a44df88c2 0xbfc3f383d5005e)) (q (w 0xf84326450b81f2 0x142c295c6530a33 0x154203815d02b2 0x142e23883db09be) (w 0x171e4a2824f1015 0x19bc4a789150bf5 0xbc123811a8d0f 0x17ac4844247846e))) (q (q (w 0x16ac017879b0236 0x12fc0c384430776 0x13540eb85c70ff6 0x215430287e308ca) (w 0x64285847107b6 0x64302815d0e02 0xbdc063824688cb 0x10fc17f83d707aa)) (q (w 0x18141f0864d01f2 0x91e02a83db0ca6 0x91c285c15d0c09 0x91e00c847108ca) (w 0x1d32232c4350ff5 0x31c4554471889a 0xf5c1ea8271004a 0x62a2f5c0f9087e))))))) (q (q (q (q (q (q (w 0x231c3fd4689804a 0x11f422b468b8f62 0x56420346918bf2 0x169403086908d2b) (w 0x1f8c329868d0e2e 0x193c13880d7022e 0x7c411181a7033e 0x5ac0b482c105be)) (q (w 0x19ac25a85be834f 0x8a405082708447 0x1f5426988b9022e 0x1a2c124816d048a) (w 0x1c040eb81a70f62 0x28634a8407048e 0x106c1ed85eb0a55 0x91c38081d70142))) (q (q (w 0x101c0ae8695080e 0x69e1c187648143 0x1812050c0a10c49 0x6600c80a1052e) (w 0x17ba050c15d0bf5 0x7ec427422982ba 0x101e4a98786848f 0x19722dfc47d0ba1)) (q (w 0x1a342bd8847121a 0x8741c189528bd7 0x1a342de87870d26 0x199c487861a843b) (w 0x130410e83e10bea 0x1a460a780188cbb 0xffa34ac1690e85 0x20b404783b7079e)))) (q (q (q (w 0x137c23088dd10a6 0x14b4379836a811f 0xcc619882e889bf 0x2ec06383bd0822) (w 0x3ec460826f097a 0xdc420984df025e 0x17ac34987870652 0x12dc016869b0802)) (q (w 0x23c00c8221029e 0x1404122821a805b 0x1c2c382370437 0x1640eb8093129a) (w 0x9941d382368653 0x8861df82210f32 0x1c11b821b0a41 0x52402c82210126))) (q (q (w 0x9bc1388171114e 0x12dc0eb802d020a 0x35c087402d8032 0x27402c81350292) (w 0xac1c088a70136 0xb7c2cd81f10fca 0x141c287867909f2 0xa2c14282b10576)) (q (w 0x13fc43285870afe 0x232c20e84b509ce 0x18142f786150ca6 0x12dc0a7808f005a) (w 0xae24780190872 0x137a016c41d1159 0x1a4a029c0530202 0x1d8a047c787005a))))) (q (q (q (q (w 0x26e08285170606 0x193432580650545 0x26c04785ef0c9e 0x134c1ed849f00a6) (w 0xb7c12488c10faa 0x16243a2868b048a 0x26e00c81d7029e 0x253404ec41d0e19)) (q (w 0x23e346857b011e 0xdc42eb809d0d25 0x139a029c08f00a6 0x10dc20e84b50b72) (w 0x181432786150ca6 0x1a2c460809b00a6 0x53c2c48745045a 0xae015801903ae))) (q (q (w 0x14e2f383830c3d 0x26e30283e30c99 0x14e34987a700a5 0x2762fe83e30c35) (w 0x16244a2824505bd 0x11c42f2410f88ca 0x19b433e84fd07de 0x4d610e84e90d0e)) (q (w 0x171c269410f821e 0x12e4329421b90ba 0x13f424c844b0436 0xe0c0fd81210b02) (w 0x17bc30a8651083a 0x91c30f421d83ae 0x26a110c7a70bce 0x12fc22183b3099a)))) (q (q (q (w 0xf6c26a85c70ff6 0x75c10d844b0442 0x86e0158691043a 0x5c417c832911b1) (w 0x414137827107ae 0xf6c386869b083a 0x6425b821b00a6 0x43c0158691043a)) (q (w 0x75c0158691043a 0x11f442c402b8032 0x86e25a869c821f 0x54c00c81550055) (w 0xd3c302402b8032 0xdc43c884ca843b 0x1e1c34985bd129e 0x12d427f42218d1a))) (q (q (w 0x8de30286530c2a 0x8dc16e869b0441 0xa5c14c8019029e 0x24a122c02b04ea) (w 0x1dbc3cc8411008e 0x5ba023c2e70746 0x229c0a48047127e 0x91408284b7062e)) (q (w 0xa6414b828f03ae 0x11e00c802b052a 0x8dc02388cb00a5 0xa5c14c8019029e) (w 0x1702023c02b04ea 0x1b743b687570a82 0xa3c0eb8317011e 0x11c1228105052a)))))) (q (q (q (q (q (w 0x640a78275046e 0x4d401582970532 0x640a78237008e 0xac14c829704ea) (w 0x52200cc01902aa 0x5404f402b8106 0x11e08288e8802b 0x17fa029c1d70be1)) (q (w 0x10a4300408f84a6 0x27e14988e48127 0x24aa09ac4250f3d 0xb2449842458586) (w 0x996164893c848f 0x18da142c2c30d4d 0x108c3eb428b885a 0xaee21687d28547))) (q (q (w 0x1aa2194c2cb11d5 0xb2c12e434f858a 0x87e10f881484bb 0x24a145c2cd0515) (w 0xb9418742cd86f2 0xc3e0e5816e85cb 0x213a1cac3950ca1 0xa5449d43b3889a)) (q (w 0x145a07ac0f502d6 0x59a1dec26f0d6a 0x189c315440188fe 0x1096176864a8847) (w 0x18ca214c3b10821 0xa5400c816b124e 0x5c44288502885b 0x162c25a847d086e)))) (q (q (q (w 0xa8c1c1886088ff 0xa8e334866f0bf6 0x7c41ca847d0ca1 0x12e610a869b072b) (w 0xe5616f82150729 0x113420e83830b4d 0x199430d85f508fa 0xe541f084b50cce)) (q (w 0x18cc0ac82df042a 0x6431982df0972 0x20e40ac83e4872b 0x17ec151847d129e) (w 0x8541ca86690cde 0x6431982df03e2 0x87613a821c8547 0xe5614b8275046d))) (q (q (w 0xe54346857b03a5 0x1a6c13a821d02b6 0x10b436c82a3052e 0x17ba0e9c0190c66) (w 0x1464328864f0766 0x18541f0810e843b 0x101a087c64d0ca2 0x1734111869b0436)) (q (w 0x1972111c10f0d1a 0x1fa4087822302ba 0x2841f2410f8562 0x1a3436988590242) (w 0x188427285cd0baa 0x19bc23e87e9129e 0x286158810f0cd2 0x284087c18312b1))))) (q (q (q (q (w 0xb6421680190c66 0x1be431940a183a6 0x8dc1104121852e 0x37a0e9c69b029e) (w 0x18ba06fc3330896 0x37c3348611100e 0x7ac02c81d30392 0xa3c388816f0396)) (q (w 0x18cc37c821704ea 0x284090869b07f6 0xd8c18040df8032 0x72c00f84a50892) (w 0xa3c0f481ed02de 0x18cc37c8183042e 0x28400c83fb01be 0x486445871081bf))) (q (q (w 0x1b420e9c8590c29 0x12d42704221929e 0x11ec0e9868d0b9a 0xac4388847b0442) (w 0xb643a2869b05b6 0x5ba0e9c0a101be 0x74c15e82bf124e 0xb6400c8633021e)) (q (w 0xc8401741d381be 0x1c440ea81208443 0x74c0ac82238e8a 0xb6416d8633021e) (w 0x286050801901be 0x37e10b82230df1 0x1d3c09081a310f9 0x19dc3e8826c821f)))) (q (q (q (w 0x125439285a5045a 0x113425a843708fa 0x88e00c863283a7 0x193a136c2eb0fb5) (w 0xbba0e9c65103a6 0x7c40e942a38ab6 0x11fc32741d38ca6 0xb7c32982b10ca2)) (q (w 0x9c38141d383a6 0x113425a84c685b3 0x1a342de864f0ca2 0x74c13a80a105b2) (w 0x64401e81b285b3 0x10f4239847508ae 0x8ec33b859d09fa 0x1f1439685bd0b8a))) (q (q (w 0x11f421b83a50376 0x193c0b784b5089a 0xa5416c81d70ca2 0x194c0e98275051e) (w 0xfbc1c187ca8323 0x18142f784b5089a 0x5ac49341bb8c9e 0xafc10582de83a7)) (q (w 0x65e24381968477 0x225c04a81a30051 0x8441564029906a 0x88c36c8095852a) (w 0xa5434a41918322 0x12445941a382d6 0xe5c37b808d03d6 0x3d425386c10d86)))))))) (q (q (q (q (q (q (q (w 0xafe10b810502aa 0x57c07a80a3094d 0x72c14b826703d6 0xafc08780df116e) (w 0x88c10b81a30e22 0x21b206fc1910142 0x1b0c17483970746 0x7ac13380f5094e)) (q (w 0x8ec0e58489116e 0x3d610b810f111a 0x3d2087c29503a5 0x88c05080df02b6) (w 0x41418b40df8322 0x28c44b801f0122 0xa3c14b830f094a 0x7b43ef8095055a))) (q (q (w 0x85c06f818303d2 0x7e05081910446 0x21ea04ac1711125 0x10743d940a182e2) (w 0x194410d864e81bf 0x6460bc87de81eb 0x24a0d1c0ff0de1 0x86c32c422386ee)) (q (w 0x86c306428f8cae 0x1e1414782890c1e 0x37c0a686148437 0x232c16381bb0c4a) (w 0x37e00f86490ca2 0x7c06f88cb0435 0x177c438867a81bf 0x114c3c388fb11ee)))) (q (q (q (w 0x7c39b80f48377 0x131c0b8826a8437 0x113438584b5095e 0x121c24a426b8cae) (w 0xd3c26182870506 0xf9c34685a50a92 0x16f413581f907d6 0x16343d285b50d1a)) (q (w 0xbac1cd86510bba 0x193407c83d707aa 0x18cc10d83db07c2 0x86e06f801f0e6e) (w 0x87445383db0fb1 0x5442f782050b52 0x193c16384b50c4a 0x87608a86490ca2))) (q (q (w 0x7c06f821b01ea 0x1f1449a84ae81eb 0xf6c1ea839b096a 0x16f41f0864d01f2) (w 0x9ae3d285b50d1a 0x9ce13980c7101d 0x3d406f821d04d5 0x59206fc21b003e)) (q (w 0xf5432640f580f6 0x232a10dc3db07c2 0x1ae4271421d81f2 0x20435f426b81ae) (w 0x37e06f8652851f 0x21ca02bc38700ad 0xa1c0dd429580ea 0x12d43c28833098a))))) (q (q (q (q (w 0x1a342a485dd0cf2 0xa5e10e88aa8377 0x642100c2870401 0xb440d041918426) (w 0xf140dd86648343 0xafe25a87a28377 0xa2447c84db0d1d 0x181434685490f0e)) (q (w 0x22bc32742d181f2 0x16dc18bc4b505b3 0xb440dd43218bba 0xe6c2dd88ab01ae) (w 0x1aac2b986330822 0x20ea0ddc7870826 0xdc40dd85790896 0x16f406f86490d26))) (q (q (w 0x6ee00f87370d1a 0xf8432681a3052d 0xafa0ddc1bb07b6 0x10920d0c4b50342) (w 0x112c2c9843b1102 0x104402385790c9a 0x12ac256839b045a 0x16f41b886770e42)) (q (w 0x181414484c90d06 0x104c20e86150296 0x189425a81a1086e 0x68632482c70c9e) (w 0x128447d847b11f9 0x1314143844b0622 0xdc42e684b50f0a 0x1a4c3c3868d0b7a)))) (q (q (q (w 0xa5e06387b6845b 0x6ec0d0822d0c91 0x86a0d0c01f01be 0x193418b839b043a) (w 0x10dc327421d87c2 0x17742db821c845b 0x68c004828f11ea 0x6841f0864d07b6)) (q (w 0x68600f81bb0c92 0xd9a0ddc5bb1155 0x107430b421d8e8e 0x4b4399841a85a3) (w 0x1d6439943178262 0x24095841a8667 0xc82095c3170666 0x474135821b0736))) (q (q (w 0x7c39983e107de 0x19340d180090262 0x7c09583db07c2 0x10c276412b8342) (w 0xe7c1ce404b8096 0x9ae1c789068343 0xc5e3b6840d0d7d 0x5ba015c1310055)) (q (w 0x4da190c55f0dc2 0xa7c06a40d381a6 0x4de07f889e81ab 0x152199c1e5009d) (w 0x23c48c40558352 0x6a6230881a811f 0x1184223819f084d 0x8142f7419f901a)))))) (q (q (q (q (q (w 0xe760448148872b 0x8aa1d2c65b0c7d 0x22dc25243b3839e 0xe560a6839487f7) (w 0x17c0ba852903c1 0xd1e1a3858483c3 0x10fa203c46b1051 0x17c2eb441b853e)) (q (w 0x10b602f8786884b 0x19ea217c05f085d 0xb14477443f80be 0x17dc0ba85ec88af) (w 0x81e298820688ff 0x1912243c05f0b85 0x1dfa244c66b02ea 0x3d40a443b98772))) (q (q (w 0x4f602f813c81eb 0xf0a0a0c05f0281 0x17c21943c380be 0x4fe02f813e8867) (w 0x10c2250c05f0d61 0x17c1e3443180be 0xf2602f83c8878f 0x1af21e2c05f0789)) (q (w 0x17c1ac44ab80be 0xd6e02f835a86b3 0x1c5a1aec05f06b9 0x17c38444af80be) (w 0x12f602f87848973 0x1782264c05f0d01 0x17c34644cb80be 0x136e02f8520899b)))) (q (q (q (w 0x1e9226fc05f0bb9 0x17c35544e380be 0x13a602f84e889cf 0x1ae21abc05f06ad) (w 0x17c3f844ff80be 0x143e02f88388a07 0x11da28bc05f0d25 0x17c2d9447780be)) (q (w 0x148602f85228a33 0x1742291c05f0d39 0x17c2e7452980be 0x156e02f884e8a63) (w 0x1722142c05f0509 0x17c123458580be 0x162602f8928848f 0x1cfa132c05f04c9))) (q (q (w 0x17c00c458b80be 0xcde02f83368033 0x20022c9c05f0b7d 0x17c3d345a780be) (w 0x7e02f801e8b53 0x4aa15fc05f057d 0x17c06f412b80be 0x16ce02f87f481bf)) (q (w 0x216a02fc05f0921 0xf1a248c8dd08c2 0x23c31145b58ae6 0x94420408f8c16) (w 0x740c645b986da 0x16fe0318140831b 0x1bea136c26d06b5 0x17063e08937049a))))) (q (q (q (q (w 0xfa61f483ed0aad 0x18ca155c24d0555 0xb4c13a81f1055a 0x135222bc2d508ae) (w 0x22a22e1c2930e82 0x3fc38745c5846a 0x10c41a084968b8f 0xd061bd857b0b4a)) (q (w 0xd6a1bdc10710d1 0x2a411545c980de 0x296052822a8b9f 0x74a2e8c3cf09b1) (w 0x1d0446e45d5834a 0x1c08445d78526 0x2d42a845dd8006 0x64c45040b58756))) (q (q (w 0x77405880390026 0x14040a0813f03be 0x1e62009c23d071a 0x74418d40b1874e) (w 0x16ec44e41d18f9e 0x6743fe41dd800a 0xb5c00982d48757 0x2bc09e40138a9a)) (q (w 0x24ca057c0d90222 0x7a2ddc54d0a02 0x1b9c27145e18fc6 0x17ae00388d48bcf) (w 0x162a2f8c54d09b5 0xc94018458b858a 0x10cc37e835a8063 0x7ec33a432586ee)))) (q (q (q (w 0xd6a2fec1390e02 0x15c02745ff8aba 0xdc43c7405786d6 0x15741ac460185d6) (w 0x169c37283c686b3 0x60c224455d87c6 0xc04288d08c17 0xe92307c1b70372)) (q (w 0x11843df43a590d6 0x185e26688028c23 0x18f230fc061027d 0xb4a310c64f048e) (w 0xc5422245f18be2 0x13f427443158f7e 0x185c27e86ba8c4f 0x15cc1e4463789d2))) (q (q (w 0x179e2f384e08caf 0x1bc273851b027d 0x5e43ef80908cb7 0xe3c25240918e2a) (w 0x92e12588628cbb 0x1362332c3db0ef9 0x13a2155c4d10556 0x11f42f346678b42)) (q (w 0x7ac0c681e88bcf 0x19a61c18430831b 0x147a0d3c205034d 0x3a408f451f8336) (w 0x48a08fc13f0282 0xf7c2ab41238166 0x1074212466b87ba 0x16d62da84e68cdb))))))) (q (q (q (q (q (q (w 0x904395467585da 0x4440cc800b0382 0x50408982d7015e 0x2be25a85288017) (w 0x138a005c00b05a5 0x199c23c41118e66 0x194c13e86488227 0x1dac024871e8333)) (q (w 0x183c41541c1811a 0x201400181c10d7e 0x5b40b5808d0526 0x90618e83988383) (w 0xc7623e8351085d 0x5ac1a8c32308d9 0x125a236c46509a6 0x232c3fc435986b2))) (q (q (w 0x14a607b892088f3 0xd32264c3770991 0x64319434d8ce2 0x19ee1bb85848ccf) (w 0x1d9233ec3e30bc9 0xb14324468183f2 0x17dc33a85f48d07 0x1a1e34184e68beb)) (q (w 0x18e43ad8683087d 0xf3c18246398cb2 0x192c46b864c8d1b 0xc441d5468f8ca2) (w 0x1576070855c8d23 0x96422584d9046d 0x1bdc220843b079e 0x19dc327889b086e)))) (q (q (q (w 0x15ec01382f905f6 0x10742ae84310c9a 0xbac12981530c0a 0x18543b883710f02) (w 0x2341618649029e 0x103c3b042378c4a 0x157619a82598012 0x1cf2349c0210011)) (q (w 0x2342ae81ef009a 0x1cbc26c86528abb 0x15fc225871b0cf2 0x1e3c219855b05d6) (w 0x944326809b0966 0x35c05f80fd0172 0xb6c302812f0dee 0x15741c1815305ba))) (q (q (w 0x1944046855f03e2 0x192410a85ef042e 0x1a4c43d40b98586 0x9640f64251866a) (w 0x23405c81eb009a 0x194445184a684b3 0xb6e1b8838306da 0x221423085db0ca5)) (q (w 0xb7612984a30896 0x9fc39784a904bd 0x94c40c889884bf 0xe6412f8653009a) (w 0xd0c3ee88b505ba 0x22042a1856d0cf2 0xbac2c3857b0afe 0x193404d878f0866))))) (q (q (q (q (w 0x4bc37b80d701fa 0x54c2f7860505b6 0x5c412c800502aa 0x8dc05c81ed03d6) (w 0x19241298625011a 0x2e631d864b0586 0x18cc31e80190d05 0x2e431e40fd8172)) (q (w 0x17641db86a28173 0xcd408c423789a6 0x1e04300877084b3 0x3cc326809b04b2) (w 0x189405c80d7020a 0xc025425981fa 0x45445288050097 0x60443d41158dee))) (q (q (w 0x59409381250012 0x45604686f7022a 0x1bdc08a886f114d 0x189405c8259011a) (w 0x22940e0411581fa 0x8dc2f04259813e 0x2014001808d0382 0x239a11bc01f0532)) (q (w 0x22f42e185d70ce6 0x8dc3828183009a 0xc8412c810501e6 0x1c5400f8299100a) (w 0x189404680b9022a 0x2a40f6411581fa 0x9663828183117a 0x46412c833509d9)))) (q (q (q (w 0x9660468101020a 0x97e2f580a90ed5 0x2216dc181114d 0x183c0f742dd8eaa) (w 0xbec04686f705b6 0xb7637b82db05ba 0x164437180c30011 0x834054888105ba)) (q (w 0x30e12c86f704be 0x1bdc06182db03d9 0x1894046811504b2 0x2e632580b901fa) (w 0x30e08b88450e35 0x4e43998493003d 0x112c2ad40fd8172 0x170c26985ef07b6))) (q (q (w 0x157c38981f1042a 0x194407e8459017e 0xa64381864b0392 0x2e409c8733003e) (w 0x202c0f2825081fb 0x72414c88cf049e 0x4563818733003e 0x3fc41585d90bc1)) (q (w 0x841b5836d022a 0x202c0f281e30306 0x72414c88cf049e 0x4563818733003e) (w 0x1dec38d83cf0bb1 0x79410a8115063e 0x8425d824f1016 0x7c14c88cf0306)))))) (q (q (q (q (q (w 0x119439981c90e06 0x7c14c80fd0306 0x1ccc381864b0392 0xb2c31e80b90272) (w 0x1b2405c40fd8172 0x9bc1248464822b 0x7c14c88d3114a 0x3f408a8703041b)) (q (w 0x2e409c87330392 0x5bc0bc887c8173 0x40e081862881fb 0x2564467824f08c9) (w 0x7c14c82ad05be 0x8de0828236822b 0x20ac2f085d90d45 0x1784296875284a3))) (q (q (w 0x8dc12888a90186 0x78c0f284650976 0x841348183119e 0x84410a801f0532) (w 0x2447388bc8043 0x7bc38d802305f2 0x6c47040c3822e 0x134c23683230186)) (q (w 0x1fec05f85c30492 0x7c14c80210926 0x8343258115042a 0xdbc1a1836c8043) (w 0x8601086668187 0x4560c586890f85 0x57a0c5c299003d 0x45c346846f11b6)))) (q (q (q (w 0x9bc23481c10faa 0x92c12782bd0302 0xab437c89251226 0x70600f82170316) (w 0xeec35080bd0235 0x1bec25f88270822 0xe1c1b083fd0faa 0x22c25289550442)) (q (w 0x16b40ea86eb00fe 0x7040b7823b038e 0x85c0c586f9003e 0x5ac0b480fc817b) (w 0x199c3258217017a 0x110c3e340218042 0x3f63b2862c817b 0x62e04582fb0185))) (q (q (w 0x129a0e0c3e1085d 0x7e4328420d88d6 0x7260e48732846f 0x4da128c2910935) (w 0xb240ed4137800a 0x96637f80b883b7 0x2e2081c1190205 0x235c05c425f9106)) (q (w 0x3561fc80d484d3 0x47a063c0c707a9 0xb1c009411f8596 0xa4616285ba8027) (w 0x782095c4c10255 0x5b424841e18592 0x2fe05f80c682db 0x242063c0ff03b9))))) (q (q (q (q (w 0xd421540918422 0x5442f740ff8a22 0x10741f782be83bb 0x2f618c80bc8423) (w 0x229444a80230891 0x7c14c81831176 0x170c1a884d2857f 0xa64232810f0492)) (q (w 0x7c2498667057e 0x17bc04d850e821f 0x22a4128865108fa 0xb7c0f882150012) (w 0xcb421a891d049e 0x60400f82bf0532 0xcb2087c667021e 0x9bc138889d0d8e))) (q (q (w 0xa640108353020a 0xafe0878003003e 0xb16327809b0d1d 0x27628b866d0139) (w 0x1bd40a980d70589 0x841a980190c66 0xafe15f810f0262 0x11f421886650639)) (q (w 0x1440d68332858b 0x26423a832b0b86 0x141c2ce835907b6 0x1d9428785b10b4a) (w 0x4b415e82df03e2 0x10dc162841d0c2a 0x43c00f829908ca 0x193c00c86330042)))) (q (q (q (w 0x1894031865108fa 0x841a985f30bde 0x93c1904051857e 0x43c03a832d02f2) (w 0x7c14c82151016 0x6d4160409980a2 0x56c04c892503ce 0x7c10a80751016)) (q (w 0x1463338051021e 0x157c2e184050891 0xd4c1388667055a 0x14400f82990042) (w 0x2640c186668133 0xa5c208405180a2 0x13ec04940998012 0x354327864d05da))) (q (w 0x28c00a82e502be 0x1294225817106e2 0x75442b805903d2 0x5a411d85ad038e) (w 0xab437c802106a6 0xa6400c8633042e 0xac051003e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,435608955238943130092289971470168253186058),(9,15975173128199684218894),(10,106115154419870),(12,12953509935),(15,16644579511),(16,12953509966),(19,118209916428351),(20,1117024664487125199),(21,113810125013131),(22,927827294809727057),(24,977373488317800582),(35,968374537145278527),(37,1035945575932190859),(40,16107708599),(41,1080969473349263407),(42,15503646889),(43,40047192331988312521137636160897663115),(47,4464621020978478563384),(57,23575750664013640577925126),(71,963870386419859479),(72,510089633608669632947941408902),(73,12322888959833724805134),(74,196823789404263),(76,66498373392173330353700998),(77,14362542169),(78,963856092365455422),(79,1121523862846480534),(80,96216798019623),(82,72543260780689007853240461),(87,66527701991486),(88,1040449725315334291),(90,28110587807869520008265734),(92,639039),(94,131957033328807),(95,118761685672083),(97,113813212414094),(99,8486470661088258408595),(100,968370137823658119),(101,4464467880446789885969),(105,4462655056206179551408873255616652),(109,15089576277628300705802),(111,1117024664419754118),(114,1540278906014392339),(122,58034896418086111723847830),(126,13577884589027586605086),(127,708127998637095610518322954246),(129,55314924076472482522644510),(136,27918860446),(137,53881036324906),(138,8486439136440018600103),(140,100615985488010),(143,15090724712026491559950),(144,9150670554525783654568),(145,1270043134344257546),(149,126456119214201),(154,193522167308361),(155,1035946125621125267),(158,1288063580369010710),(159,1288063580369010702),(160,1288063580368977934),(161,510083890325488161882828259462),(179,222104838832168),(182,1121528813870055597),(196,8523364149785366216838),(197,968387733096882311),(198,8486322025807343861928),(199,828762947891486858),(200,1085468127255666827),(202,891425031574052344718489616454),(203,517290344560671890502310452308502714417192),(204,136352327213111),(207,1121528813870039214),(208,3210107309380807507974),(209,118761685704851),(211,202317723344913),(212,9187564043225710379214),(216,1918673076490464280582),(217,1918668573440794230794),(221,8486452634044761030790),(223,2250736989464842010634),(224,193522167414871),(226,98967926169768),(228,16174530623),(230,1121528813870096557),(232,1121528813870252205),(233,101167352111273),(237,11142297321521979711530),(238,10671562768),(240,463901001343385614),(255,1842034374364004401),(256,11806461178467313852433),(259,118477091726176767405522960),(262,1121528812326486185),(264,66524480249881),(269,115458788237401),(270,1085484072322023622),(271,1121528812594897041),(272,8892123369431062618246),(273,12322934004626561294350),(274,1040450275608486038),(275,7084382987553988771984),(276,12953264144),(278,1884259),(283,131945757810735),(288,1080983221607956624),(290,1441187618577784849),(291,463901001410535438),(293,136904768463029),(296,100617461899411),(300,396355254343573518),(302,11437373169657520209951),(303,299615645461891783584133873686),(306,544997681681326127),(308,4169428079804328435734),(309,132505043869835),(310,100953275899579284265820174),(313,116010759012502),(322,66524816007216),(325,43433863667734),(327,7932924206644854997131),(328,130872972157190267312922638),(330,1085463728873414795),(337,15052930516600733884422),(341,75264192533143952200892568),(342,1040432681274704047),(343,12886392895),(349,355818457503318033),(358,12322888959833657188366),(360,105563586011200),(364,203425087127634),(365,824254950284714139),(368,216059672625224),(370,117112015798416),(378,1085481323139948679),(382,127007485976711),(383,1040450275608289415),(384,1040449175492542598),(385,8486326528305781686415),(391,130304208887976),(394,1044962121505972430),(395,7932924202246808387719),(397,1121528813870252208),(399,136903225057464),(402,508955141706661902),(403,1049431081818857606),(404,11437373169657520111647),(408,116562125742280),(411,4464621029226359275576),(413,199018182058061),(416,226506979254320),(418,9150670554527931392200),(419,132505983885488),(422,132505983983792),(423,1441214007528063023),(427,123624987840968476690931730),(429,1504246261309030414),(430,1504245711217672206),(434,66498853124626031253307535),(445,972895730905047175),(452,116562259992721),(453,132505044328590),(454,3547423),(457,132505379938449),(458,716158659998523441),(462,932332544376094855),(466,1116998272919207993),(469,36271648864101102483046444),(473,8855301943827094438029),(476,75264487744115471537578184),(478,69521167655635563243274390),(481,1540279456911474758),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(498,136349643120727),(500,224306345377817),(505,36271058496239748084465688),(509,1085481871218172070),(510,136903761952921),(512,1819516379179941928),(513,28723126303),(515,1121528812863414441),(517,136905372786854),(523,224306613780509),(525,1121514516997619865),(527,14832697501),(528,136904768422005),(529,8486430102296889712670),(530,6174670910),(531,136905372336297),(532,990911229328965786),(533,1288077325875011598),(534,6174736446),(535,23623073880),(536,23623073872),(537,23623041104),(543,35738289143856),(554,13208413748962376736809),(555,96722588789153246367694908),(559,891425031574052344718489354278),(562,9187559539074112348340),(568,13577348635934461386769),(571,62129386946622),(572,1585403418477731919),(575,8486322008206566809616),(577,8560117999400060117022),(578,1040449725315334286),(579,508942496181977135),(580,8855473083357954695207),(592,193521630511121),(597,124523824041323385426788400),(599,34086941016078),(603,127005875232903),(604,35738289045533),(606,66526359568440),(612,4464621029225755246617),(613,279253966913945622),(614,3383358),(619,1121523865061097589),(621,3539006),(623,3440702),(625,3407934),(627,3506238),(628,3473470),(629,213856219643910),(630,8486466158039661658246),(631,216055242899462),(632,218254266155014),(633,213308745809960),(634,222652312666118),(635,224851335921670),(636,224853617901608),(638,3481969),(639,34086941048854),(640,3547439),(641,1504253408134668358),(645,12953198616),(646,3514649),(648,126115634181390342),(649,3350811),(650,3383583),(651,5906235454),(652,56629546958886),(653,3514655),(654,990907380299702411),(655,33853797224871843798065196),(656,63778251751486),(657,4464634545523806371902),(658,118207567044679),(659,3285329),(660,100615582834826),(661,16644751449),(662,113813077770374),(664,66526628003900),(665,3186995),(668,3350835),(669,8855432564711244300430),(670,5050894460773104542368099266248726),(671,3449143),(672,977399330801049742),(673,3547447),(674,3350841),(675,1288077325875011610),(677,36574175471422335386771481),(678,3547457),(679,222656742391880),(680,3099395317538511470598),(681,64685206127272410331078795),(682,396364600662482975),(683,224306009833544),(687,106114953126063),(688,3481935),(689,3514703),(691,136353803796542),(692,3187027),(694,3383639),(695,3449175),(697,3514711),(699,9187564032779745624237),(700,132506722107595),(705,508966138500841551),(706,62127776186416),(708,355818457503285265),(709,62126769537071),(710,3449191),(711,3481959),(713,63779258466366),(719,3416427),(720,3481963),(721,36573880323514957748928556),(723,23623041053),(724,5906087965),(725,131955691233424),(726,103915594293390),(727,396360752975921222),(729,62128313196606),(730,396364600662540310),(731,3449203),(732,7674777880953391005831),(735,10551893428619366809617),(736,1121528813870317779),(737,1121515066753458342),(738,968375087236817043),(739,972895731307700371),(740,12322785372643577421855),(741,1035945575999725773),(743,8855378513267701153960),(744,9187523502031762817175),(746,100617193644201),(748,1035947225669755014),(750,963857191877664907),(751,224854490456104),(753,1117024664621293736),(755,63779258220604),(757,96768768565387),(760,35738289143864),(761,131955220938833),(762,569517100915682962544873619472),(766,11142342353119804121105),(767,1661872248266997774),(773,127006882062511),(776,9187564043225508987080),(779,35738289111088),(783,10551816859179364335633),(784,1035927973074952206),(787,3022910),(792,6715398548333900587023),(794,12322934004626561294410),(795,36574175408367542557196336),(796,8855301942176216121404),(801,1085495067438088337),(811,1932092074401251350),(813,355818458577100826),(814,1085497266461343889),(820,193521630543889),(821,224306345467980),(822,5369217053),(824,14832836817),(825,113813011112078),(826,3800425643785434152982),(827,3383655),(828,3449209),(829,62127709077552),(830,684626314170916880),(831,932357836364963985),(832,1657386790648553519),(833,12885418031),(834,193519952723999),(835,28724166703),(837,8486331036855224877224),(840,36271648864106050285371436),(843,1080950781651853342),(844,202317723664464),(845,136353804386393),(850,96218677321870),(857,12214345791),(859,11677474879),(863,968374535870169230),(867,16443400371),(869,1288059732078305294),(870,1121528814205984944),(871,127558852468911),(873,3514721),(874,10537361542),(875,1040449725382910154),(876,9150666051476381884584),(877,11437814525719537303574),(881,1040432131183337622),(882,2892119),(883,3416445),(884,1121530462063755417),(886,213310893555784),(887,106115087147071),(890,788217356300238987),(891,932341340804694166),(892,1085473625686343855),(893,16443400372),(898,1040432130981970062),(899,114363102503054),(905,16443138194),(906,869295345141883022),(908,1085495067438227601),(910,12215107647),(913,132502963200105),(919,1693419988129865753),(920,136350046003230),(921,12886196287),(922,199025228611682),(924,936862532081139847),(925,203417771982898),(930,1085473625417785500),(931,132505379938511),(932,13208332681418425950255),(933,208914994790429),(935,132506721845420),(936,134704537428114),(942,1085463728873529489),(946,202317723467824),(947,12215238719),(948,1040449725315760270),(953,1085485721589465289),(954,8855301946026721869968),(955,824256599015235647),(956,968391031765778567),(957,9187559539076260069576),(959,9187577558973267247304),(964,1441187619047669789),(965,15906611372),(966,199019188731978),(967,396364601333694486),(969,132506722214096),(970,8523206506205483950226),(971,101167351849095),(974,995410430440046736),(976,8855148803289835233310),(980,8486475169637500305608),(981,114363102478471),(982,193521630543951),(983,8486466158589753508040),(984,8486331036855090659496),(986,136902151184556),(988,9187523510828996608153),(989,1010267275345448851108805279782),(990,136904701305001),(991,1044962121505947848),(992,1121530463808970968),(996,84025989410114156860948486),(998,1040450275608510671),(1002,1121530462130938039),(1007,96768768655499),(1008,203426093613138),(1010,931039717331005828323848421448),(1011,132506655056073),(1013,132506990485680),(1015,972895730301067417),(1017,130305953980587),(1019,13652112894997371207764),(1020,193521630511183),(1021,101167352152230),(1023,15503794342),(1028,132506654998729),(1031,100616455241874),(1033,1121523315238314134),(1035,136903762043084),(1036,136904701501641),(1038,9150666051475844939918),(1039,1121528813870358744),(1040,136905372664009),(1041,1121523865061171353),(1042,15503769705),(1047,1121530462130856089),(1048,202317723664463),(1049,1441218405574623285),(1054,1612355194636263462),(1055,824254949143756935),(1060,1121528812595175628),(1061,108207753123015370616922210),(1062,127007486042247),(1065,136905372786886),(1072,194071386259504),(1077,1116992773347090489),(1079,968387729405624455),(1082,932356186829086859),(1083,8486322025257252274310),(1084,896312544523829383),(1085,96218408665226),(1086,96768768704678),(1087,1085463728604979342),(1090,1049465169229701254),(1091,968388282986668167),(1096,941365585442832528),(1097,196819561537574),(1099,127008023109798),(1102,8486470663288824971398),(1105,128106460790951),(1106,1040432681274695830),(1107,10671579270),(1108,968375087236792467),(1109,8486326528305781686406),(1112,91282754466612317631332366),(1118,114363102224523),(1119,13208337187767973437478),(1121,136904768422068),(1122,8523364137141049614495),(1125,16644243545),(1126,117658348617751),(1134,1121530463808970936),(1135,824246153319178382),(1137,113811198722191),(1142,1085473625417834557),(1144,1819518574713471015),(1147,27179851848),(1149,27381178440),(1151,828762947891437703),(1152,233653469462570),(1153,932341891634380939),(1157,9187564043776405405867),(1160,1751930493697449994),(1161,1085473625216540847),(1169,7261399777570449922909246547361830),(1174,2914725190629532516367),(1179,1121528813870317752),(1180,418874352126631976),(1184,1612345848115945519),(1185,12953264156),(1187,113260301246479),(1189,1117005967486820430),(1191,136349911810141),(1193,131951865233501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2445485a70c35 0x40c0a085150af6 0x1e5c02c80190c66 0x7c14c826f01ae) (w 0xffc173848c81ab 0x28c25280d5077e 0xf6c08b815f00ea 0x93c13784690faa)) (q (w 0x1be416089130496 0xa6400c8633042e 0x5402881c9003e 0xaf4048816e80eb) (w 0xd4c3cb807502b6 0x6431986f90042 0x5400f829900a2 0x205c1c880aa80eb))) (q (q (w 0x57c0dc85dd0082 0x9bc3ea81170062 0x5bc48982bd049e 0x7b40f587150302) (w 0x85c37c801500ea 0xa6402880190c66 0x12342524015803e 0x4141ff82e705ca)) (q (w 0x93c13784690faa 0x16b40b789130496 0x55437c802106a6 0x540a7874502a6) (w 0xa6400c8633042e 0x262018c051003e 0x1fac4488397068e 0x244c0b781d5094a)))) (q (q (q (w 0x51c0a2808104de 0x53c3a280310f2e 0x85c37c801502aa 0x841a980190c66) (w 0x5600f80510532 0x6628b802d0859 0x7e39980150e39 0x8630282890ca5)) (q (w 0x18f2016c3790849 0x252c2a540318332 0x197c33086090cc6 0x14602c86ca8083) (w 0xf0a03ac2b90c29 0xddc32a409185da 0xed41dc40998cb2 0x2ae109820c8147))) (q (q (w 0x3563fc86e50121 0x10bc219837511f5 0x43e01387328207 0x10c434283df082d) (w 0xce419f8472822f 0x6740c9843c828b 0x1b341a4831a82bf 0x64e1f0851682d3)) (q (w 0xc9a0ccc56306b9 0xa7c47f419d8356 0x7561bc85168357 0xe720f3c0150c91) (w 0x189c24c41e98202 0x7dc0308012841b 0x17e4030862c8477 0x604001887a8497))))) (q (q (q (q (w 0x8ec26d426f8116 0x13541dd82e88477 0x30c1fe811b063e 0x9bc14f80f7022a) (w 0x940be8187003a 0x185a00bc1ab002e 0x9613a8633046e 0xdc42f780790b71)) (q (w 0x194404d85170942 0x18cc34386d3002e 0x541a980b904de 0x2e413781e7004a) (w 0x19c005402586a6 0x26c4668625095e 0x9d426d854d0c0a 0x146c286801703ce))) (q (q (w 0x5413786330d0e 0x20fa005c3530172 0x6c39c4067800a 0x15e4235811504e2) (w 0x2c137884d0f56 0x2c20781e88017 0x2240b1400b8f56 0x41c437888707f2)) (q (w 0x2e00a800b06f6 0x2c1c3881706f5 0x5c04d851680f3 0x2e4005837100f2) (w 0xcc43d5400b86a6 0xfdc083877906e2 0x145c005802506f6 0xdec1ed83530172)))) (q (q (q (w 0x21ba005c00b004a 0x22143ef4017820e 0x71c0dc874f0006 0x1be410b8427031a) (w 0x1e60b58774804b 0xb3c34186370a2d 0x130c0cb40f783f2 0xba208ac283050e)) (q (w 0xc02061c2f90186 0x23120b5c183096e 0x2e41a9816b021e 0x61e095865282fb) (w 0x1c4a0cbc47d0b05 0x24dc3d884d5017e 0x6ae0f1874e817f 0x6320f4c3770cd9))) (q (q (w 0x118418a41c7838e 0x90c371428383a2 0x179c11f85f08487 0x242a11fc1ff0bbe) (w 0xf9c216428988c2 0xdf40b388f70a9e 0x20cc10081fd0702 0xdb2100c4cd0a92)) (q (w 0xa5e25381ed1146 0xc6c23083630889 0x3fe07f813c8533 0x16fa09ec3190f25) (w 0xf92136c06304da 0x12c2155c3db0556 0xde43c742b98166 0x165422f42bd85da)))))) (q (q (q (q (q (w 0xb0636383d4857f 0x522162c059095d 0x19ec32842c780f6 0x107c28e42c98c96) (w 0xfe416042cb866a 0xa7c374841b01f2 0xb7610286168583 0x17c2161c2c30c91)) (q (w 0x13342de430184f6 0xc761b884308633 0x2218fc1270de9 0x2402064c0c90dea) (w 0x482190c4e9086e 0x53c0128745042e 0x7c013828f055e 0x16841168474804b))) (q (q (w 0xb9c1d4802509d2 0x122c00380490822 0x6e40db878b091a 0x1fcc0e581ad08f6) (w 0x104417383a8804b 0x1c0e5878b091a 0x170c36c41218092 0x203c1e7830f093a)) (q (w 0x1b3c305805503da 0x6dc02280070306 0x9d447640458396 0x102c0f18288851f) (w 0xc3e18c84c68513 0x111a18cc2cf0061 0xc6418741ab8356 0xc3e3598653096a)))) (q (q (q (w 0x1734263828f09c1 0x137c26684b50cf2 0x842147c6530c92 0x1be430a86050562) (w 0xabc329814f02a6 0xc3c147801f004e 0x11414481ab0896 0x1fcc23d848b0242)) (q (w 0x6e40e581b7004a 0x146430e40258396 0x48628c864e808b 0x6de24b86910929) (w 0x6e632789410c79 0x9c00f41cb8b1a 0x8461bb85ae804f 0xa3e32885b30c95))) (q (q (w 0xb4a157c5b30c89 0x184123430f84fa 0xc8e0da89028633 0x5ba193c1f51245) (w 0x1382150c2a1054a 0x20c423e844b0842 0x15f4373858109fa 0x17bc0658604854b)) (q (w 0x32e32986150c96 0x5ba157c2af0c81 0x83c49b87c1049a 0x195c273432d8426) (w 0x18440d488208663 0xce623e83208667 0x37c083c10700cd 0x7ee0fd8318867f))))) (q (q (q (q (w 0x3041e6837b0a59 0x1dc1c483688633 0x2e4162836e8687 0x125a162c0d706a6) (w 0xb14312434786e2 0xd2603084ae858b 0xb1218cc3190589 0x1a6c1e242c5866a)) (q (w 0x2c32684df0ade 0x35c1a980b90212 0x14a418c80c10736 0x15436c4109858a) (w 0x2e4198864c858b 0xbac1cd80d706a6 0x426084831987a2 0x6c011840906dd))) (q (q (w 0x8e08480c10216 0xd462f689410bed 0x2203ac0750c91 0xf441b780c10036) (w 0x112c29e401b8046 0x83421b81750c5e 0x1a5c3d0862b08e2 0x30631185e90c5a)) (q (w 0x112c29084d70bf5 0x7ec1a88437107a 0x7ee0ba84df0b1a 0x7ea125c24b0281) (w 0x136c2a181750db6 0xd261a485f683f7 0xd240fd8631095d 0x169428d80c10496)))) (q (q (q (w 0x18cc0c484cd09ce 0x6c001834310ea 0x35c1a980b9043a 0xf441e681090736) (w 0x6e20480230746 0x102418c814706dd 0x7642fe401b8036 0xf2c2ec40238912)) (q (w 0x1f3400d82248183 0x22e045886e8213 0x1b5a0a3c21303d9 0x36a0ecc1090ce2) (w 0x5ec0a340d981b2 0x51e1c984a481b7 0xbac17c85550c99 0x140a6814283f7))) (q (q (w 0x1607d8125000e 0x1be26d806f0025 0x49632d80391221 0x114c21d830b0989) (w 0xaf4199864e8287 0x9c326809b01c2 0x18f430285ef0196 0x53c05c8353002a)) (q (w 0x84e0e4815502a6 0x84c37c816d038d 0x5431e80cb042e 0x54c0a780b906a6) (w 0x21f20e3c1c902aa 0x11ec251844b012a 0xac446e84e50c9e 0x1ed40b786f9049e))))))) (q (q (q (q (q (q (w 0x1b9c33b8217038e 0x10c42bd80cb0afa 0x17bc1bc8615083a 0x2e41a980150c7a) (w 0x7240aa8153029e 0x2541538744812b 0x18f40aa814f0196 0x54c00a80b906a6)) (q (w 0x25600a87670392 0x10c2065c0150ddd 0x18541bb82a5083a 0x25432880b9029e) (w 0xac401380150e3a 0x174c33c872e838f 0x71c32984b509c2 0x25432882b108fa))) (q (q (w 0x32c30280150c7a 0x107443087ac8197 0x53c0f885f30c2a 0xd4c06582df02aa) (w 0x1c7404a86510172 0x20c2065c027002a 0x193c17584fd104a 0x10cc134878f0b02)) (q (w 0xd4c0aa85f30136 0x7c04a86510172 0x32c326860501c2 0x7c0a980150c7a) (w 0x5c41168440803f 0xde42f7807b10fe 0x15b42c7857b0866 0x1ccc32780b90ae2)))) (q (q (q (w 0x25600f86490d6e 0x1ec43f82db058d 0x1adc161863d0e66 0x592065c01f0c92) (w 0x409485090f92 0x17402c800d0292 0x35c06585ef04b2 0x2541e183c7073e)) (q (w 0x193c17681390586 0x17600f87330172 0x3bc04b810d02c9 0x1414284812900e2) (w 0xdc27880010292 0xe7c02c80d7001a 0x35419282690422 0x2e4176805d0ca2))) (q (q (w 0xb0c39981390d06 0x32201bc64f003e 0xef411a80090262 0x414023810f00ce) (w 0x18f439980b906a6 0x7c32486b70586 0x7941108464808f 0x94405d82710236)) (q (w 0x2404d8777053e 0x229c16381490dea 0xf6c32486b700ce 0x11c32680370a56) (w 0x7c39982c30c7a 0x19c079809a80cf 0x11c32680370e66 0xde00f82c30c7a))))) (q (q (q (q (w 0x18f401b817d0e65 0x7c32486b70586 0xb0c0be863c806f 0x7c32486b70e66) (w 0x19e14e81d2808f 0x1adc161863d006e 0x1942038c01f0c92 0x84326869b04be)) (q (w 0x35c07981050322 0x5e43998271031e 0x1adc161863d006e 0x193c329801f0c92) (w 0x1742648650812b 0x9d4329864f0172 0x18f414d869b0c0a 0x193401b801f0586))) (q (q (w 0x11c0388095004e 0x9e0a885f2803f 0x27400c83790cf9 0x64c3314019803e) (w 0x7c2734037803e 0x17600f84da808f 0x145a038c3e30865 0x1dc1204095803e)) (q (w 0x25e1b7836707a6 0x2e608483f90051 0x13d205dc01f0cd9 0x97413188f102ee) (w 0x138a065c01f01da 0x7c18040d5803e 0x3be00f84cc81c3 0x10b2086c4310af6)))) (q (q (q (w 0x7c27f410f803e 0x5e600f856682cb 0xb5a0bec01f03bd 0x7c16a418f803e) (w 0x50600f81408323 0x98209fc01f027d 0x7c16941c7803e 0x74e00f84aa8393)) (q (w 0x12ba0efc01f04c5 0x7c25c41e5803e 0x84e00f87888423 0x132a10ec01f0979) (w 0x7c26f4221803e 0x8d600f84e8844b 0x11da120c01f1065 0x7c28c424b803e))) (q (q (w 0x96600f8520849f 0x14c212ec01f0a45 0x7c2c2425f803e 0x98e00f843e84c3) (w 0x1622134c01f0575 0x7c19b429b803e 0xa9600f8592853b 0x16ca153c01f0b51)) (q (w 0x7c02f42b1803e 0xaee00f85be80bf 0x185a15ec01f08ad 0x7c45842c3803e) (w 0x2be00f80ae858f 0x179a169c01f0ce9 0x7c08942d5803e 0xb5e00f85b48227)))))) (q (q (q (q (q (w 0x27216dc01f0be9 0x7c2f8409d803e 0x8ee00f823a85bf 0xb2180c01f090d) (w 0x7c30f402d803e 0x83600f820c8633 0x7a20eac01f03a9 0x7c33d41e9803e)) (q (w 0xb2600f82c8864b 0x196a100c01f0401 0x7c07f4337803e 0x8fe00f823e81ff) (w 0x9b20c9c01f0325 0x7c022426d803e 0xc3e00f830e808b 0xce2147c01f051d))) (q (q (w 0x7c1984339803e 0xc8600f83208663 0xaba090c01f0241 0x7c16e42af803e) (w 0x1be00f806e85bb 0xb2a00fc01f0249 0x20c01586730036 0x84411d86150c4a)) (q (w 0x192419a863303ee 0x127c1b54125802a 0x60c04286cf0fbe 0x9ac09285ee8687) (w 0x432092c3350686 0xd261b3834386e2 0xd241b1813d0609 0x22ac00d84110826)))) (q (q (q (w 0xefc02584ed010a 0x12e19a80070006 0x18940a080d70605 0x214023813d8a36) (w 0x49400380590106 0xd461ed84328693 0x7c413a85eb017d 0x104413181c9080e)) (q (w 0x43420982d1129e 0x153400a80030256 0x11c369835100ba 0xb2c00a80750746) (w 0xdac1b887470746 0x494025864d0ee6 0x1922025c349066a 0x17ac0f880bf84c6))) (q (q (w 0x162c3284125802a 0x1d409286330096 0x49600a8649002a 0x194400a858b0c91) (w 0x1d402580850c66 0xdc41304349802a 0x54029c05306d6 0x6d411587de84c3)) (q (w 0x1c140c1881d0f7a 0x17541154351802a 0xa4c2e8422b802a 0x5c40904359813e) (w 0x6d4115835d8fbe 0xecc481436185d6 0xd441b0804f0d4a 0xd4600a833510ea))))) (q (q (q (q (w 0xd4431982610c71 0x5403a804b066a 0x432130c1250692 0x19441b8858b05a2) (w 0x5403a833506d6 0xd461a4804b0c66 0xd8619a800309d9 0xe8c20880a301bd)) (q (w 0xba419a800306c2 0x1f7c0f882628147 0x19cc05181e70306 0xd2413083510cfe) (w 0x5419a8075024a 0x1dec06f40a38096 0x60c1b080c10746 0x19cc165801b04e6))) (q (q (w 0xcd4001808510ea 0x25a060c0a30096 0xcd416582e305e2 0x25c00d81ba812f) (w 0x50431240978006 0x20c09e412581ae 0x25c1b0804700b2 0x178c2224097800e)) (q (w 0x4f6179881906ce 0x6ee02c8077058d 0xf92029c0530c65 0xf0c268805302ae) (w 0x6ec1b782eb0886 0x1d4413983b102e2 0xb2c1cd801b0752 0x1742b98501027a)))) (q (q (q (w 0x193402a8651008e 0x18cc00a8335000e 0x12c05180c1012e 0x20c05c816280a7) (w 0x25c029876900ee 0x5419a80a30182 0x12443b404b8096 0x21419a87690006)) (q (w 0x104c08640538096 0x1d1c1d180558822 0xcd4029836b06e2 0x1d943284053810a) (w 0xdc402980ef0b4a 0x7c4042833506d6 0x1da443a82eb06ba 0x2fa029c085066a))) (q (q (w 0x17ac0f8812d00ea 0x5942d280fc812f 0x151c31e40a381de 0x11c04a851b0906) (w 0x1934051808f0542 0x228c04b82170416 0x4c42f581ef03e2 0x21d4025811d0092)) (q (w 0xcd4042836b06e2 0xea4208409780a6 0xdac00385ab0a76 0x14c19a80850147) (w 0x57404e40bf812e 0xdac1b880bf02b6 0x3060298085066a 0xc8c07ec8a30e9d)))))))) (q (q (q (q (q (q (q (w 0x12c06082170fbe 0x1f7a060c33510ea 0xca431f40fd81fa 0x15342a1818f0c4a) (w 0x56e29583c2827b 0xe920aec64d0aea 0x57409e82750236 0x6c1d886f70b82)) (q (w 0x5c416580d10736 0x127c0d5844700ae 0xbac0b780fd03e2 0x1d1c025864d10ea) (w 0x13b406d802f06d6 0x304001867300a6 0x21419a809704d6 0xbc1078322805f))) (q (q (w 0x6d40e7804e805f 0x13c35280a480af 0x10a2052c08500ae 0x119c2e740d18ce2) (w 0x2940f18447103a 0xc276836b00ae 0x21404b833500a6 0xb5a02bc02f0182)) (q (w 0x55c0a6808f0556 0x29c08d40a58c9a 0x29e0858161019e 0x1364053815110d5) (w 0x1d432482df04ea 0xbac1c480d1014a 0x12c45180c106d6 0x1f7c3ca817b10ea)))) (q (q (q (w 0xc02984ed000e 0xcd404b805703d6 0xbe01780bf010a 0x19ba029c3350145) (w 0x15e39884b50bfa 0xb6402b84b50bf5 0x14042db804f035a 0x174112877b0696)) (q (w 0xe8c2a0874705d2 0xdac01786330ed2 0x13e1cd83350ce6 0xe6c023857302b5) (w 0xd8406885c10c9a 0x1c02780530752 0xcd41b782eb06d6 0xcd41b5837100aa))) (q (q (w 0xac00d8054800f 0xcd41b58371000e 0x104c1a1836a800f 0xac00d804f8822) (w 0xcd4027402b866a 0x14e2258698809f 0x64c4a9894f0f72 0x55c07785a5021a)) (q (w 0x19341b083c9011e 0x11c06883a30ae6 0xdac17583710712 0x9ac025833506de) (w 0xe6c015802f000e 0x72c1124007809e 0x1e84011847e8057 0x8e04180770376))))) (q (q (q (q (w 0x1d1c253844b0055 0x140431081f10046 0xc1d1818900ba 0x16401786330096) (w 0x4941ea402b800e 0x18840f88023069a 0x11c02e851b0a02 0xcd4015841103b2)) (q (w 0x16401786330096 0x18f2011c0070106 0x11c312851b0856 0x8c326808300b2) (w 0x184a003c0070096 0x93c2fb40238176 0x146c011831908fe 0xdac1758371008e))) (q (q (w 0x12c19a826b06de 0x4c4021812d023a 0x8e0178633000e 0x11c28d83190bdd) (w 0x3b431e402b8c66 0x156025863c809f 0x13dc22782a3049d 0x194432781b902ea)) (q (w 0x34027805501c6 0x59428d858d027e 0xcc1a98047044a 0x8c0178633023a) (w 0x4c4312804b000e 0x4c4312400d800e 0x3b40b24023800e 0x1934011811d0c7a)))) (q (q (q (w 0x10c19a800d0ed2 0xd6a003c04b000e 0x163c11a400d8a4a 0x4c02e40239126) (w 0xd5c281866a805f 0x2d2021c0e70782 0x13ca025c309067a 0x98c16182b7050e)) (q (w 0x13e07785490482 0x24b202ac1f102f9 0x11a02bc2ed01ca 0xeaa03bc2ed0332) (w 0x63c3fc823d0626 0x20e2a4857b0322 0x2160b488170f81 0x23e230816d0e9d))) (q (q (w 0x25e0b48817126d 0x25e04b824d0109 0x131a051c2431149 0x70c04140a58a3e) (w 0x1d2041c499092e 0x1bc31940a782ae 0x156205fc1f10432 0xbdc17440c189de)) (q (w 0x34643d8632819f 0x7b40f781a50389 0x39e3ae863281b7 0x203a07ec07f0c65) (w 0x1fbc14f84d9017a 0x86431940bd81f2 0x26400682b08217 0x3602385630caa)))))) (q (q (q (q (q (w 0xf62017c1f9005d 0x77a092c3d70a82 0x7942a180590142 0xa640f540a180ba) (w 0x116a096c2170512 0x93a098c54f0b32 0x44a09ec00f0022 0x18ca01cc0390076)) (q (w 0xe409f4113841e 0x43c025809482b7 0x5940f280350022 0xf1c0238573078a) (w 0x382025c0470ae6 0x7c418d40e19272 0x104c087415d86e2 0x12c21182d682c3))) (q (q (w 0x4fc01d80768097 0xdd404881a100d2 0xe342b785610a06 0x8d4087809501d6) (w 0xbb4169805d044a 0x12c07686410077 0x24c03685508097 0xddc28180e5065e)) (q (w 0x1de3d682ed0c6a 0x17ba048c4eb0b29 0x112c262409382ae 0x5b60d0833081d7) (w 0x18ca06dc0db1149 0x8dc0be417b83d6 0x60c05180da82fb 0x59409f80d700b2)))) (q (q (q (w 0x292051c0470a36 0xf6c13640a5856e 0xadc1f8851e81b7 0xb7c161821d098e) (w 0x3bc2de86050042 0x2520c4c653096a 0xc410e419186e2 0x28c31941998ca6)) (q (w 0xe0c0e940a3866e 0x42429541a5840a 0x1e43fd41ab87b6 0x18cc13a8183055a) (w 0x19442f7823b05ba 0x194c018805e80f3 0x10c202fc6510356 0x40a0ddc3730832))) (q (q (w 0x6ec14084f907d2 0x1d420e825e8387 0x68c29541c58c2a 0x158c06d41cb87b6) (w 0x1740238095071a 0xfac15a80a481b7 0x3bc0cc82df0b7a 0x29632984b50062)) (q (w 0x18ca0e7c37701ed 0xddc08641d3858a 0x194a0ecc64b0ca2 0x71432941c18382) (w 0x24e016809283c7 0xe6c01981230e75 0x72c10d82ff0012 0x144c2cc87e507b6))))) (q (q (q (q (w 0x3e404988fb11ee 0x28c25a81330872 0x8942db80ef0b7a 0x3ac3df40938ca6) (w 0x4d40c480930a56 0x153436985bd0482 0x17420184b501de 0x123c21c864b0ca6)) (q (w 0x28e1e882728127 0x3ae382804d10f5 0x2022049c09303c5 0x24c3f38463062a) (w 0x18f405282848127 0x36e1bc80da814b 0x123c21c80a50ca5 0x73c32840938126))) (q (q (w 0xb1431986530c96 0xacc0ff40a58126 0x55c30a40f9882e 0xa1418785ef01f2) (w 0x76409a8479034a 0x152432586510c7a 0x29432980ef0af6 0xf9c08140938126)) (q (w 0x2960dd81350aae 0x4c2049c0930c91 0x105426282870622 0x25419e84b5043a) (w 0x123c21c81ab021e 0x24c32980ef0b7a 0x7041bf893881f3 0x3bc2bd864d02f2)))) (q (q (q (w 0xc042c58653050e 0x18cc04980290ca2 0x3e402f80f9058a 0x502014c6490126) (w 0x251c017405f81d2 0x4aa049c1390ca2 0x4542634017802e 0x16f42e683e707d6)) (q (w 0x12d4077825d0b4a 0x194c328864f089a 0x1204100838481f3 0x29402780af021a) (w 0x14e4299852711ee 0x432027c5350a6e 0x24e41f385a3028a 0x11540cc84c7056e))) (q (q (w 0x8cc129827d061e 0x50c25680b7009e 0x16342db859f0482 0x123c2a686d30b7a) (w 0x96407782250222 0x3e402e84b5008e 0x4e4329864f045a 0x18ca014c6490052)) (q (w 0x22c319404f83de 0x2be13786328117 0x8840f280b31259 0x24dc19682268167) (w 0xc5414181a90636 0xddc32540b788c2 0x80c0c740f98ca2 0xb8418986988207))))))) (q (q (q (q (q (q (w 0x40e13c8102822b 0x171202fc06d00bd 0xf7c03b41238526 0x1bec1ea40778c9a) (w 0x2160b48085102e 0x159404281f10025 0x99c0e883710b92 0x102c1ac88c302de)) (q (w 0xbac36786330f7a 0x251c1998461088a 0x192c09c86cf0c66 0x17fa095c02908c2) (w 0x1b3c305805305d6 0x1a0400985b080a7 0x14e029863303f2 0x1240cb84130821))) (q (q (w 0x3ac43d844b0146 0x60c367860b0e0a 0x14c02c89470c66 0x3e4328864b0272) (w 0x29c15e40498256 0x1e404a85490136 0x3e4328804901de 0x28c22440498256)) (q (w 0x1d3c225802280a7 0xa543ef81b502e2 0x28e08382190012 0x18140b880d90f75) (w 0x8b401c82c1101e 0xa2c00980d703ea 0x28c3198947066e 0x4e409b80db0bde)))) (q (q (q (w 0x163402e848f0982 0x652051c64f044a 0xf7c1708597086e 0x193401d82ed07ba) (w 0x15ec2c681bb0146 0x130432780ef044a 0x1ea201dc029091e 0x2082051c3a307ea)) (q (w 0x12401d40a787ee 0x2d415c84f68077 0x3640a0816500da 0xfb4116833b07d2) (w 0x2f400486050066 0xf6c0868137020e 0x11c28d80f9012a 0x167c03b82250b6e))) (q (q (w 0xebc2bd85630ae6 0x3bc02381110c66 0x3e4049810d012a 0xa409c864f0ca2) (w 0xee32580490076 0x35c05d80b302c9 0x25c042837104ea 0x17bc05f831b011e)) (q (w 0xccc31e864b01b6 0xdcc08b40498052 0x1a402b84f70342 0x17c1ef80e50662) (w 0xbb4076842b0a8e 0x193c325863d0096 0x146c077857b0272 0x98a025c0470ae6))))) (q (q (q (q (w 0x5cc0df81b3037a 0xc842398023065e 0x5bc23d844b0472 0x2ac0a3821f094e) (w 0x8e1c981d70432 0xa2c0fa801f057d 0x251c0ba81e100de 0x17bc11680230c66)) (q (w 0x193c325863d01b6 0x163424784c10272 0x8e05380a3044a 0x8c025c04b0c99) (w 0x4e402481110b3e 0x98a011c03b0052 0x12607785a50106 0x1ea43bf839b0fc1))) (q (q (w 0x17e01d863c80af 0x165c125831308b9 0x40c3d68415022a 0xa3c32880f90376) (w 0x15ec2a484390982 0xa401180ef0b4a 0xfca02fc64b00be 0x1dea036c3af01c2)) (q (w 0x1eb403683070146 0x19440dd83db0206 0x15ec2a484c1051e 0x192c31e83bf01de) (w 0xa4011805f0096 0x47c4a1403b8076 0x146c05284f700d2 0x38c07780470af6)))) (q (q (q (w 0x374302865301d2 0xf5c1d180ce8097 0x9fc285405f87aa 0x8540f68171038e) (w 0x16403186330bde 0x8940f2828b0a7e 0x12e325804b0ca6 0x193406d82290c09)) (q (w 0x24b2031c0ed01ba 0x8c4047865103d2 0x5c40e381df04ea 0x18cc2f7821503da) (w 0x59414582bb00b2 0x11c28d806303ca 0x192c02582250a7e 0x1122025c0150c7a))) (q (q (w 0x1c0588009003a 0x3b432682f9090a 0xdb200ec04b01ae 0x18e0f280590322) (w 0x12c08483db05f2 0x18e0fd806280d3 0x74034804b0a56 0x4241fa80c280d3)) (q (w 0x12cc3a5861480db 0xf6c04d84d502b2 0x194404d847d0552 0x1b407785cd025a) (w 0x79402c80631032 0x1be0258069003a 0x18cc03082290135 0x2064036806300de)))))) (q (q (q (q (q (w 0x1a400e81e500b2 0x7600a863d0096 0x12e00a812d033d 0x21da034c3f91045) (w 0xe82037c36f10f2 0x1de25884ad075a 0xa5a041c7230641 0x49203fc38f00fe)) (q (w 0xc2c20b409385d6 0xa3c3d6851106b6 0x3bc2bd864b01f2 0x4ec32880470ac6) (w 0x18f407180e909ee 0xbba04bc22d0072 0x193c0908893061a 0x26c12d80768137))) (q (q (w 0x15ac2ac809706a6 0x3a4071800109de 0x16dc2c6863d01da 0x61168039044a) (w 0x4540de8451040d 0x169416483391062 0x3e4325865101de 0x1eb414d83af0676)) (q (w 0x15ec167864b051e 0x194406a859f01de 0x1de00e864f045a 0x224c334830d082d) (w 0x1cc27b85110242 0x28443d823102e2 0x1634077857b000e 0x8b401c81d7044a)))) (q (q (q (w 0x193c0f2813d00b2 0x403b809786a6 0x194400e80150c7a 0x9a4114400183ae) (w 0x59406e86050c96 0x1de00a863d0002 0x1002049c0930241 0xcc11c832109ea)) (q (w 0x7bc43d855f035a 0x24c0b8817303da 0x35c328864f00ee 0x19340b280e301d2) (w 0x4fc02c863d0a8e 0x54023851b0002 0x3041774001803a 0xce07680e901c6))) (q (q (w 0x1ac118822f0361 0x89429f81e503be 0x1934034860480ef 0xce403b80ed01ba) (w 0x20f422584510ca6 0x5d4112858d0372 0x7432780150c7a 0x632880010c66)) (q (w 0x1c6401980390055 0x112c0eb822d06a6 0x18f40ba8121061a 0x8942c681b90c9e) (w 0xb2015c01d002a 0x13dc2978209082e 0x6bc00f819b0a22 0xcdc0f082470072))))) (q (q (q (q (w 0xc34015864b128e 0xb3c0ba81b90242 0x8942c6864f0272 0x741168001091e) (w 0x5431e80e301d2 0xfec1b880ba803f 0x105c01e84f68057 0x11ec086832108e6)) (q (w 0x112c25384a306e2 0x5c40908893061a 0x85c0ac86150056 0x38c302801f0c66) (w 0x18f432780e901ba 0x3542cf82250b1a 0x741168001002a 0x112c38c85ee803f))) (q (q (w 0x540dc894700c2 0x224a015c01d0272 0x7ac0b881ad0106 0xac319821703da) (w 0x193c00f81e500b2 0x400e82250b1a 0x761ed81608003 0x112c175857906cd)) (q (w 0x8b40dc864f0e92 0x1344225824a803f 0xac25987f68057 0x15c18386ed0ad2) (w 0x1eb41ed83af0676 0x1944116828f01f2 0x8942db80470da6 0xae1df80d50b3e)))) (q (q (q (w 0x140c197813d02d9 0x88c3d683df0086 0xa3c07c82ed0c6a 0x1b4c2b1864f0ca2) (w 0x4312402d808e 0x18541c180ba8003 0x53c0aa86510bde 0x23414b40338002)) (q (w 0x7c3198015042e 0x5430a80bb06e2 0x53c01982250b1a 0x232c153401f8002) (w 0x53c0a980398c2a 0x232c0ea403d8002 0x2ea021c5ef0c96 0x17bc30a864b06f2))) (q (q (w 0x40aa814f00af 0x12c01e401f803e 0x55402b801f0066 0x18ca000c001029e) (w 0x614319401f8302 0xf604386328067 0x18ca025c1ed0c65 0x20431940618306)) (q (w 0x1de03d863280d3 0x18ca03dc08d0c65 0x154c3194081836a 0x21e43b86328107) (w 0xc0a046c1d71155 0x1f7c319409383ae 0x28647186328137 0x18ca051c6f70c65))))))))) (q (q (q (q (q (q (q (w 0x1b3c31940a58e0a 0x2c646286328157 0x1a2a059c1d70f61 0x75c0cf40b583ae) (w 0x2fe07a8632817b 0x18ca060c1d7018d 0x62c31940c3831a 0x33e0b58632818f)) (q (w 0x18ca06cc2970c65 0xbf431940c98192 0x37618f863281b7 0x18ca002c1d70009) (w 0x25c31940e18456 0x38e19f8632812f 0x18ca03fc07f0c65 0x1bc319406780ce))) (q (q (w 0x396083863280df 0x600a80010c79 0x5600080290c49 0xa740d281dd1195) (w 0x194c328864f01de 0x412980310c92 0x3a60ee86048063 0x1852075c0010c91)) (q (w 0x192410982c3072a 0x3d607785490002 0x189203fc10b00fd 0x8e00086490046) (w 0x3e60a5815100ad 0x4324803b0c49 0x28e09780a28077 0x31c00d881707a5)))) (q (q (q (w 0x21a00dc08b05f6 0x69c0d685ef01fa 0x193c32486510672 0x3bc2d282530002) (w 0x151a00dc0150036 0x194431280ed012e 0x6c326805d071a 0xac326401b8076)) (q (w 0x1dc037864b005a 0x1e342f781ad0656 0xc432881a70672 0x4327822d0c92) (w 0x167c07785a504a6 0x192a00dc01b01aa 0xd541b8805906d2 0x1a040be82eb0656))) (q (q (w 0x19440ba87490f1a 0x3bc2d2864f045a 0x8942c6805d0a02 0x3ac00d80d50b3e) (w 0x1b402886048037 0x6c312803b0172 0xb52015c05d071a 0xcc425482a51272)) (q (w 0x1cc007801103be 0xf7c0038009015a 0x10ac2a38063006a 0x36c015864d01da) (w 0xec0d383531032 0x1742a1838d0b4a 0x3bc2a486510206 0x431280290c92))))) (q (q (q (q (w 0x9ec074400f8036 0x3bc2d280f5034e 0x19440008649001e 0x11f415b81b6801f) (w 0x162c13282770023 0x192432881f9069e 0x152400d84390002 0x3e00780ef0b4a)) (q (w 0x6e0d781f303b5 0xae04a815d0585 0xb61b881f101b1 0x664465814b0389) (w 0x189412980010ca6 0x56a014c0010052 0xc602e838d00b6 0x13d448882310441))) (q (q (w 0x13cc2cd845f02ee 0xad415b85df02ce 0x163407785490392 0x7f41084035844a) (w 0xe7c09e80ff0196 0x1ba432680ed0856 0xe3425684b10966 0x8942db805d0a86)) (q (w 0x4f404840518062 0x95c12a814108be 0x9ec30280510462 0x914018803504ea) (w 0x1894011807f0bde 0x3bc2a4848f04a6 0x8942c6805d071a 0x192400780290982)))) (q (q (q (w 0x8e327822d0002 0x11ec26e831d0949 0x109c06181ad0642 0x15240e482c303e2) (w 0x2ea018c0ef0af6 0x1854131807b005a 0x5440a5807500ae 0x8c018827b0c0a)) (q (w 0x94c00086490c9e 0xc9a011c00f0052 0x15240e482c3056a 0xb6112858d01de) (w 0xb413b82791245 0x8b432781750036 0x3c24780010c92 0x8942c6805d0a02))) (q (q (w 0x6e01484c10046 0x2122011c1130aed 0xc52016c7470b96 0x5a402f841106be) (w 0x170440f86d50636 0xf6c03a81f101ae 0xac16f82c3038e 0x118422280eb0002)) (q (w 0x102c0b8805d0a86 0xae014801b001e 0x98c2f783811271 0x7c40858095021e) (w 0x9e449b808f07b6 0xcc075802b04ea 0x6c014800f0816 0x94c00d800f017a)))))) (q (q (q (q (q (w 0x6e31e800f8052 0x5ec1b581f1068d 0x6b419585ef01fa 0x11f419c878d034e) (w 0x1924328864f045a 0x167c07785a50002 0x741b2402981aa 0x2200ec3a70346)) (q (w 0xae00381190146 0x3f400080790c49 0x22f405480e08063 0x294068804b0102) (w 0x79c018803380c2 0x6a018c0290036 0xa4018807b0066 0x205c2e382e88053))) (q (q (w 0x33408d4031814e 0x3c446184bf033a 0xa7c1fe882f04a2 0xdb41c7803382c6) (w 0xe2c0008031060a 0xa400a80070012 0x1c1a018c01b015e 0xc60148031070e)) (q (w 0x5ba019c0010065 0xe1c01680230246 0x3f4050803305ce 0x5403380af0062) (w 0xaa011c01b0052 0x8e011801b015e 0xae04d849f0105 0xac068807b0029)))) (q (q (q (w 0xa405588970ffe 0x102c00d802300c2 0x6c01180610052 0x6940ee80208047) (w 0x3bc32886530602 0x86011801501d6 0x6a014c1510c05 0xd143d5402b830e)) (q (w 0x5c326819306e2 0x22401082f50ca6 0x5e00d80150056 0x1f414881f70bdd) (w 0x3ec09788df00b2 0x3ac02e80090043 0x5400b84b70046 0x6c200ac0070036))) (q (q (w 0x57c19c80ad00d6 0x193c1168009005e 0x162c11e82250b1a 0x3ac31280230602) (w 0x6c00a800b0ca2 0x8f40084017800e 0x194415e81f90602 0x16942a484390982)) (q (w 0x3ac00a802301de 0x1eba008c01b002e 0x74234847b0e6a 0x7c408e86430cba) (w 0x794009813f01ae 0x17bc1c7884b00b2 0x193c11680090476 0x4400d800b0c92))))) (q (q (q (q (w 0x4442cf805d000e 0x1634023851b0002 0x5e0118015044a 0x7c41b580590025) (w 0x17bc1c786430af2 0x4324805d0476 0x5c00a84610046 0x22008c6250022)) (q (w 0x6c00a800b000e 0x8c02e80eb0042 0xec003c0110036 0xfbc01485ec8017) (w 0x191c07782af034a 0x2c003800f0c8a 0x74c071401181d6 0x5629582b08027))) (q (q (w 0xc00f803d01a1 0x1c06780df0007 0x4600580110026 0x41409b88a70191) (w 0x5e07280070027 0xf5200ec01b0016 0x2c40558053099e 0x2c082801d00c2)) (q (w 0x192a008c0110036 0x80c11f401d800e 0x1eb41ef832511f6 0x3bc2bd801d0562) (w 0x4607580110c9a 0x41440780610025 0x1942009c00701ca 0x10341ea40118022)))) (q (q (q (w 0xac402c83db0d7e 0x2c0828655001a 0x3600380010036 0x1afc000812900e9) (w 0x7e42c5829100b2 0x414008805d001a 0xb42006c00b0036 0x4341f186070296)) (q (w 0x432a80990562 0x34326800b000e 0xdc0138040803f 0x193400580070022) (w 0x3400a801f001a 0x7e407b8048802b 0x5421c801d06ee 0xa3200ac01f0022))) (q (q (w 0x12433584510a8a 0xddc158820d00e2 0xc042c5823d0682 0x1b4c32581f901de) (w 0x7c00a84c10d0e 0x3c000800d0c9a 0x3632880070022 0x1c32588bf0c9d)) (q (w 0x1184055801a801f 0x52c0214011801a 0x5440a68038802b 0x400a81c4803f) (w 0x2c00f8653000e 0x24c18b880e802b 0x183200fc105011a 0x8630485e5059a))))))) (q (q (q (q (w 0xf8c00e81d50bdd 0x4640a480590042 0x8d42b08011000e 0x3a011c0150016) (w 0x15e4027844b02e2 0x104c1cd851d009a 0x1c408783c506e2 0x3bc2bd800d07c6)) (q (w 0x11c2b982350b1e 0x181406e80d700d2 0x4a400b864d0046 0x5400d814b0022) (w 0x34a007c00b029a 0x7440e682e50f3a 0x52404f803f02de 0x49c230881302fe))) (q (q (w 0x414004808d101e 0x1c002800d029a 0x5e33e82da8013 0x1941bc80710041) (w 0x15ec0a6801d002e 0x1c11a856101de 0x1404680d70c9a 0x2da00bc009000e)) (q (w 0x52c0048017029a 0x6c00a800d0002 0x26007800b000e 0x40404981290291) (w 0x6c0028009096e 0x160058007001e 0x26005800701f1 0x4c44e80c5017d)))) (q (q (q (w 0xc0038001020a 0x42c01284a48007 0x27400c837101ce 0x74326800d000e) (w 0x2c002801b0006 0xe00a80110012 0x135405982490169 0x7a004c00d080e)) (q (w 0xc005801b0182 0xa9c30c400f800e 0xb4c0e1860c8023 0x9d413880d701e6) (w 0x187417680448027 0x440098171054e 0x7cc13a800907b6 0x1d413182df03ea))) (q (q (w 0x15ec000800f0c9a 0x6c075800701de 0x2c00a80050006 0x21402c80548003) (w 0xd6408285010d7e 0xccc02e8171114e 0xc003840b10a6 0x400a84b708c2)) (w 0xd800d0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h48 h55 h59 h80 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u62 := (R (R (R Z4064 u29 29) u93 93) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1199,(R Z2272 u112 112),Z3922⟩,⟨Z340,Z1406,(R u62 (R u53 Z2761 53) 62),Z340⟩,⟨Z555,(R Z1794 u97 97),Z3339,Z555⟩,⟨Z960,(R u48 Z2029 48),Z3761,Z960⟩⟩,⟨⟨(R u65 Z128 65),Z1225,(R u109 Z2364 109),Z3959⟩,⟨(R u80 Z387 80),Z1432,(R (R Z2906 u119 119) u128 128),(R u80 Z387 80)⟩,⟨Z620,(R u98 Z1838 98),Z3489,Z620⟩,⟨(R u82 Z998 82),(R (R Z2086 u33 33) u45 45),Z3806,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1305 18),(R (R Z2620 u55 55) u59 59),Z4038⟩,⟨(R u65 Z447 65),(R (R Z1551 u93 93) u126 126),Z3071,(R u65 Z447 65)⟩,⟨(R Z749 u16 16),(R u34 Z1922 34),Z3577,(R Z749 u16 16)⟩,⟨(R u18 Z1087 18),Z2179,Z3860,(R u18 Z1087 18)⟩⟩,⟨⟨Z308,(R Z1366 u59 59),Z2678,Z4110⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z522⟩,⟨(R (R u80 Z826 80) u112 112),Z1988,Z3684,(R (R u80 Z826 80) u112 112)⟩,⟨(R Z1155 u55 55),(R u48 Z2229 48),Z3885,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1208,(R u125 (R u109 Z2319 109) 125),Z3928⟩,⟨Z344,Z1413,Z2795,Z344⟩,⟨Z560,(R u34 Z1800 34),Z3427,Z560⟩,⟨(R Z964 u81 81),Z2041,Z3784,(R Z964 u81 81)⟩⟩,⟨⟨Z158,Z1231,(R u63 Z2399 63),Z3970⟩,⟨(R u80 Z399 80),Z1439,(R u57 Z2922 57),(R u80 Z399 80)⟩,⟨(R u109 Z648 109),Z1850,Z3540,(R u109 Z648 109)⟩,⟨(R u82 Z1011 82),(R (R Z2114 u97 97) u121 121),Z3828,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z4050 u29 29) u93 93)⟩,⟨Z460,(R u63 Z1571 63),(R (R Z3094 u59 59) u64 64),Z460⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1943 98),Z3614,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1108 82),(R Z2196 u59 59),Z3866,(R u82 Z1108 82)⟩⟩,⟨⟨Z315,Z1381,Z2690,Z4122⟩,⟨Z529,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z529⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3697,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2236 48),Z3897,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1213,(R (R u109 Z2324 109) u111 111),Z3938⟩,⟨Z348,Z1423,Z2878,Z348⟩,⟨(R Z588 u16 16),(R u34 Z1811 34),Z3445,(R Z588 u16 16)⟩,⟨(R u18 Z971 18),Z2053,Z3791,(R u18 Z971 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1251 57),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z4017⟩,⟨(R u1 Z417 1),Z1500,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u1 Z417 1)⟩,⟨(R u109 Z659 109),(R u109 Z1880 109),Z3546,(R u109 Z659 109)⟩,⟨(R u53 Z1039 53),(R u98 Z2145 98),Z3832,(R u53 Z1039 53)⟩⟩,⟨⟨Z247,Z1337,Z2654,(R (R Z4061 u29 29) u93 93)⟩,⟨Z504,Z1607,(R (R Z3118 u123 123) u128 128),Z504⟩,⟨(R u80 Z808 80),Z1955,Z3632,(R u80 Z808 80)⟩,⟨(R u82 Z1115 82),Z2211,Z3875,(R u82 Z1115 82)⟩⟩,⟨⟨Z321,(R (R Z1392 u95 95) u123 123),(R Z2699 u114 114),Z321⟩,⟨Z541,Z1777,Z3321,Z541⟩,⟨Z917,Z2011,Z3721,Z917⟩,⟨Z1182,Z2243,Z3903,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,(R u62 (R u48 Z2343 48) 62),Z3949⟩,⟨(R Z377 u16 16),Z1427,(R (R Z2884 u55 55) u64 64),(R Z377 u16 16)⟩,⟨(R u80 Z610 80),(R u98 Z1828 98),Z3464,(R u80 Z610 80)⟩,⟨(R u18 Z982 18),(R Z2063 u112 112),Z3799,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2594,Z4030⟩,⟨(R u65 Z434 65),(R u62 Z1516 62),(R u62 Z2978 62),(R u65 Z434 65)⟩,⟨Z724,(R u34 Z1906 34),Z3561,Z724⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u98 Z2160 98),Z3840,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z300,Z1346,Z2665,Z4075⟩,⟨Z513,(R u80 Z1644 80),(R (R Z3122 u123 123) u128 128),Z513⟩,⟨(R u80 Z815 80),(R Z1982 u55 55),Z3644,(R u80 Z815 80)⟩,⟨Z1130,(R (R Z2222 u111 111) u123 123),Z3881,Z1130⟩⟩,⟨⟨Z333,Z1399,(R (R (R u53 Z2726 53) u55 55) u61 61),Z333⟩,⟨Z548,Z1789,Z3328,Z548⟩,⟨Z948,(R u48 Z2020 48),Z3756,Z948⟩,⟨Z1191,Z2259,Z3914,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1200,(R Z2274 u112 112),Z3923⟩,⟨Z341,Z1407,(R u53 Z2763 53),Z341⟩,⟨Z556,(R Z1795 u97 97),Z3341,Z556⟩,⟨Z961,(R u48 Z2031 48),Z3762,Z961⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R u63 (R u48 Z2388 48) 63),Z3964⟩,⟨(R u80 Z388 80),Z1433,(R (R Z2907 u119 119) u128 128),(R u80 Z388 80)⟩,⟨(R (R Z643 u29 29) u45 45),(R u98 Z1839 98),Z3495,(R (R Z643 u29 29) u45 45)⟩,⟨(R u82 Z1000 82),(R u109 Z2091 109),Z3823,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),Z2630,Z4039⟩,⟨(R u65 Z449 65),(R u63 Z1560 63),Z3091,(R u65 Z449 65)⟩,⟨(R u80 Z751 80),(R u98 Z1932 98),Z3579,(R u80 Z751 80)⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3861,(R u18 Z1094 18)⟩⟩,⟨⟨Z309,(R Z1367 u59 59),Z2679,Z4112⟩,⟨Z524,(R u98 Z1735 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z524⟩,⟨(R (R u80 Z828 80) u112 112),Z1991,Z3686,(R (R u80 Z828 80) u112 112)⟩,⟨Z1156,(R u48 Z2230 48),Z3886,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1210,(R u109 Z2320 109),Z3929⟩,⟨Z345,Z1414,(R (R (R Z2801 u114 114) u117 117) u126 126),Z345⟩,⟨Z564,(R u34 Z1801 34),Z3434,Z564⟩,⟨(R Z966 u81 81),Z2043,Z3786,(R Z966 u81 81)⟩⟩,⟨⟨Z159,Z1234,(R u63 Z2401 63),Z3975⟩,⟨Z402,Z1441,(R (R (R u57 Z2933 57) u59 59) u61 61),Z402⟩,⟨(R u109 Z651 109),Z1852,Z3542,(R u109 Z651 109)⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3829,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2647,(R (R Z4053 u29 29) u93 93)⟩,⟨Z472,(R u63 Z1572 63),(R (R Z3096 u59 59) u64 64),Z472⟩,⟨(R u80 Z804 80),(R u98 Z1944 98),Z3616,(R u80 Z804 80)⟩,⟨(R u82 Z1109 82),Z2198,Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R Z1388 u95 95),Z2691,Z4154⟩,⟨Z530,Z1746,Z3317,Z530⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3703,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2240 48),Z3900,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2329,Z3940⟩,⟨Z349,Z1424,(R (R Z2880 u55 55) u64 64),Z349⟩,⟨(R Z590 u16 16),(R u34 Z1813 34),Z3449,(R Z590 u16 16)⟩,⟨(R u18 Z972 18),Z2056,Z3792,(R u18 Z972 18)⟩⟩,⟨⟨Z194,(R (R Z1256 u17 17) u29 29),(R (R u48 (R Z2460 u16 16) 48) u64 64),(R (R Z4018 u29 29) u93 93)⟩,⟨(R u1 Z423 1),Z1512,Z2965,(R u1 Z423 1)⟩,⟨Z671,(R u109 Z1887 109),Z3553,Z671⟩,⟨(R (R Z1044 u17 17) u29 29),(R u98 Z2151 98),Z3833,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨Z276,Z1341,Z2655,(R (R Z4063 u29 29) u93 93)⟩,⟨(R Z509 u66 66),(R (R Z1629 u16 16) u64 64),(R (R Z3119 u123 123) u128 128),(R Z509 u66 66)⟩,⟨(R u80 Z809 80),Z1958,Z3633,(R u80 Z809 80)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3876,(R u82 Z1119 82)⟩⟩,⟨⟨Z323,(R (R Z1393 u95 95) u123 123),(R (R (R u53 Z2721 53) u55 55) u61 61),Z323⟩,⟨Z544,Z1778,Z3323,Z544⟩,⟨Z926,(R u48 Z2013 48),Z3722,Z926⟩,⟨Z1184,Z2247,Z3906,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1222,(R u48 Z2344 48),Z3950⟩,⟨(R Z378 u16 16),Z1428,Z2897,(R Z378 u16 16)⟩,⟨Z615,(R u98 Z1829 98),Z3465,Z615⟩,⟨(R u18 Z983 18),Z2064,Z3800,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R (R Z2615 u55 55) u59 59),Z4032⟩,⟨(R u65 Z440 65),(R u62 Z1520 62),Z3007,(R u65 Z440 65)⟩,⟨Z735,(R u34 Z1910 34),Z3572,Z735⟩,⟨Z1076,(R u98 Z2163 98),Z3854,Z1076⟩⟩,⟨⟨Z302,Z1355,(R Z2670 u50 50),Z4077⟩,⟨Z517,(R u80 Z1646 80),(R u62 Z3196 62),Z517⟩,⟨(R u80 Z817 80),(R Z1983 u55 55),Z3651,(R u80 Z817 80)⟩,⟨(R Z1151 u55 55),Z2223,Z3882,(R Z1151 u55 55)⟩⟩,⟨⟨Z334,Z1400,Z2753,Z334⟩,⟨Z550,Z1790,Z3333,Z550⟩,⟨Z950,(R u48 Z2025 48),Z3758,Z950⟩,⟨Z1192,Z2265,Z3916,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,(R Z2275 u112 112),(R (R Z3924 u29 29) u93 93)⟩,⟨Z342,Z1410,(R u62 Z2767 62),Z342⟩,⟨Z557,(R Z1796 u97 97),Z3385,Z557⟩,⟨Z962,Z2034,Z3763,Z962⟩⟩,⟨⟨(R u65 Z130 65),Z1228,(R u63 (R u48 Z2390 48) 63),(R (R Z3965 u29 29) u93 93)⟩,⟨Z395,Z1437,(R (R Z2909 u119 119) u128 128),Z395⟩,⟨Z645,(R u98 Z1840 98),Z3496,Z645⟩,⟨(R u82 Z1007 82),Z2094,Z3826,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z4046⟩,⟨(R u65 Z450 65),(R u63 Z1562 63),(R (R Z3092 u59 59) u64 64),(R u65 Z450 65)⟩,⟨(R u80 Z752 80),(R u98 Z1937 98),Z3587,(R u80 Z752 80)⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3862,(R u82 Z1103 82)⟩⟩,⟨⟨Z310,Z1370,Z2681,Z4118⟩,⟨Z525,(R u98 Z1736 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z525⟩,⟨(R (R u80 Z829 80) u112 112),Z1997,Z3688,(R (R u80 Z829 80) u112 112)⟩,⟨Z1161,Z2233,Z3895,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R u125 (R u109 Z2321 109) 125),Z3934⟩,⟨Z346,Z1418,(R (R (R Z2804 u114 114) u117 117) u126 126),Z346⟩,⟨Z565,(R u34 Z1802 34),Z3437,Z565⟩,⟨(R Z967 u81 81),Z2044,Z3787,(R Z967 u81 81)⟩⟩,⟨⟨(R Z188 u66 66),Z1235,(R u63 Z2402 63),Z3977⟩,⟨Z406,Z1444,(R (R (R u57 Z2934 57) u59 59) u61 61),Z406⟩,⟨(R u109 Z653 109),(R u53 Z1855 53),Z3543,(R u109 Z653 109)⟩,⟨Z1023,(R u34 Z2125 34),Z3830,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2652,(R (R Z4054 u29 29) u93 93)⟩,⟨Z489,(R u63 Z1573 63),Z3111,Z489⟩,⟨(R u80 Z805 80),(R u98 Z1948 98),Z3619,(R u80 Z805 80)⟩,⟨(R u82 Z1113 82),Z2200,Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨Z318,(R (R Z1389 u95 95) u123 123),(R Z2696 u114 114),Z4156⟩,⟨Z531,Z1763,Z3318,Z531⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),Z3716,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2241 48),Z3901,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,(R u62 (R u48 Z2341 48) 62),(R (R Z3945 u29 29) u93 93)⟩,⟨Z352,Z1425,(R (R Z2881 u55 55) u64 64),Z352⟩,⟨(R u80 Z597 80),(R u98 Z1826 98),Z3460,(R u80 Z597 80)⟩,⟨(R u18 Z974 18),(R Z2058 u112 112),Z3793,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z4019⟩,⟨(R u1 Z424 1),(R u62 Z1513 62),(R u62 (R u57 Z2966 57) 62),(R u1 Z424 1)⟩,⟨Z688,(R u109 Z1893 109),Z3559,Z688⟩,⟨Z1052,(R u98 Z2154 98),Z3835,Z1052⟩⟩,⟨⟨Z277,Z1343,Z2656,Z4067⟩,⟨(R Z510 u66 66),(R (R Z1630 u16 16) u64 64),(R (R Z3120 u123 123) u128 128),(R Z510 u66 66)⟩,⟨(R u80 Z811 80),Z1971,Z3639,(R u80 Z811 80)⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3878,(R u82 Z1120 82)⟩⟩,⟨⟨Z329,Z1394,(R (R (R u53 Z2722 53) u55 55) u61 61),Z329⟩,⟨Z545,Z1779,Z3325,Z545⟩,⟨Z935,(R u48 Z2016 48),Z3724,Z935⟩,⟨Z1187,Z2252,Z3907,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1223,(R u62 (R u48 Z2345 48) 62),Z3955⟩,⟨(R Z379 u16 16),Z1429,Z2898,(R Z379 u16 16)⟩,⟨Z618,(R u98 Z1836 98),Z3467,Z618⟩,⟨(R u18 Z985 18),(R u57 Z2067 57),Z3801,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1299 18),(R (R Z2616 u55 55) u59 59),(R (R Z4034 u29 29) u93 93)⟩,⟨(R u65 Z443 65),Z1538,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u65 Z443 65)⟩,⟨(R Z747 u16 16),(R u34 Z1916 34),Z3574,(R Z747 u16 16)⟩,⟨(R u18 Z1077 18),Z2166,Z3858,(R u18 Z1077 18)⟩⟩,⟨⟨Z304,(R Z1364 u59 59),(R Z2671 u50 50),Z4103⟩,⟨Z518,(R u80 Z1649 80),(R u62 Z3197 62),Z518⟩,⟨(R u80 Z820 80),(R Z1984 u55 55),Z3680,(R u80 Z820 80)⟩,⟨(R Z1153 u55 55),(R u48 Z2224 48),Z3883,(R Z1153 u55 55)⟩⟩,⟨⟨Z335,Z1401,(R u62 (R u53 Z2755 53) 62),Z335⟩,⟨Z551,Z1791,Z3335,Z551⟩,⟨Z951,(R u48 Z2026 48),Z3759,Z951⟩,⟨Z1196,Z2269,Z3918,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1203,(R u125 (R u109 Z2308 109) 125),Z3925⟩,⟨Z343,Z1412,(R u62 Z2768 62),Z343⟩,⟨Z558,Z1799,Z3399,Z558⟩,⟨Z963,Z2040,Z3764,Z963⟩⟩,⟨⟨Z146,Z1229,(R u63 (R u48 Z2392 48) 63),Z3969⟩,⟨(R u80 Z397 80),Z1438,(R (R Z2910 u119 119) u128 128),(R u80 Z397 80)⟩,⟨Z646,(R u98 Z1841 98),Z3517,Z646⟩,⟨(R u82 Z1009 82),(R u109 Z2103 109),Z3827,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4048⟩,⟨(R u65 Z452 65),(R u63 Z1563 63),(R (R Z3093 u59 59) u64 64),(R u65 Z452 65)⟩,⟨(R u80 Z755 80),(R u98 Z1942 98),Z3613,(R u80 Z755 80)⟩,⟨(R u82 Z1107 82),(R Z2195 u59 59),Z3863,(R u82 Z1107 82)⟩⟩,⟨⟨Z314,Z1375,Z2682,Z4120⟩,⟨Z528,(R u98 Z1739 98),(R u63 Z3246 63),Z528⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2005 u111 111) u119 119),Z3692,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),(R u48 Z2235 48),Z3896,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,(R u125 (R u109 Z2322 109) 125),Z3936⟩,⟨Z347,Z1421,Z2859,Z347⟩,⟨(R Z587 u16 16),(R u34 Z1810 34),Z3439,(R Z587 u16 16)⟩,⟨(R Z969 u81 81),Z2047,Z3789,(R Z969 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1239 57),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3979⟩,⟨(R u1 Z411 1),Z1446,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u1 Z411 1)⟩,⟨(R u109 Z657 109),(R u53 Z1868 53),Z3545,(R u109 Z657 109)⟩,⟨(R u53 Z1027 53),(R u34 Z2128 34),Z3831,(R u53 Z1027 53)⟩⟩,⟨⟨Z244,(R u82 Z1332 82),Z2653,(R (R Z4059 u29 29) u93 93)⟩,⟨Z501,Z1606,Z3117,Z501⟩,⟨(R u80 Z806 80),(R u98 Z1949 98),Z3620,(R u80 Z806 80)⟩,⟨(R u82 Z1114 82),Z2205,Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨Z320,(R (R Z1390 u95 95) u123 123),(R Z2697 u114 114),Z4163⟩,⟨Z533,(R Z1768 u33 33),Z3319,Z533⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2010 u111 111) u119 119),Z3719,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2242 48),(R (R Z3902 u29 29) u93 93),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1217,(R u48 Z2342 48),Z3946⟩,⟨Z353,Z1426,(R (R Z2883 u55 55) u64 64),Z353⟩,⟨(R u80 Z598 80),(R u98 Z1827 98),Z3463,(R u80 Z598 80)⟩,⟨(R u18 Z981 18),(R Z2059 u112 112),Z3794,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1286 u81 81) u93 93) u121 121),(R u57 (R u53 Z2499 53) 57),Z4028⟩,⟨(R u1 Z426 1),(R u62 Z1515 62),(R u62 Z2977 62),(R u1 Z426 1)⟩,⟨Z722,(R (R Z1901 u97 97) u117 117),Z3560,Z722⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u98 Z2157 98),Z3837,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R Z299 u66 66),Z1344,Z2664,Z4073⟩,⟨Z512,(R (R Z1631 u16 16) u64 64),(R Z3121 u123 123),Z512⟩,⟨(R u80 Z814 80),(R Z1979 u55 55),Z3641,(R u80 Z814 80)⟩,⟨Z1129,(R (R Z2221 u111 111) u123 123),Z3880,Z1129⟩⟩,⟨⟨Z330,Z1395,(R (R (R u53 Z2724 53) u55 55) u61 61),Z330⟩,⟨Z546,Z1780,Z3327,Z546⟩,⟨Z937,(R u48 Z2019 48),Z3726,Z937⟩,⟨Z1190,Z2257,Z3912,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,(R u109 Z2362 109),Z3957⟩,⟨Z386,Z1430,Z2904,Z386⟩,⟨Z619,(R u98 Z1837 98),Z3488,Z619⟩,⟨(R u82 Z997 82),(R u57 Z2080 57),Z3803,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1303 18),(R (R Z2619 u55 55) u59 59),Z4035⟩,⟨(R u65 Z446 65),Z1540,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u65 Z446 65)⟩,⟨(R Z748 u16 16),(R u34 Z1917 34),Z3575,(R Z748 u16 16)⟩,⟨(R u18 Z1081 18),Z2170,Z3859,(R u18 Z1081 18)⟩⟩,⟨⟨Z306,(R Z1365 u59 59),(R Z2673 u50 50),Z4108⟩,⟨Z519,(R (R Z1654 u95 95) u128 128),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z519⟩,⟨(R (R u80 Z825 80) u112 112),Z1985,Z3683,(R (R u80 Z825 80) u112 112)⟩,⟨(R Z1154 u55 55),(R u48 Z2228 48),Z3884,(R Z1154 u55 55)⟩⟩,⟨⟨Z336,Z1404,(R u53 Z2757 53),Z336⟩,⟨Z554,Z1792,Z3337,Z554⟩,⟨Z952,(R u48 Z2028 48),Z3760,Z952⟩,⟨Z1197,(R Z2271 u112 112),Z3919,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
