import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11745452199) (lf 68725987057693) (lf 3408249)) (node (lf 12013723795) (lf 12282380454) (lf 68727060930605) (lf 10469810204)) (node (lf 121506840682645) (lf 1581121) (lf 68727329235005) (lf 11677859886)) (node (lf 127005875314855) (lf 12396716465226405969936) (lf 3277117) (lf 15704342614))) (node (node (lf 1122439) (lf 97318524493969) (lf 63229100089443) (lf 9663963152)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 7584194609) (lf 704542)) (node (lf 18144022437905) (lf 811075) (lf 3293443) (lf 136351656640566)) (node (lf 7046766601) (lf 7852433429) (lf 3211591) (lf 15705350250))) (node (node (lf 5033517067) (lf 102816485367955) (lf 7047274567) (lf 136349106503696)) (node (lf 88520954929301) (lf 35738222026805) (lf 134156727894194) (lf 12885426211)) (node (lf 106113677861009) (lf 5436416071) (lf 3522841) (lf 12885606464)) (node (lf 129204361715851) (lf 66526426882133) (lf 3391835) (lf 136355146301546))) (node (node (lf 95667176423558) (lf 3825639445) (lf 136904835670185) (lf 128653061865496)) (node (lf 32437673615379) (lf 106115557187741) (lf 136905641074869) (lf 16241680498)) (node (lf 1417379) (lf 6241755211) (lf 3457327) (lf 15435874371)) (node (lf 11611234445) (lf 119311240331416) (lf 3211625) (lf 11611234445)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 139103053652125) (lf 3539321)) (node (lf 14161436819) (lf 100617260679318) (lf 130307900154029) (lf 10469900316)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 1711436585126035516) (lf 102266795671606)) (node (lf 127005875298439) (lf 7718232147) (lf 3408193) (lf 16912449622))) (node (node (lf 1368199) (lf 7084346957107568115856) (lf 8929260084949279064226) (lf 102264245534736)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 62129722695729) (lf 15435874334)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 3482023) (lf 12482953274)) (node (lf 15637815465) (lf 14832836821) (lf 3211601) (lf 16242221170))) (node (node (lf 1400971) (lf 133603213631667) (lf 128108608643239) (lf 10200834072)) (node (lf 720660063086346376) (lf 68723570860085) (lf 68727597867123) (lf 704547)) (node (lf 319523) (lf 5436416009) (lf 3408159) (lf 126456722931776)) (node (lf 8633913990596238000266) (lf 53332287348761) (lf 3244381) (lf 16912449648))) (node (node (lf 10035389090458612408328) (lf 12685058227) (lf 7315742819) (lf 138548666662936)) (node (lf 3959676955) (lf 103916399599773) (lf 2039929) (lf 16912769148)) (node (lf 1876137) (lf 7315529805) (lf 3309875) (lf 917571)) (node (lf 15906250925) (lf 190221686292506) (lf 3285391) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 138553297830044) (lf 3391869)) (node (lf 86321931657363) (lf 66524816023607) (lf 925803) (lf 286750)) (node (lf 157232310509594) (lf 12953551024) (lf 139104597410012) (lf 12214517814)) (node (lf 1384489) (lf 133055068520594) (lf 3547567) (lf 15704342624))) (node (node (lf 92919001325703) (lf 32439284441139) (lf 893029) (lf 9664380944)) (node (lf 47832446984199) (lf 103916399648923) (lf 1666395641519816786) (lf 16643981342)) (node (lf 53328528777233) (lf 1679561) (lf 3178761) (lf 126456320278586)) (node (lf 90068884478223274941366282) (lf 16443416725) (lf 3342675) (lf 16913309820))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 15503999142) (lf 102264782405656)) (node (lf 972865490711134344) (lf 35738221912093) (lf 139104933028083) (lf 1335397)) (node (lf 1368227) (lf 15638143177) (lf 3522847) (lf 136352327729216)) (node (lf 7315234859) (lf 66526963769429) (lf 3440993) (lf 7315234859))) (node (node (lf 3422724115) (lf 1098981675319574676) (lf 130307900334251) (lf 95667980976156)) (node (lf 102264984453258) (lf 139101174472885) (lf 1693419988130136120) (lf 11677491246)) (node (lf 1026919682631073954) (lf 7315496973) (lf 3506487) (lf 16643981379)) (node (lf 1433647) (lf 6510321749) (lf 3424627) (lf 1433647)))) (node (node (node (lf 2617319431) (lf 62126769446929) (lf 1585320401323098144) (lf 3383707)) (node (lf 117108525703317) (lf 35737953443865) (lf 876591) (lf 12482723870)) (node (lf 18144022470681) (lf 1597507) (lf 1139544861982818492) (lf 126456051843126)) (node (lf 3825606697) (lf 5704933397) (lf 3260741) (lf 16912449632))) (node (node (lf 1138699) (lf 92487031319405306755432466) (lf 1941733) (lf 126453501706256)) (node (lf 100065692762246) (lf 103366643826842) (lf 134706483716307) (lf 12214255651)) (node (lf 53330676293649) (lf 1876181) (lf 3178773) (lf 136351925076026)) (node (lf 129205167038635) (lf 1540279456911376406) (lf 3490135) (lf 136354877866086))) (node (node (lf 1187975) (lf 3825639475) (lf 66528037642281) (lf 10201333784)) (node (lf 2080612379) (lf 68723570745373) (lf 139104664576181) (lf 15704342563)) (node (lf 434221) (lf 7181262859) (lf 3309861) (lf 786499)) (node (lf 4094009357) (lf 103972048106303450790821912) (lf 3162467) (lf 4094009357))) (node (node (lf 10134659219) (lf 1396146674501828630) (lf 15772434602) (lf 10469531676)) (node (lf 85837127663781805736230924) (lf 139100905971869) (lf 16712106216) (lf 11677769774)) (node (lf 88859811084653856798556166) (lf 53331750395921) (lf 3391803) (lf 786518)) (node (lf 1360113478899417126) (lf 8389369933) (lf 3309941) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 68725718556701) (lf 3424633)) (node (lf 14161207443) (lf 12282380438) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 121508719763613) (lf 35738222010417) (lf 1711436585663037532) (lf 133052584837166)) (node (lf 100617059360903) (lf 1728595) (lf 3309885) (lf 917590))) (node (node (lf 10134560903) (lf 106114751783057) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 47832447000599) (lf 1531963) (lf 7584161873) (lf 786462)) (node (lf 35736342749209) (lf 1728707) (lf 3326211) (lf 138550679928886)) (node (lf 11879653543) (lf 14564368595) (lf 3342663) (lf 917605))) (node (node (lf 10403029131) (lf 133603213615283) (lf 7047274535) (lf 138548129792016)) (node (lf 119307280507029) (lf 35738222026797) (lf 134156727763122) (lf 12886237248)) (node (lf 88521156264080) (lf 7047028807) (lf 3391773) (lf 12885688384)) (node (lf 129205167022219) (lf 48934106603545) (lf 3440987) (lf 138554169589866))) (node (node (lf 1187857) (lf 7852204085) (lf 1049465172316979368) (lf 10201464856)) (node (lf 2080595987) (lf 139101174472891) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 1482915) (lf 7315497035) (lf 3522863) (lf 15436636262)) (node (lf 15906218155) (lf 6241804315) (lf 3309929) (lf 15906218155)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 138553297895628) (lf 3187075)) (node (lf 15944596496403) (lf 35737953558581) (lf 139104127393965) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 14020088509751603462204) (lf 105565330604086)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 3440961) (lf 827488))) (node (node (lf 11208417415) (lf 797232803100295312) (lf 8929278099347788546210) (lf 105562780467216)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 62129454063665) (lf 15704342558)) (node (lf 53330676293663) (lf 1646787) (lf 3514795) (lf 12483035194)) (node (lf 15637749897) (lf 16443449557) (lf 3244369) (lf 16643981413))) (node (node (lf 11476885643) (lf 133602945163411) (lf 15571149026) (lf 10939990040)) (node (lf 7969714099905612644488) (lf 68723570860077) (lf 112434528969722038816768052) (lf 1335382)) (node (lf 352291) (lf 7047159881) (lf 3440927) (lf 128655746220096)) (node (lf 1417261) (lf 66526426882121) (lf 3318163) (lf 136355683172466))) (node (node (lf 11879587985) (lf 12148170901) (lf 7315742795) (lf 10469228572)) (node (lf 102814874558611) (lf 139100906021037) (lf 66528305946681) (lf 100067235512366)) (node (lf 1482925) (lf 5436448781) (lf 3326259) (lf 1597552)) (node (lf 12684992653) (lf 190221686226970) (lf 3482023) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 53332555800657) (lf 3416479)) (node (lf 99516071190675) (lf 66524279136281) (lf 925799) (lf 1335326)) (node (lf 157232310509590) (lf 12953551008) (lf 139104597409980) (lf 12214599734)) (node (lf 3288670247) (lf 5973385299) (lf 3178821) (lf 917600))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 958565) (lf 9664462864)) (node (lf 100615582834835) (lf 102816351084699) (lf 1666395641519816754) (lf 16912449566)) (node (lf 53330676293661) (lf 1745097) (lf 3293449) (lf 128655343566906)) (node (lf 102816082665643) (lf 48934106587159) (lf 3359063) (lf 128658296356966))) (node (node (lf 11745239179) (lf 8929043885775664726162) (lf 1908841) (lf 105563317338136)) (node (lf 972865490711117960) (lf 68723839311917) (lf 136905641320661) (lf 1876131)) (node (lf 1400995) (lf 14564270217) (lf 3178789) (lf 138551351017536)) (node (lf 4094042157) (lf 53332287332377) (lf 3490145) (lf 4094042157))) (node (node (lf 1812127763) (lf 1499191) (lf 15839617250) (lf 100066027552796)) (node (lf 1286173) (lf 106115557073053) (lf 1693419987324829752) (lf 13087653934)) (node (lf 1368103) (lf 15906611405) (lf 3522871) (lf 16644595832)) (node (lf 3288719403) (lf 6510321741) (lf 3506547) (lf 3288719403)))) (node (node (node (lf 2617434119) (lf 106114751783085) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 954862087519248530) (lf 66524816023593) (lf 843823) (lf 12885426206)) (node (lf 18144022470673) (lf 581699) (lf 3162371) (lf 128655075131446)) (node (lf 3288670217) (lf 6241853525) (lf 3293509) (lf 15435874405))) (node (node (lf 1812045835) (lf 102816619602099) (lf 2007269) (lf 128652524994576)) (node (lf 1253401) (lf 103366643761306) (lf 134706483716275) (lf 12215148598)) (node (lf 88521223381137) (lf 1026937276964864194) (lf 3277077) (lf 138550948364346)) (node (lf 129204227498123) (lf 1540278906820018198) (lf 3539287) (lf 138553901154406))) (node (node (lf 1433745) (lf 4094074931) (lf 108807456308923179341512744) (lf 10201374744)) (node (lf 1946378259) (lf 95509714816837451367415836) (lf 134706483601589) (lf 15704809578)) (node (lf 827437) (lf 12175328511995280900106) (lf 3326245) (lf 1597536)) (node (lf 7315365933) (lf 136903762026649) (lf 3309923) (lf 7315365933))) (node (node (lf 10403094675) (lf 1396146674501730326) (lf 1941613) (lf 13087506460)) (node (lf 88521223397525) (lf 139100905906333) (lf 16712106200) (lf 15369355310)) (node (lf 100617059377319) (lf 62128917192777) (lf 3440955) (lf 827478)) (node (lf 97318524510375) (lf 8389369885) (lf 3342709) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 105181121531399715324264476) (lf 3449251)) (node (lf 12013756563) (lf 100617260679318) (lf 139104127639757) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 1441187618913452080) (lf 1711436585663037500) (lf 136351119769646)) (node (lf 127005875364007) (lf 5839167571) (lf 3350935) (lf 16241279062))) (node (node (lf 11208302727) (lf 106114751766673) (lf 133606435250403) (lf 95667175669776)) (node (lf 30238650327059) (lf 33539064487979) (lf 7584161841) (lf 827422)) (node (lf 53328528793625) (lf 1859779) (lf 3350935) (lf 105565599039546)) (node (lf 11342766217) (lf 14832804051) (lf 3162443) (lf 1876080))) (node (node (lf 11476770955) (lf 133602810945683) (lf 6913024071) (lf 85772107743256)) (node (lf 119307817394327) (lf 35738222026781) (lf 133605831098546) (lf 1335363)) (node (lf 105563922071696) (lf 5973352521) (lf 3522845) (lf 12885729344)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3490139) (lf 16241279088))) (node (node (lf 10035244966473436856328) (lf 4094074901) (lf 1117020815994978472) (lf 133051108442136)) (node (lf 32437673615371) (lf 103916399665309) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 1417385) (lf 5167996941) (lf 3162419) (lf 15704342595)) (node (lf 12685025453) (lf 6241738779) (lf 3244397) (lf 12685025453)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 121510263619740) (lf 3219847)) (node (lf 10182981059645284720658) (lf 35737953558569) (lf 1067481769849749676) (lf 136349911810076)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 139104664527069) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 102158438002440724053245970) (lf 3506497) (lf 1876064))) (node (node (lf 22541666230281) (lf 864788446778294416) (lf 827491) (lf 9664225296)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 1990771) (lf 917534)) (node (lf 35736342732825) (lf 1679555) (lf 3547567) (lf 12483076154)) (node (lf 1400875) (lf 14564368533) (lf 3293521) (lf 16644874360))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 127558852821158) (lf 95667712540696)) (node (lf 972865490711134356) (lf 68723570860061) (lf 112434676543674628493180980) (lf 786467)) (node (lf 417827) (lf 5973286921) (lf 3473695) (lf 12885819456)) (node (lf 3288703019) (lf 48934106505241) (lf 3375457) (lf 138554706460786))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 7181459531) (lf 10469269532)) (node (lf 102814874558603) (lf 139100906021021) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 1876141) (lf 7315628109) (lf 3359031) (lf 16241279043)) (node (lf 15906349229) (lf 190221015138330) (lf 3359091) (lf 15906349229)))) (node (node (node (lf 873787397950750854) (lf 35737416572945) (lf 53332555800609) (lf 3506557)) (node (lf 99516339626131) (lf 35737953542169) (lf 925743) (lf 11677319198)) (node (lf 157232243359766) (lf 106115489988768) (lf 139104597278908) (lf 12214640694)) (node (lf 3825541159) (lf 6241820755) (lf 3195205) (lf 16241279072))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 1876195) (lf 9664503824)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1666395641519685682) (lf 11677319203)) (node (lf 53328528744465) (lf 1745101) (lf 3375377) (lf 12483166266)) (node (lf 129204361732267) (lf 1540279456911474758) (lf 3408215) (lf 15435956326))) (node (node (lf 1187979) (lf 8929061900174174208146) (lf 66528037642343) (lf 13087473688)) (node (lf 1269787) (lf 68723839311901) (lf 136905641320629) (lf 15435874339)) (node (lf 1466531) (lf 15638012041) (lf 3227941) (lf 704579)) (node (lf 3288702989) (lf 66526963769417) (lf 3514795) (lf 3288702989))) (node (node (lf 3422773267) (lf 11437233557518980268054) (lf 129758144512170) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 136905641238745) (lf 11677646894)) (node (lf 30239724199943) (lf 15906480269) (lf 3211577) (lf 16912449603)) (node (lf 3288719399) (lf 8389402717) (lf 3539315) (lf 3288719399)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 1237015) (lf 66524816023577) (lf 7584194665) (lf 548894)) (node (lf 35736342749213) (lf 614467) (lf 3187075) (lf 12214730806)) (node (lf 3825541129) (lf 7852466261) (lf 3342661) (lf 15436914790))) (node (node (lf 5033271307) (lf 100617462112403) (lf 1892455) (lf 9664593936)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 134706483585203) (lf 12482723875)) (node (lf 106113677893785) (lf 12027736542807803314182) (lf 3375385) (lf 12885450816)) (node (lf 102816082649227) (lf 1777753) (lf 3293529) (lf 15704391786))) (node (node (lf 1433739) (lf 7852171315) (lf 136904835915977) (lf 15369175064)) (node (lf 1946378251) (lf 106115557187765) (lf 139104933028053) (lf 917539)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3162407) (lf 1597541)) (node (lf 11879686315) (lf 136903761928345) (lf 3342691) (lf 11879686315))) (node (node (lf 12013707411) (lf 1396146124410372118) (lf 68727060930667) (lf 10469687324)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 16712007896) (lf 126455514972206)) (node (lf 127005338443943) (lf 53331750363153) (lf 3506491) (lf 1876054)) (node (lf 11879702699) (lf 68725987057749) (lf 3252619) (lf 11879702699))))) (node (node (node (node (lf 1335431) (lf 35737416622125) (lf 139103053717661) (lf 3506553)) (node (lf 14161240211) (lf 12282282134) (lf 139104127639725) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 1711436585662906428) (lf 138550143057966)) (node (lf 127005338427527) (lf 7718215763) (lf 3375425) (lf 16643981398))) (node (node (lf 1237127) (lf 106114751733905) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 7583965233) (lf 1875998)) (node (lf 35736342749201) (lf 630857) (lf 3449251) (lf 13087752250)) (node (lf 15637749927) (lf 16443416787) (lf 3342667) (lf 16241279077))) (node (node (lf 1269899) (lf 102816619585683) (lf 6912794663) (lf 10200793112)) (node (lf 119307817394325) (lf 68723839311931) (lf 2007157) (lf 1597603)) (node (lf 105563922038928) (lf 7047094345) (lf 3359007) (lf 15369502784)) (node (lf 8633859947400709554314) (lf 66526963769431) (lf 3539291) (lf 16643981424))) (node (node (lf 10035389090458612408332) (lf 7852236853) (lf 1925227) (lf 136349643374616)) (node (lf 2080595979) (lf 139100906021045) (lf 9298276040562678857908) (lf 16912449571)) (node (lf 1482921) (lf 6241787981) (lf 3277107) (lf 15705071722)) (node (lf 11879686285) (lf 190221686292554) (lf 3309933) (lf 11879686285)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 138553297895580) (lf 3375485)) (node (lf 10182981059645553156114) (lf 35737953558553) (lf 1135037413527748780) (lf 138548935098396)) (node (lf 1288047087694594070) (lf 106115489988768) (lf 139104664527037) (lf 13087719478)) (node (lf 8486322021408760414342) (lf 116562394103954) (lf 3522881) (lf 15435874400))) (node (node (lf 9740205152083657170950) (lf 1466419) (lf 860261) (lf 13087408144)) (node (lf 47832447049751) (lf 103916399648939) (lf 64329148424243) (lf 16241279006)) (node (lf 53328528777241) (lf 1745091) (lf 3383707) (lf 15369453626)) (node (lf 32438747488267) (lf 16443482325) (lf 3162451) (lf 16912449637))) (node (node (lf 112710479126669) (lf 6863008549520194945170) (lf 15571148966) (lf 100065759117336)) (node (lf 972861642219094152) (lf 68723839311925) (lf 112434676557187076642734132) (lf 1335392)) (node (lf 811043) (lf 7047028745) (lf 3490079) (lf 133053792796736)) (node (lf 4094009387) (lf 66526426882073) (lf 3408225) (lf 138555109113976))) (node (node (lf 1204243) (lf 16443220149) (lf 7181262891) (lf 10940022812)) (node (lf 85772310036618) (lf 106115557138589) (lf 1693419988130267192) (lf 105564793733166)) (node (lf 1876149) (lf 6241755149) (lf 3424567) (lf 16241942642)) (node (lf 15906218125) (lf 1810525) (lf 3391859) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 62126769446953) (lf 1585320401323098192) (lf 3539325)) (node (lf 99516339658901) (lf 66524816023605) (lf 876647) (lf 12214255646)) (node (lf 1318945) (lf 12953452704) (lf 139104060407996) (lf 15369420854)) (node (lf 7046766631) (lf 7852433491) (lf 3227973) (lf 16643981408))) (node (node (lf 900812294115631238) (lf 92487031301390908245950482) (lf 1908965) (lf 15369109520)) (node (lf 83573018345606) (lf 103366643826858) (lf 1666395090623021106) (lf 11678277678)) (node (lf 53330676293657) (lf 1876173) (lf 3457297) (lf 133053390143546)) (node (lf 102815948431499) (lf 1540279456911474710) (lf 3424599) (lf 133056342933606))) (node (node (lf 11745239175) (lf 8929061901273685835922) (lf 66528037642313) (lf 10201251864)) (node (lf 32437673631771) (lf 68723570810909) (lf 139104664576213) (lf 15436374118)) (node (lf 1859747) (lf 5167996939) (lf 3260709) (lf 1597526)) (node (lf 7315267629) (lf 66526963769369) (lf 3539297) (lf 7315267629))) (node (node (lf 5570453523) (lf 1396146674501828646) (lf 15839617194) (lf 105563585773596)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 136905574121688) (lf 11677728814)) (node (lf 56628540203047) (lf 62128917192781) (lf 3359035) (lf 16913031292)) (node (lf 3154468903) (lf 6510321693) (lf 3277173) (lf 3154468903)))) (node (node (node (lf 4765048839) (lf 106114751783081) (lf 1859683) (lf 9663922192)) (node (lf 30238650343447) (lf 66524279021593) (lf 7584194641) (lf 1597470)) (node (lf 53328528793629) (lf 680003) (lf 3285391) (lf 133053121708086)) (node (lf 7046897705) (lf 5973385237) (lf 3162439) (lf 15704342629))) (node (node (lf 5033385995) (lf 133602945179827) (lf 7047274595) (lf 133050571571216)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 134156727894226) (lf 12483584058)) (node (lf 106113677893777) (lf 1646665) (lf 3424537) (lf 13087801408)) (node (lf 129205167055019) (lf 53332287348821) (lf 3359067) (lf 133056611369066))) (node (node (lf 1433735) (lf 4094107701) (lf 136904835915945) (lf 126454038577176)) (node (lf 3959660571) (lf 106115557187757) (lf 139104933028021) (lf 1335408)) (node (lf 1384611) (lf 5436448843) (lf 3326251) (lf 1876163)) (node (lf 12684992683) (lf 136354006204616) (lf 3178857) (lf 12684992683))) (node (node (lf 10403111059) (lf 100617327796375) (lf 68727060930637) (lf 10469769244)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 2072701) (lf 128654538260526)) (node (lf 100616656707719) (lf 62128917192721) (lf 3522875) (lf 15435874390)) (node (lf 11879702695) (lf 68725987057741) (lf 3375481) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e10782190ddd 0x83c312820d0c55 0x1ed424a86fc841f 0x124c24d87008dfb) (w 0x151a37ec6fd0fa3 0x1f562c387d38c32 0xf5c33147d7821e 0x43a3ecc7c70f26)) (q (w 0x1ce409587db81d2 0x12403047dd8d62 0x163e296858e8fbf 0x153c185852b0b19) (w 0x1f8e06a82b88fc3 0x162c3f2c6050c05 0x13c429686088fcf 0x109422547e98aa2))) (q (q (w 0x1fb630285d08fd7 0x4ac20e46038c06 0x1fc63e985cc8fdf 0x18642ff47f38226) (w 0x1fde30c85cc8feb 0x18e22bbc6190aed 0x187a3fcc7b506fe 0x15b23fdc6ad06fe)) (q (w 0x69c23247f58fea 0x154629685508ffb 0xa1a3ffc2490505 0xc2a400c0b50306) (w 0xfdc3444803841a 0x15842f5854c900b 0x202605787da900f 0x6fc34c480b8256)))) (q (q (q (w 0x2cc141480d8d2a 0x204604e8282901f 0x1ed2409c32508e5 0x44240ac491092e) (w 0x2066095881781d2 0x1ed63da81810e39 0x206e09581270c65 0x20760aa824d0029)) (q (w 0x154c2b2c60b0ac9 0x9da40fc15d046e 0xb1c18248218522 0x1f8e15f87e2860b) (w 0x208e092809f0225 0x20960ef81e30a25 0xa9c413c5770b0d 0x20a609582c7060e))) (q (q (w 0x1132415c54b0225 0x1344261482d830a 0x20c63ea8112905f 0x184c2e748338612) (w 0xbb415c48358c22 0x1d5c3658014906f 0x20ee297860e9073 0x16342e9c5d50ba5)) (q (w 0x15ba41fc41b107b 0x20ec2a345278a4e 0x21063f8841a8a8f 0x162630886130b11) (w 0x17342dfc6190b7d 0x2116295857c9087 0x15242bcc6130af1 0x211642285c4908f))))) (q (q (q (q (w 0x52424c5bf0c1d 0x52425c6e90eee 0x52361c73f0d86 0x52367c6cf0eb6) (w 0xbf235fc7270d7e 0x2136189831703ca 0x156c19485250b39 0x145c0f48314909f)) (q (w 0x14a42b0485185ea 0x158636980148a53 0x13c2369c6190ad9 0x8bc15448538fce) (w 0x215e295857090ab 0x144242cc54f04f6 0x16da42dc4390876 0x217e2a5885d8c0a))) (q (q (w 0x18642d948618772 0x152a431c5ff0b67 0x1fc05c48658a4e 0x1c3c35d801490cf) (w 0x158e29685628d77 0x1e1a434c21b0629 0x21ae3a087110522 0x1c82436c1850511)) (q (w 0x21be3898711078e 0x1842438c5b30b99 0x14ac2a748738c26 0x153e0d381708a57) (w 0x1c4c3a182910f2d 0xb7410f817090eb 0x1ca43be86cb0dea 0x86c0b8487783ca)))) (q (q (q (w 0x8e428f856690f3 0x1b2c0b8451f8aae 0x164c19445678efa 0x10e421d85128d97) (w 0x1ec4374817090f7 0x125424d845a8dd3 0x574292855a90fb 0xca4130859d0a4b)) (q (w 0x21402380148ab7 0x21fe0d982bb056e 0x21e2440c4d109f5 0x77415b4879843e) (w 0x153a441c2df0622 0x13ec27e843b09aa 0x10ec260454f82a2 0x12c15b4885886a))) (q (q (w 0x20f418448878572 0x1bdc0de86ce9113 0x22360df82029117 0x1302447c1bf08ed) (w 0x109423a489189a2 0x225630985c09127 0xfa244bc4250989 0x134427b48998712)) (q (w 0x15bc302882a9137 0x5440aa82808adf 0x227e1348280913b 0x22863b184930ed5) (w 0x22740c2889f10f1 0x1ab424886aa90f3 0xb1c162868e913b 0x1cc416286849147)))))) (q (q (q (q (q (w 0x1a2c1628736914b 0x1a7c02e8014914f 0x22ae19284509153 0xaea3f0c7e10225) (w 0x52456c1bd008e 0x26a457c6b70de6 0x36433f426b84d6 0x10d421d84be9163)) (q (w 0x6360a8818c9167 0x22d624b84930f79 0x22de16e823b056d 0x22e621b843b09f1) (w 0x22ee05982470505 0x22f63de84990e01 0x22f424a84910dfd 0x1bd41e387048dff))) (q (q (w 0x1bdc24c8790917b 0x19fc1fd8798917f 0x77c0f684769183 0x2316105830a9187) (w 0x17b22f8c6050be1 0x162418346198c32 0x232611782b6918f 0x180241dc83b0bd9)) (q (w 0x182c28d460190e6 0x23361eb84f09197 0xae2467c4c90d61 0x184c2f748d1857e) (w 0x14bc2f684b28bdf 0xeb61d6809a8a5f 0x1aca2f6c353006d 0x146c00048cf919e)))) (q (q (q (w 0x1fd4279451b8a3a 0xafc183451d84f6 0x199a469c2b90b0e 0xaaa46ac28f0522) (w 0xa3c3844827904e 0x14b6296857e91af 0x10a22bfc2931199 0x140a214c157086a)) (q (w 0xa4418548cd8802 0x131c15f851491b3 0x2376148869a91b7 0x237e1f784c70a29) (w 0x238628b826f0a21 0x16ba471c2350551 0x16922d7c5930c16 0x114c27945a58c16))) (q (q (w 0x239e171851491cb 0x1c04474c20b0c79 0x23b60f8820d11d7 0x1d42475c20f11d5) (w 0xb3433b48ef8526 0x23ce0b5822c91e3 0xd4e1d583530675 0xaf247ac3cf09e1)) (q (w 0x6a427e48f7845e 0x1954325801491f3 0x446585928c97 0x57c00a48cb8652) (w 0x23ee12482bc82bf 0x1442427c84f02b9 0x10d421348fd8756 0x22264448418884f))))) (q (q (q (q (w 0x103e20783350821 0x12fa208c37f0839 0x147c0ae48ff875e 0x24063f884188a3f) (w 0x2840874903821e 0x241e12484c4920b 0x1522484c23d0505 0x211c088490b8c26)) (q (w 0xa7c05f490d8552 0x211c155402d805a 0x15be2b78278921f 0xc1a488c2d5060d) (w 0x21c420e485390a6 0x4f418949138772 0x170648585c0922b 0x242e07483eb0fb6))) (q (q (w 0x245e136826f056d 0x43a48cc7f10839 0xf24430491b81ae 0xfaa48ec9050142) (w 0x210c20c491f87ea 0x17542f9484387d2 0x169a490c5c50962 0x41ad85230b0a)) (q (w 0x249612484c09247 0x11e2493c4d308c9 0x215c2dc4929884a 0x219413c485784f2) (w 0x1062495c10f10cb 0x44a2dbc5b70fda 0x24b61db87ed90be 0x43a497c919021d)))) (q (q (q (w 0x24c6057886190c2 0x19c2499c227062d 0x5fc143493585da 0x24e61708914926f) (w 0x24522cec59d0651 0x249c225493b85ee 0x12fc26b848f02ca 0x1bec37e8335084a)) (q (w 0x15b63fb856c89af 0x16e23fbc2790832 0x163c48845b98baa 0x16442b949278bae) (w 0x24f616682a88ae7 0x44249fc117062d 0xac0c649418fe2 0x112a4a1c2810506))) (q (q (w 0x9b40b884e708be 0x1bf421284bf098a 0x135c19d84850912 0x135e37986fb0d6e) (w 0x164a4a2c0af021d 0x164e19485d90c16 0x17e24a3c4c709f5 0xca4266859b0b96)) (q (w 0x174442e83b69293 0x25361d184fa9297 0x13f24a7c0830505 0x12240b8495188be) (w 0x254e1d384d50676 0x11324aac95109f6 0xcea4abc45f0302 0x253624284d1129a))))))) (q (q (q (q (q (q (w 0xdfc08b806d0c49 0x184c2e784170832 0x18461fa85030c22 0x18422cbc5970651) (w 0xdd422681a50346 0xe9c4a9833b08be 0x1bf4212847b098e 0x1bcc26b894d0e0e)) (q (w 0x11e2308c6b70df6 0xe3c19a848f03c6 0x109430884c10112 0x135c4a687010dfa) (w 0x2552308c6fb0de6 0x135c37e8611077a 0x1bdc35b86fb0de6 0x112c3fe845089af))) (q (q (w 0x109437d84d70c23 0x134428844d78dfa 0x1ff60d684768d6f 0x118a4a6c5cd0835) (w 0x8fc2614953834e 0x131c281495589aa 0x3a41f5495989f6 0x166e2cd832892b7)) (q (w 0x12fc262826d09cd 0x257e30184ec92bb 0x1bb24b0c3bd09f5 0x24d607480d9126a) (w 0x1bba2d7c5af0651 0x17542e249638612 0x175649384188b8b 0xfa2493c2bf0621)))) (q (q (q (w 0x1094239496581aa 0x25a606a82bc92cf 0x25ae141802b0501 0x9aa214c3250851) (w 0x55c213426b80fa 0x9560aa8254884f 0xe3a0c5c1510315 0x10ec271438f8646)) (q (w 0x139621d84e489c7 0x94a215c1570855 0x54c0e2425382aa 0x7260a981c8838b) (w 0xe420e3c153038d 0x5440c743918646 0x95e0aa8256831f 0x93a128c15504a1))) (q (q (w 0x10ec273424f82aa 0x123621c848c89cf 0x1192231c43708c5 0x10e42474465886e) (w 0x23ae18088ea891f 0x6c21a9c43b06a5 0x10bc22d41b18296 0x133621984cc88b7)) (q (w 0x133a1adc31d06b5 0x10cc26544cf8866 0x8e60a682388997 0x120a11bc14d046d) (w 0xc7c1c644838862 0x5e60a48178871b 0x108a19ec31b0679 0x10bc43e414f829e))))) (q (q (q (q (w 0x21f605a89368847 0x248a40fc14d103d 0x1a4c4544923863a 0x21fe0b0887e9153) (w 0x249bc1210fb5 0x148c00045218a42 0x148e2a9815c8003 0x5722a9c55502b9)) (q (w 0x15640ae45558aae 0x155e2ca832882bb 0x150a194c5990651 0x181429f45438c26) (w 0x14de2f585368a7f 0x15122a0c5910a81 0x182c2ec45458b22 0x1646305859e8ab3))) (q (q (w 0x155a2aec60b0ab9 0x17f42a945578c1a 0x16562fe85968aa7 0xca22aac5e90aa9) (w 0x172c29943298bd2 0x165e2e585ac8a67 0x14822ccc5cb0b79 0x172c2cd45218b96)) (q (w 0x157e2c2855e8b37 0x22b5c5850ad5 0x54400a40018b0a 0x58e0b1801482a3) (w 0x520abc1570029 0x55400a415382a6 0x5860b0801482ab 0x522c2c6c50029)))) (q (q (q (w 0x1a4c00a459f8da2 0x16f636b80148b5b 0x522e5c6e10029 0x19bc00a45d98dbe) (w 0x17ae37280148bd3 0x522fec6db0029 0x1c0b840158c46 0x360068170800f)) (q (w 0x5c2008c01102e1 0xc840a741718d8e 0x1d7c2b0414f885a 0x109e1928426885b) (w 0x55a215c4350855 0xc642c24157864a 0x15863ae859e8633 0x16b20b8c75f02e1))) (q (q (w 0x1d8c2de45858d3e 0x16b63b785ca8b3f 0x17a22dec76b0bb1 0x1dcc2f545cb8cf6) (w 0x17a63b385fc8bb3 0x247200ac62f0029 0xf042cd45eb824a 0x15e415443c18796)) (q (w 0x181606f893c8bfb 0x182e006800702a9 0xc1a306c0e91209 0x12c0e34613858a) (w 0xae40ef81c68c47 0xbf4189462f857a 0x19ee2e081108cdf 0x1a4e2788863076d)))))) (q (q (q (q (q (w 0x15221e0c3c102b9 0x1f9427945fd8bfa 0x1b1e06c89448d8b 0x1312368c3a511fd) (w 0x12321d3c4c1074e 0x236bc51503da 0x1b6e08980ad014e 0xe3a36fc2d30a49)) (q (w 0x2241c746e18106 0xc2c3f384f28dcb 0x4400388ae8ebb 0xe0c26147e7801a) (w 0x247606c890491ff 0x145a49ec22f0505 0x2bc3f0496d85c6 0x1a4e051869292df))) (q (q (w 0xfa24b8c5c107d1 0x141c3028973895e 0x25de23d847292eb 0x14524bcc2351255) (w 0x78c247497b85da 0x28c1db497d88f2 0x2606014815092ff 0x1a4a4c1c22f1021)) (q (w 0x236c27846938526 0x16cc2c785ff060e 0x166c2f349858b76 0x26260ed89878906) (w 0x262e1da84450961 0x11fe240847f109d 0xc5c18981e50455 0x263626e84fa8903)))) (q (q (q (w 0x14424c7c0d5021d 0x37c4ba46d78dae 0xfec1f4497587f6 0x2244a7499181b2) (w 0x248649083e6929f 0xe323f3c6fb0fcd 0x67c22d45af8b5e 0x101c204833a9327)) (q (w 0x23f61d488fc880f 0xae22f2c5e50905 0x164c0a7499584da 0x265e1c183e88b27) (w 0x25724ccc2f70ddd 0x98c266499b884a 0x1302266c4ed09e6 0x604143499d89b2))) (q (q (w 0x13b44c984f0933f 0x268611387e69327 0xb4c28281d70611 0x141c41a84189347) (w 0xc1c41e8418934b 0x78c198848e934f 0x10944b3847909ae 0xaf417581c69353)) (q (w 0x252e4a584189357 0xaf415d826904a5 0x26be420810e935b 0xaea4d8c22f04f1) (w 0x26d60e189b381da 0x11e423981b9091d 0x26e61248280936f 0x34406980790135))))) (q (q (q (q (w 0x26f64b8810e9377 0x26fe20d88350a11 0xcea4e0c45d0895 0x13924e1c3dd07b6) (w 0xbbc4d049c584da 0x268648a831705e6 0x145a4e3c4e509f5 0xcea4e4c4871186)) (q (w 0xc1a4e5c517090a 0xb1c18449cd858e 0x274626f84f8939f 0x274e24382eb0a2d) (w 0x275626f82e70a29 0x275e15d808504a5 0x91c14449d9856e 0x121c17d851693b7))) (q (q (w 0x137c4a887e693bb 0x278626f87e693bf 0x278e17c82fb0fcd 0x19c24f2c2c71111) (w 0x279e1f783f713ba 0x141a4f4c4d509f5 0x6e415b48c7918e 0x278c33849eb8492)) (q (w 0x278e1f783f70a2a 0xae24f6c09f021d 0x90c26149ef8492 0x1b9426049f189aa) (w 0xb7c18846e5897e 0x25d6166897493e7 0xcf24fac1a908c5 0x449185a3064e)))) (q (q (q (w 0x7401f807380e6 0xedc1da83e707d2 0x168e0f181c4864f 0x22ba4fbc193109d) (w 0xd6a4fcc05900aa 0x133a2d2c6cb0b4a 0x27ee25884b704ba 0x25624fec4dd0675)) (q (w 0x53c4fd4959893e 0x166c2fb85db13f7 0x7403945db8652 0x1ce01f83b5076e) (w 0xae24bfc3c912fd 0x280613689ff84de 0xedc1da801d0679 0x13b424e8502803b))) (q (q (w 0xe2419343b58992 0x21cc3f283b4864f 0xed620b85cf0ba2 0x105e27984a50615) (w 0x141a24ec143062d 0x180c20c4a038992 0x16862ab85a08c07 0x84e10982170a49)) (q (w 0x128c281860109d9 0x85e26483b5093e 0x44a1dac0d50221 0x26643384601815e) (w 0x96612c881e940b 0x132a40fc13f0625 0x1faa503c59b0bf2 0x15443ed4a0988a6)))))))) (q (q (q (q (q (q (q (w 0x99c1ce8a069417 0x205a133c5090a06 0xcd41ef439d9202 0x93415e43df8662) (w 0x16cc2df8326941b 0x106a193c4190b9a 0x16fc2e7860f12b2 0x25da4acc3e7112a)) (q (w 0x21cc2588503083e 0x283e2e685cf0c32 0x169401f867b07d1 0x131c507841b06ee) (w 0xf1434a86f909f6 0xef445e8959077e 0x1ad4233843d064e 0xfe37a83890de2))) (q (q (w 0x1bf24acc0e70b49 0x1c0c38386f7007e 0x19c201fc6ff0e02 0x193431286ef1342) (w 0x494094812b023e 0x1a5437b803f022e 0x19364d486fc807f 0x1bfa4d0c5510225)) (q (w 0xd7c4ac464d8c9a 0xfa4acc3e707d2 0x45c189403f8c9a 0x26a609586ef0c9b) (w 0x13da507c493064d 0x6e419d89df08ba 0x1bb41ae82bb131a 0x35449a80e90bb6)))) (q (q (q (w 0x18641f486fd0926 0x1be437d86f30b7e 0x13a438084ff0de2 0x124c2ed46ed88ce) (w 0xddc4ac85c30be2 0xefc37685cd0836 0x119c50783bd078a 0x13fc35a86f10df2)) (q (w 0x1bb627487010712 0x119c37688bd141d 0x1ad437887010dfe 0x166c2fc46ed8dea) (w 0x1a543768702926b 0x210c03983e68ddb 0x124c21284bf0706 0x16fc2d984670dfa))) (q (q (w 0x1344039c4190b9a 0x256638086b50de2 0x1bf42638a0909d9 0x1c0435a86f100e6) (w 0x1c1420c85d10fca 0x1ce37686f512b2 0xef435ac8811179 0x1bdc01f86ed00e6)) (q (w 0x28144d440738dfe 0xfc039812b023e 0x1c1a01fc6f70d2a 0x1ce01f86f707ea) (w 0x115c376c95f0839 0x164400e495986f6 0xbdc4b1495f8d96 0x16e42f94963857e))))) (q (q (q (q (w 0x12d22edc5db12be 0x8bc4f1898d898e 0x1bac14382830302 0x18641db809d015e) (w 0xdec20e85cd0b66 0x1bc437c84e90bb6 0xe241f883f309fe 0x278a2edc43d08ce)) (q (w 0x256437584c7133e 0xedc4af809d015e 0x1bc437c85cd0b66 0x256621e83f107e6) (w 0x129c26389630a29 0x53c2c785ef0962 0x257c2ac85bb0b6a 0x256420e837b0d96))) (q (q (w 0x1c0434a85db0e0a 0xfcc1f786f10df2 0xfc1fb867107e2 0x1c0c37a83890dee) (w 0x1bf421e807308ce 0x27844f145db8dfe 0xfc4a886ff13ce 0xef445e86fd0dee)) (q (w 0x176e03986f70bb6 0x9b422581a70fcd 0x109426284bf08a2 0x1adc4e084d68fcf) (w 0x282426644d7884a 0x166c2d985f90bfe 0x256420e837b12be 0x1f9c26b83830e0a)))) (q (q (q (w 0xfbc37886f9087a 0xfc41f984ad09fe 0x1cc2ed870113ce 0x1a5437e86f7007e) (w 0x1ca26bc6ff0dea 0xef437b85db0d6a 0xe241db44d789ae 0x4ac4cc89a88bb7)) (q (w 0x135c1fb86710d2a 0xfe03986f7007e 0x24b2039c81d0571 0x19c605084d78712) (w 0x13ea35ac8450555 0x137c28a46f989be 0x1c1604f856e8e03 0x144a3f3c4d90a29))) (q (q (w 0x25c44a248bd83d2 0xeac27249598712 0x26924ccc4f912c7 0x13024d4c4010262) (w 0x37c1f449df884a 0x278e4a3850693c3 0x542308c4250c21 0x19ca4f3c02b0106)) (q (w 0xfd41fb872305da 0x27961fa89e4940b 0x156a504c1c108ed 0x6640ea836b073e) (w 0x17521cfc0f701ea 0x130c38f455b8802 0xb5420088888bab 0x284e14e87209423)))))) (q (q (q (q (q (w 0x54a50ac1bf0579 0x20fc4e74a178096 0x116423f483f87ea 0x13242ea445788ae) (w 0xa744d34459898e 0x39400045d587ae 0xb3c183400181c2 0x98c28340e1852e)) (q (w 0x148a072c2cf060e 0x273a131c2070412 0x148250cc2c7104e 0xc1a50dc0e301ce) (w 0x57214ac2c1052a 0xaf2103c2070412 0x1aea104c2bb04d2 0x287638b8011001a))) (q (q (w 0xfc41f985b312bd 0x104438885cd0712 0x16c34b86270252 0x1bac24987150e1a) (w 0x1c6c3f5871f092a 0x1c7424984910e32 0x257e1a8833f077a 0x1ae438683270e21)) (q (w 0x1a5c02d86270252 0x119c38e84950dd6 0xef438c87eb0e3e 0x1c724afc35112be) (w 0x288638d8a1f8922 0x124c38e495f92be 0x257e389895f1447 0x2872512c3f71085)))) (q (q (q (w 0xe8c25f4a1d800e 0x13d43724a278756 0x1fac2128611144e 0x1c24176851689eb) (w 0x1c8c3398817090a 0xfbc1fa83f70aa2 0x4a420e8a0f0bae 0x1c44389862706fe)) (q (w 0x1ae4386805b0d2e 0x184624a86eb08ce 0x205c28a8a050e11 0x175c1fa85510e46) (w 0x189c0948411141e 0x1bac35c870d00b6 0x1c443898697092a 0xcec1d583a908ce))) (q (q (w 0x1c6427a871f0c22 0x1c5c4af83bd0926 0x13d638e8a210e1e 0x11e2308c1bf0575) (w 0x1094513470f8852 0x283e1d1838e92bf 0x1fba514c2690a29 0xe8c3704a2b90e2)) (q (w 0x28b612182b68dc3 0x2872266c9350999 0x93415c49358e2e 0x28be1778312943b) (w 0x25f64b3842512f9 0x28c612184d50981 0xada519c17d0405 0x106251ac2bb010a))))) (q (q (q (q (w 0x7ac0284a378b9a 0x4420f5c1070212 0x4c43354a3981b2 0x28ee11a84b28263) (w 0x114422981730a39 0x9c0aa4a3d8896 0xc22520c081147f 0x2040aa4827904e)) (q (w 0x12fc136824e9487 0x6f44d64a45898a 0x291e0c28286935b 0x112c22881a70315) (w 0x11e42d184729493 0x292e1b9840c8b47 0x12d2526c5150a26 0x22e43d64a4f846a))) (q (q (w 0x26ae4d582b894a3 0x3d2529c2d3109d 0x1b92045c0db0116 0x13ec51380db89a2) (w 0x289c3724a5589a2 0x296605783b694af 0x1d0c34d81290c55 0x297606c868894b7)) (q (w 0x13ea52fc0af0add 0x88c3a74a5794ae 0x1c2d64a618c7e 0x182a531c7a9001a) (w 0x1afa532c21f0436 0x1afe397800d000e 0x1c0a981510405 0x32533c171001a)))) (q (q (q (w 0x1a9c0034a698d4e 0x29ac534858494d7 0x80c023898094d3 0x29ae1c488429303) (w 0x54a35fc0110d7d 0x28d44c04a6d82e2 0x299e0088a6694df 0x6cc537ca6f0575)) (q (w 0x1a9c0088a6894e3 0x144c1d784e294d3 0x3400886c289c7 0x13c2539c747000e) (w 0x77c15c46038c06 0x10942284a75857a 0x29e6212844c94ef 0xbac24384e313a5))) (q (q (w 0x274e17589d889c7 0x11d253dc3a5071d 0x29fe0da8a7d890e 0x2a061fa83f70d1d) (w 0x2a0e39583f70ce9 0x176a542c4d10a25 0xeb406445b78b6e 0xb7418943ad81a2)) (q (w 0x12361b9848c950f 0x2a2628a8513037e 0x4416e82410569 0xad60fe821b043e) (w 0x23fa545c1bf08f1 0x130c3a748ff898e 0x230654088c0951b 0x287650e80870985))))))) (q (q (q (q (q (q (w 0x1236289848d0a29 0xa1c547ca410501 0x1aa424d86949523 0x254a549c1890306) (w 0x2a5627c84fb06a2 0xeac199895309f9 0xae254bca9509ca 0x9b413789170096)) (q (w 0x78c0f482029533 0x2a7602481c89537 0x144a54fc2e30621 0x1aaa550c4df05ce) (w 0xbe428a4aa3892e 0x2a9e1fa8418954b 0x1132554c3510fd5 0xf3c3494aab88be))) (q (q (w 0x1194198897c8d27 0x130426a897d89b2 0x6ec5248a69047e 0x11440d380030382) (w 0x16120ddc7eb084a 0x13040e28089030e 0x2ab626a8a31097e 0x90c2c281870389)) (q (w 0x25f425f84c10112 0x69c0f18a69155a 0x6ec3f5842508a2 0x6ee212847912ce) (w 0xef41e384fd0d61 0x2ab616f82ba92fb 0x2abe3c683c714a1 0x2ac61e383cf0cb1)))) (q (q (q (w 0x2ac433383c90f2d 0x1de41eb86569567 0x2ade10f8316956b 0x9b425e808904a9) (w 0x2acc55a8786897b 0x2ae613682809567 0x198241dc83b0a09 0xc4255dc7910792)) (q (w 0x80a55ec21b05ea 0x86c5344abf8092 0x2b0e1e486a09583 0xa1c140808104a9) (w 0xbcc1778a68958b 0x2b261ba8050958f 0x42408685170086 0x4360dd86ae8087))) (q (q (w 0x4644f64acb8d52 0xef427e8ab293db 0x157e2af85a6959b 0x206c30f81390d45) (w 0x169e270833a8273 0x206e4e1809701a5 0xcc6198833507c1 0x279a215c3250855)) (q (w 0x10dc4a949e78646 0x27e602d89f892a7 0x2ad209cc13914b5 0x443054a5b9562) (w 0x247608c891c8c17 0x2572271c16b09c5 0xc7c2d7495d9166 0x281e2198a068b5f))))) (q (q (q (q (w 0x2a522d2c31d0b49 0x4cc5084a959172 0x206e0b7881a9423 0x115a23fc43108fd) (w 0x5c43054457885e 0x28761268a1c8c17 0x17524d6c00b1359 0x1cbc35f45d5826e)) (q (w 0xe9c27384c08d7f 0x2ac616a88c68e5f 0xc4255ac5d30831 0x78c0e44acf85e2) (w 0x632568c203157e 0xa1a0c6c255000a 0x12c4c04ad3804e 0x1b4636886e495ab))) (q (q (w 0xa02454c05f1151 0x442ec4ad7847a 0x1eb456cc007001a 0x2b762ed877895b7) (w 0x13243c44adf8f2a 0x1fc0774ae18f0a 0x2644424850695c7 0x2b9601380b69093)) (q (w 0x50a573c0ff0285 0x1fc15c4ae980b6 0x22dc31182b895d7 0xada311c2dd02d6) (w 0x13243d84aed83c6 0x55a577c7ad0f52 0x10d4003800d0022 0x2bce11d860a95e3)))) (q (q (q (w 0x27ca57ac01102a1 0x7ec1884af78436 0x15562aa858095f3 0x160638f84c90e41) (w 0x176a57dc21f0621 0x6fc5374afd8142 0xc9419689b695ff 0x2c0e04384c49603)) (q (w 0xaf2582c37f0835 0x10a423a4b07808e 0x22ec40085849613 0x2bcc17482ba9617) (w 0x2c3e15f82ba961b 0x5ec586cb0d0579 0x8941138af29623 0x2c5612482b69627))) (q (q (w 0xaf258bc13f0629 0x2c6e1418b1980fe 0x9244dc802b0505 0x2c7e5798282963b) (w 0x138a0bfc02b02fe 0x2c8616f81b9162a 0x176a591c2bf056d 0x7ec2284b25879e)) (q (w 0x11c0774b278856 0x2cae0148ad29653 0x2cb627e81a90405 0x2cbe124823b09c9) (w 0x2cc645681e5157d 0x1a8a58dc2471635 0x6141404b338802 0xa1c0c08af2966b)))))) (q (q (q (q (q (w 0x23fc2834b378506 0x20d450148ff87d2 0x266427e4b398832 0x2cee10f8a329333) (w 0x227424a880d0d2a 0x124c3544b3d8d5a 0xa8c3568b3d167f 0x2cf616f82dd14d2)) (q (w 0x2d0635781bb0d55 0x2cea5a1c45f1331 0xf2c2764b3b837e 0x14721e5c47f08ae) (w 0x115e14983cf0146 0x12ca23fc23504f1 0xb9c15c451d9076 0x34008864a9077))) (q (q (w 0x2d1632e80070cba 0x6741a683bf109d 0x1fbc20d836f03b2 0x19c03483090616) (w 0x1f4c29b85870b9a 0x1c2f440698a9a 0x6763d08011001a 0x28d21a6c17b050d)) (q (w 0x1c0a9436f8366 0x12643d94b478022 0x134427c4b498936 0x2d3617182b69697) (w 0x195a5a7c2e30a25 0x1b3a5a8c0af013e 0x1b3a5a9c5cb07ee 0x2d560068011000e)))) (q (q (q (w 0x2d5e06f80e90cd5 0x63a5acc0d90ce9 0x28439440298052 0x1c420c7c6510d32) (w 0x2d465a8864f0142 0x2d6e09081250c65 0x2d525aec00d0029 0x1c2cf4b558f1a)) (q (w 0x2d7e3ce800d0022 0x27b25b0c01114c5 0x2bc13d47e98fd2 0x2d9606b89ec96c7) (w 0xc2253ec1b914f9 0x1f4c3c98587041a 0xa3c091830696cf 0xdd61ba848e96d3))) (q (q (w 0x2dae3c884910f25 0x1bdc5b6c4950f25 0x2a64575815096df 0xa04141802b04de) (w 0x17044c8402b84da 0x19fc458810f16e3 0x2dce1898915022e 0x149c15581f704f5)) (q (w 0x2dd62a4854b0af2 0x424082804f0815 0x2dde24d878e8817 0x293a5bcc20b0fc1) (w 0x124c3c94a4f8712 0x132c2b585fa96f7 0x25822b5c25d046e 0x141c20c8b7d898e))))) (q (q (q (q (w 0x10ec21b84f696ff 0x23b4107874c89ef 0x23b61118314841f 0xc94191832f12b9) (w 0xb541fd884892bb 0x2e0612484c29093 0xfaa5c1c2250629 0x1f4c29e46b58d6a)) (q (w 0x20c41834b858226 0x2e1e3e981109063 0x10625c4c5510221 0x2d444bc4b8b9282) (w 0x12443c149798e22 0x2e3e4ee8781171b 0x166a54dc1851535 0xb3c36f4b9187fa))) (q (q (w 0xffc1fe859c8dbf 0x2e461ff8b9087fb 0x2e4e0c480b5050d 0x11425cac4ad1589) (w 0x6142284187830e 0x2e6612082b8972f 0x20e2583c1bd160d 0x16c3184b9b81d6)) (q (w 0x1e145708a3a973b 0x5e62ae81789477 0x224a2aec01b0a46 0xfd420d4b9f836a) (w 0x2e8e02e88389743 0xd7c1a281d7130d 0x106c20c85090726 0x17142e9860f07d2)))) (q (q (q (w 0xaac35a857d0aee 0xb1c1fa80e91432 0xe4c1c646b58256 0x84c2d883e90832) (w 0x4ac1fa86b51432 0xaac2be85d30b8a 0x1e0a1c6c2c701d2 0x13ec1de87ef094e)) (q (w 0x4ac414830910d6 0x15dc2c3857d0ba6 0x16c63a082c7054e 0x20a41c6c2330719) (w 0x6b4364877b0eaa 0x8c60d688290462 0x8c4145838d0b61 0x1c44364877b0eaa))) (q (q (w 0x8c62568741035a 0xaac00080ab0225 0x161c1fe87d30aee 0x214c18388c707aa) (w 0x1dec3aa878710d6 0x4ac16387110d92 0x5f4555438d8e82 0x1ad2463c42510a7)) (q (w 0x6b43bd87550926 0x13542b388c70efe 0x1d0411884c7071a 0x8c63c081b5035a) (w 0xffc1c6c5530bc9 0x141428381d70942 0x183c2d88309098e 0x15dc146828b0b0e))))))))) (q (q (q (q (q (q (q (q (w 0x1e1411a82a71052 0x1b243bd812b0462 0x6b43a082c70e22 0x1ca45c686a10ef2) (w 0xffe24b877e8463 0x24a43bf84930f05 0x42ee45538f02 0xaa451d801b029e)) (q (w 0x15dc30c882108fe 0x13fc36487550da6 0x63c28235058e 0xd2c1b684a1130d) (w 0x280c28281d70736 0x183c18284f109de 0x2b8400085870bfe 0x1dec3aa878710d6))) (q (q (w 0x1e143a082c709fe 0x3a415440018e22 0x1412182c5770037 0x129c25087ef16fa) (w 0x161c2e6860f0612 0xb1c0958783060a 0x1c3c21e80010ef2 0x1e1411a87810e82)) (q (w 0x62a986a10e22 0x2182c12b0ef1 0x63948231171a 0x8c626283a7071d) (w 0x16ba1a5c17304f9 0x106c1af8393068a 0x173448f83e90832 0x15243e9806f112a)))) (q (q (q (w 0x17402f88171072 0x1de41fa80e90ef6 0xe3e39486a1095a 0xe6e439889511fd) (w 0x24521d3c2f30acd 0x4f418b455385de 0x179654e8a328b63 0x243235ac1730405)) (q (w 0xd142d2482981d2 0x104237835f070e 0x247c1f484190836 0x15e444a85cd055a) (w 0xfd440b85490fa6 0x3a438882350ef6 0x11be3c287290ef2 0x154c10f821b0acd))) (q (q (w 0x11bc35045b18b62 0xe9e17783a688df 0x195a1c7c38f08dd 0x47c092867d0b62) (w 0x195c2a9867c88df 0x18c42b381210236 0x23fe10f82230436 0x1a841c7846f0ef1)) (q (w 0xdfc5d040018002 0xb3406b890c871f 0x28ee1118b169433 0x2aae07483f5135d) (w 0x2c5e17c82fb0acd 0x161c5c6c0e9170d 0x2e9604b82709743 0x121c5cf4ba789b2))))) (q (q (q (q (w 0x124424987810efe 0x5f453b4b9f8f06 0x124424987810efe 0x2e9c2b34ba98f06) (w 0x4160f38104974f 0x2ea458b8b9f174d 0x21aa0f3c0010f12 0x1dfc18384251122)) (q (w 0x124424985870f02 0xb143c18741170e 0x79c33e80d70e82 0x1a8400087890e52) (w 0x161c3e987da83cf 0x814147830b170f 0x20c25d3c6a10e22 0x16ba418c741057e))) (q (q (w 0x9e420c823307a6 0x225429385cd07d2 0x15242a587d306be 0x3a43ed890b135e) (w 0x14541f78407067e 0x2ea45cf856709b2 0x1ca43ab877d0ef6 0x1e243bc8831095a)) (q (w 0x195c1478b510002 0x79c35087110e82 0x9ec0d686b48467 0x152c2bc85270556) (w 0x35c4f6828f0a92 0x2e9c119867d058a 0x1ca40f3865716a2 0x79e35087410e22)))) (q (q (q (w 0x159a119c4930efd 0x27821e9cb170fce 0xe5c26745af87ee 0x110c0cb855c899f) (w 0x21ac277882108fe 0x8d4364877b0f0e 0xb0416187110f0a 0x8645ce41978e82)) (q (w 0x25442b3455d8f06 0x161c2ae83088d6b 0x15763a08729171a 0x1e043bf89c11395) (w 0x13743c184910926 0x131c2598197083e 0x1b4c30c87e50a2a 0x1d5c3be85870b16))) (q (q (w 0x8d4000878903e2 0xafc39487110f0a 0x17fc0a7852e832f 0x129410984ef0bba) (w 0x1dec3c3886b0616 0x124c24887410d92 0x270c26f86b4894b 0x1e043bf8485094a)) (q (w 0x2e3c3c184910926 0x43c487570efa 0x1ca43888785046a 0x65c28a8517098e) (w 0xb0415f80010f12 0x1a8439487410aba 0x8d4486419783ce 0xb1406b87110f0a)))))) (q (q (q (q (q (w 0x65c39487410cfa 0x1a820cbc1e70d42 0x35c08844a58aba 0x2b22297c67d09df) (w 0x42408585190276 0x21403e816b04da 0x94612b82510016 0x42c09d81ef1591)) (q (w 0x2c042807d0212 0x145c25d84bd148a 0xb1433e82510a2a 0x1ca40cb84a5057e) (w 0x4263a080010f12 0x8bc11a81e70f09 0x15ba0cbc7110e52 0x1c443508b51051e))) (q (q (w 0x65c08487410cae 0x79e41486a08213 0xfa420c838707b1 0x15243e988950b9a) (w 0x16644408785102e 0xa4414683dd02ba 0x1c44364877b10d6 0x1d04074833f0176)) (q (w 0x16a410a838084a3 0x16742ab815d0426 0x106c1c9835f0b36 0x17344ad83e90832) (w 0x205c2a487d3112a 0x3a45d082510616 0x19f4203833f0ef2 0x79c16182c50582)))) (q (q (q (w 0x1b243be877b0eaa 0xfbc35087410eae 0xb0c1c989f683cf 0xd7c1f482750832) (w 0x17345b482950616 0x2e844d788950a4e 0x242c2a4854b0fa6 0xcfc3bc80e90fb6)) (q (w 0x1df43bd8755080e 0xa3c1f787570d92 0x35c2fe8b648427 0x2d44109867d058a) (w 0x65c08481e70cae 0x43c487110e52 0x1a8418286a10e82 0x134428a41098e82))) (q (q (w 0x10442b6847e832f 0x2d4455987850526 0x1c442d883d30cae 0x1e0c10d821f0f0e) (w 0x1de447f82230c62 0x195c5a8893683cf 0xbdc18842138b62 0x94608480010f12)) (q (w 0x2acc20c8a0b0bad 0x95e3bc83ef16a2 0x35c1fb89410835 0xdfc35081e70cfa) (w 0x1e0c11186310ef2 0x159c1788313022e 0x2c120f3c21b043e 0xfdc5c487830bae))))) (q (q (q (q (w 0x18c413ac72901ae 0xc1623783170282 0x1dfc260842515a1 0x1e0c22a822f02e6) (w 0x1444279827904f6 0x1e1426387e50a4e 0x2d944bc87e90a96 0x195c5598b510526)) (q (w 0x94433e80d7060a 0x4240f3871108de 0x1de439480010f12 0x13ba0f3c6a10f0e) (w 0x16c42eb867d0aa2 0xfbc47f82570836 0x18c43c1877906fe 0x19f2128c6a10446))) (q (q (w 0x11bc12b85b1060a 0x1ca408481e704a2 0x1c020f3c6a10ef2 0x87c10d856705e2) (w 0x2e7413a877884a3 0x1e2417b867d0d42 0x1de4350846f0002 0x94412bc3110212)) (q (w 0x424000878903ce 0x1544109852e8003 0x18c41bf841b0bae 0x11bc3c183ef0446) (w 0x1ca412b86a10ef2 0x1e0a000c0010212 0x79e37a8109892a 0x154440b40018002)))) (q (q (q (w 0x9460b984508427 0x95e2918559029d 0x53c25984cf096d 0x148c29285590bf6) (w 0x295213ac28d0516 0x12643c04305884a 0xe1e24a86f4867f 0x1a82044c089049d)) (q (w 0x3a41cd424f96a2 0x8406743d387ea 0x3a442a83d28043 0x11be0da847687b3) (w 0x12960ee81e908ed 0xaac153807504b1 0x96604e883280eb 0x291c1408abf1481))) (q (q (w 0x205c35044bd830a 0x2a541368a96899f 0x14be09586a08a33 0x15dc3ed89830551) (w 0x3a418485870fa6 0x15b655f8a908abb 0x2cc41c456f82f6 0x2045958ba28b33)) (q (w 0x124c3bf8a47166a 0x16c63c186f50002 0x27d22eec48708dd 0x17f64408b4b06a2) (w 0x2d2c0cb8351080d 0x4242d846b59102 0x11741ee84fc8b63 0x1fa60bd8ac48deb))))))) (q (q (q (q (q (q (w 0x1a3a1cec3f50739 0x1eca410c68b0992 0x1c72414c815116a 0x222418382190522) (w 0x20c620c85d70b1e 0x1c2a42ac2910ce5 0x154447fc69b0c02 0xfd43e7490d8bae)) (q (w 0x9601280ce926f 0x57412081911269 0xafc16982b906de 0x39c05685211062) (w 0x1aec088811300de 0x1c5435c870d0d2e 0x175c2c780e10aa2 0x86435648318832))) (q (q (w 0xa44300830b1283 0x163c02f805d1062 0x23fc20c85d70aa2 0x20c620c85d70aa2) (w 0x297c3e9822f11a5 0x20c2469c2910c02 0x234c359483187ea 0x20c641887530e46)) (q (w 0x234e3e985cd154d 0x256e35888ff8c02 0x1aea4bcc7cf0e42 0x17c454884b11fe) (w 0x25e441880ed01d6 0x22a6564810a9063 0x5724c1c38f0f8d 0xc24145828d0422)))) (q (q (q (w 0x85403449cb860e 0x272c16982cf0a4a 0x161c20d83fd1722 0x27d630087d30b9a) (w 0x18043e985cd1305 0xf1c43787cf0d62 0x20c60a281171062 0x2a9a4fbc4950e39)) (q (w 0x2362505c58d0ba6 0x23fc34d48d98416 0x282e4fb8a0b11b2 0x25be105829112dd) (w 0x282c3a987230d66 0xa345294a0b92f2 0x1f8441983790516 0x82c520c0af13ea))) (q (q (w 0x1b8c3a887cf0d62 0xefc43787710f56 0xfc50583c7078a 0x12d2418c1171062) (w 0x15443004a538712 0x2436486841894ab 0x10b458681b315e5 0xa0c143834d0306)) (q (w 0x44408980d5013a 0x174469842d9176 0x6b40b981f891a7 0x35404e82bb050e) (w 0xc240888113057e 0x158e2c785630aa2 0x2a462b185d7154d 0x2b26469803f0416))))) (q (q (q (q (w 0x2b2a568c05d1615 0x126424d86ab064e 0xfd4568803f1597 0x2b2656486910d3a) (w 0xa0c19382490e9d 0xfc04e84990936 0x1cf436088d30226 0xfd420c85d70aa2)) (q (w 0x158a469cac90d36 0x60c2b64ac98416 0x2c4455f4b178012 0x212c588c1bd01da) (w 0x1f225b2c7b1162e 0x158c2eb8b898822 0x1acc5b2803f0416 0x234e45d88d30ea6))) (q (q (w 0x2c2a4d9c1bd1365 0x44a216c9b3085a 0x1a6c1a68b0b813a 0xb940f2830914e6) (w 0x163c2a8842d057e 0x10b61028aa70bae 0x2c3415f82590699 0x9660de80ed1366)) (q (w 0x212c3a987b10d66 0x81445d8801085a 0x7a45848b48885b 0xa1c114818903ba) (w 0xfc58e80b510fa 0x8a40ee8b0c9613 0xfc1028a908453 0x1a441fa8aca9523)))) (q (q (q (w 0xfc5488acb8d3a 0x176a548c8d3085a 0x26e414387cd013a 0x212c07682290346) (w 0x1acc2b185bb1612 0x81445d8a910f62 0x2a46469842d007e 0x1d3c08982491021)) (q (w 0x126c2eb83270aa2 0x1b041fa84190932 0x2a443a9869b0e7a 0x10b6469842d007e) (w 0x5ec0de80ed1619 0x1dcc58b856d0bb2 0x175c1e3898291a7 0xfc10585631307))) (q (q (w 0xf1c3588aaf11a6 0x200412c85d891a7 0x2592548c2051176 0x21f43e582290712) (w 0x3941504965963a 0x1f4c0c885870616 0xe407686db0452 0x16742ba89650bb2)) (q (w 0xfd420d83790aae 0x1dc445d82730176 0x175c2e386e30f56 0xfc10285630c2e) (w 0x8a646987511522 0x2abc3a887cf0d62 0x10b41e383c5077e 0x45c0a288311176)))))) (q (q (q (q (q (w 0xc1c28084188543 0x1f942c385cd09e2 0x187a2bac54b0fa6 0x189c14885750c02) (w 0xf1c3158643022e 0x2c5c58880148db7 0x109411848318c6e 0x18e4193863f0492)) (q (w 0xfd424c849b0c76 0x189631286210c5a 0x96400a46399062 0x81445d86371002) (w 0x187c0a286390c4a 0x96645d862b022e 0x190c32083c70db6 0x3940ae42a18542))) (q (q (w 0x85443985870b36 0x15243e983790422 0xfd430089f51482 0x84637187ab0ee2) (w 0xa22312c6db0c81 0x44003800d02a2 0x42a36dcaf302e2 0x7861748b0d03c2)) (q (w 0xae415e81df05fd 0xc2c25587c89063 0x1f4c3f2858709e6 0x364087892f0a96) (w 0x1a3c3598291015e 0x29542eb44ab8e46 0xa824b2c41911a7 0x1f4c30049f580b6)))) (q (q (q (w 0x29564888a418b0e 0xf1c548c40112c9 0x1d4c3a886770e16 0x83438e4b098d36) (w 0xf1c3398a111623 0x2bc2ba811296cb 0x15d61e38b650522 0x1a5c33582910ab5)) (q (w 0xf1c25583c70aea 0x166c1b485088957 0x106c488828b040e 0x21cc2c385cd0612) (w 0xefc30085490fa6 0x100416a8a91078a 0x1f3c34687210d62 0x12ac3b887ab0dc6))) (q (q (w 0x45c58489f5007e 0x172a103c2a10276 0x2afc2d644ab80a6 0x14c2d6455b9372) (w 0x16b22bac8310492 0x6f41378427124a 0x8ec15e82b9037e 0xed456845758aea)) (q (w 0x280c2ad81850aea 0x175c2e7855110e6 0xb545088419040a 0x200445d84ab0802) (w 0x12ac029884a8957 0x12ae40088bb078e 0x17622adc09d131d 0x22ec40084ab00a6))))) (q (q (q (q (w 0x172c02482ba8957 0x59c0b2887d05fe 0x222410686888aeb 0x11a4343498f807e) (w 0x20840dc84b30a06 0x8bc1248af30d16 0x263c15f82bb0572 0x17342e7861910e6)) (q (w 0x15d446086830832 0x23045c545759176 0x15d41e3882181aa 0x15d61e384ab0cd6) (w 0x1f124c7cb0b0505 0x70c35549f58492 0xaf44c780b50b0a 0x27d645d89f50506))) (q (q (w 0x27d406a81111595 0x15444398a030932 0x106410685d70b9e 0x15d420082d51422) (w 0x15d61e384ab007e 0xac1db83831701 0x25741418831013a 0x230c17f49f58492)) (q (w 0x2a460e182bb1423 0x2bcc0c481b90e1d 0x212c05a887d050e 0x8ec24c87c31522) (w 0x15442d989f5131e 0x22ec20c85d70b9a 0x230435987b1007e 0x20842ba83c70956)))) (q (q (q (w 0x15d61e385750d66 0xaf405a804902a1 0x1dcc45d82810506 0x62424d87b89043) (w 0x1f024c7c0b5050e 0x263c2ec8a910932 0xfc45d88210476 0x45c09d85750956)) (q (w 0x43c1cd85488957 0x3541248283013a 0xe2433d89909043 0x35441087cb0cf7) (w 0x1ac420082d50956 0x45c2ba87cf0d1a 0xe0c54644ab8276 0x9bc15f83b71406))) (q (q (w 0xa0c41882b9013a 0x10fc12b45758ea6 0xb6416b8469033e 0x233427884b309da) (w 0x9243a784c91406 0x18643608745045e 0x1f942e788730b9a 0x95e20084190ba2)) (q (w 0x95c141855b0ae9 0x17342d985d70aa2 0xf1c20c85cf10e6 0x1d443a986770802) (w 0x45c10384ab0d36 0x19ca103c2a10276 0x12643e142578c02 0xafc52083068543)))))))) (q (q (q (q (q (q (q (w 0x297c35144ab8572 0x8bc25586a28ab7 0x17c01f44ab8ab6 0x1f4c2c388d90ab7) (w 0x3b407589450d9e 0x1c4c43a84ab01aa 0x12ae3a186a30f2e 0x222c0c081c31691)) (q (w 0x21f445d82810d9e 0xae417282e916aa 0x18645294575857a 0x19c1a4802e9043) (w 0x29c290803b00ca 0x14cc0888113015a 0x1486400888a8077 0xb4c181803b02b9))) (q (q (w 0x14d43078a030077 0x1b343c580bb1042 0x1e54264822f0eb2 0xa6c14b85750492) (w 0x233641085fe8a67 0x141418484a90f25 0x12a630785870e86 0x2ec41085350076)) (q (w 0x8bc3ac86cd0f16 0x15d412487950992 0xa6c14b86330d46 0x22fa4c7c7970e86) (w 0x1564416814f08ce 0x107c21f85230f1e 0x17bc25484b305a6 0x114c4c785490fa6)))) (q (q (q (w 0x13c427682970536 0x8bc366878b119a 0x15d412487950992 0xf0221fc7970e86) (w 0x1414184836d03ae 0xec2c380e10c1e 0x1e2c05d829b0a66 0x38429a87590d9a)) (q (w 0x1e5426488210b0e 0xee2ba822f0492 0xafc01f85210575 0x161c01d8307118a) (w 0x1324123822f1042 0xee2ba82490f2a 0xdb62a485ef14a5 0x1e54264843f0076))) (q (q (w 0x45c2ba822f0492 0x1d0c35186330f2e 0x12d42b185f48077 0x13241c4820b0783) (w 0x200411787950dee 0x1b3c05a8283163a 0x12ac01d80ed01d6 0x1e5c3a181170d46)) (q (w 0x51410386330f32 0x1c4c43a8a548077 0x1e643a1867f0d46 0x114e0e188be887f) (w 0xa0c05a8163037a 0x22ec3ad8831057a 0x100c1e587928953 0x38428385050536))))) (q (q (q (q (w 0x161c2ff860f1222 0x9243ca84c91042 0x1b3425480e1845e 0x1d0c33f82d50eb2) (w 0xe6c3ca44038f32 0x152443988c11406 0x1e64141809d021e 0x1b3407084a981aa)) (q (w 0x1e6433f82d50eb2 0x4ec351843f0806 0x81c3a187970076 0x180427a403b822e) (w 0x1c72103c4fb01c3 0x106c25384038c02 0x18542c785d30612 0x81c26385070c2e))) (q (q (w 0x21cc5bf420787ea 0x10fe3e985cd0a92 0x12ae18d831f0775 0x81c282c3f5087d) (w 0x148615c82bf040f 0x1bfa299c20b1065 0x20860d985358372 0x81e01d8117040d)) (q (w 0x254441481bf0df9 0x1f4c1de8a36919b 0xfd44c7c601119a 0xec45c81170c16) (w 0xef447f49f58576 0x27d451bc26d09f6 0x208415f803b022e 0xaec08b803b0a42)))) (q (q (q (w 0x23324fac207057e 0x126438d4a4189ea 0x182c0d981b9007e 0x290427a84fb04da) (w 0x81c15f82bb13ea 0xec45c81170a42 0x82c4c0803e840f 0xde42ce4521840a)) (q (w 0x8c24fac3c5077e 0xe244668a6315e2 0xfd420c83e9077a 0xadc41080eb01aa) (w 0x1f4c2e68549112a 0xfa52ac0d5128a 0x5cc10281f50406 0xc401380ce951b))) (q (q (w 0x106c1b485028063 0xf141df83fd0b3a 0x140c218884e87fb 0xd7c1e283bf140e) (w 0xfd448f84190836 0xa2c546830905a6 0x9e42568149032a 0x8bc159825304fa)) (q (w 0x225407584e914aa 0x161c293854910e6 0x217425587d30b9a 0x2bc06a89450a96) (w 0x28de08b8a3694ab 0x85614682150615 0x2a46235849f130d 0xd7c1e283bf0862)))))) (q (q (q (q (q (w 0x247c20c841b0a06 0x131c4d1c9a307ea 0x3f407d8a3704e2 0x161c2a48873112a) (w 0x217425587d30b9a 0x45c06a89450a96 0x3f408b8a55015e 0x29562358986946f)) (q (w 0x247c1f48503070a 0xdf41bf889510e6 0x43c4d7854906f2 0xb4c21f4ad187ea) (w 0x2b461fa810f15a2 0x131c568809d0041 0x189c35d84f509f6 0x3ec51b87150e1a))) (q (q (w 0x81c06a80ed01d6 0x81e01d813b022e 0x227435681bb167d 0xfc24c86aa8377) (w 0x156a35dc1b30372 0x29a446683bd1596 0x6ec129455b8d76 0x156e2ad82b7146f)) (q (w 0x13ec1c483bd1085 0x2c26121826d0d5e 0x85428386df07f9 0x16fc2c785cd0c1e) (w 0xe2442183e90b8e 0x9c426384d50d5e 0x16141fa855b1612 0x3b407580fb01fa)))) (q (q (q (w 0x1a74348811701aa 0x1a5c09d861f0d4a 0x2c2624c803e8ab7 0x2b2c585c80d1139) (w 0x29a44668b65877a 0xa8c15d86bb8d76 0x25f40d580ce96ff 0x25044444b8b877a)) (q (w 0xafc1748a691716 0x28dc048808116fe 0xaf24a0c61f07ea 0x1aee15189410d76) (w 0xae41368b6509f5 0x156c35d82e50576 0x4ec01d81170546 0x21944a24207840e))) (q (q (w 0x281c4d1455b815e 0xfa425580e50712 0x21cc42e85870b9a 0x152c3e98379112a) (w 0x2bc4a289af0a92 0x1aee1fa83bf078a 0xcf22aac55505b5 0xfc422385a18b42)) (q (w 0x10641dc835d06fa 0x21961de89c3125e 0x13ec13680310c15 0xc600b800910ca) (w 0x250627d84bb08f1 0xc242aa81cb0061 0x156c13e85210516 0x1dd4151822f0566))))) (q (q (q (q (w 0x2bc37387b10f5e 0x152c42e85270012 0x1f4c2c382150b9a 0xc639180d5128a) (w 0x6cc0dc82a1007d 0x166c2b482389347 0xdf41f8838b0516 0x29641ae8b6304fa)) (q (w 0x21942ed892f0832 0x1c46683bd1386 0x1ebc3ba82a31346 0x5c00480af0f62) (w 0x17342a5885d0a4e 0x164a2b4c9450fa6 0xefc1f9844508da 0xfb425883bb078a))) (q (q (w 0x1f341c485db07d2 0x15a413884c709aa 0x1ebc3ba8031056e 0x15242f78895015e) (w 0x3544a2854b10ba 0x3ec07e884b0e46 0x3cc08b80ed01d6 0xc6359813b0c86)) (q (w 0x15a64a889411051 0x161c13e8a8d0611 0x164e2a587d30a4e 0xaec4a0c2bf0c02) (w 0x219251bc22f015e 0xee420c801f07c6 0x21742e6827d14b2 0x2bc2a587d30a4e)))) (q (q (q (w 0x1441968601077a 0x2334063810b008a 0x1dd408b89a30c16 0x4ec32187b10f5e) (w 0x28dc157822f0d66 0x2e2200fc6b3022e 0xef452c85b30b9a 0x9b43e684fb0712)) (q (w 0x190c08b801f0486 0x166a00fc6b30276 0x10741c2834106f2 0x173452c83b91396) (w 0x152c3e9885d0b0e 0x2332196c601015e 0x1ba41968865877a 0xae415f82e505d2))) (q (q (w 0x1dd408b801f057a 0x4ec32186e70f5e 0x81c01887230d66 0x281c568401f8076) (w 0xecc1e283790f4e 0x106c18e83850712 0xb3c48f83e90832 0x1f4c21f88950b9a)) (q (w 0x3541fa84e90a92 0xa1a018c3b50492 0x96405a83bd004a 0x22ec08b8031002a) (w 0x15842638ad0804b 0x2d427d80150632 0x94141809d018a 0x45c06a80ed01f6))))))) (q (q (q (q (q (q (w 0xfa012c8bb0276 0x2bca018c20b00ba 0x31c14381a703c2 0x22e427d84f9018a) (w 0x21f40f08006818f 0xaec022810a840f 0xc661fa8506808b 0x27410188eb1065)) (q (w 0x2bcc0d381a9050e 0x11415f82e9055e 0x13f41038155063b 0x2cbc4b1832f0132) (w 0x45c124823b018e 0xcb645d88b90276 0x13f40d3800d14d9 0xb9417480c5016a))) (q (q (w 0xaf415c82830502 0x22ec45c8025065a 0xa1a012c01f0076 0x3b42c280b51526) (w 0x80c37e432d9176 0x29a40d3845f0352 0x161402282e9055e 0x258c04c84fd040e)) (q (w 0x92411d80c7165e 0x13f22b0c8bb1172 0x31453487a7834e 0xa0c14082e505d2) (w 0x9419685610572 0x1eea012c03b003e 0xfc0c4832d8936 0x212c05a8801050e)))) (q (q (q (w 0x212a2b0c8bb01da 0x26427e8207063a 0x8ec0638b2f12c6 0x22ec45c81170492) (w 0x1ba218ec6b30276 0xb9417480c50f4e 0xc7415c82830502 0xec00f80250ac2)) (q (w 0x960578672803f 0x3ba18ec48908ed 0x15444a24489810a 0xef420c85d709ea) (w 0x122602384888ac3 0x129c20d47a7803e 0x163c2e9871d0612 0x10fc30b8615128a))) (q (q (w 0x212e26184c70a0e 0xe244248b7d1085 0x10fc4a286730e3e 0x283c25c84fa9397) (w 0x3544e582311096 0x12e4043884a8973 0xafc06a88c11396 0x158406744b9856e)) (q (w 0x22e441080110066 0x19cc4ac868a8ac3 0x1582425c9cb05aa 0x2304077807f00f6) (w 0x12e625c804b01aa 0x27c42b0c087141d 0x245c15f84fb1396 0x212a4acc0d5056e))))) (q (q (q (q (w 0x12c077808713e2 0x12e406a88c112b2 0x51401d81170f4e 0x6fc49444b9803e) (w 0x1c1c3e187bb0f4f 0xe0424a84910926 0xfac1af85570b52 0x3542d4c7af0eea)) (q (w 0x22643e6470780c6 0xf141df87071097 0x2bc46089af0832 0x1f4c2e68549112a) (w 0x12e406a8723128a 0x12e600f8145022e 0x278a383c05b007d 0x210c2df83bd0c1e))) (q (q (w 0x6ec357838907d2 0x19ac06a82d51666 0xec08b84b90d66 0x14941fe44b9803e) (w 0x10fc28182d30862 0x13ec263854910e6 0x1f4c2e68419077a 0x256621f86009133)) (q (w 0x28de15d89cb857e 0x1a1a536c1bd0b95 0x2a360dc81b31612 0x2a3445c898f0c15) (w 0x252a51bc243146e 0x27c427d8383077a 0x28dc418494b89aa 0x256251bc0af1296)))) (q (q (q (w 0x230451b895985aa 0x2a4e24a8688946f 0x141c1fe828d0dbd 0x15cc2e9860f04f2) (w 0x12d42fa85f30c32 0x8bc4ff883087fb 0xef427d84c707fa 0x19b434583890b6e)) (q (w 0x2bc4ac86790d02 0x45c1fec8c1146e 0x1a0601d801f0972 0x212430a83b31569) (w 0x13d427d84c70a0e 0xb5421f80d9021e 0x1a041d9c6730802 0x1a0600f803b022e))) (q (q (w 0x13f426383bd1351 0x1254356495989f2 0x7c0a287071353 0x100433546818d02) (w 0x1ba4432841893ff 0x1b1c3e989a30b9a 0x90c44a884a9347 0x36436389a30a92)) (q (w 0x212e15f82bb0572 0xe241e285a90f99 0x3d41f484190732 0x1f4c2a188950b9a) (w 0x36436389af0a92 0x514031884b015e 0x2304359868f022e 0x7c25c86810e46)))))) (q (q (q (q (w 0x17c44c643998076 0xfa41de85c309f6 0x2ca225cc3891086 0x200453645a99176) (w 0x219419346819176 0x2a3424d849915e6 0x1a2c33686791172 0xae4340803f0492)) (q (w 0x19b615f82d50576 0x27a2340c8bb13f1 0x9244188283018a 0x219654986809097) (w 0x230421f81171471 0x31427d498d822e 0x20c415c828304de 0x1a044c689a89347))) (q (q (w 0x5143368865028a 0x16a62d481171182 0xfc336c4950f91 0x51445d80ef00a6) (w 0x36425c46818b52 0x8bc432c68f0973 0x268c08b86b31182 0x16a4340884b0f9a)) (q (w 0x7e01d801f0732 0x1d321ccc1b90639 0x43c3e985cd071e 0x6e43a545a981aa) (w 0xfc4c78499000e 0x1a06385874700be 0xaec34080490d85 0x2bc4a5862b0b52)))) (q (q (q (w 0x1c2c4e5824d0e16 0x33c0d580368093 0xccc04c80050102 0x13f413684e504a6) (w 0x1d3c2db83bd09f6 0x1a6c05787530092 0x1263a983f50e16 0x29cc1fa898f0e15)) (q (w 0xaf415c82e505d2 0x1c2c05785a90092 0x4ec3a9869b0c56 0xf144274049822e) (w 0xb5c1c2835f032a 0xfac13e841905b2 0x149c2e6843f1322 0x15242a587d3112a))) (w 0x36436389af0ab6 0x45c11780af0802 0x19dc39e86c10e8a 0x1958ea6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12483739734),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1414163272303001631),(14,103375185313602399407587400),(15,5111711971772845663105089853382721),(16,972861642219094151),(18,6715317452202982998039),(20,126456052383911),(21,1103488573884522677),(22,693282995252667918627511648273),(24,76420420608017),(29,76171477085576141542203479),(31,1425454),(33,626464157735231702525732356240),(34,66497856896835771717288075),(36,343046001972360465165504540113280673964096),(52,26216800788927012968970154280951686093392832618513),(57,73449401725068866288173190),(58,52174511276858908223245567086349860904),(68,950361788171845811),(69,85837127663781805736271891),(99,41377170821498938871663306582290284697),(109,1139547611231699156),(112,10552514991342399782943),(114,114859759342597481028821024),(130,56826044448500371395133588),(132,704559),(134,129208119345182),(152,702614870398582801),(156,12886081569),(167,194620672491619),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(174,14905419600110310195234),(175,873791246241448070),(176,873793445264703622),(177,873797843311214726),(184,107214464712872),(188,14352026281799475060742),(191,8412557571358731853959),(195,127008761045127),(197,819750800968704134),(198,599232499111751435999570624679),(199,102264782405655),(202,343046001972340651777830683359078284451871),(203,1139547611231649980),(206,1053941280395296874),(216,10994736874783114616842),(221,1990686),(226,837765199746654346),(227,1053937981860438154),(228,1053944578930204810),(240,4624934139773900778510925570457748),(243,1425494),(245,544755278406032920444406988938),(259,37887460473027795435766378059887968391),(260,102816485294234),(263,864786795630829615),(264,2765462565741645284714409993192327372215672849),(265,238048227098655),(266,11806208971389213605905),(267,37783396492999085485949016),(276,56093088264108961692775920122703195588111641631625690964223608299702481838097),(280,133605830836370),(281,15435964502),(283,11289920813158069854226),(284,11289920815357093109778),(295,100065759379479),(296,15503999015),(297,1089971177462849682),(298,1089973376486105234),(299,86444911419898189041623068),(300,261367932211761832756032230584576467722256),(305,117269494144196338226946082),(307,517249969341432039186687935647780430217282),(309,116560246309013),(314,33798608172834084806772845579824859166915435003938),(330,11806208973589042167833),(336,138554169589807),(346,68915893003516763687829651),(386,1139547611231772903),(396,1711436585662947388),(398,129206374998186),(403,19109802627395240609997669900025610272),(404,14794739153262386675778),(406,138553901154351),(408,14564303000),(414,1468229558448218118),(415,15704178735),(421,1396207697397170198),(422,100617059377302),(425,1103501219409182857),(429,1486246156249423882),(438,1292596872447975474),(439,846779546028318867),(442,138554371309709),(451,11677868118),(454,2271899778577775211286597128749090),(455,12987070839973862440977),(456,16242073746),(460,129206375112877),(461,126039482614154373628395546),(462,4612122915973714149407),(463,212523165492200682788326650029407069528578917757329434),(467,869298643206905942),(470,54407565543407564495143048),(473,41375913153628445916109955286182395935),(474,157240564908063),(480,254561618900309815639203891622427607957535),(485,4192710258614144095408718211193115768867061794),(489,1032515441575152631512595652639),(492,1032536902406527520762688397343),(495,16644776141),(510,23021427492106869688408591144878633695027365412895),(511,15435915350),(513,10552357326872534843423),(515,9335079443521531822237),(517,623985859804967667872587481233),(519,16913244316),(520,12987016787981636993041),(523,931027628072796158036596424736),(529,1621353595046060072),(531,15705358563),(532,16242229475),(533,16242262243),(534,2810155262947070267762736220175130189592002577),(543,86749614598901636551639072),(553,842268799306653792),(555,4464580488031405129753),(556,63475320946320323218677814),(557,13282160193960348811304),(561,128108541313192),(562,136355079848104),(567,129758144094381),(575,11437499272096421175318),(576,869290396869722256),(577,13429734148749316948012),(580,12013764763),(582,1139544861848338604),(583,138554371571884),(590,869291495575978128),(594,15772033197),(596,41874393988936126063753504333175717919),(597,188022327369750),(604,5050604746838147291431069932576797),(606,1040438178832842927),(613,13724918087124272185396),(614,511805285337479959051515661745160391819330),(615,157235934617632),(619,4243147501551309021206),(625,9335169527061300076717),(626,1135041812513849524),(627,1135043461982617780),(631,1288061931168718877),(634,14564114486),(635,16711983320),(642,10589552563342484668448),(652,76171514204267914326335655),(653,14351864145614343323654),(654,37783212025555599678210098),(655,2312442300355490579888528234397714),(656,58639174842432787174531089),(657,14315123789751604543522),(658,15089887040847405711394),(659,3449143),(660,3481903),(661,3514655),(662,3547451),(663,53332085841953),(665,19647258389713345988182033),(666,102816015556779),(667,3481873),(671,3449113),(672,3547417),(673,3416349),(674,3547421),(675,3121439),(679,1121529912374952103),(680,3547423),(681,106115020071065),(682,2515266397298923014271456770277404),(683,14499591248083033849922),(684,3187043),(685,26296202859679909463449626),(686,55310754594347283441254431),(687,2711851),(688,14564352155),(689,1072112598055007393321467510815),(690,3186995),(691,98967590600790),(692,9187573042176077414569),(693,36272091640008663909163026),(694,873798944836411558),(695,873798944836411561),(697,3547447),(698,56524034377041947284152416),(699,3383611),(700,3416379),(703,13872496542762679066649),(704,9150675031733708955702),(706,80273610948638),(708,3121473),(711,3547457),(712,3187015),(713,710628964295488875331831726102),(714,14647165200672710262850),(715,3318097),(716,6752197464743073595478),(717,14942313105852063088706),(718,15052993570294320398402),(719,1035908187906162790),(720,252569994259103259350857695238),(721,1058470169729679498),(722,32040223946946570214768650),(723,75264672202539662455619765),(726,1089951383434608754),(727,1558298802887548957),(728,1523798),(729,3383639),(731,34760196396650438494257174),(732,3514711),(734,80273610948720),(735,3383643),(736,2842911),(738,3514715),(741,702641815480746012),(745,3514721),(746,4464548965583463874585),(748,1116972981198831736),(749,1540294300385599510),(750,139103992930477),(754,70730683680984159992774825),(756,1053922586415644778),(757,3579060201952221806617),(758,977373487780929670),(759,3416435),(760,3449203),(766,1139547611231731889),(768,1288077325875019807),(769,36574286124867380446691360),(770,1414199006430904349),(773,1026919683100868776),(774,10551929455767185514521),(776,1058449279075868826),(777,11806208973589243494429),(780,3383667),(785,70729281732942006387622062),(786,5111781296414861176954799306498064),(791,8633918497494601515146),(796,2085368792001399997786784777805659796186333200),(805,684627416971264024),(806,12953550881),(822,16912449583),(823,76169447916702588174860444),(824,4243147501551309021209),(829,37783175005924876754329626),(841,4464634531228745654297),(858,76473745663674069454127261),(859,1139547611231781084),(861,170161123848020116647520590696944293330961),(863,837768498281513018),(865,864771402066083904),(866,1896081970556502072),(867,10551929453568162258973),(869,14315123807345938333762),(871,80273610948704),(872,134156727894237),(873,3383607),(875,1139544861848600780),(877,68915671624575129729958038),(879,123617277192009961460531234),(880,14564352151),(882,134156727894228),(884,1135006073687965820),(886,36574286156395326617550880),(890,136904701452441),(892,139104932790453),(894,1884334),(895,1917102),(896,1139547609687883957),(898,2066283061724913590297),(899,1187886),(903,133056679428266),(919,9298276039463032750258),(942,36573843362462369216593952),(979,1094503917570973871),(986,761200153763561526),(1000,1425511),(1001,3383583),(1002,2629919),(1003,1445673074652561430),(1004,136349643309145),(1005,1288061931168718870),(1006,86447346525242053827764246),(1007,95668988412038),(1008,2398328957551801262102),(1009,102816283074587),(1010,3449209),(1011,1139544311153000629),(1012,8929061901823508865193),(1013,133606435258599),(1014,188568391901206),(1015,12986944725439260139551),(1016,2892063),(1017,194065950040086),(1018,3088695),(1019,240188176162094098593387642902),(1020,1035907085978312785),(1021,79171347423262),(1022,15839617067),(1023,133603213631638),(1024,100617059246215),(1025,11806425149669892284448),(1026,85769423954013),(1027,2482463),(1028,10551929455768729026591),(1029,86441775162645191313514527),(1030,1058439924568932382),(1031,100617260572819),(1032,12282380311),(1033,15839617219),(1034,1884267),(1035,157234122457119),(1036,1288082824104468511),(1037,616555801939071663091001532552),(1038,8965991420966902775942),(1039,106115489833105),(1040,12550774955),(1041,1288082823433150489),(1042,139104596893867),(1043,19647258443765338347929626),(1044,1917158),(1045,230899589570582),(1046,1044962122311065775),(1047,1139547611231568050),(1048,76169411027718040785748122),(1049,2398346971950310744086),(1050,3121505),(1051,1139513522008596634),(1052,80273610948694),(1053,1139513522210095258),(1054,2892097),(1055,37782510891631169639940128),(1056,1292586425543950368),(1057,3579082729849385910298),(1058,2842939),(1059,2580767),(1060,4612208481068501950493),(1062,9298028310144358809756),(1063,2028448957264014187371642338213922),(1064,1139531664957218976),(1065,1121523315976298665),(1066,6715317470896962609180),(1067,1544765462205054998),(1068,1292563883072208918),(1069,16980418780),(1070,3449175),(1071,2810143),(1072,26599578080260235488083990),(1073,3088727),(1074,343046001242037718737225492379806021713951),(1075,100065961238662),(1076,869298093920985248),(1077,1116998272918667321),(1078,1040432131183337622),(1079,136351656386614),(1080,2892119),(1081,3416445),(1082,1116998272918749241),(1083,7121294490094010843182),(1084,69823878667341090608521391),(1085,16980418748),(1086,100616656593031),(1087,7158183480145334345862),(1088,139104933011672),(1089,106115422896301),(1090,16309330098),(1091,103366643826827),(1092,29319845722916825407553568),(1093,6899852479376994861102),(1094,1058448728581857446),(1095,129758144192687),(1096,1139547611231699122),(1097,1094504467595583658),(1098,3416411),(1099,1094503917571162290),(1100,3200495877997752731198113619736719178917494816),(1101,1139547611231748312),(1102,1916958),(1103,103916131229862),(1104,1884355),(1105,1134992872366907451),(1106,8486340029205837258813),(1107,8929061886975671803965),(1108,4807475826508591366795195292188810),(1109,15503745190),(1110,103366643802251),(1111,783706608773414958),(1112,85768349671451),(1113,16309330130),(1114,1917031),(1115,869297544702107818),(1116,2040037),(1117,102816619372691),(1118,1139544858761240749),(1119,15704899680),(1120,16912711773),(1121,15772131501),(1122,11806208971939372072977),(1123,9187573052624927580329),(1124,103366643761203),(1125,2028448957264014187361744988487686),(1126,1121515067021811881),(1127,1135043453391888414),(1128,102816283836477),(1129,1589818500908843039),(1130,1116976274834137143),(1131,6863008486290155315225),(1132,96718529974000387191210001),(1133,139102985822269),(1134,864757652734271518),(1135,139100838338653),(1136,139104060407989),(1137,11585073225236054728730),(1138,1693481561116835896),(1139,1139544860908855483),(1140,648579923354984495),(1141,95667175825457),(1142,869298093920878737),(1143,9150449786876590481433),(1144,7084252354570109820987),(1145,864790646137094288),(1146,13872496542762007986201),(1147,102815746965555),(1148,136903694622889),(1149,1094477526070542490),(1150,139104060383445),(1151,37782510927672061018243103),(1152,1292586425544015904),(1153,29319845722898681519357974),(1154,10551929440923711389721),(1155,1094498968359362743),(1156,100617461874835),(1157,3394534208372723671062),(1158,475423984789461221038434549792),(1159,1292566082363932698),(1160,11806479192865420607517),(1161,29319698144468883111936022),(1162,106115489833113),(1163,134702725243050),(1164,1292586425275514912),(1165,10551803340134145040406),(1166,1288077324264382489),(1167,1558314197057093658),(1168,4280162592940008030282),(1169,32039338462675541940060166),(1170,1099011914909311159),(1171,12953452605),(1172,133606435250346),(1173,16926990841650492131721238),(1174,3247018815222586794006),(1175,29319698112917294823981078),(1176,26599578080272879938953242),(1177,106114214789265),(1178,819754099772031030),(1179,1135043453593067613),(1180,106115422724249),(1181,139101174210713),(1182,12282150963),(1183,12953452577),(1184,3833796341000057640492732430671894),(1185,1035928531555958952),(1186,10551929453568162258970),(1187,16711876725),(1188,2515308503280075497729613917339700),(1190,1855536378965262368),(1191,14161469587),(1192,136904701575337),(1193,128108541313191),(1194,1121529911972389045),(1195,1121523315976364201),(1196,75264192123264151119437841),(1197,614056042845067048750173052960),(1198,138555110088899),(1199,1094503917571219669),(1200,16712106073),(1201,1135041812513890484),(1202,29319845722928919699783711),(1203,133606502392039),(1204,102816283967515),(1205,12282380423),(1206,1139540462862344379),(1207,299607786041963098112555999249),(1208,157786093273114),(1209,12765673883391505096730),(1210,114860719424487788795879453),(1211,15772434541),(1212,623996739915803093675771879456),(1213,1139544860908806301),(1214,1044888445837303838),(1215,12618009843415447429145),(1216,7158129430352400441490),(1217,1069655151955507581047024123921),(1218,849303339624973870246088081440),(1219,2271899778577775247328590166507564),(1220,2271899778577775247328590166507581),(1221,916178996508921049908308009042),(1223,41376014602827963537061774283166187551),(1224,1558314196050108445),(1225,931039717331005828323848421448),(1226,1103485275349622938),(1227,190229672329242),(1228,1135044011537268916),(1229,623996742166823858302160109778),(1230,1139544311555596466),(1231,127005875314838),(1232,238046415151126),(1233,41875732662641658382368554972106408089),(1234,37783211944482009621430304),(1235,29319845722916825407619104),(1236,385054),(1237,76473192009122789901680778),(1238,8929066404873044705419),(1239,29319845686869884500394006),(1240,1396214294534086678),(1241,846779546028187787),(1242,1058449279075721355),(1243,1135036313881903291),(1244,133603213631654),(1245,65289816489413132611166344),(1246,3394570222326268510230),(1247,37782916796576829731733536),(1248,136904701657289),(1249,9187505488733100589209),(1250,1135041812513849523),(1251,9298280542512233480372),(1252,139103993299117),(1254,11806479192865622130720),(1255,11806479192865622065184),(1256,139104932921525),(1257,76473487157030168680571050),(1258,1139547609687875765),(1259,73146948904729977818603690),(1260,8929070911221921120426),(1261,842273746773524627),(1262,1139539913106366621),(1263,1099011915513651378),(1264,1558296054108479517),(1265,14020647011082119643196),(1266,37782510927659966658904096),(1267,116009685147786),(1268,136905506881717),(1269,8966176069101918019757),(1270,10551785325185745502233),(1271,1094478076094898330),(1272,1121529911972421813),(1273,106115422879917),(1274,1010189298781429888547734175761),(1275,12214255663),(1277,61816607172050968150277726847409750098),(1278,76473745672681269380055234),(1279,702630267856855070),(1280,134702725243034),(1281,14020088512500852293692),(1282,6973711533054597242934),(1283,297140974714950986839901093940),(1284,129758144094347),(1285,41875712380230540400178267404634423313),(1286,1094477525197996179),(1287,14564352146),(1288,9298217464627847397532),(1289,9150404751430072582169),(1290,1058448728716075162),(1291,873792346357121158),(1292,4611951758295341195293),(1293,14942159955973921529862),(1294,1099011912359174291),(1295,12214689846),(1296,15704965174),(1297,12214657078),(1298,3579064712148986077210),(1299,133605831155925),(1300,1139544860908757171),(1301,12654903332112488210463),(1302,1094478076094881962),(1303,106115020095645),(1304,1121529913046163637),(1305,1040428282691272873),(1306,103366643761299),(1308,157232310509597),(1309,869298093920854161),(1310,69823804556050088738611222),(1311,873796744135196810),(1312,9187320821904710115382),(1313,873796744135131270),(1314,8966135548799832473746),(1315,127005875363990),(1316,1040455770951762054),(1317,130306960687260),(1318,1139544860371943580),(1319,13651113095329600725047),(1320,1876088),(1321,1666395641519726642),(1322,2271899776763796186066940924018732),(1323,136905574211810),(1324,12617969311018801094687),(1325,10201538649),(1326,85769423413275),(1327,3209985700644520198175),(1328,8929021365024385925136),(1329,8929034874177625145458),(1330,564559297937638673671957897362),(1331,8412526042313250930856),(1332,98967590600734),(1333,34760196396650438494257178),(1335,7158183480145401471146),(1336,7158183480145401471149),(1337,864790096045736000),(1338,102816283992218),(1339,133606435250342),(1340,1094503917638443174),(1341,14832787602),(1342,1139539913509134509),(1343,1139539913509036205),(1344,138548934877277),(1345,102265051127866),(1346,1139547611231781052),(1347,106115422920864),(1348,76473560948512811589664939),(1349,129207784399023),(1351,873798944165126282),(1352,2211030260196320079027192029790252),(1353,10469367836),(1354,136905574105255),(1355,76171514204267914326343847),(1356,134702725243019),(1357,1067480117562171565),(1358,128655344107691),(1359,139101174456496),(1360,1139547610761617589),(1361,15704317982),(1362,1139544860908757149),(1363,1585335794821431328),(1364,1094503917571219657),(1365,37782510891627869292978198),(1366,869297544030929050),(1367,15368659031),(1368,37783211921949165929889821),(1369,16644243545),(1371,106114617516192),(1372,134702456807590),(1373,1053925882802675799),(1374,139101174358189),(1375,96768768655499),(1376,7121253957703338098718),(1377,53332286881817),(1378,1089973376687440038),(1379,869298643206905886),(1380,1072112598055007392770705055761),(1381,37782510927672060481372190),(1382,15570501721),(1383,139101174407344),(1385,12282282119),(1386,7158129430351393734795),(1387,100617462005907),(1388,9150611980242568675448),(1389,1116991675178483832),(1390,1540294300922478614),(1391,1540364119910842390),(1392,1135040155125456982),(1393,85772310077578),(1394,10201784466),(1395,995384038738034832),(1396,96218073235608),(1397,846779546229465235),(1398,1067456478330634413),(1399,1135043461781430389),(1400,124806650757288),(1401,8412557571359201657000),(1402,564559297457987292910505246854),(1403,106115422871725),(1404,869298093920968871),(1405,106115489980585),(1406,12618090908758831259673),(1407,8670843516337842946223),(1408,138554237280443),(1409,1094498966211616915),(1410,12987016787981905428497),(1411,102816284008587),(1412,1425515),(1413,94012136865822),(1414,68915671624569631903293594),(1415,102815746965565),(1416,819690869933613103),(1417,68915893003520062491336849),(1418,1094478076094898346),(1419,100617126535303),(1420,842270998262898835),(1421,102816619511955),(1422,133603213631623),(1423,8412557571358731862166),(1424,76473708734137883092770989),(1425,102816283967549),(1426,12618117945200002408470),(1427,8929278100993700389035),(1428,10470252690),(1429,1499271),(1430,9187451422445546053798),(1431,9298262511619103187123),(1432,842269349196906635),(1434,127005875388591),(1435,8523422685585472848022),(1436,309521584070576447957808676896),(1437,8671010152272834715817),(1438,106115557187614),(1439,15435964446),(1440,127001244287006),(1441,9298280542513239851177),(1442,810742502202212376),(1443,68915929865476964667949194),(1444,15705358383),(1445,139104933011688),(1446,1139516821147631786),(1447,1139544861982597307),(1448,100065758928919),(1449,702641815480746077),(1450,98967590600800),(1451,10469466139),(1452,837755296490446875),(1453,79167052046361),(1454,564555065922452710034360025104),(1455,1035926881885814886),(1456,8929251051358054056050),(1457,11437373169657520111647),(1459,10588863479611665014816),(1460,11806208974138932191257),(1461,1917024),(1462,786479),(1463,1425504),(1464,1292601818035249181),(1465,477901680322945362972878561302),(1466,710595718614070529746301829142),(1467,15435825199),(1468,19647110815760756311769105),(1469,843872),(1472,1099011913835569335),(1473,869298093786661009),(1474,154483531440150),(1475,1445687918126686230),(1476,106394769843600203001888785),(1481,127005875183751),(1482,837770148085809267),(1483,127008761110703),(1484,846779546430816403),(1485,6899789433930282745942),(1489,96217066422358),(1490,9002857884217955819673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c1cd81db1521 0xe241af83c50e9e 0x26441f58419070a 0x1f4c44a88730b9a) (w 0x36436389af0a92 0x2bc200873d0e8a 0x19dc2748117032a 0x1c2c024869b0ea6)) (q (w 0xed2024c01f0076 0x1120cac0d512e2 0x183c3618507057e 0x12d404c8619040e) (w 0x65406384c7165e 0x92411d874f0712 0x1d4c3a38117045e 0x78453940459176))) (q (q (w 0x1b0c0d380ed1532 0x30405a84fd09f6 0x1d1c1418281018a 0xfd402240999176) (w 0x51434d80990ea6 0x11600f80490076 0x8bc12484b90e9d 0x19dc200869b022e)) (q (w 0x10fa04cc7530276 0x1b0c087804b1646 0x268c04e80b501aa 0x22ec08b80990506) (w 0x4ec33b84010d36 0x7c02480450ea6 0x127c1c6401f8076 0xf41ac850300ce)))) (q (q (q (w 0xe2428d84cb06ae 0xfa41f5838b070a 0x29dc3c7403d8a46 0x11637b88bf0936) (w 0x17c0228a530f29 0x17ec0b9803d0a02 0x14dc36f82d304fa 0x22542f788730a4e)) (q (w 0xa341458593002e 0x14842a4854b0a9a 0xacc087855b0d9e 0x1e2c06a80ed01d6) (w 0x2bc3ad87590d9a 0xd2a01ec22f0d46 0x18042a580450a4e 0x26d445f4045815e))) (q (q (w 0xc402e8833057e 0x1b3c02f80448063 0x2bc08b824d0062 0x17c3674031845e) (w 0x2bc4a08a348093 0x2660df8b6a80cf 0x8bc389804900ce 0xc45b6803f135a)) (q (w 0x1c4c3518633022e 0x18cc2748117007a 0x26401f40318e26 0xadc024cb6d007b) (w 0x14cc01e406781fa 0x19c15e82b9057e 0x2bc01886a3022e 0x1d0c01d86a3028a))))) (q (q (q (q (w 0x7c31987130f32 0x26441c487948063 0xf62a488950736 0xfac284846b0f21) (w 0x164c44a8873037e 0x230445886c70a92 0x2bc3cc867f05aa 0x19e08b8b6d007e)) (q (w 0x2304458803d0d8d 0x8bc01ec67f0f32 0x19fc16a811700ce 0xc409d86a30f32) (w 0xc600f87430e26 0xa0c07680b50d9d 0x15b2033c8bb0aea 0x31c0bd896311f2))) (q (q (w 0x1b3c44580ed161a 0x8ec5b6803f1002 0x1d6c3c680670492 0xc401d88bb003e) (w 0x14c367403b828a 0x22ec5b6803f1002 0x7e018801f0076 0xafc2b4843f01c1)) (q (w 0x22e455682bb0c16 0x263c52040318486 0xc440ee803b8c16 0xc4033c8b9055e) (w 0x10fc08940318486 0x8aa04cc2bb057e 0xc44060c16702d6 0x19e04c82af00ce)))) (q (q (q (w 0x2bc33984b90e3d 0x8bc244803100ce 0xc601f88c10cda 0x21415888ad01dd) (w 0xc440fe82ba80cf 0x19c300843f057e 0x29042b44067822e 0x13ec38f826d0c16)) (q (w 0x19c33984f50972 0x22e4117813d022e 0xdfc3e4406795ee 0x3640578099935e) (w 0x19c34787230c86 0x4f40a080311182 0xabc1014031822e 0x7a423b889c80cf))) (q (q (w 0x6a41368a6903ba 0xc441de897d09f6 0x124c19386ae818f 0x31c35681bb0922) (w 0x27fc34e8691167a 0x4f408b80310d66 0xf1c48086c68063 0x3863e38689018f)) (q (w 0x90c07ec3890f95 0x2abc3468ad91322 0x22542e68419078e 0x3820cac5490fa6) (w 0x28e20f0c8c1092a 0x19cc103c4190fe2 0xfc0f082b390de 0x5cc03341e19182)))))) (q (q (q (q (q (w 0x149c10f827d0622 0x2bc117854b032a 0x45c300419595ee 0xb661e3841885af) (w 0x1f4c0ca85cd0f9e 0x4f408b88c105ae 0x45c46081e10566 0x1aba0cac031027a)) (q (w 0x78635681bb042e 0x1acc35889ff078e 0x4f401881950567 0x3bc00280608063) (w 0xafc15c82b70096 0x12543e48061887e 0x28e20cac03f0c02 0x654339872300c2))) (q (q (w 0x7f418840619182 0x65621f82bf056e 0x26216bc1170c02 0xb5c347864301b2) (w 0x50409e8117015e 0x1c8c0ca8a388133 0x4f408b80990ce6 0x50401880611182)) (q (w 0xda030c117027a 0x1ec0d480cf06aa 0xef44be800500fe 0x12c5858acb01de) (w 0x2cf415c82b70622 0x45c15180610d66 0x1860188141027a 0x99c1cd81db14a9)))) (q (q (q (w 0xde448f83890f96 0x190406c8991071e 0xf141df87ab0d1a 0x12ac20d8419078e) (w 0x2254439885d0b9a 0x2662a4854b0fa6 0x65608b80af0c02 0x76c23583630719)) (q (w 0x141c12f819f0796 0x116427884ed0a06 0x1f941c18385123e 0x174442185bf10e6) (w 0x106406c85cd0b9e 0x1c3443786730e42 0x45c0ca87150d72 0x31c39141959182))) (q (q (w 0x23040ca87cf0d1e 0xc403082b3022e 0x11e2018c141027a 0x1f12030c429055e) (w 0x18fa063c6890972 0x31a0cac61d0972 0x67e124822f071e 0x2994159c495007d)) (q (w 0x141c19782bf0622 0x13ec2638b2f018e 0x92411788b91176 0x67c2e788730476) (w 0x27cc0ee8aac85af 0x13e40d38af30697 0xb5c0628963050e 0x67c2eb8551076a))))) (q (q (q (q (w 0x8bc124823b032a 0x22e40a0813d022e 0x67e54c800c832b 0x54415c82dd02e1) (w 0x13ec0d3819f01de 0x220c06280b509fa 0x22ec09e82830502 0x21943e642d79172)) (q (w 0xb5c1178249032a 0xc409e81171182 0x36433d4195803e 0x10641e3868d0f96) (w 0xd5e0bd86fc85af 0xa1c1a58af3166e 0x44c088809d01aa 0x92416b85d70aa2))) (q (q (w 0xd8e06c8a6a86b3 0x1ea42df83891321 0xb5c1ac85cd0d06 0xd8a16bc2491182) (w 0xf1c3e6868f1182 0xb5e12482d70f9e 0x1a3406c8099021d 0x1fcc20c4099878e)) (q (w 0xa0c04e809906b3 0x240a04cc2d71182 0x1a3c3e783c701b2 0xa0c04e88c10132) (w 0x4f408b819505ae 0x26600f80310282 0x29940cac9a90d29 0xd8e353869f0476)))) (q (q (q (w 0xae415b80b5142d 0x1a7c18883630506 0xc445d8099167a 0x87c0334099803e) (w 0x22e4579817b15f6 0xf1c3e3406795ee 0xed620d841906fe 0x2bdc4f984a5117d)) (q (w 0x80c1578afa8797 0xf2c5aa804514ca 0x5cc117875b0f1a 0xe243ca824d0486) (w 0x2254293899104fa 0x1e6436385490a96 0x1a8c38980af0cfe 0x225c3ca4045845e))) (q (q (w 0x2dec1c183890f1e 0xf415f8b6b16e6 0x1a8c38980af0f32 0x7c09e8099008a) (w 0x19c5b7403d822e 0x13241b68a38808b 0x1e6411780450f2e 0x11635182490f2a)) (q (w 0x13f427d81a7033d 0x12a422982bc80cf 0xb745aa817b057e 0xa0c05a86cf110e) (w 0x1e5c14088831176 0x31405a86cf00ce 0x11414182811106 0x19fc351803d1176))))))) (q (q (q (q (q (q (w 0x7c09e80990f1a 0x117c227401f822e 0x22e4121803a807b 0x259427a403b9042) (w 0xebc4e24045877a 0xfbc01d804509f6 0x40c07f82bb022e 0x8201dc01f028a)) (q (w 0x1140de881d004e 0xaec08083ef007e 0x51400f810301fe 0x8601d895d022e) (w 0xa44033c4950f8d 0x84080ca5f0133 0x8608b803b045e 0x843a883c71219))) (q (q (w 0xec00f83ef022e 0x6f402f881c8043 0x844378a0b007e 0x3fc15d811712ba) (w 0xec00f81450206 0x67e1bc88ca8043 0x25e41e283bf0421 0x84608b8a5f0522)) (q (w 0x1d443a783c70b6d 0xfbc08b80af0422 0x11a438d4211803e 0x21cc0df84b30a06) (w 0x17342e7803f0c32 0x21bc2c084191416 0x45c01082110e3e 0x3fc15d822f07de)))) (q (q (q (w 0xec00f81450206 0xf1c14887f68043 0x1d4c39187cf015e 0xfbc117803b0042) (w 0xec3128117003e 0xee09d840e8043 0x2c2a010c01f0042 0x3fc15d82a31352)) (q (w 0x7c01d81450206 0xae2010c0210077 0x103c108c10301fe 0x8600f802106db) (w 0x1d2a1e5c3af165d 0x175c31c84991592 0x6e401f82a10832 0x69c57981dd0366))) (q (q (w 0x13e41de80c5050e 0x45c2748a5109f6 0x841e5824707de 0x3fc08182bb0276) (w 0xf1c21642a1803e 0x2abc11486408797 0x8a61e383c5077e 0x8408b842d04b1)) (q (w 0x8a43a842598276 0x8409d8259078e 0xf2c3e74229822e 0x45c11482598c86) (w 0x91c150813b0042 0xdb400f840f0042 0x103a010c03b003e 0x8600f8021027a))))) (q (q (q (q (w 0xee0d981b9117d 0x40c07f80490575 0x7a010c01f0042 0xf8200fc021081e) (w 0x13ec27c83a906a2 0x12622f86fc8043 0x193a081c3f50b6d 0x194a114c8d51426)) (q (w 0x191a150c8d511de 0x2d1a1b6cb510146 0x94a1e5c171001a 0x3ac07f89d5032e) (w 0x2334305440f85da 0x13443df442d8a6a 0x3ba229c8250372 0x214207814500aa))) (q (q (w 0x1be42164459803e 0x42c2428050885b 0x78c0058091038e 0x1460cb851704a6) (w 0xbb443d842d0575 0x33a234c3bd085b 0x1374129826b0102 0x1be401984fb1102)) (q (w 0x12a629a860a8913 0x12e643d84b58576 0x12e2207c40f08d1 0x122430582eb08b2) (w 0x7c37c840f028a 0x94a207c3bd09ee 0x101c192801301b6 0x2924231446980a2)))) (q (q (q (w 0x101c27c83250012 0x11a40b389d509be 0xaec21683dd07b6 0x10b6176813b10f6) (w 0x122637c84890c15 0x12e60cb8a4b1509 0x14064ea8a4b1541 0x148643d85350911)) (q (w 0xfbc063c495018d 0x270c0e384850a2e 0xfc12980130016 0x12e429a8501045e) (w 0x21ec15d852107b6 0x1222280c01f022e 0x121423b448989ee 0xc9421389c30ad3))) (q (q (w 0x13445a586e508be 0x1f122bac8b907b6 0xfdc5494581841a 0x22e43058575018e) (w 0xbac17382af0912 0x45c21681450a02 0xfc22c822f003e 0x13f423084a8885b)) (q (w 0xaec37c8051080e 0x2754234405185da 0x1441ee83db080e 0x1a9c176813b0576) (w 0x37449140518d3e 0x210c1f380a90162 0x1abc1c485b70932 0xf6c4e184b906ba)))))) (q (q (q (q (q (w 0x1a5c01f82bb0a42 0x16fc34f86a70d22 0x19ac1fb84190b9a 0x222410686ac8153) (w 0xfdc05482bf0163 0x10b402881450cd6 0x7c01f811708b2 0xfbc0cb4051881e)) (q (w 0x17342ed84190e9e 0x18042a587d310ba 0x2a6057811705da 0x37636383f71201) (w 0x1a6c38580a90cee 0x103c02880a9822e 0x14601f8b6d003e 0xcec067800910cd))) (q (q (w 0x6ae27e84610356 0x6ac4e180090fbd 0x13740e383cb090a 0x145c28a80fb03c6) (w 0xadc443887b13aa 0xbb409d82110572 0x6ae01980ce81f7 0x1ec0d585350795)) (q (w 0xadc44380ef00fe 0x103e27b86f90572 0x34077442d877a 0x254437e44598022) (w 0x13dc37c845908d3 0x26c06744a985d6 0x71c001800b0172 0x1374287842908e6)))) (q (q (q (w 0xf2c01984fb12a2 0x2204254c4a9057a 0x13dc37c842d05d6 0xc9c38f442d877a) (w 0x15444a286b90e1a 0x10a420c843d0bae 0x121428b847307de 0x140629a81c708ce)) (q (w 0x2bc4a2885f0bb5 0x12e428087130f2a 0xadc20783db1386 0x3bc00980d510f6) (w 0xfc4d482b9110e 0x220427b84a8881f 0x2222254c2e705d6 0xfdc05844b9841a))) (q (q (w 0x12a420740b18cd6 0x14407d8145085a 0xc22254c01f022e 0x21742c385db0b02) (w 0x2bc4a2854b0fa6 0x1c7450284b88a03 0x35422c85750a02 0xb9c17582bf057a)) (q (w 0x154420144b99172 0x106444485d7041a 0x109c24286b707de 0x2d2c192845f1386) (w 0x2c42201c8b91122 0xfdc06c88890a02 0x12e41e584031526 0xb9c17582bf007e))))) (q (q (q (q (w 0x45c05480b11172 0x1b1a054c2bf007e 0x1d0c389867f16ce 0xafc25480a90d46) (w 0x514216803f081e 0x45c00f805101f6 0x1f141c483c080a3 0xfc08b820f092a)) (q (w 0x13ec2638249045e 0x2c624a874c8153 0x2bca054c03f0152 0x4ec05440fb8092) (w 0xfc1de89a90153 0xfbc4ee43c180a2 0x100e2eb84190dfe 0x100c05881170ac5))) (q (q (w 0x103e01f8117041e 0x3142078b370df9 0x2db409d88b90152 0x14400f83c1007e) (w 0x5c2054c03f1352 0x54c27e81e3034e 0x221c06289d50a2e 0xa044b58211056e)) (q (w 0x7c17680a90506 0x11da054c0511176 0xf0637f81b9090e 0xef427e88b901f6) (w 0x103e0e1847881f7 0x3c2d68b530b6d 0x27423984850676 0x6ac23086ff0852)))) (q (q (q (w 0x22ec45c887d12a2 0x137413584fd0492 0xf0457941ab89f6 0x31a0d5c8b90356) (w 0x12144e1800f16a6 0x5fc21486ff08e6 0x22ec45c803f166e 0xa1c0d58249045e)) (q (w 0x45c0d580c50782 0xfc07d8b6d003e 0x1440548145003e 0x32063c03f1352) (w 0x5c207dc88705d6 0x54415e89ab0372 0x13f40d380fb01de 0xa044b580c50df2))) (q (q (w 0x22ec05480c70506 0x14600f80511172 0x2a617582e716a9 0x79a063c7d31471) (w 0xa443e3405180a2 0x18f410587e101f7 0x6ae4fb80af092a 0x1682135c03f022e)) (q (w 0x5dc1c2837906fa 0xedc1dc841d02ea 0x149c42e85cd04fa 0x2bc300854b0fa6) (w 0x1d44315870b078e 0x45c13587450e7a 0x10620bbc22f007e 0x174c135c4f111be)))))))) (q (q (q (q (q (q (q (w 0x12a62c5858d0fca 0x187c1e3829111b2 0x5dc34d86970d62 0x7c08b813b05da) (w 0x4020bbc03f00a2 0xb440ae4101845e 0x576184829b052e 0x21bc33983f7040d)) (q (w 0x372080c101040f 0x19dc38584b9878e 0x1ab2080c1010ea2 0x10642eb858f1006) (w 0x19ac1e3829107ee 0x40434d86970d62 0x14401f811702ee 0x155c18f801c8203))) (q (q (w 0x10bc2ef85e10b22 0x145426384ed1326 0xfbc1f983f106fa 0x175c30484190fde) (w 0x126c31e8ac90b76 0x19c00ec3c7092a 0x2c44d482ed007e 0x5de01f81170276)) (q (w 0x1b743b483f7064d 0x1f1c1e386890f8a 0x125424d84990a03 0x5dc01f81170492) (w 0x406028801f0202 0x2bc1e382911479 0x26a437e871d0f8e 0x71c23884950162)))) (q (q (q (w 0x145c15b888703c6 0x71e01f821105da 0x382108c3f706b1 0x386344871d07ee) (w 0x1ab21acc0051491 0xfc24a852181c2 0x167416885248a6b 0xddc184828d0516)) (q (w 0x14d22b1c20d1006 0x7c0288117038e 0xbac57641c78202 0x16060e184768aeb) (w 0x131200ec01d1351 0x221c077808708e2 0xfa2c5c2b9056e 0x2044087459380ce))) (q (q (w 0x36420c85d70aa2 0x16a634385a187ee 0x162c37e850f13bd 0x12644d485010b52) (w 0xf1c01f84950936 0xfc24c85a88a03 0x2d405985ca8b17 0x22cc3d445a98506)) (q (w 0x16042d085a88b5b 0x14044d483c70b16 0x5dc01f81170b26 0x7c0288101038e) (w 0x2d8c0fa830a80a3 0x1f4c29385870203 0x4ec33f86c70a96 0x21d40578b790c66))))) (q (q (q (q (w 0x5de3a181170e26 0x14601f805116d9 0x39c1e883d5033d 0x174c08884190836) (w 0x163405580a50fa6 0x29646c8b790b0e 0x14601f80510211 0x2ae0b581e313ad)) (q (w 0xa020cfc7a916c1 0x1c00681c782a2 0xce4206885a8a03 0xfd43e4458b866e) (w 0x16a61fa86428b43 0x1aca2e5c2d5087d 0xb543e445df87ea 0xb944ca45fb8d12))) (q (q (w 0x29614880a48c4b 0x11661e584590579 0x18ae16380af0a65 0x1f2407486bb0739) (w 0x125439a863d0e3a 0x9d616182748c73 0x13a431c46438bde 0x18ac3954639807e)) (q (w 0x18e43cc87130c66 0x18ae028803f022e 0x1bfa31cc85d0bb5 0x9d2336c6fd060a) (w 0x1e8c184830b046a 0x83c3e2871d0dba 0x9f40fb82ac841f 0x83a0fbc0af046a)))) (q (q (q (w 0x1f4c2f785870cda 0x126439a88170a92 0x13a401f84950936 0x16c4315811709fe) (w 0x83e01f89a900a2 0x161c15581f30611 0x9d62a487d30af2 0x19ee074862b8222)) (q (w 0xfc24a87351146 0x1a1c18288a68d03 0x149c16288a503ee 0x15242a582750af2) (w 0x3a424c849b1012 0xfc24a87350e3a 0x4ec4d485b10d02 0x14401f8117041e))) (q (q (w 0x1acc1e38aca83ef 0x25bc314420f8d62 0x1a0638486990e72 0x149c03382910201) (w 0x20243e985870a96 0xdf442741019352 0xb0c14d83f307e2 0x231420c87ef0582)) (q (w 0x1f4c2c385cd0612 0x1c84437820b102e 0x1ae438686970c4e 0x1a8a080c1010e2a) (w 0x45c340810102ee 0x1442d881f7007e 0x20241628b748203 0x21d4395867f1162)))))) (q (q (q (q (q (w 0x5de01f80af0a6a 0x19cc07482c50c55 0x16c401f81770e12 0xf1c14889a682ef) (w 0x1a5c34c82c507ee 0x5dc33586b10d46 0x7dc080813b0b62 0xfa080c051022e)) (q (w 0x40608081778162 0xfc0fbc4950e69 0xb1c33d453580a2 0x1254340c7c90cf7) (w 0x1b1e01f81170d2b 0x7e41528a530f89 0x15242a685ef0a52 0x2b1440b855d02e6))) (q (q (w 0x13ec44086f9098e 0xfbc38042a5892a 0x173420184190c16 0x15743e98551057e) (w 0x22e413987b5102e 0xa1c141849b092a 0x82c15283bd018a 0x45c24a86c70c7a)) (q (w 0xc9437242a5807e 0x220426886b507b6 0xa940a245299172 0x14d408080510b62) (w 0x18ac1628688854b 0xfc24a86c781d2 0x8bc408891a8dbf 0x4ec36f46f7887e)))) (q (q (q (w 0xa9629a8117054a 0x26a23dacb410d51 0xa965b7803f054a 0x213a3efca390ce9) (w 0x231420c829b07e2 0x161c2e6837d06f2 0xf1c40b87d300d2 0x18f436e87a30ed2)) (q (w 0x157416182c10f8e 0x23ac3f7c03f092a 0xa9429a8101022e 0xc9a028c0510b62) (w 0x4ec363410187de 0x14d408b849500a2 0x13b2028cb6f007e 0x652152c433085e))) (q (q (w 0x2342028c17700a2 0x161c13e8309045e 0x10ce2a587d30a4e 0xfa2276c3f51131) (w 0x1f141c485db0826 0x1a427687c9060a 0x1b743d18769015e 0x12543c186fd0dfe)) (q (w 0x152c42e8549112a 0x161c10a803f0416 0x14d609581110fa6 0x13a420c86bb0f91) (w 0x4ac08887d30b9a 0x97c29a871c8d77 0x161c01f8495118a 0x18f409581110fa6))))) (q (q (q (q (w 0xc2229ac03f092a 0x1f4c2c3853511d2 0xfc24a812b0222 0x1941be802e8a6b) (w 0xb6c0ad81d900d2 0x146c27685830a62 0x5240ba84ab1436 0x1534219885d0a6e)) (q (w 0xa8c05786010a96 0x82c07180e701aa 0x4ac462825f042a 0xbe01f84950f06) (w 0x161c3e986010f05 0x125409580bb005e 0x2bc3c1402f807e 0x1254095802f1066))) (q (q (w 0xfa017c03f0416 0xbc31e406593ee 0x1254079853500ca 0x221c0ab402f807e) (w 0x38e1248b1d0462 0x1bfc4da8b930b79 0x1820a4c8bb0dfa 0x2cdc14187b30492)) (q (w 0xafc1748833013a 0x18f410581490256 0x126c24c802f1172 0x6aa017c03f092a) (w 0x18624a87830256 0x175c1fa89830831 0x964095803f1592 0x743e341498256)))) (q (q (q (w 0xfc24a814905da 0x18424a87830256 0x125431e803f005e 0x3541fe401d807e) (w 0x2a043e483b30d76 0x332017c4950256 0xdc00280230136 0x13ec26e89bb06aa)) (q (w 0x8e23486f909fa 0xef427a80dd0d11 0x161c063867280c3 0x4ac5bc88c5015e) (w 0xbc03080228137 0xfc0958051092a 0x158c31e402f803a 0x26bc1e283bf0b0e))) (q (q (w 0x3641fb80dd0fa6 0x189c30e80af0c02 0xbc31686210c6a 0x79c00e812b007e) (w 0x37429289f4805f 0x1b8c34682d100d2 0xa2c29987710f56 0x2bc3008291051a)) (q (w 0x1a6105812b0136 0x1e1c33e83f70149 0x1a43aa877b0d92 0x12e430e40698256) (w 0x81c03486310c82 0x74095803f005e 0xb5433c8986805f 0x140c283843103b6))))))) (q (q (q (q (q (q (w 0xde427d87c9098e 0x106c1de83c5077e 0x1062034ca810832 0x1a401183bd100a) (w 0x4ac01f84950932 0xfc56486170bae 0x8c3c440698256 0x28e420c85cb077a)) (q (w 0x175c034867d07ee 0x8e095803f1592 0x1ee43e08425120d 0xe0c1c483c70f96) (w 0x3641fb83e90832 0x171c24d84991526 0xfc0958ac90bae 0x166c0ae88c480d3))) (q (q (w 0xf541e883790b0e 0x28e420c841b0fa6 0x1b243c3867d07ee 0x8c03487550ef6) (w 0xfc1058ac90bae 0x125431e40238256 0xbc01f802300d3 0x179a00ec051003a)) (q (w 0xda424183810b2e 0x10fc43982d30a06 0xda44c440238a92 0xae2017c5030a0e) (w 0x15d41e5409b896a 0x2ac30540a5856e 0x112a052c87b014a 0x121419d80ab864a)))) (q (q (q (w 0x11a437e86ff07ba 0x145426e80a50092 0x21ec4ea81970a2e 0xfbc1fa87c905da) (w 0x1f4c011894c814b 0x13ec38e84c70c02 0x149c5b140238256 0x18043f0854b03ea)) (q (w 0x298a063c12b015e 0x94c1c482b708a6 0x26c06a80eb07d2 0x1f2417686f91102) (w 0x225420c83c50046 0x18042a487d30b9a 0x11427b84690e3a 0xfc24a8499014a))) (q (q (w 0x276204dc0630256 0x189427d40a58372 0xfc04d81088293 0xef4244842c8137) (w 0x10641e2802282b7 0x4ac54087c9008a 0xfc24c849500c6 0x3741e0815a8047)) (q (w 0xfc24a80230d12 0x4ac30087d30b9a 0x424032801d0136 0x2640634023807e) (w 0xfc4fb803f00cb 0x8e01f81090046 0x125402a8b2b0b79 0x7401188bb007e))))) (q (q (q (q (w 0x8e0db82ba803b 0x17a202ac0ed1735 0x116204cc49900b2 0xba4011409b8c16) (w 0x1c0088b5c8047 0x1bf421286fe818f 0x4ac340873482b7 0xfc00e815d892a)) (q (w 0xd42d384fa82eb 0xfa01ac81b1386 0x3a4384415d82ba 0x6de074873a8357) (w 0x152413a86430ab5 0x1b743e28809046a 0x4ac336871d0f46 0x126c24a84ff09d2))) (q (q (w 0x16c439a80e90932 0x5d400e803f092a 0xd4204851483b3 0x2e201ac4df05f2) (w 0x270c06941e7804e 0x440838033009e 0x11c07842078122 0x3c4042880e81e3)) (q (w 0x1184305894281e3 0x342105c8b90dea 0x1bd41aa894304fe 0x13f427d84dd0676) (w 0x145a068c8b91386 0x85617d84090916 0x3c2d184990ecd 0x3445624253864a)))) (q (q (q (w 0x59417d82150a52 0x82c4fe40d182d6 0x270c37c84fd09f6 0x69c562420b9172) (w 0x10a12cc4fd1102 0x54212fc09705f2 0x964562800d000e 0x140213ac8b91102)) (q (w 0x69c5a542d18c16 0x30c141828704aa 0x21f40af804d020e 0x102445c827505a2) (w 0xa1c0d280c8809b 0x13404880b30022 0x82c204825f01e2 0x30e45c825301a2))) (q (q (w 0x3c00985a30131 0xfc068800f864a 0x3c4103804c8133 0x22e401a820b0812) (w 0xfc0618099001e 0x76400e805102ea 0xd60aa81c6801f 0x4ac01f86df03ed)) (q (w 0x1c72007c01d001e 0xfc2d8849500ca 0x146095862a809b 0xc2a032c12b0fdd) (w 0x201c0fc40998952 0x5cc28d81af1032 0x26414d82870a46 0x4ac15f82c30582)))))) (q (q (q (q (q (w 0x16542d583808133 0x10641ca834107e6 0xa9425583b70772 0x1f4c3f2885d0b9a) (w 0xf1c3ed892f0a96 0xc7c04c40c381d2 0xfcc49183ed054a 0xab420c814b035e)) (q (w 0x15e444a87e50b9a 0x20642a4854b0fa6 0x2b40538283045e 0x3a402880c3013a) (w 0x1254095806500c6 0x164c1e3803f0932 0xfc24a815d0e6a 0x742d8800f009a))) (q (q (w 0x19c1e3826a809b 0xafc18187e50b9a 0x2064028854b0fa6 0x57439a804d01d2) (w 0x16c4095803f092a 0x27aa007c01d001e 0x3c5b7401d85d6 0x3b407586ce801f)) (q (w 0x3e0078194809b 0x144c28a84710da1 0x18e42a868c80a3 0x3400380110b79) (w 0x1e8c3b4884e80cb 0xfd43e140678dba 0x12fc04484c08133 0x34646085088187)))) (q (q (q (w 0xcea078c1ed08e9 0x21c15c410788c2 0x13e20a5c4c50462 0x3c0bb415d89aa) (w 0x5d608f8210801f 0x62a0bbc1dd0795 0x28e20c5c451000e 0x11320d7c3f71082)) (q (w 0x71e18b81a90346 0x76608f81290c39 0x7de0b582f10919 0x13020fcc60b0461) (w 0xb42103c26904de 0x187a105c1710022 0xf2a098c1d90262 0x2bc423984790872))) (q (q (w 0x95608f891a84a7 0x97e170813d0629 0x19fa135c1411265 0x2cc0a8411b8236) (w 0x9d6141828112d6 0x94a160c4990339 0x47c06e425385e6 0xb4624a85bc81bb)) (q (w 0x162c00680070022 0xfc17a82f105ee 0x2bc40c542d3801e 0x504252822a8317) (w 0x148216dc3130622 0xb4c16d42fb823e 0x2452169c6ff001e 0x1bfc007855304a6))))) (q (q (q (q (w 0x95421f80e084a7 0x1f24057811f059a 0x1cd438e86890d5a 0x94c46084950f26) (w 0x38601f800105a6 0x94e0b584d90919 0x3c37f82e305b5 0xb7c16042db81c2)) (q (w 0x7c19f430385ba 0x38416d83030626 0x26a181c00f007e 0x2a1c18b831303ca) (w 0xdfc0d743159172 0x18c433e86a10f06 0x45c0a0801f067f 0xda616f8b8286ab))) (q (q (w 0x7a40dc889313b1 0x62e170825f0316 0x62c344831505f5 0x1ab43c18031150e) (w 0xc0c24a86fd0f4a 0xb6c070800f007e 0x2d5416f83128063 0xc43bc801f150e)) (q (w 0xc600780e105b6 0x26a4084806108d1 0x1254135893b0262 0x4c42904061807e) (w 0xfc24a826b1276 0x1e0c007803100c2 0xfc5b6803f092a 0x11a42e683b480c3)))) (q (q (q (w 0x4a430080450fa6 0x1ab43c1863d07ea 0xfc24a87c90e3a 0x184007803104d6) (w 0x4f400f82fc8063 0x2db200fc3170622 0x3ba018c03f0062 0x1f1a022c2b9110e)) (q (w 0x8441de83c708d2 0x1ab4344899f013a 0x9ac09884950dfa 0x3c018893b05a6) (w 0x9ac098833f007e 0x2dbc007893b05a6 0x386563831280c3 0xb020c5c20f0d41))) (q (q (w 0x82c578843908e6 0x154c48a82f3041f 0x1a341e3839c84bf 0xf62160c68f0cea) (w 0x1f2c3e78739059a 0xfa420c8389078e 0x1f4c2bc88950b9a 0xb0406c8a390a92)) (q (w 0x21cc570802e85a7 0x15241e883d507a6 0x205c1ce81af045e 0x1ca43c38a19059a) (w 0x19f43c487550ef6 0xb6e098849905a6 0x92407182bf0735 0x2b8424c802e81c7))))))))) (q (q (q (q (q (q (q (q (w 0xfa420c839301c6 0xdf444a88730b9a 0x4440d785490fa6 0x1d543c4867d01b2) (w 0x2a4a071c7870ef6 0x97c4d482fb823e 0x1bda181c00f0062 0x1a2439a8a19059a)) (q (w 0xc0c24a833f8f92 0xc412f88c11352 0xc52181c061001e 0x18412f830306aa) (w 0xb4a181c00f0062 0x26a417d810904be 0x3c018825f1182 0x83a169c30300c2))) (q (q (w 0xc5c5438481044a 0xc412f82d306aa 0x1bf2107c061001e 0x97e27c84bb12ae) (w 0xed41fa801b0e75 0x15243e985790b9a 0x6e03481290226 0x18c41bf81291555)) (q (w 0x6c3c487830e52 0x274117825f0376 0x68c1438281158a 0x245418b82bf0352) (w 0x9ac0b3813d1272 0xafc06283128037 0x68c4ac84fd050e 0x62c335801f0352)))) (q (q (q (w 0x59c35086b30c3e 0x1a6135813102ca 0x258c06289b90cdd 0x68c27e84f9050e) (w 0x97e0b281670352 0xc4418b835505f9 0x97e0b2816704be 0xa0416b849505b5)) (q (w 0x5940b3801f0346 0x1a413581311182 0x22ec071401f84be 0x18c40d7837f05b6) (w 0x1a412f801f0cfa 0x9ac00d88c10262 0x1840078031041e 0x1452007c03f16da))) (q (q (w 0x7e26f801b8042 0x494329403185f2 0x4dc32340618256 0x840cb40698256) (w 0x2bc40fc40e389a2 0x8945a241378022 0x6be09481250c36 0x60422f8b4b1589)) (q (w 0x221c571828283f3 0xc4c0a18b130572 0x47c322420f8622 0x4bc335425f824a) (w 0x842097c25f0c8e 0x198c3c186890142 0x97e24a81f1001e 0xf2412f42d39566))))) (q (q (q (q (w 0x3c4d481090cc6 0x3c097849503e2 0x113c37e42d783e2 0x1cd216dc1a30352) (w 0x8ac59084030426 0x84e24a81f10dfe 0x674578843908e5 0xb6c10942fb8416)) (q (w 0xbdc1898311027e 0x84e0f8800f1566 0xb5a032c7a500c9 0x4044ee42138426) (w 0xf2416d82fb0f8a 0xc407186dd0ed2 0x42433183110f7a 0x125424c849b03e2))) (q (q (w 0x84c4d4403185ee 0xb5c0f8800f0062 0x2c416b82f70c9a 0x38e1e58b4c8063) (w 0x259a080c637018d 0x62a109c92903c6 0xfd43c442d7902e 0xb5c3e985cd0832)) (q (w 0x12542d042d78e52 0xbee3e985cd0832 0xc0e40b818f0225 0xc5633483d70f9d) (w 0x15440c588170e51 0x178421143558bae 0x155c59284cd005a 0x1ebc3e7837d0142)))) (q (q (q (w 0xfd42d486690eea 0x107420c836707e2 0x1f9429f885d0b9a 0x62c181854b0fa6) (w 0x2acc0f8800f05ae 0x1ca2016c1f1001e 0xf2456542d7899e 0xb5c18186b30c8e)) (q (w 0x3c2eb855105af 0xe3c3c1430383e2 0x16a21bec7890c62 0xe0620c83f51712) (w 0x198c334838f0c35 0xc0c1be83810792 0x45c09f81f1001e 0xcfc3ec43038626))) (q (q (w 0x7c4007849504be 0xc0c0358142867f 0x7c400783130622 0x19a41e487888607) (w 0xcbc595815486fb 0x92407684fb09ca 0xd2c1de8ab3048e 0x30411583811106)) (q (w 0xc0c18883130286 0x1df2060c1f1001e 0x83c20c832f955e 0xc4c060813f1502) (w 0x30618181f1001e 0xd8a1cec1110d41 0xd2c12380d50222 0xd8e0f8822b1106)))))) (q (q (q (q (q (w 0x1974341891d0ef9 0xd8c09f820f0d4e 0x7c400783130622 0xc0c06085d70aa2) (w 0x83e16d83108183 0x30632681f10182 0x13e422484790dfd 0x844160430383e2)) (q (w 0x62c559841906aa 0x2dc00581c50606 0xa0c4a1896b013a 0x9a4137889f1182) (w 0x7c4007816b05de 0x2b0c32342118182 0x7c40078419067e 0x22c1cb856a8583))) (q (q (w 0x141c4ba89e10c0a 0x1acc32386990cd6 0x14b42df8873067e 0x175c2e685cf0a8a) (w 0x82c17988c10582 0x3c13984e91172 0x84406082bf03e2 0x28417d87da8117)) (q (w 0xbcc1d38b450d7e 0x62c559825f1566 0x7c400782110116 0x2ce43d4408b8182) (w 0x2944492840107ae 0x2d14578843b0d06 0xb8416f820b0dd2 0x7c4007808b05ba)))) (q (q (q (w 0x2d12045c0c1057e 0xbbc56382f3024a 0x7c4007808b025e 0x4fc18b408b8182) (w 0x14141be418b844e 0xb5c3e985cd0702 0x62c01681f1001e 0x22c06082bf05c2)) (q (w 0x97c0248acc805b 0xbf459e81f1001e 0x22c0b28167005a 0xbf459e82d30182) (w 0x3040f8800f005a 0xb6045816502ce 0x30609481350c8d 0x30430f81250c35))) (q (q (w 0xb4097818b0183 0xb60f8800f0116 0x2c2045c3c90cbd 0x182a016c031005a) (w 0x4fc5c1403194a2 0x4d617b881e8163 0x2204513846107c1 0x217c3ed42119696)) (q (w 0x2c2160c5db04bf 0x286434640b185e6 0x188a169c7390f9e 0xd444e342d78476) (w 0x8ec4cc84630666 0x1c57a42fb9286 0x12320b8c00d02e2 0x134454a4303917a))))) (q (q (q (q (w 0x18dc2a980c6867f 0x8aa063c12903b2 0x2cc48441d983d2 0x22e454b8ac48457) (w 0xd8e11f8b4486ab 0xe06346811f05a5 0x6364a1818d1589 0xb21d3c0eb0c95)) (q (w 0xf243c143b38602 0x2aec3c043b58cc6 0x19441e487288783 0x19141e4867c87a3) (w 0xf5622e83e087a7 0xdb20f7c1ef06e9 0x3b4011436d84e6 0xdd60408aea8047))) (q (q (w 0x1821fec1671685 0x10c44c341af835e 0xe36218838c8807 0x2a5a204c11f1431) (w 0x22e428c44239172 0x10ce15284cc885b 0x962226c425097d 0x59c0fc425982ce)) (q (w 0x78e0f183ca83f3 0x2892071c60b01c5 0xc8c25f43cb81be 0xb7c16e8ada88a7) (w 0x1186255875488b3 0x1caa234c24702a9 0x2da244c729078e 0x22ac25e448b8102)))) (q (q (q (w 0x125c3db4499830a 0x125c3dd44a98f7e 0xffc3c044ab8f86 0x12d6249806487ff) (w 0x4c4319811b0d45 0x1e641e387888237 0x12f617988688973 0x12fe39984970e61)) (q (w 0x130634284970d0d 0x147208cc1190cfd 0x16a2210c4c90842 0x59c3f444c586fe) (w 0x133e10d8310899b 0xb3406bc0d70551 0x13de249873089db 0x124c3c745018e6a))) (q (q (w 0x80a28cc7930a0b 0xf1c5aa451d953a 0x1e4a290c56715b6 0x14a63e38783078e) (w 0x1042298c4890e71 0x7ec15b45338252 0x14de57985358502 0x2d7a2a2c15308f1)) (q (w 0x1a434d44b5896a 0x124c2cf454d80c2 0xfd44d245578b7a 0x15d61fb85b68ac7) (w 0xaec15c824702a5 0x24409d80c88b07 0x165e23c88288b27 0x16860df82470579))))))) (q (q (q (q (q (q (w 0x17442c787e5082d 0x128c3ae44178bae 0x105e20b841d094e 0x3222d1c2ed0b05) (w 0x1d2a2d3c0cd0bda 0x32a2d4c749092e 0x125c2f440cb828a 0x5ec10145ab8b3e)) (q (w 0x17461368a288b97 0x2c0a2f0caa30d51 0x4ac3a345ed810a 0x24f415446178d4e) (w 0xdb4127461d8afa 0xdb60ab8544849f 0xc9419180131489 0xa86150870a8a8b))) (q (q (w 0x17041f4c0e907d1 0x2d6c35146218fb6 0x1d2a060c0c10cb2 0x188e35587910256) (w 0x1f5a315c58f139d 0x2d52319cb69013e 0x15e41ec4635945e 0xc5a31bc54907b3)) (q (w 0x2adc578464391f2 0x197609e8553097a 0x302336c859021d 0xc2a337c11711da) (w 0x6cc30546798452 0x26cc03946818486 0xaec34082b880e7 0x12c07581528573)))) (q (q (q (w 0x55a340cb1513de 0x5f401e46bb81d6 0x3ac0a982b6807b 0x1ce4d98073103a) (w 0x3235dc0ed0d75 0x6f40a940238046 0x81415f8a6e8d8f 0x1e4a364c30b060e)) (q (w 0x1a5a099c6890266 0x2c5236fc7130256 0x1ac2025c9ef0096 0xd3458f42d385a6) (w 0x1bde1238a3e8deb 0x1a5a229c32508a5 0xeda127cb51049e 0x217c1dd475d90ae))) (q (q (w 0x1d9e42289e08777 0x1dd608787db16b1 0x13ea3d9c2990a49 0x2c05b47d79572) (w 0x2c56a47d98006 0xf1c37c87ca8fc3 0x5823f4c795077a 0x1740aa416180be)) (q (w 0x91c58c47ef80be 0x132443188f48fef 0xb43a14803964a 0x149c128827c805b) (w 0x17062e083ec84a3 0x7460ed81d10555 0x1d72150c2290541 0x20b401f475d846a))))) (q (q (q (q (w 0x203e5a4803e900f 0x1c4c32c88b10c65 0x125c3c8481b8e86 0x18ce0918632903f) (w 0xeda364c1bf0d91 0x156a410c3cf0142 0x157c0d8482d845e 0x73c020836106b6)) (q (w 0xab415483e907da 0x17d42f9852d0b8a 0x24120d8c0e9096e 0xc1c3f181cf8246) (w 0xd6e091858f0aa2 0xfb613782690985 0xc42078c1b501e1 0x14de57b8afb0a6e))) (q (q (w 0x27b22afc16f05ba 0x47435047e381b2 0x1f4c51c86a09083 0xafc42083090b0e) (w 0x7c443b8741040a 0x112410148418546 0x212e420867c908b 0x14be3a0852f0ef1)) (q (w 0x213e2d88117150d 0xda442789330acd 0xda629781170b62 0x18c43bc81290d41) (w 0x16c007436986d2 0xb7c10d8a6e8a5f 0xb7c2b346318366 0x12443c0484f85ba)))) (q (q (q (w 0xe1c00087a710ab 0x22044e180208f4f 0x90c103814a90af 0x1e9e3d382328297) (w 0x1c3a014c0290405 0x1e9c3c2470f895a 0x274c083856690b3 0x13ec37c84fd09ba)) (q (w 0x1df43ab81bf0ad2 0x270c00084ad070e 0x21ac3be87570ad2 0x1d04388828f0cae) (w 0xe1c0008855037e 0x59c297822c820f 0x142415f89d914de 0x223c1cc887308f6))) (q (q (w 0xef44e18aa70b9e 0x21ac3be83690eae 0x1d04388828f0cae 0xfd41c38001037e) (w 0x3c40f288448733 0x13f448b89d90ace 0x1de41cc895109f6 0x41c3c484930efe)) (q (w 0x41c38855037e 0x2762078c86b095a 0x41e0df816b1186 0x21621ccc44909f9) (w 0x6fc46440f181e2 0x1df6369885504ee 0x21162c386c910a9 0xda43ab82ed0efa)))))) (q (q (q (q (q (w 0xda43ab884490cb 0x41c3874101e2 0x21045198232908b 0xb9c2b38855037e) (w 0x19f4422877d05d6 0x41c3871110ca 0x2ac2119c0f10e82 0x15433e83fb12e6)) (q (w 0x8bc50a80d500be 0x161c36985bf04ee 0x21541b487570d92 0x216407882330f12) (w 0x41c387110e82 0x11e459d842881e3 0x2e8a119c1bf109e 0x8cc0df8a3500be))) (q (q (w 0x41c388550f4e 0x2ca2078c0f10467 0xbb44254277946a 0x16c01e822c8da7) (w 0x11e43d38429020e 0x40df82030466 0x12443c080f102e6 0x1b4c1014107870e)) (q (w 0x3c40b98001037e 0x1b4e1c384910f02 0x59c0b580570459 0x28d44ec80471072) (w 0x6fc10182330c22 0x1e0407881730002 0xe7202bc3870922 0x12ca078c36901aa)))) (q (q (q (w 0x285411786d315c2 0x1e1c3c2805701e2 0x1b242c386190fa6 0x12443c0810710d6) (w 0xda41c382330e82 0x107c3d380010eae 0x12443c081bf08f2 0x63c18001070e)) (q (w 0x239c2618a1d14f5 0xadc0df842680af 0xba41728a6681e3 0x11fc2758a4e820f) (w 0x171c2b980af14b2 0xe242e185f110ba 0x107443885da845b 0x47430942338792))) (q (q (w 0x2c542148596870f 0x6cc58f439d830a 0xe760bd87a5073a 0xb9e17382eb00c9) (w 0x10760bd87a5163d 0x20a2158c2b10505 0x23ec259c42908ea 0x10740f681df0562)) (q (w 0x3b42de42b1830a 0x11c2de40ed81d6 0xac6158839c883b 0x174123805f0b79) (w 0x1072144c2b10512 0x1fdc15e82810306 0x49c41942b18512 0x299431e874d0d5a))))) (q (q (q (q (w 0x80c37b8053040a 0xafc158823b04fe 0x1fdc04e87a50ed6 0x11c37b40538512) (w 0x14c15b82bb008f 0x2a3a029c2890ed6 0xa243b581bd0402 0xa44392405380a6)) (q (w 0x36434342898e72 0xe7607487348563 0x1f8a030c0610e85 0xf1c3c2441d96e2) (w 0x7060e0847889d7 0x170e28a891713b1 0x25fa2ccc0b50b31 0x50403646d38b66))) (q (q (w 0x2bc1dd860080db 0x1c4624987ba8def 0x16ac24d8a8b0de5 0x55c13f88ab0b3e) (w 0x145a0aac24702aa 0x12040ec814301fe 0x3fe175834b153e 0x18213fcb13062d)) (q (w 0x153432c86a30246 0x45c060827f00c3 0xc242c4831884ff 0xd2e2ed87408633) (w 0x2da0aacb2b02a9 0x3c05b44819386 0x16261be87988a9b 0xc222cfc3b50f25)))) (q (q (q (w 0x1d4a379c74d0bf6 0x1a8a106c7c9041a 0x185c3c6477d8bbe 0x91c02e854c8c2f) (w 0x1bfa001c1550006 0xa1c2118449081e 0x2664001823b0492 0x55602e823b0492)) (q (w 0x9241438b370859 0xecc367440f8006 0x554143803f0312 0x91c124800305f6) (w 0x1de217dcaf702ca 0x1a8c3ca86590ce2 0x5b413f803f0766 0x92457b800f1566))) (q (q (w 0x2c4c07f427f85f6 0x3c0b6816513e6 0x83a07fc27f15ee 0xb8c43d860b15f6) (w 0x2db2107c0ff0476 0x1484376427f8766 0x2e5c1bf879d08aa 0x1eb4577878d0202)) (q (w 0x88c10f8053086a 0x92413f803f0a6e 0x45c10780ff0476 0x108217dc3110626) (w 0x11e43ce819d08fa 0x67c5788031172e 0xc6117860b0dd2 0x14c018821f0b95)))))))) (q (q (q (q (q (q (w 0xfa018c23b0492 0xabc018827f84fe 0x83c07f82fb057e 0x1e840df84748063) (w 0x13a4528840e855f 0xc607f820f0062 0x3fe2af817b0415 0x70c1ba8b0102c5)) (q (w 0x82c45b82dd05ae 0x83e2748a5101fe 0x25ac10781810df9 0x294444180ff0506) (w 0x83e018828109d2 0xdd436783b3115d 0x83c17182d7910e 0x220c141896b01fe))) (q (q (w 0xc4274828114a2 0x25ac16b8282841f 0xecc5bb42d78062 0xb741058181007e) (w 0xa0444180ff05ae 0x168441440ff8062 0xe3c08042d780fe 0x1a9c111811f0f4a)) (q (w 0x5440de82bd0fc2 0x280c30a85d305ae 0xafc17086830802 0x1d7c4b582830502) (w 0x5bc21a8925033e 0x2d3c3d881691106 0x1bec59a843b0872 0xc420a8c7ad0766)))) (q (q (q (w 0xecc37d81510a6a 0x83c01880ff0f1a 0x2cd40fd84b28063 0x1364567826d0502) (w 0x2af410540ff8a26 0x3fe43d8afb01fe 0x7220a8c21f0add 0x2afc101856d1026)) (q (w 0x82a0dec21f02f6 0xbdc17881bd0b16 0x3fe01880ff05ea 0x5ec26684530ad9) (w 0x143c178820b043e 0xd20e4c43905ea 0x2b5c107cad300ba 0xb5c45588a085af))) (q (q (w 0x9c428688a885af 0xa0c0a1807f00f2 0x1e601a823d0456 0x82c56781ff05ad) (w 0x3fc0e48afb0872 0x1ac207fcabd0062 0x10642eb85510c1a 0xb5e24987b883ff)) (q (w 0x28bc55b84bd15b5 0x1e1c55981fe85f7 0xbec08b813d0cce 0x1f3c018873907ea) (w 0xe142d241ff81fe 0x5d424b834506f2 0x1ee44d7890b0c42 0x2cd401c8787013a))))) (q (q (q (q (w 0x50c11782750506 0xfd43b987ab0702 0x1f3c0ff868d01be 0x45c018873901fe) (w 0x15aa06fc6b10c82 0x269403b8397095e 0x2acc16683f50796 0x45c06f814105a6)) (q (w 0x1f3c0ff868d04e6 0x1de018873901fe 0x1e1a06fc8110c41 0xc4c42683ed01fa) (w 0xb4c11780df0706 0x1ce43e783f50d62 0x47c35840df8062 0x7fc346807701be))) (q (q (w 0x88c098407781fe 0x2d7a06fc117062e 0x28bc25e80fd8926 0x1945cb8117156e) (w 0x37c51784bd15e2 0x37e01f8117156e 0x2bc40328b9701f9 0x2adc51784bd01fb)) (q (w 0x25742b641ff807e 0x3f410f817b099a 0xd7c1c985a481fb 0x18840ba8497068a) (w 0x2743bf89af1216 0x10241178283166a 0x1a843bd867d0072 0x1a2a169cb571072)))) (q (q (q (w 0xbee117823f0c0a 0x19ac35782cd0735 0xbec141809d021e 0x173c1c485510a5a) (w 0xf1c20c88430bae 0xa0a169cb5705a6 0xe2404e87cd047e 0x1a3c3c4884302ea)) (q (w 0x2d5c16984b90d66 0x1dc2a988010456 0x183435942d381fe 0x1e2420c85d70aa2) (w 0x165a17dc669062a 0xab42148379835a 0xa0c523822f047e 0x154407487db013a))) (q (q (w 0xe0620c85d70a5a 0xb4c03b8a5b0d42 0xf1c1c081e08727 0x3f416982fb0726) (w 0xfc07f807701be 0x2843c441e18062 0x1f2407484c5125e 0x4fc33483150d66)) (q (w 0xfd446081ff0aa6 0x3fc06f80fd03c2 0x13da09fc031007e 0xe2439b823f166a) (w 0x194439a87291042 0x17342d980fd0aa6 0x4fc39d83f50832 0xfc07f807701be)))))) (q (q (q (q (w 0x2743ba40778062 0x786018823f0506 0x78439b83890e51 0x3f403b86751322) (w 0x17342df85d70aa2 0x4fc39d83f50832 0xc401f80ff01be 0x14c4018813f0d32)) (q (w 0xc4203bc031027e 0x86c0c288291186 0x80c0ef831081bf 0x1dc06fc21b01be) (w 0x3f60f88077807e 0x207a07fc81f0f1d 0x4fe3c7842908e6 0xfb42138a0913cd))) (q (q (w 0x2cd4141813f040e 0x6f45aa8269113e 0x2b9209fc0df0062 0x15e4276867f0aa6) (w 0x1a8c3cc87db0a92 0x8bc136809d0a26 0x61459a8a4715ae 0x4fc18981170a32)) (q (w 0x1cac06f81bd16aa 0xbbc068413f8062 0x2b3c1888799057e 0x8ac02e86ce81a3) (w 0x1d6c0a88b551002 0xdcc08541e181be 0x25403f848f03de 0x1f640a180b700f2)))) (q (q (w 0x11ec068830d03c2 0x152402f8873027e 0x45c351809d0fb6 0x37c3ad815116aa) (w 0x1e602d80310e56 0xc4c3c988790a09 0x146204ac78d062e 0x1e604a8079148e)) (q (w 0xc4421481fb0b2d 0xa0c5238269047e 0x3f403c4095850e 0x154c4c8867481a3) (w 0x8cc2e686510b7e 0x1ca41c4837f071e 0x1cdc39d86290d32 0xfd8e6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491030),(1,102816619585687),(3,1026919682631073927),(6,1026919682631073931),(7,1425561),(8,1026919682631073939),(10,657604719695413264),(13,1139547611298496664),(14,9335147005211651268781),(15,1139547607540342936),(16,136905574031512),(17,8412557569709195894923),(18,6715317452202982998039),(20,8486322025807343861928),(21,1103488573884522677),(22,105565397712943),(23,517249969260297448407461202620828797698114),(24,12953542839),(26,873798942822842502),(29,102815948431456),(30,136904701239465),(31,1425454),(33,626464157735231702525732356240),(34,846779546229506194),(35,7158178974346952007831),(36,136904835449001),(37,1094478076094898315),(38,842259452384034912),(40,9335151513212546416811),(41,102816619552880),(42,842259452384034902),(43,76473561196214090502463666),(48,12886147105),(49,9150404801458388541468),(50,98967590600816),(51,33853022344527157685223464),(52,83569393803297),(54,7121235930108675588232),(57,73449401725068867697614982),(58,52174511276858908223245567086349860904),(59,1116998822741680174),(60,106115154436192),(68,950361788171845811),(69,8486186877131357364311),(74,869295345544585366),(76,1135035756072149085),(77,8412557569709464420508),(82,73148682903179255057121453),(84,1139514622124294240),(85,15571148995),(88,106114483200145),(96,10201727009),(97,9003105606937009897652),(99,477896845173195353846318374943),(101,534848131166699065170480726152),(104,136352395354287),(107,11584825526706189361181),(109,1139547611231699156),(110,3579064714899308666909),(111,106115154436269),(112,869287097797943326),(113,76472970675220451356410024),(114,114859759342597481028821024),(118,842259452384034928),(120,8486524694388450672815),(125,1116954284601581623),(126,41875590688250010593851310360733417494),(127,15705358432),(128,810742502202146832),(129,37783175050991663111733270),(130,56826044448500371395133588),(131,68915745429563624255717533),(132,704559),(134,129208119345182),(140,702614320642777113),(141,10470162465),(151,85772108308513),(152,85771571437601),(153,85769423691809),(154,139101174210705),(155,1094500065857601704),(156,12886081569),(164,9187451429043353919642),(165,133605830910133),(167,194620672491619),(168,873804442864312489),(169,873792345753075846),(170,9298280512273448853643),(171,124804368777350),(173,16309313710),(174,136905507012789),(175,873791246241448070),(176,873794546588336266),(177,873797843311214726),(184,1026919682631073959),(186,436897544447172630),(187,1026919682966642856),(188,14352026281799475060742),(191,8412557571358731853959),(195,127008761045127),(197,106114214764689),(198,73148498426729119549341864),(199,102264782405655),(202,1425438),(203,1139547611231649980),(206,1053941280395296874),(207,1089970077414260850),(213,837769589873172507),(215,54408192786748712834834463),(216,284758249185788416955393622047),(219,1135009369000501275),(221,1990686),(222,71333744638245720944902313),(224,129207784300683),(226,837765199746654346),(227,1040455771689918624),(228,76473302716614878042710191),(231,10551929459065653248025),(232,1414190210337841178),(236,1067450430144184464),(241,1067478468093370536),(243,12215050386),(245,544755278406032920444406988938),(251,1139544861848379573),(252,9335174024610325127337),(259,133605830926517),(260,102816485294234),(261,1026921332435419304),(262,1135012667535532079),(263,873798944769228946),(264,9335174031210079133848),(265,133606435250349),(266,139101979648157),(267,37783396492999085485949016),(276,1116992773347090489),(277,100617461899411),(278,104878779481596708480540703),(280,133605830836370),(281,34760196374128038619848726),(283,11289920813158069854226),(284,11289920815357093109778),(295,12215058455),(296,15533198965825870381078),(297,1139544312092524725),(298,10551974491763392094230),(299,86444911419898189041623068),(300,9335174016363987919017),(303,1544767109928837142),(305,117269494144196338226946082),(307,517249969341432039186687935647780430217282),(309,106114214731921),(314,873798944970449034),(315,846779545692635291),(319,12953510062),(324,9150449853946866901047),(330,11806208973589042167833),(336,1116998272919207993),(338,206716307021912),(343,8707894651362940936298),(344,1053928081825456155),(345,1425521),(346,68915893003516763687829651),(348,73450656103665879947215002),(352,34759864332723166975877142),(360,80273610948655),(363,136354877866097),(364,12987052816778924843040),(365,11879694505),(371,1139514622124294256),(385,1139544861848338609),(386,1139547611231772903),(396,37783211944467164335308832),(398,129206374998186),(403,19109802627395240609997669900025610272),(404,14794739153262386675778),(406,138553901154351),(407,1876057),(408,14564303000),(414,1468229558448218118),(415,1139547611231731879),(421,12618437700773613142038),(422,100617059377302),(425,1103501219409182857),(426,76171514204267911507796148),(427,126456119500967),(428,1040455770951762067),(429,1072112597870639041122626953241),(433,73448995856158602634133528),(436,704545),(438,1058452574858985606),(439,846779546028318867),(442,103366643605651),(444,15436890155),(446,1134990677303369817),(451,11806208973589243486237),(454,277331515939561726010775109666),(455,12987070839973862440977),(456,16242073746),(460,1121523316043743399),(462,102262097829915),(463,212523165492200682788326650029407069528578917757329434),(467,56523075042764573104979992),(470,54407565543407564495143048),(474,83570400698457),(477,1292580927314640918),(480,128653061865561),(485,3579064712150798041117),(488,837753100084912186),(489,702645111263797276),(490,9187528014428691398808),(492,126039482375448198067478559),(495,16644776141),(500,1558296054108479519),(502,133604757184693),(510,1135044011537260713),(511,15705358422),(513,277331515939597768003812868140),(515,9335079443521531822237),(517,623985859804967667872587481233),(520,12987016787981636993041),(523,36574175444400737622622240),(526,4612055343835482660889),(529,9298280542513172742311),(531,15705358563),(532,16242229475),(533,16242262243),(537,62476231120297846563851675032787419202),(543,86749614598901636551639072),(550,1099011915513651410),(553,16376553667),(555,4464580488031405129753),(556,9150454359204419666040),(557,13282160193960348811304),(560,22951780374),(561,128108541313192),(562,136355079848104),(564,7158178974346951868550),(567,129758144094381),(575,11437499272096421175318),(576,616563056342643179739413627014),(577,13429734148749316948012),(580,102262702284858),(581,98416492470406),(582,1139544861848338604),(583,138554371571884),(588,127005875372207),(590,869291495575978128),(594,15772033197),(596,133056612319346),(597,138554170458236),(602,126455918198952),(604,138546787590233),(606,869290946961080477),(607,128658297012282),(608,128658296766492),(613,13724918087124272185396),(614,1089973376687399081),(615,106115489980589),(619,4243147501551309021206),(625,9335169527061300076717),(626,1135041812513849524),(627,1135043461982617780),(629,1089937637928345689),(631,1288061931168718877),(634,14564114486),(640,15436562490),(652,1884256),(653,14351864145614343323654),(654,8633913992795529773222),(655,2312442300355490579888528234397714),(656,1116991675178483801),(657,14315123789751604543522),(658,15089887040847405711394),(659,3449143),(660,16643915865),(661,3514655),(662,3547451),(663,1253521),(664,136351924822074),(665,12987016787981636984849),(671,3449113),(672,3547417),(673,3416349),(674,133603750527158),(675,3121439),(678,95667646251142),(679,1121529912374952103),(680,3547423),(681,106115020071065),(682,2515266397298923014271456770277404),(683,126453636219014),(684,3187043),(685,26296202859679909463449626),(686,55310754594347283441254431),(688,14564352155),(689,4612208489316382900256),(690,3186995),(691,98967590600790),(692,139103993176234),(695,873798944836411561),(697,3547447),(698,34760196378635486537949206),(699,3383611),(700,3416379),(703,13872496542762679066649),(704,129758144192651),(705,58639839069354975732777094),(706,80273610948638),(708,138548666663001),(711,3547457),(712,3187015),(713,5792966772361025167496),(714,14647165200672710262850),(716,824242854582894678),(717,14942313105852063088706),(718,15052993570294320398402),(719,10201464921),(720,8670811988390866796691),(721,626456299680560257235109888134),(722,32040223946946570214768650),(723,50780788071051228687237254),(724,128658297061440),(725,1053968766440915078),(726,15369650290),(727,1558298802887548957),(728,1523798),(729,3383639),(731,34760196396650438494257174),(732,3514711),(734,80273610948720),(735,3383643),(736,157785422118938),(737,76473487305652255388516522),(738,3514715),(744,139102986346675),(745,3514721),(746,4464548965583463874585),(748,1116972981198831736),(749,1540294300385599510),(750,139103992930477),(751,138544975421470),(752,15705358366),(754,70730683680984159992774825),(756,1053922586415644778),(757,3579060201952221806617),(758,133605830647955),(759,3416435),(760,3449203),(765,1134992875521056829),(766,1139547611231731889),(768,1288077325875019807),(769,36574286124867380446691360),(770,1414199006430904349),(773,1026919683100868776),(776,1058449279075868826),(777,11806208973589243494429),(779,15369502753),(780,3383667),(782,15791237168294584082458),(784,3394570237169742635030),(785,128655746220065),(786,1103484725190959258),(789,15975443353523980730400),(791,8633918497494601515146),(792,873804443132747949),(793,2398346975798534291481),(794,7121217923957510086752),(795,86749393237972749889527839),(796,1896078670947868694),(801,1121515067424448672),(805,684627416971264024),(806,12953550881),(814,1022423230030520473),(822,16926990787607296603275286),(823,869298093920813089),(824,4243147501551309021209),(828,96723215973969593341706272),(829,4611978784841914384415),(832,73449401725068868234485894),(841,4464634531228745654297),(842,9297451779564140494879),(858,76473745663674069454127261),(859,1139547611231781084),(861,1022419930287661190),(863,837768498281513018),(865,864771402066083904),(866,1896081970556502072),(867,7158178969948368552070),(868,792352656692724705340707766304),(869,14315123807345938333762),(871,80273610948704),(872,134156727894237),(873,15237447501882203758617),(875,1139544861848600780),(877,68915671624575129729958038),(879,100059920646177),(880,14564352151),(882,134156727894228),(884,1135006073687965820),(889,96723363592960381469196320),(890,8412557571358933221526),(891,3210102802481504583711),(892,139104932790453),(894,1884334),(895,1917102),(896,1139547609687883957),(898,2066283061724913590297),(899,1187886),(903,129208052695155),(904,138553901154417),(919,9298276039463032750258),(942,284752808613771781502900035606),(947,1418684465659994141),(954,10552375365456609140758),(958,16912195614),(985,1012665177679264893948108488729),(986,62679277158430),(1000,1425511),(1001,3383583),(1002,2629919),(1003,1121515066753458342),(1004,10201784459),(1005,1288061931168718870),(1006,86447346525242053827764246),(1007,10552375365458353979423),(1010,3449209),(1011,1139544311153000629),(1012,9335142471920310231127),(1013,133606435258599),(1014,188568391901206),(1015,106664641814674),(1016,2892063),(1017,194065950040086),(1018,3088695),(1019,842273747041968275),(1020,1035907085978312785),(1021,79171347423262),(1022,15839617067),(1023,133603213631638),(1024,100617059246215),(1025,37783396492984789082775574),(1026,85769423954013),(1027,1044962122311065646),(1028,10551929455768729026591),(1029,86441775162645191313514527),(1030,1058439924568932382),(1031,15705358510),(1033,15839617219),(1034,1884267),(1035,157234122457119),(1036,1288082824104468511),(1037,475423986966447242110038179871),(1038,8965991420966902775942),(1040,12618117929806504124441),(1041,1288082823433150489),(1042,139104596893867),(1043,19647258443765338347929626),(1044,1917158),(1045,230899589570582),(1046,54102640413455298880331802),(1047,1139547611231568050),(1048,76169411027718040785748122),(1049,2398346971950310744086),(1050,3121505),(1051,1139513522008596634),(1052,80273610948694),(1053,1139513522210095258),(1054,2892097),(1055,37782510891631169639940128),(1057,3579082729849385910298),(1059,2580767),(1060,4612208481068501950493),(1064,1139531664957218976),(1065,1121523315976298665),(1067,626472924513779037803952832706),(1069,16980418780),(1070,3449175),(1071,2810143),(1072,26599578080260235488083990),(1073,3088727),(1078,1040432131183337622),(1079,136351656386614),(1081,3416445),(1082,1116998272918749241),(1084,69823878667341090608521391),(1085,16980418748),(1087,7158183480145334345862),(1088,139104933011672),(1090,16309330098),(1092,29319845722916825407553568),(1094,1058448728581857446),(1095,129758144192687),(1096,1139547611231699122),(1097,1094504467595583658),(1098,3416411),(1101,1139547611231748312),(1102,1916958),(1103,103916131229862),(1104,1884355),(1105,1134992872366907451),(1107,8929061886975671803965),(1109,15503745190),(1114,1917031),(1116,2040037),(1119,15704899680),(1120,16912711773),(1121,15772131501),(1123,9187573052624927580329),(1127,1135043453391888414),(1129,1589818500908843039),(1131,6863008486290155315225),(1133,139102985822269),(1134,864757652734271518),(1136,139104060407989),(1137,11585073225236054728730),(1138,1693481561116835896),(1144,7084252354570109820987),(1145,864790646137094288),(1146,13872496542762007986201),(1147,102815746965555),(1149,1094477526070542490),(1150,139104060383445),(1151,37782510927672061018243103),(1154,10551929440923711389721),(1155,1094498968359362743),(1157,3394534208372723671062),(1159,1292566082363932698),(1160,11806479192865420607517),(1161,29319698144468883111936022),(1163,134702725243050),(1164,1292586425275514912),(1165,10551803340134145040406),(1166,1288077324264382489),(1167,1558314197057093658),(1168,4280162592940008030282),(1171,12953452605),(1172,133606435250346),(1173,16926990841650492131721238),(1174,3247018815222586794006),(1175,29319698112917294823981078),(1176,26599578080272879938953242),(1177,106114214789265),(1178,819754099772031030),(1179,1135043453593067613),(1180,106115422724249),(1183,12953452577),(1186,10551929453568162258970),(1187,16711876725),(1188,2515308503280075497729613917339700),(1191,14161469587),(1192,136904701575337),(1193,128108541313191),(1194,1121529911972389045),(1197,614056042845067048750173052960),(1198,138555110088899),(1199,1094503917571219669),(1200,16712106073),(1204,102816283967515),(1205,12282380423),(1206,1139540462862344379),(1211,15772434541),(1213,1139544860908806301),(1215,12618009843415447429145),(1216,7158129430352400441490),(1218,849303339624973870246088081440),(1221,916178996508921049908308009042),(1225,931039717331005828323848421448),(1227,190229672329242),(1228,1135044011537268916),(1229,623996742166823858302160109778),(1230,1139544311555596466),(1231,127005875314838),(1232,238046415151126),(1234,37783211944482009621430304),(1238,8929066404873044705419),(1239,29319845686869884500394006),(1240,1396214294534086678),(1242,1058449279075721355),(1243,1135036313881903291),(1244,133603213631654),(1246,3394570222326268510230),(1247,37782916796576829731733536),(1248,136904701657289),(1249,9187505488733100589209),(1252,139103993299117),(1254,11806479192865622130720),(1255,11806479192865622065184),(1256,139104932921525),(1257,76473487157030168680571050),(1258,1139547609687875765),(1260,8929070911221921120426),(1261,842273746773524627),(1262,1139539913106366621),(1265,14020647011082119643196),(1266,37782510927659966658904096),(1268,136905506881717),(1269,8966176069101918019757),(1271,1094478076094898330),(1272,1121529911972421813),(1277,61816607172050968150277726847409750098),(1280,134702725243034),(1282,6973711533054597242934),(1283,297140974714950986839901093940),(1286,1094477525197996179),(1287,14564352146),(1288,9298217464627847397532),(1290,1058448728716075162),(1294,1099011912359174291),(1295,12214689846),(1296,15704965174),(1297,12214657078),(1299,133605831155925),(1301,12654903332112488210463),(1302,1094478076094881962),(1303,106115020095645),(1304,1121529913046163637),(1305,1040428282691272873),(1306,103366643761299),(1308,157232310509597),(1309,869298093920854161),(1310,69823804556050088738611222),(1313,873796744135131270),(1314,8966135548799832473746),(1315,127005875363990),(1316,1040455770951762054),(1318,1139544860371943580),(1319,13651113095329600725047),(1321,1666395641519726642),(1323,136905574211810),(1324,12617969311018801094687),(1325,10201538649),(1326,85769423413275),(1328,8929021365024385925136),(1331,8412526042313250930856),(1332,98967590600734),(1336,7158183480145401471149),(1337,864790096045736000),(1338,102816283992218),(1339,133606435250342),(1340,1094503917638443174),(1342,1139539913509134509),(1343,1139539913509036205),(1345,102265051127866),(1347,106115422920864),(1348,76473560948512811589664939),(1349,129207784399023),(1354,136905574105255),(1357,1067480117562171565),(1359,139101174456496),(1362,1139544860908757149),(1363,1585335794821431328),(1364,1094503917571219657),(1365,37782510891627869292978198),(1366,869297544030929050),(1369,16644243545),(1371,106114617516192),(1373,1053925882802675799),(1374,139101174358189),(1376,7121253957703338098718),(1383,139101174407344),(1385,12282282119),(1387,100617462005907),(1389,1116991675178483832),(1390,1540294300922478614),(1391,1540364119910842390),(1393,85772310077578),(1394,10201784466),(1395,995384038738034832),(1396,96218073235608),(1400,124806650757288),(1403,106115422871725),(1404,869298093920968871),(1405,106115489980585),(1406,12618090908758831259673),(1407,8670843516337842946223),(1410,12987016787981905428497),(1411,102816284008587),(1412,1425515),(1415,102815746965565),(1418,1094478076094898346),(1419,100617126535303),(1421,102816619511955),(1422,133603213631623),(1423,8412557571358731862166),(1427,8929278100993700389035),(1429,1499271),(1430,9187451422445546053798),(1432,842269349196906635),(1434,127005875388591),(1435,8523422685585472848022),(1437,8671010152272834715817),(1438,106115557187614),(1439,15435964446),(1442,810742502202212376),(1445,139104933011688),(1447,1139544861982597307),(1448,100065758928919),(1450,98967590600800),(1451,10469466139),(1452,837755296490446875),(1455,1035926881885814886),(1457,11437373169657520111647),(1461,1917024),(1462,786479),(1463,1425504),(1472,1099011913835569335),(1474,154483531440150),(1475,1445687918126686230),(1482,837770148085809267),(1483,127008761110703),(1484,846779546430816403),(1490,9002857884217955819673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42e1c483f50c41 0x1f2435687c50f06 0x27a207ec0fd0926 0xc407e89550dc2) (w 0x254111809d00f2 0x6a07ec0d1022e 0x4fe37c84df018a 0x1eec3fc8aab0d51)) (q (w 0x34409f80fd0e62 0x1e4018830d0446 0x3f608b8095013a 0x34427d80c515d1) (w 0xc4413782ef012a 0x1740b140c581fa 0x6144558ad71002 0x2b5c57240fd818a))) (q (q (w 0x3140c2809501fa 0x21e454a80d0812b 0xc5c189889f04de 0x82a04ac16f012a) (w 0x31604a80df1172 0x1e455b81f100ee 0x4c09e80b680ef 0x72417e8b17050e)) (q (w 0x87c0bd81bd02a2 0x1dc06880c515f6 0xc601880df012a 0x1de08b89330181) (w 0x7a018c03104fd 0x28c1dc407985e2 0x3162688302812b 0xdd2001c003050d)))) (q (q (q (w 0x241a068c7f703be 0xdd40a981570646 0x5ac4e940df962a 0xe001828081fb) (w 0x78a025c04b01bd 0x89c18740df8872 0x117c213413f8282 0x6f64c283b682a3)) (q (w 0x180a02bc2e300ad 0x237434b41c9878e 0x74c0c9855483bf 0xbc43f3419384b6) (w 0xb8c43d80e283c3 0x51e0a381ea81c7 0x46609781190cb1 0x20620f1c5d10c15))) (q (q (w 0x12f20f5c2c70c6e 0xbb403941ef827a 0x1acc41f869a83f7 0x243c40b41ff8d32) (w 0x6d4014425b81d2 0x9b640b87de84d3 0x1ac213fc00f0181 0xa2438442d383be)) (q (w 0x1c7407d874c8513 0xbee1d584e681f7 0x45c05884bd04fd 0x65c0f686b684ff) (w 0x1ab410c861e83db 0x4420ffc1ff0d36 0x5141d642199232 0x5942f284268607))))) (q (q (q (q (w 0x3544cb430d843e 0xb7450e8044862b 0xb5439d40458486 0x2a9216ac8a30cea) (w 0x154c08d437389b2 0x2cc3f743818182 0xe5e5238b350727 0x37e23980df08f1)) (q (w 0xe6e3a684930e91 0xd611588010069 0x1aa21d5c7110f91 0x2b3a1d6c719015e) (w 0x2adc09c43b38446 0x135452b43b9822e 0x191c14e86b08803 0xd8e1b186648813))) (q (q (w 0x3e21cfc345073d 0x14ec292808d03aa 0x1a02046c3290b3a 0x1a4a07cc2ed163a) (w 0x124439941d58712 0x9dc15d440f8e6a 0x10860748b5884ef 0x92216c85f1041)) (q (w 0x961368115023a 0x293a08ac92711c5 0x17bc2bc88e311b6 0x11560c0800284db) (w 0x106212bca3904ad 0xc24183841b073e 0x1f4c2a185870b9a 0x1ce223ac2c50a92)))) (q (q (q (w 0x11e223ec68d09de 0x1b24259c1bf064a 0x139e014800e898b 0x2852276c3ef1609) (w 0xb7451644ef903a 0x1416268885689ef 0x8b61c4822d07d1 0x14364af8aa90675)) (q (w 0x198229ac0310059 0x14de3c086ab039e 0x4e20f1c85b03c5 0x62440745558062) (w 0x9e01382870306 0x108a2afc18915a5 0x25ac0bf823b14fa 0x22e40018b1d0852))) (q (q (w 0x1aa4338865e8847 0x2acc24d877f0f6e 0x3c2af8423163a 0x1554013805f007e) (w 0x199c57e86b0804f 0x9a211c7870f96 0x2e1c4e6402780b2 0x1acc0db890480b3)) (q (w 0x19ec35441b78cd2 0x8c404187fe8aab 0x106a2afc249120e 0x23ca2b5c509093e) (w 0x13fc460456d82ce 0x1a341e3867c8b17 0x19fc2c582170cfe 0x129c4df458b8d1a)))))) (q (q (q (q (q (w 0xe243ae45978942 0x179641e89cc8b97 0x42305c09f0fb5 0x1e3a306c2ef05e6) (w 0x8fc118408b8116 0x80c0c287b88c2b 0x1742ec461f892e 0x1c0c24a87c48c6f)) (q (w 0x1a0e17183128cf7 0x9ea349c3d7082d 0x12443e246a78526 0x19ec0df86b78f7e) (w 0x2561e780948dc3 0x1aba1e7c1bf122d 0x175c2a886ed8222 0x183c2b546fb8836))) (q (q (w 0xaac2be85770ba6 0xdfc51d863e8ad7 0xb3434586fb0cf6 0xfd43ca856b057e) (w 0x1bb2166c7c50f2a 0xb1c155857d0a56 0x1c7a166c2cd0e9e 0x137c5d2456b966a)) (q (w 0xa4414787cb0cca 0x19941cb871e8aef 0x19ec3b780a1015e 0x8bc2bb856a8ccb) (w 0x15e42c382ad0616 0x199408785490fa6 0x1abc3c284930f6e 0x19ec41382bf114e)))) (q (q (q (w 0x1f1416687cd0546 0x298418b456b8e9e 0x45c09581290e9e 0x3a439b45778cf6) (w 0x1a2c08387368df7 0x19ec3d480d901d2 0x79415d86fa820f 0x1cda37dc0d503ba)) (q (w 0x1bec074810714e2 0x1bee33d876f02ca 0x12a2381c6e10575 0x1b8451984291516) (w 0x35433d8703020e 0x2c9a083c0e90e6e 0x1cdc17282bb0c22 0x19ec06c80e90d16))) (q (q (w 0x113a254c10701aa 0x67c227c1a30352 0x41e08386fb0952 0x12a63db84930f89) (w 0xc442b54107820e 0x67c3f4892f094e 0x12a40da866502fa 0xafc16687cd0f8a)) (q (w 0x4442a485790556 0x1cdc3ca85770f0a 0x6b4083867b037e 0x18fc27685168ad7) (w 0x15ac228805b08e2 0x15e42e682ab057e 0x1f142a487d30f9a 0x6fc39b8111059a))))) (q (q (q (q (w 0x12a4083867b035a 0x1f2a155c7950aee 0x10441de83c709fa 0x1f4c31f87c50b9a) (w 0x11e4376805b0892 0x41c33d82ab0406 0x1e542bb87850952 0x1fa43e642ab8d6e)) (q (w 0x1f4c2e68411071e 0x1e142548665021e 0x41c3e287950aee 0x273c1e78736859b) (w 0x1fa43e587cd09f6 0x12443df83bd09d6 0x161c33d82cd14c2 0x12a4332810f0fa6))) (q (q (w 0x1e542bb81070f0a 0xe3e15582050f8a 0x10cc1f787010f95 0x128c1bb83850f9a) (w 0xedc55384190682 0xafc1c78861125e 0x17341668a610612 0x1f4c3f2885d0b0e)) (q (w 0x1db4332810f0a96 0x81425481070cf6 0x1e542bb87850556 0x8840cf42cd8f8a) (w 0x1e52110c67b043a 0x12940cf43778432 0xef427587cb12a2 0x88431f837f06ee)))) (q (q (q (w 0x1efc3ca8577059a 0x12a415587c50922 0x276a083c6af020e 0x91c3f7419f830a) (w 0x88659a80310e7e 0x107c34d83890361 0x1c94233818508a2 0x8840838b35045e)) (q (w 0xc43a080310dde 0x29cc0f488928443 0x8fc24c81a902ee 0x614018874714f2) (w 0xc43778221166a 0x1bbc2158b968443 0x2cd2110c0310442 0x17c02e86c30496))) (q (q (w 0x88611080310dde 0x130a155c4950736 0x278a166c3af074a 0x6140014377858e) (w 0xdd61728374871f 0x1b2a1d2ca77020d 0x1962208c3f107e6 0x28bc5a244a980d2)) (q (w 0x41a275c18b0162 0x136454443d987b2 0x87c10d80e309ee 0x1fba276c2e3153e) (w 0x6fc15b8a350966 0x245a246c2e3091a 0x87c071848d03fa 0x3f20fec2e30622))))))) (q (q (q (q (q (q (w 0xc427681fd0366 0xb8c0ee831083fb 0x25b40ec8310891b 0x3a276c16505c6) (w 0x2b9c276456b83fa 0x1a0c0fe8a9f044a 0x8962b5848d155a 0x38c54f81fd05b5)) (q (w 0x123626f82db844a 0x2a7c189806b03b1 0x2d3c0fe82db02ce 0x15a035c2e3091a) (w 0x1bf202bc4d90486 0x49434b41d983fa 0x19640518ade85b7 0x13b60fe8194891b))) (q (q (w 0x2a7c0d181a914f1 0x15e112805701c6 0x1bfc02b84d7020d 0x2acc08b81d90002) (w 0x7f40188b5100d6 0x3c171831309da 0xb840a1405783fa 0x316062810680d7)) (q (w 0x7da071c0ab0ec5 0xfbc310414389b2 0xfbc13641a384da 0x7de417810683b3) (w 0x41a0fec3050bf9 0x28d43f740c38186 0x2cec22c8225856e 0x12443e342e38ee6)))) (q (q (q (w 0xb8e17184d78f82 0xb8e17181bf09ad 0x1e5a276c4930f8d 0x2322b5c68d023e) (w 0xc1c1b282610332 0x3dc07a83eb0612 0x150c44a85870ea2 0xefc2a487d305c6)) (q (w 0x3744a283c9078a 0x13b43dc886d0e42 0x35437187ab0ee2 0x15ac042807f00de) (w 0x28d415f87870d62 0x3ac346879707ee 0x21608986b080df 0x80c0b988f704f9))) (q (q (w 0x1bc4198527040a 0x2142ec86b10a96 0xafc390805d00be 0x1f02046c4590ea2) (w 0x20cc2d082050c3e 0x17c2ec86b100de 0x11643a8808d00ba 0x18da046c2bb057e)) (q (w 0x236046806f00be 0x81441982bf1469 0x80c15a8751024e 0x17c2ec87ad00de) (w 0x16c32086b100ba 0x44e16b87c681eb 0x1c84093c0af0f0d 0x2740898a4704c3))))) (q (q (q (q (w 0x199a07ac6b101ea 0x21408b81210192 0x49c13e85710a56 0xaf41178a4300fa) (w 0x16c32086b10ee6 0x176403781a502e6 0x5ec390805d00be 0x49c046408581ea)) (q (w 0x1c8417486b10ad6 0xaf4104824715b6 0x1be042806f146a 0x82456d805d02c1) (w 0x32603780850ee6 0x23404e8b1f04c1 0x79456d82e50ad6 0x1bc4c080850f5a))) (q (q (w 0x1fbc15b40858ee6 0x1dcc03780c9010a 0x2160df806f8d62 0x135a046ca0d020d) (w 0x12443a64085810a 0x6d449440c98e96 0x1d44200895114e6 0x3d62128741078e)) (q (w 0xe6a089c0dd0ced 0x194c00783bd01ea 0x1d0438581130792 0xaac3a640f58e86) (w 0x1a6c06480f50227 0x3d625486528193 0x62c275812501c1 0x38608b812f0182)))) (q (q (q (w 0x292090c223062d 0x1132052c16b1186 0x41a093c99b09b6 0x109420041619126) (w 0x8fe11f81068413 0x41a121c243020d 0x13540834245848a 0x9f626d810684c3)) (q (w 0x41a155c4d9020d 0x109408342b58986 0xb8e25684e4857b 0x10aa1b2c81d020d) (w 0x12ec08343eb895a 0x109626881068803 0x41a1c8c4ad0721 0x134c08342498492))) (q (q (w 0x93612681068857 0x41a125c24b020d 0x12b421444598a9e 0x12ee4aa81068853) (w 0x41a261c7eb020d 0x27a408344d18dca 0x1356513810689a7 0x26b226cca31020d)) (q (w 0x12b427144db895a 0x1396448810689c7 0x41a275c72f020d 0x2c5408344ed963a) (w 0x15ae4dc81068a9f 0x41a2bbc99d020d 0x12b41fe45a192ba 0x17665c0810687fb)))))) (q (q (q (q (q (w 0x41a30fcb4b020d 0x2914083463793e2 0x19964f581068c7f 0x41a0cbc197020d) (w 0x1ad408346779102 0x8c611881068cf7 0x41a182c305020d 0x6ec0834683918e)) (q (w 0x56e0ad81068377 0x41a345c4ad13b1 0x1440834207840e 0x84e109810680a3) (w 0xd52129c253020d 0x12b40c64355895a 0x11362268106831b 0x41a108c211020d))) (q (q (w 0x12b4266433f867e 0x17b62f68106899b 0x41a039c073020d 0xae408346818d02) (w 0x7600e81068573 0x41a2a2c545020d 0x23ec08345fd8bfa 0x4de09b81068d5f)) (q (w 0x41a06dc0db020d 0x226c083445388a6 0x52e0a581068d6b 0x41a2e1c4ad0b85) (w 0x27bc083415d82ba 0xfb61f681068d6f 0x2662361c6d1020d 0x1ffc08346d1895a)))) (q (q (q (w 0x12e02581068dc3 0x3f2372c885020d 0x7b408340fd895a 0x7ee0fd810683db) (w 0x41a0f0c1e1020d 0x114083437386e6 0x3e607c8106808b 0x41a0f5c1eb020d)) (q (w 0x13dc08345058a0a 0x185630a810689ef 0x108a286c50d020d 0x13bc0834423895a) (w 0x157e2af810689df 0x1232166c2cd020d 0x50c083448d895a 0x7f60fe81068287))) (q (q (w 0x292064c0c9020d 0x49c08340a5895a 0x41e1048106824f 0x1e5a104c0df1051) (w 0x1d9c30244ad87ee 0x1a1c08f86aa8c0b 0x24141c4842c8ddb 0x1bbe02b8722885b)) (q (w 0x1c4a036c03300d9 0x1c4a16dc64f05b6 0x1bee3398697023e 0x154c25e8ab71269) (w 0x45c00786df0e16 0xaf436146df8df6 0xb6e36f82da8df7 0x1bac54582bd0e31))))) (q (q (q (q (w 0x1c7424a8a210926 0x1bae15e8a8a8dbf 0x1cac24480dd0d31 0x122613980010cea) (w 0x1c02256c4ad0d19 0xe0409c470185f2 0x1c0e29781388703 0x4a400a471180c2)) (q (w 0x117435a40158d9e 0x1b3e55b8a688d6b 0x1e4c17b866f0565 0x1254331471f80c2) (w 0xfc38f81250e53 0x46403082f70cde 0x18417b864c8cdf 0x4be09786a28c9b))) (q (q (w 0x11fa326c66f0c9a 0x19be389872b0146 0x38e195846501c5 0x882232c947149d) (w 0x15cc337402d805a 0x1c7e49b87968cdf 0x167a397c3c916dd 0x2bfa39bc3c10922)) (q (w 0x117427e473f8966 0xb54478875288bb 0xdde30783768e8f 0x5bc37280890b59) (w 0x82424a88068113 0x10dc0b4843502de 0xf1c20b42098f4a 0x82438b45ad8522)))) (q (q (q (w 0xfd43744209815e 0x5b43c683ef10b6 0x16da307c16902de 0x29a419784d10412) (w 0xce421d84350c2e 0x5bc0b685670f1a 0x1032104c60f02d2 0xcdc43d885b05ee)) (q (w 0x2d7a197c2090672 0x5bc01f844b0936 0x10dc0b68169086a 0xcdc24882ae866f) (w 0xabe3d28439086a 0x1ba41fa8521042d 0x5a40b7816d0f4a 0x22419788b90f5a))) (q (q (w 0x1e341048031055e 0xedc43184f28113 0x1ac4204869282d3 0x1f6c07485c082db) (w 0x8260418ae482df 0x2d40ab8a430461 0x20c19183910412 0x1f6402e800e816b)) (q (w 0x12e43e740b5816a 0x1d1c16a87248413 0xabe3ee8750842f 0x79a16aca2b076d) (w 0x161205ac0b50106 0x5bc3844015802a 0x1b6404c832683cf 0x22419d43238eca)))))))) (q (q (q (q (q (q (q (w 0x460448010865f 0x1a006c0890019 0x2244e140078112 0xce60448406866f) (w 0x5fa19dc08914cd 0x22459b417f8112 0x101e044867a8723 0x26a206c0890db5)) (q (w 0x224105409b8112 0xae604482b88417 0x4da011c0890045 0x2240bb41378112) (w 0x5c6044817082ef 0x1bd221ac0890901 0x22428244378112 0x10ee044850c8873))) (q (q (w 0x49a225c0890c19 0x28c35340898112 0x1ce02f8072824f 0x2bc1c387d51235) (w 0x126c3da411d823a 0x10221c3c03f1612 0x1a7c34d81df072e 0x93c11941df89d2)) (q (w 0x1ab2119c6470d42 0x154c3674409967e 0x892240c13d03de 0x1ab424886ab101a) (w 0x1a6434f81f1167a 0xfbc4ea877c844b 0xc7c18d86f68973 0x18b409487588637)))) (q (q (q (w 0x1d5434e831b00b6 0x1da424a86f08637 0x134218dc31b0a0b 0x1aec17f450d89aa) (w 0x1d9415e8b968a43 0x125424887610de2 0x1da418d870d0926 0x27452385048b0b)) (q (w 0x118618d870d08c2 0x1da206bc2c501ad 0x1da2282c7610926 0x26d42c145c1892a) (w 0x18361f58b968b07 0x12dc2f985b908c1 0x161418f8321045e 0x16ec230431f8a0a))) (q (q (w 0xc7c436809d1342 0xc439e869d0256 0x1bc418d870d0eb2 0x1d0a18dc5050b82) (w 0x2e6218fc79900ae 0x117c368432185ca 0x43c3ea830688c3 0x3ac35d8230896f)) (q (w 0x1cd2118c4ed0492 0x11c587450580a6 0x161c14082870612 0x80c10281110fa6) (w 0x22ac0f88221037e 0x13841974047830a 0x6e40bf81528443 0x6d419d41538386))))) (q (q (q (q (w 0x1a0c15e810708f2 0x6e60b2826882ff 0xa8c5ab890f0ee9 0x9a6487810e8387) (w 0xee203bc07700c1 0x1de03b800f00b6 0xcbe007803d1051 0x2a2c39f852109dd)) (q (w 0xcee0b281670966 0xe6c28081eb0755 0x1fec0ff43b98376 0xcec1dc851883ff) (w 0x10643cc433b8d06 0x17341de84c70a16 0x116454a847b10e6 0x223444785490fa6))) (q (q (w 0xafc17e88c104ae 0xc442048001027a 0x59c19d8031062e 0xcbc341807702ca) (w 0x95e007805d00be 0xafc204825b0a01 0x36c0d684710a26 0xcfc1ed8203111a)) (q (w 0x1dc12b8677084a 0x95e007832f0d06 0xe6c28089e50755 0x148415b425b8a32) (w 0x17c02e840109de 0x96c25981bf1516 0x17f427e84f9077a 0x95c102821f0352)))) (q (q (q (w 0x59c007832f0d06 0x93a12bc07702ca 0x1bf217ec09d050e 0x204c21d831183e2) (w 0x95c1988165091e 0xcbc4a88310865f 0xc440ad82108623 0x80a188c25703e2)) (q (w 0x8401f851108e2 0x844182833f03fa 0x3a413441fd884a 0x80c0d68501065f) (w 0x14043fe832e8677 0xcec22c8331091e 0x1dc0b28409049e 0x1a0c57d82bf043e))) (q (q (w 0xc4412b81fd007e 0xb8457441fd8062 0xfc55b8afb03fa 0x1bfa0fec2570622) (w 0x1bfa188c1fd00b6 0x1ac57d433b83fa 0x95c188833b156e 0xc34429882880d7)) (q (w 0x1ae0fe806b0dfe 0x95c10881510c3d 0x36e26a80da82a3 0x11c419f820302b5) (w 0x10ec2fe80db11fa 0x114c12b833102a2 0x7da06dc677084a 0x187a0a8c383045e)))))) (q (q (q (q (q (w 0x19dc06d83e106a2 0x20240dd40db84ae 0x1f4c000850109ea 0x846248879083fb) (w 0x1bfa186caa70e45 0x1bf2188c829007a 0xc4421d81fd111e 0x140c1f0847b0656)) (q (w 0xcae19884c70856 0x124213888d03f9 0x13e422f81a9034e 0x173c439832b0a1a) (w 0xef41fa8aa70b9a 0xaca0fec07704ae 0x14643c982b3807a 0xacc3e441fd83fa))) (q (q (w 0x7f41d580db03fa 0x20421a41fd81b6 0x6044cf8b2b0502 0xa1a055c45f0156) (w 0x2ac12580b706ae 0x7f459582570662 0xacc1ab82808567 0x95c19881fd0156)) (q (w 0x22842b780488157 0x2ac4a884fd0352 0x1eec34187c28093 0x125401f84930922) (w 0x235c32841a98f92 0x175c2c789e50616 0x1a0c3a541fd954e 0x140c25081fd0e92)))) (q (q (q (w 0x124c24a8873007e 0xfd455384910b9e 0x1e44341878e8567 0x2db401f84910926) (w 0x158a159c2b30657 0xacc0d4433b858e 0xb1c2cb83188567 0xf441e486530633)) (q (w 0xacc195800107ea 0xcec39a42b38352 0xacc2cf87930e9a 0x20d428141a98352) (w 0x6a2159c3f5154e 0x1f0a0d4c4fb098e 0x124c24887bb0dd6 0xcae3e48495007e))) (q (q (w 0x36c05580490352 0xcee03b825700d6 0x9e41c5814d0a3d 0xb3c051828f12fe) (w 0xb3c4a8839a859f 0x17342b985b30dbe 0x158c21881db0bae 0x6441e482b3154e)) (q (w 0xa8c00084fb098e 0x197c375803e8323 0x76e3318493092a 0x64433184910cc2) (w 0xace43985028323 0x2ac02481910351 0x1dc12b806b01b6 0x116459641918676))))) (q (q (q (q (w 0xfc5b58165037e 0x6a40c88793092a 0x1ac06d80ab0092 0x1d4a024c07704ae) (w 0x1f243cc8209082e 0x234c55387530522 0x41e38a210376 0xfc44a4406b8092)) (q (w 0x184a03bc31b07e6 0x132c01740ab825a 0x106c5538345077e 0x15243e988730b9a) (w 0x109a017c31b07ea 0x1b0c4128439063a 0x1132096c42503da 0x262044c0890556))) (q (q (w 0x7a40b041918cee 0x4da0b0c17f036a 0x5fe34082e505d2 0x35448f846b0a6d) (w 0x17342df85d70aa2 0x63c4d086988353 0x1adc18a85d8831f 0xafc16384c7031e)) (q (w 0x16fc2eb85090a06 0x8262e788730b9a 0x95e26380b50bb1 0x1adc37082bf0a0e) (w 0x8242e788730352 0xfd4018802d00d2 0x1d40f9803e8353 0x8140cc81d70932)))) (q (q (q (w 0x63c16389cd139e 0x9cc10484310352 0xc4016806907ea 0x1d62eb852d0b1e) (w 0x1a403a87370831 0x1a61fa8031005a 0x1dfa03ac4930769 0x1d603a808b8116)) (q (w 0xa090c1410241 0x14220a0c4fd034e 0x4cc2fd81110a8e 0xe32099c7c90d5a) (w 0x4cc07b80e506e2 0x21cc2a185fb0dba 0x1f2448881990a92 0x1f4c2c386f30d12))) (q (q (w 0x75c18086ad0222 0x1f4c2c386f30266 0xfec35683010222 0x39634484670f92) (w 0xb62099c2fb0569 0x1fd4278418f8fe2 0x95442380d68333 0x10642e9861c81af)) (q (w 0x1407585a2834f 0x1142005c00b0026 0x1b24414817307d6 0x1f4c293858716c6) (w 0x92c14141a98a96 0x112430f41d78166 0x5d20f9c33f09ca 0x1e4c3c1859f0142))))))) (q (q (q (q (q (q (w 0x75c35686890cc6 0x13cc1a180768413 0x1f1c14e88f50bd6 0x10642a587e50f46) (w 0x73c3e985cd154e 0xa1212ac12b0f06 0x9540fb808303e6 0x1f240058735052a)) (q (w 0x1f4c2c385cd154e 0x8243c1859f039e 0x1d3409581d70cc6 0x1e4c35680310496) (w 0xaa40a88a588017 0x25ec15f83bd0e6a 0x1f2421281970cee 0x15e41f7880507ea))) (q (q (w 0x5462a5885d0a92 0x17e42418159005d 0x99c2cd846b0bce 0x19dc3e4891f06be) (w 0x26bc1de83c5077e 0x21cc2e681510832 0x25142a487d3112a 0x1e0c05787930f46)) (q (w 0x192017c31b09d2 0x54606984d30066 0x194122826104e1 0x89c03641598896) (w 0x54419b804f02b2 0x18f434480b10122 0x4a408f874d0cc6 0xbc08b812b024a)))) (q (q (q (w 0x2c38e87930026 0x204099404f8d5a 0xbdc2c980d30106 0x4f4048813f0066) (w 0xbdc021403382ce 0x106455383ef0f92 0x4a44a287d30b9a 0x10e06e86890c7a)) (q (w 0x164c06683df06a5 0xaac13e840b00fe 0x112c032824504e2 0x24400980430066) (w 0x14a406e8689027a 0x2c38e8793009e 0x412019c6ad0f06 0xbcc2d3830f00fe))) (q (q (w 0x1401981650162 0x374344813d0122 0x1c743c9804f0a52 0xce35687830016) (w 0x1064553825d00ed 0xd043f285cd09e2 0x24bc2ad854b0fa6 0x10e05789451262)) (q (w 0x1e8c3a680fb0256 0x10a036c7c70e3a 0xcc33181250526 0x13c3e3852900da) (w 0x1e4c35687a30f06 0x1da005c00b0e3a 0x1064553825d068e 0x1f942e684f109e6))))) (q (q (q (q (w 0x24bc495854b0fa6 0x18cc3a64033821e 0x1f240cb82bf05ee 0x173420c8aa707de) (w 0x43c0ba87d30d12 0x1652027c125013e 0xc6c19440778636 0x24618d859a8107)) (q (w 0x1672069c31b0d95 0xc6c28d40fb8636 0x47e18d8266820b 0xc9a099c31b140d) (w 0xc6c219413f8636 0x56618d840282a3 0x11d20e7c31b073d 0xc6c20841d78636))) (q (q (w 0x36e06d82e683e7 0x109452683a90ced 0x36c20380db032e 0x26da06dc76b0f92) (w 0x140a0fbc4d1066a 0x56c0fb84c712ee 0x21cc1fa84ff0dfe 0x7de06d8aa70b9e)) (q (w 0xae2104c8ff0f05 0x82444e422785c2 0x14c375871d01b6 0x35400540db83ee) (w 0x17c3b5836d09de 0x7dc06d805d1052 0x7de11886ae81b7 0x3963568a5d01c9)))) (q (q (q (w 0x16c2104c2a30b61 0xc4016405580aa 0x4be08c812e805b 0x9208cc1191035) (w 0x12343bc40258842 0x1e4c402813e8463 0x2c2421e87830dba 0xba41c8425580a6)) (q (w 0x1bfc12a80ed0b06 0x14e01380530ed6 0x95605783bb1289 0x99e44e80af1441) (w 0x189a138c4910d0d 0x9f638e8713160a 0x134c25d894f141d 0x21742c485da850b))) (q (q (w 0x48c54581b70a96 0x19a43598429013a 0x8f41158b350506 0x1e2410580310ea6) (w 0x1d4c0958798836f 0x834184412b8062 0x27408787d30b0e 0xba441880d50506)) (q (w 0xc43a9824902d6 0xad2106c2bf007e 0x604374826f016a 0xcb4124856b0506) (w 0xa0a0c0c03f041a 0x12e12484ed0096 0xfb450841818302 0x12ac0bd80b502fe)))))) (q (q (q (q (q (w 0x13b4141804b166a 0xc43bb81810ad6 0x1aca025c6b30492 0x1f22025c04b0256) (w 0x208a095c7c30922 0x12bc13c41818a56 0x882106c29109e2 0x88619b84fb08ba)) (q (w 0x74616581d10a11 0x210a11ec1250e09 0x8e407383f3095e 0x14ec2b281050106) (w 0x1c41d0808f0a72 0x2fc05e834f0032 0x208a038c25d024a 0x9ec038853d0fa6))) (q (q (w 0x181c2b8857f09e6 0xf5c04f823d0302 0x27e0928b8480e3 0xf5c09286710f05) (w 0x56c2af42398d5a 0x3a41ce85050472 0xfc4033415b8d5a 0x10640e9819b07e6)) (q (w 0x9942c385cd0616 0x43c25b83490fa6 0x2fc05e815b125e 0xf5c3568125013e) (w 0x30204fc0310e9a 0x4940ca80bb00b6 0x18f409486ac8177 0x12f455b810082b7)))) (q (q (q (w 0x30408b81290aa6 0x12040ad8495007e 0x3040ad8495007e 0x18fa080c1390262) (w 0xb4401f415b857a 0x11420cdc157172e 0x66c0ab8a490402 0x145c3be419b8aae)) (q (w 0x79415d41d387de 0x15f408a41dd83ba 0x118422a81f8822b 0x8060a0825883f3) (w 0x87610e821b0271 0x87409880c70901 0x45c55b893f0446 0x98415a40c7801e))) (q (q (w 0x162c3444131848a 0x1bb43c8421d8d1e 0x1c00680148473 0x154c135819c800f) (w 0x49431d86610162 0x188c35582390252 0x15c47f87c2801b 0xc438d8781001a)) (q (w 0x128c4c940158d56 0x14543e084c702a2 0x24417b85e3032e 0xe541f7809907e6) (w 0xd041db8419154e 0x24c43f2885d0b9a 0x3a42a587d3125e 0x1a1c00a87331012))))) (q (q (q (q (w 0x2bc006879f02ea 0x1aac018871b0f02 0x152424f82b2802b 0x49605788091556) (w 0x4943998af7001d 0x131c0ce87bd0f86 0x6444a884d30cee 0xef41e387c109f6)) (q (w 0x1c6c006843d002a 0x20a43c086ab0062 0x36449c8686802b 0x3402b8099137a) (w 0x1aac018871b015e 0x4a63c080150712 0x15241f7826d0131 0x1ccc40480e90c42))) (q (q (w 0x3400a83890252 0xc438d8781015e 0x26c415a40158d56 0x7242eb84c70ae6) (w 0x28ec31d41298832 0x1a1c06a82268323 0x182c48e89450e66 0x175c2a883110d56)) (q (w 0x3427f8aa70646 0x5433080310e36 0x65e3c088b50f82 0x24bc17b837f0321) (w 0x3406e80e90d0e 0x1c6c00a86610146 0x15c39986ab0062 0x1e043de81970f86)))) (q (q (q (w 0x7cc22181788323 0x13cc1a480190342 0x17fc05f812705b2 0x16cc2a085730b9a) (w 0x28c04a89130b76 0x3a402140198526 0x604038857108fe 0x64414986ab01ba)) (q (w 0x28c006879f0db2 0x1c6c00a86610f02 0x3600a83c10062 0x16c43ab802b09f5) (w 0xc4c07a40958002 0x125438340bf822e 0x49e32c837f0c36 0x11b420f80df0781))) (q (q (w 0x195c1c483e70962 0x106c2e686190b7e 0xfbc32681798cb2 0x1094093816509be) (w 0x3d20c8c4c71566 0x2aea0cbc11710a2 0xfdc32289dd0922 0x195c26f865902f2)) (q (w 0x2acc212812702ca 0xdf40c88197098e 0x191a0c8c59f0cb2 0x293c2fa85511012) (w 0x18441e041978cae 0x167c24a8491007e 0x191c12789bd01aa 0x195c1c4819707a2))))))))) (q (q (q (q (q (q (q (q (w 0x4020d0c64f0cb2 0x65c08b80f51266 0x3641e941018cb2 0x191c12782ed137a) (w 0xf4402b80f50342 0x80432786590202 0x195c1c483bd1566 0x154440482328203)) (q (w 0xf020cbca4f0bea 0x1254248803f037e 0xf44176868b0b3e 0x10542098645032e) (w 0x195c32c810107ee 0xef455982010c9e 0x109426f8191168a 0x19641be8ab3098e))) (q (q (w 0x4061de8ab309f6 0x18842e2809d0c39 0x64607483e9058e 0x29d20aac15508d1) (w 0x65e5a28023074e 0x7e427e89530005 0xac1718333032e 0x13ec26388490c8a)) (q (w 0x194c0c883d102aa 0xef40188b2b01ea 0xfd427f86551566 0x195c1c481010cb2) (w 0x2584559402b8c8e 0x5e4093859e8323 0x3540c88625098e 0x364322862107a2)))) (q (q (q (w 0xfd432b8389137a 0xac12781010cb2 0x16c0a341278c8e 0x123c24a8581007e) (w 0xec419a859f0e6e 0x64431282e3075e 0x26f406a80d90c8a 0x93c31083d109fe)) (q (w 0x195c1c4810107ea 0x59401586590c8e 0x2bec37e4147824e 0x49c0a383fd05c2) (w 0x26f41e880d90c8a 0xfd427f8ab30c42 0x195c1c481010cb2 0xae015824f0c8e))) (q (q (w 0xac093c0e101e9 0x58401f402b8cb2 0x1a42cf8147892a 0xef42698075026e) (w 0xac02481010cb2 0x127c0ac40759566 0x21cc08f81d108d6 0x2aac2a4835f0af2)) (q (w 0x93c07488091216 0xf141df865b0c8e 0x1d432783f50cae 0xac080865914b6) (w 0xf440ed873680eb 0x49c015865900ea 0x49c32c402b8cb2 0x1d5c43f85b080eb))))) (q (q (q (q (w 0xc5c111872e8203 0xef4269411f8182 0x190c13f8b54824f 0xbac080803e82b3) (w 0x459585b10212 0x10a406f83fe8203 0x2c1c0778ae3033e 0x16c42b38a750002)) (q (w 0xfc24a859e8213 0x55453a80550212 0x5042b38b2b0202 0x42d88757012a) (w 0xac55983bd0792 0x256249859e80ab 0x1f5c39781850116 0x1de40158ab3077a))) (q (q (w 0x273405584048213 0xa5429285c90532 0xd842c380fb00ee 0x5bc3ed86210fa6) (w 0x73418440778142 0x1f4c1618587065e 0x1d0c03087db00ee 0x1a8c050878b0d9a)) (q (w 0x15242f7846480ef 0x1c4c35187790fb6 0x2ac08b811e8157 0x2acc1de80770062) (w 0x2841c483c3079a 0x1543bc802b0d46 0x125443f803e80ef 0x5043ad80a90f26)))) (q (q (q (w 0x26f2054c3bd1566 0x29d406a804d1182 0x1845aa80a902aa 0xc40a081091656) (w 0xe243ad8ab3077a 0x1de401586a30142 0x2a602a80770e56 0x34c2c880950679)) (q (w 0x26f412a801707f2 0x19fc0a480d5009a 0xef437c8799083a 0xf0c1e6878b1566) (w 0xac35180a10712 0x1c4c03b872b0ef2 0x46200bc0550152 0x1a2c15f82e905be))) (q (q (w 0x180201dc6a30076 0x1e4c24a803f0352 0x1a8c14787790eb6 0x1cac05487130056) (w 0x1bf2015c05500ee 0xff407f84291516 0x2d54015874300ae 0x1cac55980170076)) (q (w 0x5e054805500ee 0x1840978a8702b1 0x1dc3958017022e 0x5e55983bd00aa) (w 0x2dac10d81610371 0xef42698ab28057 0x584045403b802e 0x1244249803f0782)))))) (q (q (q (q (q (w 0x167c00b8ab3092a 0x2acc024803b026e 0x280427d4017802e 0x13622281b08077) (w 0x1e0a02ac3cf09f5 0xc43a0829d082e 0x294a03bc7870ef2 0x20dc4bd822f098e)) (q (w 0x3541f7871f0d1a 0x17bc2db8575055e 0x16d40508551120a 0x1e5c21186b10b76) (w 0x22e00b80770062 0xe242db83ef0379 0xb4054c29d012b 0x2ac054839a8157))) (q (q (w 0x200c3e440a98062 0x5c14e8417053a 0x5c05481130157 0x5b435640a98062) (w 0x2a405080310d36 0x22e00b80770116 0x1dc04586710d45 0xa8411e4077802e)) (q (w 0x1ce441b8057045e 0x1c7c4a287db01aa 0x3742db85510d1a 0x108c35880a30b76) (w 0x1dc00080170e42 0x2ac04a80008117 0x93c00080170452 0xfd437787088153)))) (q (q (q (w 0x1a5c21685b701d2 0x93c00082930542 0x79c35e80708157 0x5a41f280e9085e) (w 0xe242db8575085a 0x1a5c2e586988213 0x15d403841098212 0x1a6c360870b0e8a)) (q (w 0x1b9c3d78070823f 0x15d440187230283 0x1a5c46781d48293 0xa8c08f80570292) (w 0x93c05480ab0212 0x22c03b8001002e 0x93c3f682308117 0x5c04586a30e26))) (q (q (w 0xc7c337407780ee 0xa4c56e88030b76 0x48c050803105b6 0x2ec351879700c2) (w 0x1de00b807706d2 0x2a9a045c2ed0d01 0x1ecc05e40a98bca 0x14ec154808f0586)) (q (w 0x159404180fb046e 0x7cc1c2838b06ce 0xd041db82950832 0x14fc42e85870b9a) (w 0x1f4c2f5892f0af2 0xabc07485490a96 0x1b8c3d582730e72 0x2840ba80310ea2))))) (q (q (q (q (w 0x95c4d2408f8d62 0x1f3c49b86e1057e 0x23c013808b0d02 0x1ac405081750d1a) (w 0x44a047c7730f0e 0x28404f40ab8062 0xa7420b85b10d5a 0x5c03b808f0156)) (q (w 0x131c1c185d8813f 0x3643018843017b 0xfd42ea40fb87ee 0x22c3408789057e) (w 0x1a8414e80fb0cfa 0x157c19280310e82 0x208405e88f48117 0x9241ad85bb0c12))) (q (q (w 0x22c0dd80bd853a 0x6fc2d4408b804e 0x324016803f03ee 0xc404f808b0a6a) (w 0x22e00b8077011e 0x130a047c0bd0d45 0x1f6c2a587e511ca 0x1de4351809f8142)) (q (w 0xc43a18797053a 0x3ee22086c4817b 0x3a43ed88610a96 0x1de43c786a30142) (w 0x42405e8b6a8213 0xa7403b80170e56 0x22c01887430f2e 0x1e5c3bc8077011e)))) (q (q (q (w 0x184018808b0e86 0xaf451e408b8062 0x111c1d287b8811f 0x3a4498866d02e6) (w 0x1ce405184d70d62 0x403b80170e42 0x1c205ec08b0452 0x122434c80f381e6)) (q (w 0x42638486bd0e5a 0x44e356839d00d9 0x105c03b83010002 0x22c1148017017a) (w 0x17341c186d2817b 0x1f1a08fc4190252 0x1c7c09a86410a66 0x1f4c34685cd0832))) (q (q (w 0x28c35887db02ea 0x439087510e72 0x128c220845a8247 0xfcc04881510bc6) (w 0xedc20c8aa7070a 0x1f9442e85cd0682 0x152c3e985eb125e 0x1c2434b87db01d2)) (q (w 0x246149829f0e2a 0x152c2f580fb0e31 0x1a5c3ed80e9013e 0xa9204fc0910e12) (w 0x3a42a580330fca 0x111c22b40fb8fb6 0x1aa40f880190882 0x3ec352810d070e))))))) (q (q (q (q (q (q (w 0x404f80910212 0x5c0918017049e 0x6605e808b00ee 0x288408480fb1139) (w 0x93c26b80010122 0x640458077002e 0x9ec0fa803e8033 0x16342b886790d92)) (q (w 0x1dcc39086b10302 0x105c38e40918452 0x1e6c36a8070813f 0xfc1c3849b02ea) (w 0x1f4c30081ba80e3 0x1c425986c90b0e 0x27c1518001011e 0x1dc00b824f0122))) (q (q (w 0x24604582290032 0x27e3e080851611 0x2f604580911441 0x6f41f1806d0375) (w 0x41f784170602 0x4360a086b28213 0xa8c1fa83f70212 0x27c05e8001023e)) (q (w 0x6403b8017049e 0x246048808b0452 0x1f3a04fc6ef0e15 0x1c843a8805712b6) (w 0x1fcc34b40bd8002 0x5c04f8aa7049e 0x27e04880190116 0x1d1406480f30d35)))) (q (q (q (w 0x1272079c2930d82 0x4dc277821f0d76 0x18c427b805f00b6 0x17454581bf01e6) (w 0xa8c00b80710966 0x23c14980010146 0x2f404f80a30526 0x22c0008077002e)) (q (w 0x432038c0910032 0xfd41fb80f300ae 0x28c26b8293023e 0x1dc00b80711442) (w 0x64151808b0002 0x23c28c40198122 0x5c3cb871300e3 0x1c4c14980a316d6))) (q (q (w 0x403b80190f2e 0x23e05d80198116 0x1e5c14980a300e1 0x400c82db011e) (w 0x2dac00b80770116 0x9c2c14019811e 0x1f6c06a865105da 0x8a42dd8551021e)) (q (w 0x199c32a80950bb6 0x5c0ba86450cae 0x128c33140278032 0x10641c283f302a2) (w 0x21742e68341076e 0x1f4c430892f0fca 0x13fc3ed80e90a96 0x9e4263819880e3))))) (q (q (q (q (w 0x20dc15d822f00a2 0x193c150803301aa 0x1c432882ed01f2 0x199c32a865b004e) (w 0x5d432286530cae 0x2a9a013c019002e 0x14633480338fe6 0x9e00c8017004e)) (q (w 0x78c2668729007d 0x210c32283ef13ba 0x5c32880e90796 0x1de00c86570712) (w 0x91c1c881530e1d 0xbf4141807709c6 0x64323809d0caa 0x105c3314077849e))) (q (q (w 0xfdc16281a68117 0x5ec131803e811f 0x72c16183630aba 0x1944324865b0a46) (w 0x1f4432f40918492 0xe432581890306 0xa0c1258091020a 0x192414d829705fa)) (q (w 0x29c127809d0cce 0x6432b8647015a 0x5c03b808b0073 0x1de00c86530cce) (w 0xe24264898b027d 0x173430c85b307ea 0x1b84328408b954e 0x19a404580390152)))) (q (q (q (w 0x9c04e824f00ee 0x192400b86590952 0x194c23386670cae 0xeda013c0190c8e) (w 0x1f94293885d041a 0x7642a440398a96 0x20240748071045a 0x195c00b8647049e)) (q (w 0x1964018864f0cce 0x6401380570ca2 0x4bc09a80c080e3 0x6ba038c02700e2) (w 0x2fc18b818b05de 0xcc06081170cb2 0x191c12780dd0c8a 0x193c03886690cb2))) (q (q (w 0x195c00b80270062 0x124433140278032 0x6600c80270cc2 0x6459581550505) (w 0x9e3ab85b10002 0x64212802103d9 0x2cd40408ae48067 0xbac00d4071948e)) (q (w 0x11e203bc019084a 0x61422487d9038a 0x174444f84630506 0x2744010801b06a2) (w 0x6410586f909be 0x4405b82868037 0x40c39d409182e2 0x291c2458b34813f)))))) (q (q (q (q (q (w 0x28c34a803e8147 0x42c0db40a79656 0x29c02e88a106da 0x2cac00d8017013e) (w 0x2a62d880a10156 0xfc24d85550659 0x6c04f80a70152 0x2ac2d880a1002e)) (q (w 0x8419886d68037 0x8600c84df0df2 0x10f40518b090645 0x29c08584aa814f) (w 0x24400d8021013e 0x2cac2d880a1002e 0x13340fc86fc8037 0x97c395402182ce))) (q (q (w 0x28400b801b15ba 0x6e00c80210b62 0xfc24a82c10e69 0x16c4050801700e2) (w 0x29fc16084be8043 0x5c0108429031a 0x5940b585b10142 0x24401083548123)) (q (w 0x6e00d816b0032 0x2c2445f80690f85 0x4dc109803300e2 0x8600c8049050a) (w 0x10641f781ed0755 0x1fc400c8017154e 0x140428c80a10fb6 0x640248285026e)))) (q (q (q (w 0x6e00d85b10042 0x64010c107081d 0x4c43f782b480d3 0x152c42e83b70706) (w 0x28400b80690fb6 0x6413085450b62 0x5c2d8801b0ce2 0x16c433881070dfe)) (q (w 0x9e2034c019002e 0x13ec11784f5051e 0x21741db8383056a 0x6413080170a4e) (w 0x284034839b1056 0x5c2d8801b0ce2 0x103c0a3873480d3 0xcc55387c28123))) (q (q (w 0x173401784910f22 0x28843ed80e90fa6 0x2441098019002e 0xce00c8049026e) (w 0x7f401f82050371 0x12fc398873b0936 0x81412d40a78e56 0x3fc55384aa8153)) (q (w 0x1f4c2e680a90372 0x29c37e80170fb6 0x284019839b025a 0x12403481370a8a) (w 0x5c2d8801b0ce2 0x20ec072401b8032 0x1fc24a83750c5e 0xe4401f854d0fb2))))) (q (q (q (q (w 0xce595823b0146 0x7e400880b70819 0xce00c8b2b0066 0x9a034c0d1016d) (w 0x125402940278202 0xcc0348071007e 0xb65958017005a 0x6fc0e08b1b1071)) (q (w 0xffc3bf849b007e 0x15d407f40339656 0x2dc1ba8a8b0982 0x2cac00b823b0506) (w 0x5ec10540538852 0x10a401980530006 0x10a401980a10dfa 0x19c40134003805a))) (q (q (w 0x5c595800300d2 0x2bc454540038036 0x5c3384027807a 0x4da001c0030002) (w 0xa14595886d00d2 0xb600c80490492 0xec1d183d509f1 0x16ec2a8890501aa)) (q (w 0x98431b8383076e 0x2d440008019002e 0xd940f282b68067 0xf60d98b310406) (w 0x1aec15f86330191 0x100453a82b701aa 0xc9401e844909f2 0x9442a540538366)))) (q (q (q (w 0x354117890500d3 0x222203fc2b9056e 0x230406d80a18b2e 0xafc17481190192) (w 0x17c195805300fe 0x6cc0b080771442 0x45a88033026e 0x12400d8017005a)) (q (w 0x1e4a016c0190006 0xb401f849501b6 0x64001801b002e 0x12c05080e4805b) (w 0xe6c28c88c1057e 0x4dc0bf8665003a 0xa145958325084e 0x6402480170abe))) (q (q (w 0x28542b08054803b 0x90c31b84d9084e 0xadc147882c8097 0x7941cd86df01aa) (w 0x4dc0d9802903ba 0x6c00e80010096 0xb400c80030092 0x1a62001c02d0dfa)) (q (w 0x16ec2b984b908fe 0x93c147897f0b6e 0x1a8c0ca80710d2e 0x227200dc6a10712) (w 0x29a40ca8a9b08de 0x9ea00ec01903f2 0xc2c23f82790326 0xfd42c78573060e)))))))) (q (q (q (q (q (q (w 0x25fc2db85750b76 0x7434b824f051e 0x1a6c35183890036 0x5c35086a50d22) (w 0xc20480030032 0xe03080030376 0x6e34b82c10e11 0x1dd435f82f7003d)) (q (w 0x154402b80190582 0x400b85db0b76 0xecc3fd401d8062 0x1a8c0ca8a690466) (w 0x76018824f003a 0x12c41f0841f1381 0x117c27c84c709ba 0x16d42f7801d12a2))) (q (q (w 0x6400b83890bb6 0x76018824f0002 0x18a200fc0790031 0x1cac39a80b10a66) (w 0x16ec2a882c10eea 0x42ed85b30b9a 0x121c0e9402d8062 0xb4351889d0b6e)) (q (w 0x400b801d05ea 0x7602b8031049e 0x16da016c09f0e55 0x5c33886a30bbe) (w 0x74018824f0002 0x2c0ab401d8006 0x17c02e80e90922 0x103c09b802b001a)))) (q (q (q (w 0x7c0dd80c30dfe 0xc42128057060a 0x13a005c0190092 0x340198491073a) (w 0x13d437f81bb16d6 0x6400b84d3020e 0x7e00e80030062 0xaf40b0835902b5)) (q (w 0x34248802e8067 0xcc37f8a210056 0x152c42e83b70706 0x5c04880e90fb6) (w 0xc412780010032 0x3424880da805f 0x5c10986ff0056 0x6ea006c0310032))) (q (q (w 0x7c09b800d005e 0x6400e80490006 0x14041608408801b 0x10a400080171516) (w 0x1bf44148031049e 0x118a00ec00d0006 0x124269815d06a2 0xa2017c019003f)) (q (w 0x20a437e81b50436 0xbc09b80338062 0x3400180190092 0x62c31a400d803a) (w 0x38409780c104fe 0xe00681170006 0xfdc33487010c89 0x124409f83ef07ea))))) (q (q (q (q (w 0x10f432480190cc6 0x3600b80030cae 0x93c01382c10ca1 0x19144ee8b4503f2) (w 0xfbc1fa83f70cd2 0x124401f8661027e 0x5c0068663092a 0x3d432c86490032)) (q (w 0x10f400186470cae 0x197c2498662801b 0x36001800d003b 0x6408384910cc1) (w 0xbe0018663001a 0x124401f81610cc1 0x1240178b45092a 0xc3318019001a))) (q (q (w 0x19a2006c003003a 0xb041fa865100ae 0x38412786570b6e 0xc32c80170c8e) (w 0x14200cc00d0062 0x5c323824f0016 0x6400680310cb2 0x1d4001801d0006)) (q (w 0xe430040038006 0x2cd445583928017 0xc0078185148e 0x5e2978002801b) (w 0x238200cc7d50989 0x166421b401d890a 0x25a2017c0030b62 0x17c0df804708d2)))) (q (q (q (w 0x22ac02e8035172a 0x1834001800f030a 0x1cea01cc003001e 0x1c2404580af012a) (w 0x1ce439286bd0512 0x2a01fc0010a62 0x21741a5400b815e 0x2bc300800b0a96)) (q (w 0x28142e187228017 0x1ae409f808b07de 0x6fc03783c70016 0xc0078467007e) (w 0x2e01c8001087a 0x1c2405780950059 0x14c439c87250512 0x12b44de402d8002))) (q (q (w 0x26f201fc0d501d6 0x20ec346893701b2 0x2b6c120803f0642 0x1dcc03781b30d8e) (w 0x21bc1e380af0712 0xfe0008003001e 0x2bc31c854b0c01 0xf1c24887c0808f)) (q (w 0xe24496804b8a52 0xe4000800b04ce 0xe61cb80028017 0xb02027c1851156) (w 0x1a44044051815e 0x21bc0578053846a 0x107c0d840618412 0x21bc03082350712)))))) (q (q (q (q (q (w 0x824001800f03e2 0x189c1bf821880c3 0xc04b80cd0276 0x14442388a3280d3) (w 0x17c425884c7089e 0x152c088406f883e 0x1c4037845080e3 0x2774034893502fa)) (q (w 0x27433983ef0e46 0x6c1e5813f0116 0x1ae40d5871d0712 0xa8c21e872109ea) (w 0x18402884670412 0x824001800f08ce 0xb0200dc00b001a 0x3400d804b04ce))) (q (q (w 0x1802005c00b0412 0x18416040198032 0x3c23380190e56 0x1de438980af0006) (w 0x1d0c006887516d6 0x53c490400b8016 0x34c07385590b4a 0x131c1fa835d137a)) (q (w 0x1be427d873b0442 0x1cb4393843d0006 0x6d425282028033 0x6c1cc84788037) (w 0x2bc00c86bf036a 0xefc23387090712 0xef44a88001078a 0x1a2c46180268033)))) (q (q (q (w 0x640df802780aa 0x17dc4fd4019877a 0x17bc0f980830ab2 0xfd416a85b506f6) (w 0x2bc52c83f307e2 0x1c2439a8389027e 0x186392872d0d7a 0x15409f8a050d15)) (q (w 0x119c00084f50d72 0x640308047037e 0x13c00084e9087a 0xef4013401988ce) (w 0x18042a5885d14b2 0x1cac3898389037e 0x2c02780010032 0xc6200cc003001e))) (q (q (w 0x13ec39184c707ea 0x18ac2e340278df2 0xfd416383e90b2e 0x9c49a85dd0e46) (w 0x4385871d0712 0x942013c951009e 0x20240d8854b083e 0x11e11a80af0712)) (q (w 0x11c02784f5004d 0x119c027800103e2 0x9c0238712804f 0x40f884670032) (w 0xc007800b009e 0x35404c89bc8033 0x26f2013c03b0df2 0x1a2c04c82e90562))))) (q (q (w 0x9c0ce81b301fa 0x26f2013c0010712 0x18606a80ed100a 0xba4040807d0195) (w 0x16c1b78a75006e 0x136c01d85bd00ca 0x103c013849100c2 0xfac42981871382)) (w 0xe2400c8a21015e 0x3c005804f0002 0xb8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491030),(1,152),(3,6641602578040122114081),(5,571993587228172568570651475999),(6,1892535),(7,1425561),(8,98967590600851),(10,1053948425945301089),(11,145),(12,8671010151718245892127),(13,129204361732262),(14,1139539913106628789),(15,136904634179698),(16,9187518982488008310842),(17,842272097640358027),(18,86445059110982305872093215),(20,8486322025807343861928),(21,75262753533974469072011360),(22,5030513006902465596054853837389855),(23,824254950620086358),(24,1581239),(25,126456790622376),(26,7158160958848662446218),(28,127006613627055),(29,1121515067021893786),(30,58639802121818136032362610),(31,41209861130589229050934910536894382111),(33,164715609117155298699828612638125523722266),(34,9002880405514828873842),(35,4685521376692315724394158109229087),(36,16711491698),(37,1117021356958621783),(38,2332739578841136040265014619521055),(39,15503646895),(40,34759864332723168519389215),(41,4685796202101120172948100418363414),(42,9187537013379595411631),(43,16980123835),(44,37781330205429910439452694),(49,9150404801458388541468),(51,33853022344527157685223464),(53,5111746634093761222323255907196960),(54,41209962542620925998984423794842787866),(55,69955755309712563990204276840023875666),(57,7158183480145334214770),(66,136351992635512),(68,9150643533480057020530),(70,842266599142613106),(71,3712052368799739347042960610140186),(72,9187518982487471439930),(77,842272097908883612),(82,1058448728984494195),(90,1728663),(98,9335174026259726737522),(99,106113140531233),(100,105563586183232),(107,29318849468124207614500886),(110,3579064714899308666909),(111,129207784341672),(113,136352529449062),(118,842259452384034928),(120,8486524694388450672815),(125,20106885871128635034461739461237792790),(127,15705358432),(131,1121525515335147634),(133,309519770017719185218528862230),(137,5030513006902465591559503164932183),(138,129362183934674533876162586),(141,10470162465),(142,26296534919090934823247901),(144,106114617385105),(146,20771540473457102832105515252141260831),(147,136901345296473),(149,16913350780),(150,9335174024061106102386),(153,36272091640008665385730100),(155,98967590600818),(156,12886081569),(159,2332739578539458082275106188705824),(161,1139539361538678898),(165,124257364779122),(171,124804368777350),(175,873791246241448070),(176,9187537021625127247986),(177,873797843311214726),(186,436897544447172630),(187,98967926169768),(195,127008761045127),(199,10588976087196683132960),(205,94018043199622),(209,567633027192184585793323448632406668689430),(220,8671005642625155195053),(221,933918),(224,129207784300683),(225,47150320839994852866514966),(227,1040455771689918624),(231,3166841946426044148029137236295895989476368410),(233,129754989305886),(235,47688082829932397421023843468236267546),(238,102816216883354),(239,8523260549397656051742),(240,1139531664957284466),(245,4612199482115584647199),(246,1139547609687761010),(247,869290946961055897),(253,76471716269595242729095282),(255,76169411023194644512243742),(259,124257498996850),(263,873798944769228946),(264,15704399968),(266,139101979648157),(267,1135012671697158205),(270,1135043456009134108),(274,106114616606750),(277,100617461899411),(287,100617462112370),(289,102816485367922),(290,99517816004722),(293,100617327632498),(294,102816350888050),(297,1139539361203134578),(298,26297162157928485549760538),(304,136905640812658),(307,128655074975767),(308,18136064199188913963876374),(312,128653330358300),(314,873798944970449034),(315,103366643761308),(318,12987327562194717425696),(324,9150449853955188408377),(341,139104664068210),(346,134154512908402),(348,6936818041063652671602),(350,129208120270962),(352,34759864332723166975877142),(358,121510330515570),(361,1116998272918429726),(363,136354877866097),(364,12987052816778924843040),(381,1135043461982658740),(385,475423382503541968087664427144),(390,106394770104808981389557792),(396,309520072839514953374958575648),(400,842272646657949843),(411,1121515617918664857),(412,1139532215182966941),(422,100617059377302),(434,7158178972145177116786),(439,846779546028318867),(441,1139531664151781490),(443,124528546871701757514752059),(444,15436890155),(448,12147884065),(455,127006143865007),(461,15436611648),(470,1035927976699158551),(485,3579064712150798041117),(487,1103511113872875695),(492,126035128894307206712221727),(500,1558296054108479519),(501,15705333875),(512,134705409581170),(516,1884190),(519,15704997946),(523,36574175444400737622622240),(528,102265050619931),(531,15705358563),(532,15436898419),(543,86749614598901636551639072),(561,128108541313192),(574,86447346525261846580297759),(576,869290945887281182),(580,837755300718526519),(594,15772033197),(601,129205704024239),(602,126455918198952),(608,128658296766492),(614,837770147750289523),(615,106115489980589),(617,136903694655602),(627,8486322025807008301209),(629,9298276030114096889970),(631,581890458266250536891381235826),(634,14564114486),(640,15436562490),(646,134155586969714),(652,1884256),(654,8633913992795529773222),(660,16643915865),(661,3514655),(663,1253521),(664,136351924822074),(673,3416349),(674,107214867447922),(679,846779546565165170),(680,3547423),(681,106115020071065),(683,126453636219014),(687,124257364795506),(692,139103993176234),(694,105565264421008),(699,1139534962686836850),(700,3416379),(720,138555109695602),(722,32040223946946570214768650),(723,50780788071051228687237254),(725,1053968766440915078),(726,36574175444400187866800160),(727,1558298802887548957),(728,1523798),(731,34760196396650438494257174),(735,3383643),(738,3514715),(750,139103992930477),(752,15705358366),(756,1053922586415644778),(758,124255217016946),(770,4612100394677042561053),(778,1017914133247574130),(782,15791237168294584082458),(792,873804443132747949),(795,1121511768487010418),(814,1022423230030520473),(858,9335174024612338540658),(861,1022419930287661190),(863,837768498281513018),(879,102816551944246),(885,1058472918575865970),(892,139104932790453),(893,1099007517198622834),(897,12886155297),(904,1572897),(958,16912195614),(1001,3383583),(1015,106664641814674),(1024,100617059246215),(1028,10551929455768729026591),(1029,86441775162645191313514527),(1030,1058439924568932382),(1034,1884267),(1044,1917158),(1079,136351656386614),(1082,1116998272918749241),(1094,1058448728581857446),(1095,129758144192687),(1098,3416411),(1102,1916958),(1104,1884355),(1109,15503745190),(1120,16912711773),(1121,15772131501),(1157,3394534208372723671062),(1167,1558314197057093658),(1174,3247018815222586794006),(1178,819754099772031030),(1179,1135043453593067613),(1180,106115422724249),(1186,10551929453568162258970),(1192,136904701575337),(1232,238046415151126),(1239,29319845686869884500394006),(1246,3394570222326268510230),(1248,136904701657289),(1252,139103993299117),(1287,14564352146),(1290,1058448728716075162),(1295,12214689846),(1296,15704965174),(1297,12214657078),(1318,1139544860371943580),(1324,12617969311018801094687),(1332,98967590600734),(1338,102816283992218),(1345,102265051127866),(1349,129207784399023),(1354,136905574105255),(1363,1585335794821431328),(1365,37782510891627869292978198),(1371,106114617516192),(1374,139101174358189),(1376,7121253957703338098718),(1393,85772310077578),(1403,106115422871725),(1404,869298093920968871),(1411,102816284008587),(1437,8671010152272834715817),(1451,10469466139),(1461,1917024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe2400583bd1259 0x400c8a21015e 0x2dac001800f009e 0x99c029400b8032) (w 0x9e1f580011442 0x3c02780190016 0x105c356400b8006 0xc00781df0033)) (q (w 0x1a8c35083c70d36 0x3ac190404f8016 0x2c02786b080a7 0x1540528a68809f) (w 0x15634c838f12a2 0xcdc09f85690ef9 0x7c44068055077a 0x1a7c21e8003001e))) (q (q (w 0x119c35086a30d22 0x1acc263831880ab 0x1a8c37c84fb0efa 0x177402d81fe80c3) (w 0x1a6c4a8806114d2 0xc00786ad0d46 0x2c02780550546 0x1bc2bd82a680c3)) (q (w 0x29a40e98473057e 0x15a400e8485035a 0x4fc1f7877d1392 0x8d403083bd066e) (w 0x119c02a80390d2e 0x1a7c21e8003001e 0x1a841c486a30d22 0x2c44e804f0016)))) (q (q (q (w 0xbc000400b8e22 0xb60168698803b 0x1c8c11a804d04a9 0xbe07483890f76) (w 0x2bc2df83770e15 0xbc1fa810b07d2 0x2c001800f03e2 0x11e2017c38908ce)) (q (w 0x2600480130336 0x37a01cc1b508f1 0xc01a8a8b099a 0x14a2004c1c10012) (w 0x6201ac3c705ae 0x6634d86b105a6 0xb041d680af1445 0x7401680350032))) (q (q (w 0x10a401c80090382 0x66001800f0016 0x1522016ca230e31 0xb440480af0346) (w 0xe2400480e9005e 0x10a40e08039003a 0x1024001800f0016 0x144204402f8016)) (q (w 0x140401783bd09ea 0xe400481c1003a 0xc007800b0852 0x2a2c00585190032) (w 0x2c2148003001e 0x2bc24b871a8013 0x20a200cc5e1075a 0x26388800b0012))))) (q (q (q (q (w 0x2e39188090e75 0x9f200eca831379 0x16bc2df81210b9a 0x41c4800307ee) (w 0xbe00480310e26 0x4f432e81c71269 0xbc339855303de 0x2401880030e12)) (q (w 0x76210801c805f 0x4f432e81c70d7d 0x11c00e855303de 0x7c4001802f015e) (w 0x2401880010712 0x26c16e8276803b 0x6fc3188b3b0cba 0x2400184b31516))) (q (q (w 0x1a00ec467003a 0xe0408d81ef0022 0x5c0018117156e 0x46004801d000f) (w 0x240188027081d 0x374510401d8022 0xc4000821d007e 0x287a013c00900ae)) (q (w 0xef401d402f8062 0x2bc4de85b701aa 0x41c48027005e 0x2400180150062) (w 0x5600480571182 0x26a013caf70011 0x240018939002a 0xbe0be8450802b)))) (q (q (q (w 0x61c00e8027002a 0x31c0088b6b07d6 0x44004800316d6 0xab2008c003001e) (w 0x8d42a4857906f2 0x1084280802d128a 0x10a400480310002 0x2adc25a40158022)) (q (w 0x542a981ef027a 0xc00780110012 0xc003800e802b 0x765458828800f) (w 0x54001800f0852 0x460048011000e 0xef41e386f90d61 0xfdc30283cb0d66))) (q (q (w 0x1a643358389046a 0xc400086a30d2e 0xc00485530022 0x4544a88ac0802b) (w 0xef41e385c50d62 0xe245ab83cb0b5e 0x1a5c24086990cd6 0x2401880010d46)) (q (w 0x54001800f0022 0x540088408802b 0x2406386a2802b 0x5600a80030022) (w 0xc00780110449 0x2600480150546 0x240c2823f0501 0x1ce409380dc8023)))))) (q (q (q (q (q (w 0x1cac38484890cea 0x9200ac5b10012 0x1ae433983f703ae 0x9621085b10e2a) (w 0x18c34683c701f5 0x1eac0e74027815e 0xa4418489af029a 0xb141fb80dd01ae)) (q (w 0x150c2c38027023a 0x2bc4a285490fa6 0x10842d88009004a 0x21d408e867e804b) (w 0x962d880250e26 0xc2415f80c5042d 0x1f4c28e8587040a 0x143427c89450892))) (q (q (w 0x134c130810709ea 0x5ac0088015004a 0x3242d88003001e 0x1692008c0090842) (w 0x122439c40278f56 0x32401dc0250e12 0x24201fc00d0012 0x9c434440478012)) (q (w 0xdac2538066809b 0x3dc4d783bf078a 0x15242a183f701ba 0xa341848b6b128a) (w 0x13408e82c50516 0x99c4a287d30b0e 0x72c0b080471442 0x3401f8049026e)))) (q (q (q (w 0x16c4001800f0022 0x4621080090192 0x1854400805d02ad 0x24001803f8456) (w 0x1a142498688808f 0xf1c0208026809f 0x9a41a2835f070a 0x26bc4de81751216)) (q (w 0xf1c23e402787ee 0x27430e808f0a56 0x205416285b1004e 0x140428c8421009e) (w 0x100402e8274804f 0x20a401c801b152a 0x4dc00180091142 0x2402380270092))) (q (q (w 0x13e2013c003001e 0x134c13083dd08c6 0x59c00a80250083 0x32400880270006) (w 0x9c01d40158012 0x9600480c90022 0x6426082c50385 0x3c27381b9035a)) (q (w 0x11dc41440198006 0x140400c817703d2 0x540128049026e 0x3242d88011004e) (w 0x2401f40118012 0x83a00ac003001e 0xc1a6817b0166 0x9602e85568033))))) (q (q (q (q (w 0x6c0c180030166 0x92c01240279052 0x6c0c180090506 0xc00780271052) (w 0x544508019026e 0x240068003001e 0x14c42d68112801b 0x1cac38487250e72)) (q (w 0x56004800d0b62 0x1f3a00cc2c707b1 0x2a00dc00903d6 0x175c2e785510032) (w 0x24da005c5b10012 0x22541f482450aee 0x15240c3838302c6 0x202c15e80890382))) (q (q (w 0x24437804b078e 0x94a00cc003001e 0xdcc17c82ab0df6 0x16b418640258012) (w 0x64036801b0016 0x3a400485450b62 0xfd40c788088017 0x2c3a9870b0ea2)) (q (w 0x1e62005c5b1004a 0x21d40578059004a 0x16c400587430e26 0xe401789348017) (w 0x660048a21057a 0xaf401c802f026d 0x16b43a5401b8012 0x12c03684910f82)))) (q (q (q (w 0xc00780190036 0x2c07480090b62 0x1e4c00d8210804b 0x3c00a800b004a) (w 0x2e008800d0006 0x175c52c83e305b1 0x2bc02189a10b76 0x1cb439c82890a62)) (q (w 0x16c4004872b0e12 0x124c2d687b8802b 0xd4036802d0736 0x3a400585b10012) (w 0x2c28c800d002a 0x5600480208017 0x12400a8091026d 0x15b200ac5010012))) (q (q (w 0x13e4224851d0a5e 0x134c13081070a1a 0xc007800902d6 0xce419b86b48043) (w 0x2400181ed042a 0x4cc092874c804b 0xefc1af82c70592 0x2a9c48f83d9068a)) (q (w 0x173409583f51556 0x20242a487d3112a 0x13a40048a21015e 0x945b5802781d2) (w 0x3c01081370036 0x1242a285b10006 0x44006800b002a 0x2400f40118012))))))) (q (q (q (q (q (q (w 0x242a2812c803f 0x9c25281b88043 0x7c09b80210a32 0x2c02480150022) (w 0x16c4001800f001a 0x2e00187030012 0x2e00580090375 0x50c0f082ab0df5)) (q (w 0x2be4228400d8012 0x2415e820708f2 0x5602580dc8023 0x440268a2116d6) (w 0x16c4001800f0aa6 0x132008c00b0062 0x7e00c8015802a 0x6c5b580310b62))) (q (q (w 0x2c001800f0022 0x4f455b81368043 0x44010802583de 0x2c001800f0012) (w 0xb3412287ee8023 0x78417882ab149a 0xc2a9800f0012 0x146401a84188043)) (q (w 0xb44a287d30b9a 0x154c21080211182 0x16c400485450006 0x2c00380110062) (w 0x13c06e802c8043 0xc400885b1006a 0x9400885190016 0xc00780090042)))) (q (q (q (w 0x4600481bb0016 0x240068abd026d 0x2dac06e804c801b 0x134c08383bd09ea) (w 0x10fa010c0310012 0x133c0958945057e 0x4dc00d80190056 0x16c421088c10042)) (q (w 0x12400680070062 0x3c00580110012 0x7bc09b40078006 0x3600480030aa6) (w 0x1c0198041026d 0x240088049001a 0x6ec001800f0016 0x5436f40078012))) (q (q (w 0xe3c37580010376 0xc0078009000e 0x360a285a68017 0xe3c375801f0001) (w 0xc0078009000e 0x3c00386eb113a 0x38c03940018006 0x2421e816705ca)) (q (w 0x4dc17480728023 0x4421e800901c6 0x7ec03580848023 0x22ac00b813900be) (w 0x2c375801102fa 0xc0078009071e 0x16c0064011800e 0x283c0028093001b))))) (q (q (q (q (w 0x1c31b84d3016a 0x3c00880090092 0x1ec00640158006 0x29d45838ae301de) (w 0xf422484f90802 0x12409b805f064a 0xc00780150012 0x232006c0070022)) (q (w 0xc0a00bc0090bda 0x6cc00b80b9006e 0x3c0048049026e 0x270429780070006) (w 0xe3c00a805f001a 0x440018007001e 0x14c50784d2801b 0x17a200ac0090c6e))) (q (q (w 0x1bac02f80ed0922 0xba41b782b90046 0x5409b8003001e 0x440248007001a) (w 0x174077400d8012 0xf3c50a82b5010e 0x240a58243084e 0x153c46184268023)) (q (w 0x560d980090abe 0x7740f2836f01dd 0x6cc00a805d0052 0x560088009026e) (w 0xbfc043850f0569 0x57c2778365111e 0x109c0df805f04ee 0x5940088009064a)))) (q (q (q (w 0x7400bc01500ba 0x340038003001e 0xc00a800e8033 0xb940784015800e) (w 0x6e004814b0486 0xadc1b783250fdd 0x1c0d9801905d2 0x4dc00e8003001e)) (q (w 0x1c00680190036 0x760048003001e 0x109c02f86bb09dd 0x17c2d5401f864a) (w 0x6402e801f1516 0x3c0048007001a 0x7ec27540218006 0x840028013049a))) (q (q (w 0x74024805d003e 0x3400c801b0012 0x16001800f000e 0xc00786eb16d5) (w 0x360048005000e 0x5c009ca8b01fd 0x340038003001e 0x7c0094017800a)) (q (w 0x24006801700ba 0x140038003001e 0x114130800a800b 0x2e00280070012) (w 0x2c09b80490001 0x24001800f15ee 0x1baa000c007000a 0x24e4001400b8012)))))) (q (q (w 0x2c0008b6a801b 0x3c0038005001a 0xbec06740018006 0x21c03d81a5056a) (w 0x109c50a888d15c6 0x17c0af836509d6 0x44024821f0b42 0x24000805d002a)) (w 0x1c002800d00ae 0x3001e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h55 h59 h61 h64 h92 h99 h101 h103 h104 h119 h120
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u71 Z1167 71),Z2345,Z3859⟩,⟨(R u65 Z446 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2768,Z3953⟩,⟨Z710,Z1606,Z3196,(R Z4030 u120 120)⟩,⟨Z952,(R Z2034 u39 39),Z3602,(R Z4119 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1214,Z2499,Z3898⟩,⟨Z519,Z1418,(R u55 Z2863 55),(R (R Z3970 u79 79) u107 107)⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z3325,Z4048⟩,⟨(R u18 Z986 18),(R u34 Z2137 34),Z3644,Z4144⟩⟩,⟨⟨(R u1 Z213 1),Z1267,(R u55 Z2600 55),Z3916⟩,⟨Z592,Z1501,(R (R Z2960 u123 123) u125 125),Z3987⟩,⟨Z820,(R u34 Z1800 34),Z3439,(R Z4068 u107 107)⟩,⟨Z1065,Z2226,Z3735,Z4160⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),(R u18 Z1302 18),Z2693,Z3935⟩,⟨Z630,Z1529,Z3007,Z4012⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z3540,Z4091⟩,⟨(R u82 Z1108 82),(R (R Z2271 u107 107) u112 112),Z3794,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1187,Z2375,Z3864⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2789,(R Z3957 u120 120)⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),(R (R Z3201 u61 61) u64 64),Z4034⟩,⟨Z963,(R u45 Z2076 45),Z3615,(R Z4123 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1229,Z2538,Z3902⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2872,(R Z3975 u79 79)⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z3335,(R Z4054 u107 107)⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3690,Z4148⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1274,Z2624,Z3920⟩,⟨(R Z612 u92 92),Z1507,Z2966,(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),Z3462,Z4073⟩,⟨Z1074,Z2230,Z3745,(R Z4164 u120 120)⟩⟩,⟨⟨(R Z378 u7 7),(R u82 Z1319 82),(R u55 Z2701 55),Z3939⟩,⟨(R u45 Z634 45),Z1534,Z3071,Z4016⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3560,(R Z4095 u120 120)⟩,⟨(R u82 Z1115 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3823,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R (R Z2379 u109 109) u112 112),Z3874⟩,⟨Z486,Z1401,(R u63 (R u55 Z2808 55) 63),(R Z3961 u79 79)⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R Z4039 u107 107)⟩,⟨Z970,(R (R Z2116 u107 107) u109 109),Z3620,(R Z4136 u112 112)⟩⟩,⟨⟨Z175,Z1236,(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107)⟩,⟨Z532,Z1479,(R (R Z2933 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z792,(R u98 Z1735 98),Z3351,Z4059⟩,⟨Z1046,(R u98 Z2163 98),Z3706,Z4152⟩⟩,⟨⟨(R Z296 u66 66),Z1283,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3924⟩,⟨(R Z616 u92 92),Z1514,Z2992,Z4003⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z3467,Z4077⟩,⟨(R u18 Z1083 18),Z2235,Z3760,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1337 u92 92),Z2733,Z3943⟩,⟨(R (R Z670 u79 79) u109 109),Z1539,(R (R Z3094 u59 59) u64 64),Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1924 34),Z3578,Z4099⟩,⟨Z1129,(R u45 Z2330 45),Z3837,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1202,(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z498,Z1411,(R u63 (R u55 Z2821 55) 63),(R Z3965 u79 79)⟩,⟨Z778,Z1659,(R Z3229 u128 128),Z4044⟩,⟨(R u18 Z981 18),(R u34 Z2126 34),Z3637,(R Z4140 u112 112)⟩⟩,⟨⟨Z194,Z1260,(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),Z2946,Z3983⟩,⟨Z797,(R u98 Z1742 98),Z3412,Z4063⟩,⟨Z1058,(R (R Z2195 u47 47) u59 59),Z3722,Z4156⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),(R u18 Z1290 18),Z2665,(R Z3931 u112 112)⟩,⟨(R u45 Z622 45),Z1520,Z2998,Z4007⟩,⟨(R u18 Z894 18),(R u45 Z1872 45),Z3495,(R Z4085 u112 112)⟩,⟨(R u18 Z1093 18),Z2247,Z3765,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),(R (R (R Z2752 u101 101) u119 119) u125 125),Z3947⟩,⟨Z697,Z1545,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4026⟩,⟨Z940,Z2026,Z3591,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z1150 u7 7) u31 31),(R u45 Z2337 45),Z3848,(R (R Z1150 u7 7) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2348,Z3860⟩,⟨(R u65 Z447 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2776,Z3954⟩,⟨Z713,Z1617,(R (R Z3198 u61 61) u64 64),Z4031⟩,⟨Z960,Z2064,Z3603,(R (R Z4120 u107 107) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2511,Z3899⟩,⟨Z522,Z1447,(R u55 Z2865 55),(R (R Z3972 u79 79) u112 112)⟩,⟨Z783,(R u98 (R u65 Z1694 65) 98),Z3327,Z4049⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3651,(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z1268,(R u55 Z2601 55),Z3917⟩,⟨Z595,Z1502,(R (R Z2961 u123 123) u125 125),Z3988⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1802 34),Z3452,(R Z4070 u112 112)⟩,⟨Z1069,Z2227,Z3737,Z4161⟩⟩,⟨⟨Z353,(R u18 Z1303 18),(R Z2696 u120 120),(R Z3936 u120 120)⟩,⟨(R u45 Z631 45),Z1530,Z3015,Z4013⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z3543,Z4092⟩,⟨(R u82 Z1109 82),(R u45 Z2283 45),Z3799,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R (R Z2376 u109 109) u112 112),Z3866⟩,⟨Z460,Z1395,Z2799,Z3958⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),(R Z3203 u64 64),Z4035⟩,⟨Z964,(R u45 Z2077 45),Z3616,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1231 u120 120),Z2539,Z3903⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),Z2878,(R Z3976 u79 79)⟩,⟨Z787,(R u98 Z1730 98),Z3337,(R Z4056 u112 112)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3691,Z4149⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3921⟩,⟨Z613,Z1509,Z2989,(R Z3996 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z3463,Z4074⟩,⟨Z1076,Z2231,Z3756,Z4165⟩⟩,⟨⟨(R u71 Z387 71),(R u82 Z1322 82),(R u55 Z2703 55),(R Z3940 u79 79)⟩,⟨Z650,Z1535,Z3087,Z4017⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3561,(R Z4096 u120 120)⟩,⟨(R u82 Z1119 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3830,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1197,Z2446,Z3875⟩,⟨Z488,Z1404,(R u63 (R u55 Z2811 55) 63),(R Z3962 u79 79)⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨(R u18 Z971 18),(R u34 Z2119 34),Z3632,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨Z184,Z1247,(R u34 (R u18 Z2561 18) 34),(R Z3909 u112 112)⟩,⟨Z541,Z1490,(R (R Z2934 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨Z793,(R u98 Z1736 98),Z3357,Z4060⟩,⟨Z1051,Z2174,Z3716,Z4153⟩⟩,⟨⟨(R u71 Z329 71),Z1285,Z2647,Z3925⟩,⟨(R Z617 u92 92),Z1515,Z2994,Z4004⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z3488,Z4078⟩,⟨(R u18 Z1087 18),Z2236,Z3762,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1341,(R (R (R Z2747 u101 101) u119 119) u125 125),Z3944⟩,⟨Z671,Z1540,(R (R Z3096 u59 59) u64 64),Z4021⟩,⟨Z917,(R u98 Z1948 98),Z3579,Z4100⟩,⟨(R u55 Z1133 55),(R u45 Z2331 45),Z3840,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1210,(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨(R Z510 u66 66),Z1412,(R u63 (R u55 Z2824 55) 63),(R Z3966 u79 79)⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z3317,Z4045⟩,⟨(R u18 Z982 18),(R u34 Z2128 34),Z3639,Z4141⟩⟩,⟨⟨(R u1 Z199 1),Z1262,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),Z2947,Z3984⟩,⟨Z814,(R u98 (R Z1745 u66 66) 98),Z3417,Z4064⟩,⟨Z1059,(R (R Z2196 u47 47) u59 59),Z3724,Z4157⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R u18 Z1293 18),Z2670,Z3932⟩,⟨(R u45 Z625 45),Z1525,Z3001,Z4008⟩,⟨(R u18 Z896 18),(R Z1875 u39 39),Z3496,(R Z4086 u112 112)⟩,⟨(R u18 Z1094 18),Z2265,Z3773,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2753,Z3948⟩,⟨Z698,Z1546,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4027⟩,⟨Z948,Z2028,Z3593,(R Z4116 u107 107)⟩,⟨Z1156,(R u45 Z2339 45),Z3849,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,Z2355,Z3861⟩,⟨(R u65 Z449 65),(R (R Z1391 u92 92) u123 123),Z2787,Z3955⟩,⟨Z718,(R (R Z1628 u31 31) u64 64),(R (R Z3199 u61 61) u64 64),Z4032⟩,⟨Z961,(R u45 Z2065 45),Z3613,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),Z1222,Z2525,Z3900⟩,⟨Z524,Z1452,(R u55 Z2866 55),(R Z3973 u79 79)⟩,⟨Z784,(R u98 (R u65 Z1695 65) 98),Z3328,Z4050⟩,⟨(R u82 Z999 82),(R u98 Z2148 98),Z3661,(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z1271,(R u55 Z2606 55),Z3918⟩,⟨Z598,Z1503,(R (R Z2964 u123 123) u125 125),Z3991⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1810 34),Z3458,Z4071⟩,⟨Z1070,Z2228,Z3739,(R Z4162 u120 120)⟩⟩,⟨⟨(R Z374 u7 7),(R u18 Z1305 18),(R Z2699 u120 120),Z3937⟩,⟨Z632,Z1532,Z3016,Z4014⟩,⟨(R u82 Z906 82),(R u34 Z1912 34),Z3553,Z4093⟩,⟨(R u82 Z1113 82),(R u45 Z2285 45),Z3813,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,(R (R Z2377 u109 109) u112 112),Z3868⟩,⟨(R Z483 u2 2),Z1399,(R Z2802 u120 120),Z3959⟩,⟨Z723,Z1646,Z3220,Z4036⟩,⟨Z966,Z2088,Z3618,(R Z4134 u112 112)⟩⟩,⟨⟨Z158,(R Z1234 u120 120),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),Z2912,(R (R Z3977 u79 79) u120 120)⟩,⟨Z789,(R u98 Z1731 98),Z3339,Z4057⟩,⟨Z1023,(R u98 Z2158 98),Z3694,Z4150⟩⟩,⟨⟨Z282,Z1280,(R (R Z2642 u119 119) u123 123),Z3922⟩,⟨(R Z614 u92 92),Z1510,Z2990,(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),Z3464,(R Z4075 u120 120)⟩,⟨(R u18 Z1077 18),Z2232,Z3758,Z4166⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1323 82),(R u55 Z2712 55),Z3941⟩,⟨Z652,Z1536,(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z3572,Z4097⟩,⟨(R u82 Z1120 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3833,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1199,Z2448,Z3878⟩,⟨Z491,Z1406,(R u63 (R u55 Z2815 55) 63),(R Z3963 u79 79)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R Z1656 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z4042⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3633,(R Z4138 u112 112)⟩⟩,⟨⟨Z185,Z1248,(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨Z546,(R Z1494 u95 95),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨Z795,(R u98 Z1739 98),Z3392,(R Z4061 u120 120)⟩,⟨Z1053,(R (R Z2191 u47 47) u59 59),Z3718,(R Z4154 u120 120)⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1286,Z2652,Z3927⟩,⟨Z618,Z1516,Z2995,Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z3491,(R Z4081 u107 107)⟩,⟨(R u18 Z1088 18),Z2240,Z3763,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1362 u31 31),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨Z694,Z1541,Z3111,(R Z4023 u107 107)⟩,⟨Z934,(R u98 Z1950 98),Z3582,Z4101⟩,⟨(R u55 Z1136 55),(R u45 Z2332 45),Z3841,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z512,Z1413,(R u55 Z2860 55),(R Z3967 u79 79)⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),Z3318,(R Z4046 u120 120)⟩,⟨(R u18 Z984 18),(R u34 Z2131 34),Z3641,Z4142⟩⟩,⟨⟨(R u1 Z201 1),Z1264,Z2594,(R Z3914 u120 120)⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),Z2948,Z3985⟩,⟨Z815,(R Z1769 u39 39),Z3432,Z4065⟩,⟨Z1063,Z2223,Z3730,(R Z4158 u120 120)⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R u18 Z1297 18),Z2681,Z3933⟩,⟨(R u45 Z627 45),Z1527,Z3003,(R Z4009 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3498,Z4089⟩,⟨(R u82 Z1103 82),Z2269,Z3774,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2755,(R Z3950 u107 107)⟩,⟨Z700,Z1551,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4028⟩,⟨Z950,Z2029,Z3595,(R Z4117 u107 107)⟩,⟨(R u71 Z1158 71),Z2341,Z3854,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1184,Z2374,Z3863⟩,⟨(R u65 Z450 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2788,Z3956⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),(R (R Z3200 u61 61) u64 64),Z4033⟩,⟨Z962,(R u45 Z2070 45),Z3614,(R Z4122 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1225,Z2537,Z3901⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),(R u55 Z2869 55),(R Z3974 u79 79)⟩,⟨Z785,(R u34 Z1719 34),Z3333,Z4052⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),Z3670,Z4147⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1273,(R u55 Z2613 55),(R Z3919 u79 79)⟩,⟨Z604,Z1504,Z2965,Z3992⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1811 34),Z3460,Z4072⟩,⟨Z1072,Z2229,Z3741,(R Z4163 u120 120)⟩⟩,⟨⟨(R Z377 u7 7),(R u18 Z1306 18),Z2700,Z3938⟩,⟨(R u45 Z633 45),Z1533,Z3017,Z4015⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3559,Z4094⟩,⟨(R u82 Z1114 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3816,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,(R (R Z2378 u109 109) u112 112),Z3873⟩,⟨(R Z484 u2 2),Z1400,(R Z2805 u120 120),Z3960⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1653 u92 92) u95 95),Z3221,Z4037⟩,⟨Z967,(R (R Z2112 u107 107) u109 109),Z3619,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1235,(R u34 (R u18 Z2557 18) 34),Z3905⟩,⟨Z531,Z1478,Z2922,(R Z3978 u79 79)⟩,⟨Z790,(R u98 Z1732 98),Z3341,Z4058⟩,⟨Z1037,(R u98 Z2160 98),Z3697,Z4151⟩⟩,⟨⟨Z288,Z1282,(R (R (R Z2645 u99 99) u119 119) u123 123),Z3923⟩,⟨(R Z615 u92 92),Z1513,Z2991,(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),Z3465,Z4076⟩,⟨(R u18 Z1081 18),Z2233,Z3759,Z4167⟩⟩,⟨⟨Z406,(R u82 Z1332 82),(R u55 Z2716 55),Z3942⟩,⟨(R (R Z666 u79 79) u109 109),Z1538,(R (R Z3093 u59 59) u64 64),Z4019⟩,⟨(R u82 Z914 82),(R u34 Z1923 34),Z3575,Z4098⟩,⟨(R u82 Z1121 82),Z2329,Z3835,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,Z1200,(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨Z497,Z1407,(R u63 (R u55 Z2817 55) 63),(R Z3964 u79 79)⟩,⟨Z777,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z4043⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3635,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1259,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨Z796,(R u98 Z1740 98),Z3395,Z4062⟩,⟨Z1057,(R (R Z2193 u47 47) u59 59),Z3719,Z4155⟩⟩,⟨⟨(R u71 Z332 71),Z1287,Z2664,(R Z3929 u107 107)⟩,⟨Z621,Z1519,Z2997,Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z1861 45),Z3493,(R Z4082 u107 107)⟩,⟨(R u18 Z1089 18),Z2242,Z3764,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2750 u101 101) u119 119) u125 125),Z3946⟩,⟨Z695,Z1542,(R (R Z3118 u123 123) u128 128),(R Z4025 u112 112)⟩,⟨Z935,Z2025,Z3589,Z4102⟩,⟨(R u55 Z1142 55),(R u45 Z2333 45),Z3847,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1213,Z2488,(R Z3897 u79 79)⟩,⟨Z518,Z1414,(R u55 Z2862 55),(R Z3968 u79 79)⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z3324,Z4047⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3642,Z4143⟩⟩,⟨⟨(R u1 Z212 1),Z1265,(R u55 Z2595 55),Z3915⟩,⟨Z590,Z1500,(R (R Z2959 u123 123) u125 125),Z3986⟩,⟨Z817,Z1799,Z3434,Z4066⟩,⟨Z1064,Z2224,Z3733,Z4159⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R u18 Z1299 18),Z2682,Z3934⟩,⟨(R u45 Z628 45),Z1528,Z3004,(R Z4010 u120 120)⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),Z3525,Z4090⟩,⟨(R u82 Z1107 82),(R (R Z2270 u107 107) u112 112),Z3793,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1381,Z2767,(R Z3952 u112 112)⟩,⟨Z701,Z1552,Z3177,Z4029⟩,⟨Z951,Z2031,Z3596,(R Z4118 u107 107)⟩,⟨(R u71 Z1161 71),Z2343,Z3858,(R u71 Z1161 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
