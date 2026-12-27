import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2001132 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 936862535504150670) (lf 139104597278908)) (node (lf 96216999387271) (lf 133602945163411) (lf 104576584825608357357961290) (lf 3547567)) (node (lf 3825410071) (lf 12550824107) (lf 136905372803241) (lf 3219847)) (node (lf 4362330137) (lf 127007486189767) (lf 13651140117479000129618) (lf 1523770))) (node (node (lf 7305658333200028598407) (lf 11142328842320922066958) (lf 941365585509941392) (lf 3162371)) (node (lf 97316511015049) (lf 16443154611) (lf 68725718605853) (lf 3293523)) (node (lf 32437673615371) (lf 139101174472891) (lf 129758144315562) (lf 105562780467216)) (node (lf 56628540203047) (lf 1908937) (lf 13724936101522781667380) (lf 126457662455886))) (node (node (lf 11476770955) (lf 62126769446953) (lf 16309182611) (lf 3178785)) (node (lf 12013723795) (lf 1515577) (lf 63229100089443) (lf 3539303)) (node (lf 120409073868947) (lf 1581243) (lf 132507057627309) (lf 105563585773596)) (node (lf 12416524455) (lf 120410416439435) (lf 66528306077753) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 1728711) (lf 3359031)) (node (lf 30238650327059) (lf 136902151184553) (lf 1044962122311188646) (lf 3539313)) (node (lf 990895282651824268) (lf 12953559217) (lf 70926084186217) (lf 136350046027806)) (node (lf 58827831861259) (lf 14027432077) (lf 8255332411) (lf 58827831861259)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 1712209) (lf 1056879)) (node (lf 113810124955787) (lf 1089971177462849682) (lf 121510733439179) (lf 3293509)) (node (lf 101715094462601) (lf 35738222026797) (lf 1080992019110232232) (lf 3539325)) (node (lf 4362280977) (lf 13893165191) (lf 134706483716307) (lf 136351925076026))) (node (node (lf 92919001325703) (lf 11745452199) (lf 1728595) (lf 3326211)) (node (lf 936828446616682632) (lf 12685058197) (lf 121510733389981) (lf 3473755)) (node (lf 50031738707979) (lf 139100906021037) (lf 68727060930667) (lf 126453501706256)) (node (lf 127005338427527) (lf 58829979639883) (lf 139104664576213) (lf 1785946))) (node (node (lf 13624270987) (lf 132503030849709) (lf 6241820755) (lf 3227941)) (node (lf 14161436819) (lf 66524816023607) (lf 15705358563) (lf 3441003)) (node (lf 8043618172539944263818) (lf 1532087) (lf 1135039063399170220) (lf 131951865233436)) (node (lf 11879653513) (lf 981897982156300426) (lf 1693423836756508728) (lf 138554169589866))) (node (node (lf 918828892453707914) (lf 1466419) (lf 14094483606) (lf 3522871)) (node (lf 10268893331) (lf 9150418326558640242840) (lf 1908841) (lf 3473779)) (node (lf 2080563215) (lf 630857) (lf 111225898279995991730552880) (lf 126455514972206)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 2072701) (lf 129204227498123)))) (node (node (node (lf 11208302727) (lf 15906218125) (lf 132505178595533) (lf 909407)) (node (lf 6420178585566483398790) (lf 7852171315) (lf 120960977617098) (lf 3342663)) (node (lf 12416393365) (lf 68723570860085) (lf 59930565173323) (lf 3441023)) (node (lf 1482921) (lf 7047028807) (lf 134156727894194) (lf 1572928))) (node (node (lf 900812294115631238) (lf 62125695688749) (lf 1522279351851835410) (lf 3514795)) (node (lf 1204243) (lf 1499191) (lf 1135028616763703500) (lf 3162467)) (node (lf 102814874558611) (lf 106115557073053) (lf 13429788193594314162220) (lf 138548129792016)) (node (lf 1035923583082487942) (lf 12175328519691929477130) (lf 139104933028021) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 132504104607919) (lf 14832804051) (lf 3359023)) (node (lf 117108525670547) (lf 66524816023605) (lf 13208364209916567371846) (lf 3178861)) (node (lf 103914386186389) (lf 1499295) (lf 7584210991) (lf 102265185058846)) (node (lf 8560118009301034123400) (lf 1679437) (lf 16712016057) (lf 8560118009301034123400))) (node (node (lf 43433863553039) (lf 63225878470707) (lf 1646745) (lf 3440955)) (node (lf 12282175639) (lf 32439015923739) (lf 66528037642313) (lf 3342709)) (node (lf 10671579287) (lf 1745101) (lf 132506789224625) (lf 102266795671606)) (node (lf 837765199746654346) (lf 100949364644900102929465358) (lf 114852675792889672658288700) (lf 837765199746654346)))) (node (node (node (lf 13355835527) (lf 25841409253391) (lf 132505178595473) (lf 8658067521)) (node (lf 7600842271574514024582) (lf 93091568025198314593337364) (lf 990912328639266970) (lf 3457359)) (node (lf 32437673631771) (lf 68723839311901) (lf 109412288176132714901618730) (lf 86871082516496)) (node (lf 30239724216359) (lf 13490512009) (lf 2007157) (lf 136352327729216))) (node (node (lf 5033287691) (lf 35737416622097) (lf 133605361361107) (lf 3277079)) (node (lf 10403094675) (lf 1396146674501730326) (lf 6376087631) (lf 3408231)) (node (lf 120409073885339) (lf 139100905906333) (lf 139104127639757) (lf 136349643374616)) (node (lf 3825606697) (lf 129207314784459) (lf 1117027414004367540) (lf 1966192))) (node (node (lf 112709673787531) (lf 132503030833297) (lf 2007253) (lf 3506479)) (node (lf 954862087519248530) (lf 101717107974297) (lf 128108608643271) (lf 3375473)) (node (lf 846763051944411276) (lf 4362575921) (lf 7449927759) (lf 1294366)) (node (lf 58827831877675) (lf 15906480331) (lf 8389615707) (lf 58827831877675))) (node (node (lf 87420906365067) (lf 133602945179827) (lf 136353670561944) (lf 3309885)) (node (lf 12282224791) (lf 11585104749883086422042) (lf 132506789404873) (lf 3424633)) (node (lf 2080612377) (lf 56630151012359) (lf 132506990543024) (lf 131953610063926)) (node (lf 4094009387) (lf 114912858300559) (lf 139104664395965) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 114363102478478) (lf 139104060407996)) (node (lf 113809185431687) (lf 133603213598867) (lf 104576584825608357357961242) (lf 3178821)) (node (lf 84122774184073) (lf 846779546229620890) (lf 132506789159081) (lf 3375485)) (node (lf 4362330129) (lf 15503794375) (lf 13651140117479000129586) (lf 126456320278586))) (node (node (lf 1122313) (lf 11879702699) (lf 1080978823360118928) (lf 3187075)) (node (lf 97316510998665) (lf 12685090997) (lf 139103053766869) (lf 3359067)) (node (lf 50029859659787) (lf 103916399665309) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 127005338443943) (lf 1646729) (lf 13724936103172250435636) (lf 128656685744206))) (node (node (lf 13624254603) (lf 62126769446929) (lf 133605361344659) (lf 3277089)) (node (lf 14161207443) (lf 35737953558581) (lf 194620672491619) (lf 3309929)) (node (lf 120409073868939) (lf 1581239) (lf 1135039063399415980) (lf 119857237147676)) (node (lf 11342766217) (lf 129206509461643) (lf 1693423836756607080) (lf 131956831289446))) (node (node (lf 112711552868493) (lf 7084346957107568115856) (lf 1728663) (lf 3408183)) (node (lf 30238650327047) (lf 136902151184537) (lf 1044962122311188646) (lf 3359091)) (node (lf 1302559) (lf 12953526449) (lf 62129722695729) (lf 138549069316126)) (node (lf 129204361732267) (lf 15906611405) (lf 8255266907) (lf 129204361732267)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 62127843434569) (lf 1056863)) (node (lf 113811198697611) (lf 1089973376620322962) (lf 121510733439131) (lf 3342661)) (node (lf 10268893321) (lf 35738222026781) (lf 1117020816129196200) (lf 3359103)) (node (lf 1297071878934036496) (lf 127007486173319) (lf 134706483716275) (lf 138550948364346))) (node (node (lf 92919001391241) (lf 1450033) (lf 63228026200147) (lf 3350935)) (node (lf 936845489248256140) (lf 16443220149) (lf 139103053766813) (lf 3490139)) (node (lf 87421711769747) (lf 139100906021021) (lf 68726792478765) (lf 128652524994576)) (node (lf 127005875298439) (lf 50033081278475) (lf 139104664576181) (lf 126458467762266))) (node (node (lf 11476885643) (lf 97318524493969) (lf 7852433491) (lf 3260709)) (node (lf 7748434236364146507923) (lf 31339772715033) (lf 16242229475) (lf 3457387)) (node (lf 8043618171440365453450) (lf 1532079) (lf 7584211051) (lf 136349911810076)) (node (lf 15637815465) (lf 1053955576194228362) (lf 16712114409) (lf 136355548954736))) (node (node (lf 1171471) (lf 32439284441139) (lf 2040021) (lf 3211577)) (node (lf 87421443301511) (lf 1531963) (lf 66528037642343) (lf 3539315)) (node (lf 17044242358287) (lf 178126521466952) (lf 132507057856721) (lf 128654538260526)) (node (lf 102816082649227) (lf 1695823) (lf 68727329366077) (lf 102816082649227)))) (node (node (node (lf 13355786375) (lf 8707709976289488486540) (lf 114912858316945) (lf 1720445434587889758)) (node (lf 7600842263877932630150) (lf 4094107701) (lf 990912328639266970) (lf 3244363)) (node (lf 12416393353) (lf 33539064438813) (lf 109412288176133265261609034) (lf 3473791)) (node (lf 1482925) (lf 14027399367) (lf 134156727763122) (lf 126456722931776))) (node (node (lf 900812294652502150) (lf 35737416622121) (lf 14698586323) (lf 3547567)) (node (lf 3422740499) (lf 31339772796967) (lf 995415378645057692) (lf 3309923)) (node (lf 120407060603027) (lf 139101174472877) (lf 139104396091627) (lf 100065759117336)) (node (lf 1035927981531652230) (lf 120410416455883) (lf 139104664330421) (lf 138553095848026))) (node (node (lf 1155085) (lf 132503030849681) (lf 16443416787) (lf 3408175)) (node (lf 99516339658901) (lf 66524816023593) (lf 13208364209916567371814) (lf 3244397)) (node (lf 121508719730843) (lf 1433759) (lf 7449960551) (lf 105563719991326)) (node (lf 1400875) (lf 7315497035) (lf 136905574121656) (lf 1400875))) (node (node (lf 25840603750411) (lf 63225610002451) (lf 2039961) (lf 3473723)) (node (lf 10671546515) (lf 11585104750433446281258) (lf 66528037642281) (lf 3252619)) (node (lf 10671579279) (lf 14228750536) (lf 132506990739664) (lf 105565330604086)) (node (lf 1053944579064430763) (lf 100949364644900102929432590) (lf 114852675792889672121417788) (lf 1053944579064430763)))) (node (node (node (lf 11208417415) (lf 11142328842871013457958) (lf 132505178579089) (lf 8658034801)) (node (lf 1187857) (lf 12416622771) (lf 120410617757850) (lf 3490127)) (node (lf 50029859676187) (lf 95509714830349899516968988) (lf 130307900334283) (lf 95667175669776)) (node (lf 56628003282983) (lf 1712329) (lf 68727597867123) (lf 138551351017536))) (node (node (lf 5033385995) (lf 62126769446959) (lf 120410819158163) (lf 3408159)) (node (lf 12013707411) (lf 1396146124410372118) (lf 6376087583) (lf 3424615)) (node (lf 120407194820755) (lf 7084401006900703232156) (lf 139104127639725) (lf 86871887822876)) (node (lf 7046832169) (lf 120410282221707) (lf 1135041812513849524) (lf 1982578))) (node (node (lf 95118293049483) (lf 106114751733905) (lf 1745045) (lf 3522863)) (node (lf 1237015) (lf 106115288703129) (lf 128108608413863) (lf 3408241)) (node (lf 990878240020267148) (lf 4362543153) (lf 7449927727) (lf 128653464518686)) (node (lf 32438747488267) (lf 13758980237) (lf 8389615675) (lf 32438747488267))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 1794139) (lf 3350935)) (node (lf 12282159239) (lf 12685107371) (lf 132506789404841) (lf 3449251)) (node (lf 2080612369) (lf 1468216364308684806) (lf 132506722107568) (lf 136351656640566)) (node (lf 4094042157) (lf 114912858267791) (lf 139104127525053) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 114363102445710) (lf 1139544861982818492)) (node (lf 113810124972175) (lf 837769598330101906) (lf 104576584825608357357895706) (lf 3195205)) (node (lf 101715094462613) (lf 1548349) (lf 1117024664621465800) (lf 3391869)) (node (lf 4362313753) (lf 13490512007) (lf 13651140117478999998514) (lf 128655343566906))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 1080978823360086160) (lf 3260675)) (node (lf 114910844559497) (lf 12416622741) (lf 121510733455517) (lf 3391835)) (node (lf 50031738740763) (lf 139100906021045) (lf 129207784521898) (lf 119856431841296)) (node (lf 127005875314855) (lf 15638012041) (lf 139104933028083) (lf 131955220676686))) (node (node (lf 10403045515) (lf 106114751783085) (lf 1089990970819895442) (lf 3178789)) (node (lf 12013756563) (lf 66524279136309) (lf 194621209362531) (lf 3359083)) (node (lf 6862900449933387776138) (lf 1581231) (lf 1080994218401956012) (lf 1277980)) (node (lf 15637749927) (lf 129207314768011) (lf 13872528070710125199416) (lf 131957099724906))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 1630359) (lf 3424567)) (node (lf 10256524826167014998022) (lf 7084382990303170461848) (lf 127558852591782) (lf 3391859)) (node (lf 2080595991) (lf 106115557171377) (lf 111225898279995991999184944) (lf 105564793733166)) (node (lf 102815948431499) (lf 14832738445) (lf 8255266875) (lf 102815948431499)))) (node (node (node (lf 4765048839) (lf 12684992653) (lf 44535523123217) (lf 1007727)) (node (lf 113810124955783) (lf 1482805) (lf 121510733373595) (lf 3162439)) (node (lf 12416393367) (lf 68723839311931) (lf 1117024664621220008) (lf 3383707)) (node (lf 160532187676712) (lf 15503777927) (lf 133605898215603) (lf 113262583201856))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 63228026183699) (lf 3449251)) (node (lf 936845489248256136) (lf 16443154581) (lf 139103053717661) (lf 3318163)) (node (lf 87421711769739) (lf 106115557138589) (lf 68727060930637) (lf 131951059927056)) (node (lf 819750800968704134) (lf 58829174300683) (lf 134706483601589) (lf 128657491050586))) (node (node (lf 13624369291) (lf 132503030849705) (lf 7852499029) (lf 3309861)) (node (lf 1220629) (lf 66524279136297) (lf 16242262243) (lf 3506539)) (node (lf 8043618172539877081226) (lf 1532063) (lf 7584211047) (lf 138548935098396)) (node (lf 15637881001) (lf 1053962173263995018) (lf 136905641238713) (lf 138554572243056))) (node (node (lf 25840603766799) (lf 63225878454323) (lf 1745049) (lf 3359035)) (node (lf 10671562903) (lf 33539064487963) (lf 62129454243913) (lf 3228021)) (node (lf 10551960965571011592206) (lf 1679561) (lf 132507057856689) (lf 131953073193006)) (node (lf 129204361715851) (lf 43435743043599) (lf 114852675792889672658419804) (lf 129204361715851)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 132505178595529) (lf 8658067577)) (node (lf 7600842271574581174410) (lf 7852204085) (lf 120960977617050) (lf 3293515)) (node (lf 828746454143238280) (lf 68723570860077) (lf 109412288176133265261609002) (lf 3506559)) (node (lf 12081004712) (lf 1646791) (lf 1099011914909499570) (lf 128655746220096))) (node (node (lf 1138699) (lf 26941189333009) (lf 16309199059) (lf 3383707)) (node (lf 3422773267) (lf 1396146674501828646) (lf 1135028616763703452) (lf 3342691)) (node (lf 102814874558603) (lf 139101174472861) (lf 132507057873101) (lf 105563317338136)) (node (lf 1384489) (lf 129206509478091) (lf 1135043461982863572) (lf 1884262))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 14295916693) (lf 3440943)) (node (lf 117108525703317) (lf 66524816023577) (lf 13208364209916567142438) (lf 3342701)) (node (lf 103914386137229) (lf 864793395251757214) (lf 7449960527) (lf 113260301500446)) (node (lf 32438747504683) (lf 14027432139) (lf 8389615731) (lf 32438747504683))) (node (node (lf 25840603750407) (lf 63225878437907) (lf 16711852185) (lf 3506491)) (node (lf 12282159251) (lf 11585104750433446281242) (lf 13282196226605859799080) (lf 3375481)) (node (lf 10671546511) (lf 1630279) (lf 132506990739632) (lf 1490998)) (node (lf 1053937981860438154) (lf 100949364644899552838074382) (lf 139104664527069) (lf 1053937981860438154)))) (node (node (node (lf 13355901063) (lf 11142328842871013457934) (lf 132505178546321) (lf 8658034753)) (node (lf 82209907429028706310520840) (lf 12685058227) (lf 1810525) (lf 3539279)) (node (lf 50031738724379) (lf 106115557187757) (lf 129758144512202) (lf 100065222246416)) (node (lf 56628540153895) (lf 15638077641) (lf 68727597867093) (lf 119860592590926))) (node (node (lf 9597722763) (lf 62125695688721) (lf 16309248211) (lf 3490079)) (node (lf 14161191059) (lf 12416639155) (lf 6375989279) (lf 3457383)) (node (lf 120407194820747) (lf 9298023808194401697964) (lf 139104396091597) (lf 100066027552796)) (node (lf 7046897705) (lf 129206375243915) (lf 1135043461982617780) (lf 2031736))) (node (node (lf 112710479093899) (lf 132504104607913) (lf 16443482325) (lf 3309875)) (node (lf 30238247673875) (lf 136902151184565) (lf 127558852821190) (lf 3457393)) (node (lf 990895282651873428) (lf 11806492703664571351088) (lf 7449731119) (lf 131951999451166)) (node (lf 58827831894059) (lf 14832771277) (lf 8255332459) (lf 58827831894059))) (node (node (lf 113809185431691) (lf 133603213615283) (lf 51133398278171) (lf 3375425)) (node (lf 6715326495144419672198) (lf 12685107355) (lf 136904835915945) (lf 3539321)) (node (lf 4362330141) (lf 1468229558448218118) (lf 1085497268139327664) (lf 105565599039546)) (node (lf 7315267629) (lf 113813078204559) (lf 139104597410012) (lf 7315267629))))) (node (node (node (node (lf 1204363) (lf 12685025453) (lf 113813011087502) (lf 1056891)) (node (lf 113811198713999) (lf 1089973376620331187) (lf 104576584825607806998102042) (lf 3227973)) (node (lf 10268893333) (lf 35738222026805) (lf 1117024664621465768) (lf 3416479)) (node (lf 4362313745) (lf 15503843527) (lf 13651140116928103333938) (lf 131953878499386))) (node (node (lf 92918464454791) (lf 97318524477583) (lf 1080978823225868432) (lf 3293443)) (node (lf 792713258540826760) (lf 16443187381) (lf 139103053766861) (lf 3440987)) (node (lf 50031738707987) (lf 103916399599773) (lf 1941613) (lf 1179664)) (node (lf 127004935774343) (lf 1663051) (lf 136905641320629) (lf 138552290541646))) (node (node (lf 11476787339) (lf 97318524526737) (lf 1744981) (lf 3195173)) (node (lf 14161240211) (lf 35737953558553) (lf 133606435250403) (lf 3391851)) (node (lf 8043618172539944263826) (lf 1581215) (lf 1135037413930401964) (lf 128653330300956)) (node (lf 12416589993) (lf 1053962173398221003) (lf 1693423836756607032) (lf 136355146301546))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 14161600663) (lf 3473719)) (node (lf 87421443301523) (lf 9150449853405433594024) (lf 127008761233574) (lf 3424627)) (node (lf 2080595983) (lf 106115490054320) (lf 111225898279995991998988336) (lf 1425454)) (node (lf 129205167038635) (lf 15906480269) (lf 8255135803) (lf 129205167038635)))) (node (node (node (lf 9597689991) (lf 15906349229) (lf 62127843434513) (lf 1007711)) (node (lf 113811198697607) (lf 4094074931) (lf 120410684874907) (lf 3211591)) (node (lf 10268876937) (lf 33539064504349) (lf 1925227) (lf 3408255)) (node (lf 1417385) (lf 1035941177416278150) (lf 134156727894226) (lf 119859653066816))) (node (node (lf 110512261243017) (lf 26941189365777) (lf 1522266157712302098) (lf 3482023)) (node (lf 936845489248239752) (lf 9002857885867424759956) (lf 139103053652125) (lf 3514795)) (node (lf 120407194837147) (lf 139101174472885) (lf 68727060930605) (lf 136349106503696)) (node (lf 1035927981531660455) (lf 12175256455500821782538) (lf 139104933028053) (lf 131956025983066))) (node (node (lf 13624500363) (lf 106114751783057) (lf 1745107) (lf 3326245)) (node (lf 86321931657363) (lf 66524279136281) (lf 1892455) (lf 3539307)) (node (lf 1286173) (lf 1499311) (lf 7584211023) (lf 100066161770526)) (node (lf 15637749897) (lf 1053962173398212746) (lf 16712114361) (lf 15637749897))) (node (node (lf 43432789811215) (lf 32439284424723) (lf 2040009) (lf 3391803)) (node (lf 10268893319) (lf 33539064422427) (lf 66527500754985) (lf 3309941)) (node (lf 87421577519247) (lf 1745097) (lf 132507057660081) (lf 136351119769646)) (node (lf 129205167022219) (lf 100949364644900102929465414) (lf 114852675792889672658419772) (lf 129205167022219)))) (node (node (node (lf 11208351879) (lf 26941189349415) (lf 114912858284177) (lf 8658067569)) (node (lf 7600842271574581174406) (lf 7852236853) (lf 120960977551514) (lf 3359055)) (node (lf 1269787) (lf 68723570860061) (lf 109412288176133265261412394) (lf 3539327)) (node (lf 1368103) (lf 15638012103) (lf 133605831098546) (lf 131954281152576))) (node (node (lf 2885804043) (lf 62125695688745) (lf 14295916691) (lf 3375377)) (node (lf 5570453523) (lf 1396146674501828630) (lf 1135028616763637916) (lf 3359079)) (node (lf 120407060603019) (lf 139100905971869) (lf 132507057873069) (lf 1245208)) (node (lf 3825541159) (lf 113813212455051) (lf 1135043461982863540) (lf 1917034))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 1810645) (lf 3457327)) (node (lf 954862087250813074) (lf 94298575369917379513745432) (lf 13208364209366475784230) (lf 3285391)) (node (lf 121508719730837) (lf 1581121) (lf 7449960495) (lf 119857371365406)) (node (lf 58827026571307) (lf 14832738507) (lf 8389615723) (lf 58827026571307))) (node (node (lf 43433863667727) (lf 11289920815357093109778) (lf 16711753881) (lf 3522875)) (node (lf 10671546503) (lf 11585104750433446215706) (lf 136905372803303) (lf 3408249)) (node (lf 87421510402190) (lf 56630151028807) (lf 1085497268139327664) (lf 128655075131446)) (node (lf 1053944579064422538) (lf 114912858300615) (lf 139104664527037) (lf 1053944579064422538)))) (node (node (node (lf 13356032135) (lf 11142328842871013425166) (lf 1080978823360118984) (lf 8657969217)) (node (lf 97316511015053) (lf 12148170901) (lf 68725718605909) (lf 3162451)) (node (lf 32437673615379) (lf 106115557187741) (lf 129758144512170) (lf 102264245534736)) (node (lf 30239724199943) (lf 14027399305) (lf 68727597867061) (lf 1687630))) (node (node (lf 10403029131) (lf 62126769446957) (lf 14698569875) (lf 3522847)) (node (lf 10403111059) (lf 828762948696850582) (lf 1859683) (lf 3506535)) (node (lf 120409073901723) (lf 9298010295745849426076) (lf 139104396091565) (lf 102265050841116)) (node (lf 11879653543) (lf 129207314800843) (lf 2039929) (lf 2064508))) (node (node (lf 95118293082253) (lf 132503030800529) (lf 14832803989) (lf 3424565)) (node (lf 30238650343447) (lf 106115288604825) (lf 127558852821158) (lf 3482023)) (node (lf 990895282651873420) (lf 12953559225) (lf 1974385) (lf 133051511095326)) (node (lf 58827026554891) (lf 15906513101) (lf 8255332443) (lf 58827026554891))) (node (node (lf 87420906365063) (lf 133602810945683) (lf 50033349713947) (lf 3522881)) (node (lf 1253401) (lf 103916399648939) (lf 136905372803273) (lf 3187075)) (node (lf 2080579601) (lf 13893181639) (lf 1990771) (lf 119859250413626)) (node (lf 7315365933) (lf 114363102478534) (lf 139104597409980) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e393823d0ecd 0x90e11e82430ec9 0x90c38d823b0e41 0x15342a787a08487) (w 0x1d961cd83728e37 0x1f4620383930805 0x1f4e3e185510ed1 0x1f4c2a6855b0ed9)) (q (w 0x1f56036821c8fa7 0x19523ebc70d0d6d 0x1f6e35d87d98df6 0x1f763da84eb0f79) (w 0x100a3efc0470121 0x1f8e04387e18826 0x1be233fc6330cfd 0x131c26e46f98df6))) (q (q (w 0x1f9e23883728fcb 0x170a328c70d0ca1 0x1c2c30947e989d6 0x1c3437a46358c6a) (w 0x1c2e386870a8fd7 0x1fa426887d70de9 0x19b23f6c54d09d6 0x18bc35e466d8e1a)) (q (w 0x1bd23f8c4d70fdf 0x1fce309870b8e16 0x19823fac7e90a9a 0xefc24847eb8fd6) (w 0x1fe60e2850c8fef 0x10143fdc3d50ec9 0x1ffe38686d88ffb 0x2006209841706e5)))) (q (q (q (w 0x18fa401c3b706e5 0x68410d463f8c66 0x201e32886d8900b 0x1dfa38ac7150c25) (w 0x101a404c5e30bca 0x12ec3ac47fd8ffa 0x77410e480b8f52 0x203e0c18726901b)) (q (w 0xad2408c2830011 0xc341ae48138592 0x205e15385bc902b 0x20662bd83df0ae9) (w 0xdca35bc7ff0d6d 0xe4c1c7881b8822 0x207e14d8284903b 0x57a410c5330ae5))) (q (q (w 0x113c3fd4823866a 0x209e2d28592904b 0x1a6a34cc6df0d31 0x20a632c869b8d5e) (w 0x22316c62d0cc9 0x1a8a415c133026e 0x17643c546a38e1a 0x18c433a482d8efe)) (q (w 0x20be383866e8ceb 0x1efa33ac6750d55 0x1a8c38148318c32 0xdac315868a9067) (w 0xe1c1ff48358c9e 0x1c463888612906f 0x20e625383b3092d 0x195a3f3c46d0fcd))))) (q (q (q (q (w 0x2243cf483b8c5e 0x1c0a3483d8012 0x1c3433041478292 0x19863f582b88293) (w 0x1b8241fc26905e9 0x1c4a420c5690c66 0x195e30986570dbe 0x18cc32d4843843e)) (q (w 0xdca423c21f108b 0x1c1c3824849894e 0x18c6318863c9097 0x1dd43c882c90f79) (w 0x21362ea85f08c7b 0x193a341c68306d5 0x125a315c18d0c56 0x224004464f8782))) (q (q (w 0x20bc331484f8f1a 0x214e263851e90a3 0x1e6242ac7070d49 0x1ef242bc61b0c3e) (w 0x186c3de48598c2a 0x217629e857890b7 0x217e3c8861d0f79 0x362332c7d90cc9)) (q (w 0x366154845f02ae 0x10141ff80490121 0x1e142f387ac82af 0xf04248445f9012) (w 0xc34185874c8fb3 0x202635b85688e9b 0x21863dd84c10f6d 0x1ee2431c4a902b5)))) (q (q (q (w 0xe842bd485b90b6 0x18bc36e48658736 0x1332434c56910cf 0x1eda435c04d0a42) (w 0x1ea2436c7670aae 0x21be3a287bf0942 0x21c6101820f0a41 0x1b12439c3df0a91)) (q (w 0x21de37a88758e1a 0xbda43cc38b0809 0xba243dc31703ba 0x1b9a174c18f0326) (w 0x11c053487d8df6 0x1ffc362487f8082 0x1b8e38686e28d8b 0x151a386c5270ae9))) (q (q (w 0x22062bd857507be 0x1bda441c389080d 0x1bde2e285ed1096 0x1ea2442c6650441) (w 0x1882443c79f0972 0x63400086450dfe 0x222e0bd87269113 0x1b92446c59b0ec1)) (q (w 0x15e43dc488f8e0e 0x224e0ee82209123 0x1e5244ac3a30061 0x1d8a44bc7c70592) (w 0x1884000488d911a 0x20bc35c46218c46 0x7600e84048c47 0x172244cc13b0011)))))) (q (q (q (q (q (w 0x194a3f5c2b90fd6 0x19be337889b8e0e 0x1ce616382c90e71 0x1dbe3c481dd0edd) (w 0xdca44ec1790e6d 0x18cc33b489f882a 0x19de186878c8c67 0xbd4450c66d0e05)) (q (w 0x18be31786669147 0x1492451c8a31099 0x1722452c0470092 0x14cc28f48a789d6) (w 0x1a5e3ff86969153 0x12f63cf84bd0eb1 0x17f23ffc80b077e 0x214415a48ab8b32))) (q (q (w 0x22b629985fc90a3 0x2122457c2710b0d 0x22c624888498946 0x1d12459c4590b71) (w 0x1bfc32248b582f2 0x1c9a34fc18d0d3e 0x226c37248b782fe 0x22e645b87588dcb)) (q (w 0x125245dc5990c01 0x1b7c36548bd8282 0x17f2460c673117f 0x1af2461c6030556) (w 0x184426b82b50c5e 0x1af613882f48c5f 0xbda462c1dd0a2d 0x232628b88c79182)))) (q (q (q (w 0x198c465c7070d8d 0xbdc4608514919b 0x233e2b785449183 0x1b9e37386fb0d91) (w 0xbca468c5810a26 0x13e42b948d38c66 0x235e0cb84e091ab 0x874363c89b0d8d)) (q (w 0x226e308860f0a32 0x221c1f5808d1079 0x236e0d082b491b3 0x126a46ec45d0c05) (w 0x13a42e448df877e 0x1db411c872c91c3 0x229a471c2150476 0x14a42f948a78c16))) (q (q (w 0x239e167879891cb 0x159a474c43d0935 0x1bec35d48eb8a52 0x23b61c384068d77) (w 0xdca477c0450805 0xc5c3a048f186fe 0x6c00f84688e83 0x23d622b837291e7)) (q (w 0xffa47bc3dd0736 0x23442748f986fe 0xe541c7484f8f1a 0x15e40e5850a91f7) (w 0x11641b948fd8ae6 0x24061c4846891ff 0x240e1b984570929 0xae4332c6650435))))) (q (q (q (q (w 0x241e2908794920b 0x2306308860f1181 0x182c2b486b709a9 0x210432d46b78c22) (w 0x9ac13788888cb7 0x68440484d29083 0xaac2de480989d6 0x20222fcc5f91213)) (q (w 0x2302404c6110c16 0x12fc2c848c183ba 0x243627485d29217 0x17f241ac8350319) (w 0x199415d490f88b2 0x8ec0d086110ccb 0x24463b387b90eea 0x12d625a8371096d))) (q (q (w 0x2240bb804d080d 0x129c1dc8496896f 0x245622e858e9227 0x11a248bc3bf07fd) (w 0xf5c24a4919872a 0x1c1c31d491b8936 0x184c38585c68c77 0x1c3a48ec59b0e17)) (q (w 0x247e309848110aa 0x24861ce839309c9 0x17f2491c4c70b1d 0x1341e54925841e) (w 0x151a1e5c4950922 0x9742ba454787c6 0x152c2948512924f 0xe6401949298bae)))) (q (q (q (w 0x13dc2bd43998026 0x18ee31d86a49257 0x15ec2b9820b0a8d 0x1b2c36f86a88d4b) (w 0x1b2e1d485190902 0x2bc055800f0065 0x24b61c38468801f 0x24be202801702ad)) (q (w 0x1472477c04d11dd 0x21420249318a72 0x166413485929267 0x24de02a8050926b) (w 0x1c3a49cc70f0c25 0x1c1630987050e0e 0x1a2c1b545ed8bda 0x1c1e01281148d17))) (q (q (w 0x1c5a387c7030bdd 0x184c17c893b8c66 0x19a63408668927b 0x1a0630982b70e2e) (w 0x24fe201801907fd 0x24041c48015080d 0x250e33482ba9283 0x1b7c389c7130c25)) (q (w 0x13ac26846dd8dba 0x13f40d284de8dbf 0x169c13c8590928b 0x1a1e343836a928f) (w 0x1fe626e87f909cd 0x14824a4c5a50bf9 0xbe24a5c1d3074e 0x494242494d824a))))))) (q (q (q (q (q (q (w 0x11a40788478929f 0x1a26344836a92a3 0x163c2cb82a10b79 0x1fce3f985c892a7) (w 0x126a355c6af0d55 0x24ec30946af8286 0x255625185fc9277 0x147c28e804f0791)) (q (w 0x24ee49d82f492af 0x202a4acc4f70ae5 0x11742fc48d991b2 0x1fa630d87e88bf3) (w 0x21ea3f6c61b0fd9 0x189c000487b8bb6 0x18a631480008c4f 0x632000c6250001))) (q (q (w 0x191c0c646258c8a 0x191e324818c8c8b 0x632324c64b0319 0x197c14c418d8c9a) (w 0xdae342836a8533 0xa62309c7170c25 0x1bfc35842998df6 0x193637f868c8c97)) (q (w 0xdaa322c7010c89 0x1bcc376436b8e02 0x191e37986468cbf 0x2342c6f30d0d) (w 0x1b5c32440018dae 0x1a1e35686948c93 0x189a346c6ad0d41 0x1ab434446278d5a)))) (q (q (q (w 0x18a633d86288d13 0x205233dc3df119d 0x12c43546198c32 0x1a861ba83fe8d2b) (w 0x19f2356c3e30af1 0x1b742b346b18c6a 0x1976313865c8daf 0x245236ec53d11f9)) (q (w 0x114c2cb46ed88a2 0x1241e646f38b22 0x1bee20283ff079b 0x139237fc8551271) (w 0x12fc2cb4701925e 0x205602381f48e2f 0x5da435c4290b25 0x140a548cf81b6))) (q (q (w 0x9a42148716922b 0x242e134890a8e2f 0x1a92497c8a105ed 0x14a436b46a589ee) (w 0x256e1c684688daf 0x15224aec32b0c01 0x1a24361495f840a 0x1fa443b89288d87)) (q (w 0x20d23f4c59b0982 0x16e2296c52f0a5a 0x21f435348358556 0x57c05c80d68d4f) (w 0x64234487782c2 0x258e274857292c3 0x20d62fe88350c05 0x247e2aa83a9123d))))) (q (q (q (q (w 0x259625684af06e5 0x1b524b3c5df0e29 0x115c48746d58c56 0x13724b4c835121f) (w 0x15d24b5c38309f2 0x1aca1cec579073a 0x10c626284310d1a 0x254a346c3a10ae5)) (q (w 0x131c28e496d898e 0x172414a85a092df 0x25c621a858e8b43 0x16842e149738b52) (w 0x25d62d585908b43 0x160c2c080b7085d 0x14d41dc851c816f 0x25de1968194885f))) (q (q (w 0xec24bcc0ef08d1 0xe61f983ef0072 0xd9a1d8c3db0151 0x11c4424497b84c2) (w 0x228e13888a292fb 0x23a24bfc3831091 0xe5c26f4981826e 0xbf4301439789ce)) (q (w 0x81402781f485fb 0x25bc1eb895683eb 0xe844104983898e 0x33c06549858736) (w 0x164c08b883e930f 0xb4c30c483f892a 0x9041ae49898482 0x167c2ce852d05a6)))) (q (q (q (w 0x15224c5c5f30be2 0x79e292851d03ce 0x1da43b584f91041 0x153c3b685590aaa) (w 0x12a425283728ed3 0x14941f1895e8ed7 0x7c0d6476d8a3a 0x263629e85fc92bf)) (q (w 0x257e26f895f09b9 0xdca4c7c4ff06e5 0xdca4c8c46f08d6 0x1d9223ac47708ea) (w 0xee4498476587ba 0x1c4443e85809263 0x265619c86029327 0x15f24cbc20104c5))) (q (q (w 0xf64248499984b2 0x129c4a4499b87c6 0x10f44cd8990933b 0x26861ee8372933f) (w 0x26764c8899f1339 0x148a4cfc53f0bfd 0xe9c35049a3897e 0x269629a83728d43)) (q (w 0x1fda4d3c38709b9 0x8140f849a9889e 0x161c14885a29357 0x14ec2ff49ad8b02) (w 0x26c63b58496935f 0x14944d9c0470805 0x115c4d449b58786 0x26de2cd884c9353)))))) (q (q (q (q (q (w 0x12ca1b5c36b0d1d 0x904315468f86de 0x674269423f847e 0x5c0d6419d89de) (w 0x26e61eb88f48483 0x12124ddc3a10ff1 0x26f609287150d56 0x1f824dfc3c30805)) (q (w 0xed41ff47e1876a 0x227e208889e9383 0xdca47cc41511f1 0x270e2998985121e) (w 0xe1c41b83cd0809 0x271614e8284879b 0xe724e3c4fb124d 0x1a2437749c98a66))) (q (q (w 0x1bbe1c584068d13 0x11124e5c1e10a31 0x2fc49649cd889e 0x26ec26e49cf818e) (w 0xdc429e88349377 0x274e0df81ac93a3 0x5da4eac3df06e5 0x13ac2b449d78256)) (q (w 0x276e20987e693b3 0x1bea4eec67505ed 0x1bee1b68395130a 0x17fa4c2c5ab0c01) (w 0x1a6c36649df8b56 0x278e31982f693c3 0x27961b983e30ae5 0xf2e1b9844f0795)))) (q (q (q (w 0x14f42fe85cb0ae5 0x27a610585fe93cf 0x16ee2e984590b75 0x5824f5c4bf09a5) (w 0x72c28649ed8222 0xf6c03349ef8742 0x27ce08e848293e3 0x1dea4fac4c70ff1)) (q (w 0x131c292477b85aa 0xe2422787fc93ef 0x152c47549f99202 0x23962eb88e491d7) (w 0x21724a7c5e7129d 0x8cc0c6485d8836 0xed43f1422d845a 0x5c11389d293f7))) (q (q (w 0x25c622c8970844f 0xa7430049d3898e 0x10be217876c93fb 0x1db624b80c70921) (w 0x16822cac27f0b29 0x7241cc45a18d12 0x25da344c0a90156 0x2e40b049ff8662)) (q (w 0x82c30140b982be 0xe841b94a01840e 0x9f42d385909407 0x2816103857884fb) (w 0x652503c3e311f9 0x282e16d8a0985be 0x5f63a2817d0eb1 0x1cda506c80b0266))))) (q (q (q (q (w 0xb1c31e8a0f88e6 0x283650687909423 0x1ee40f882510af1 0x16f43f685210326) (w 0x164c25f84c90b32 0x228a128c7bd0b2e 0xc5c12887bb0b36 0x127442488f70f7e)) (q (w 0xecc4cd87bd0eda 0x182c3f3846d08e6 0x31408b80070c1e 0xdfc1ba89cf0f6a) (w 0x10fc05f84bd08d2 0x5043c081330e8a 0x74c49742519016 0x22723b6c5210be2))) (q (q (w 0x1d643a28a0d04a2 0x9463ba880b0266 0x245c28e839b13a9 0x124c05f80088fdb) (w 0x230618b88c09147 0xc5c43d88a111c9 0x8ac27485769143 0x1fbc430821d09a2)) (q (w 0x132433985971076 0x184428781dd10f6 0x20c20245778f6a 0x3ec004487b8712) (w 0xd3c3b340fb81ea 0x12f44a088a2925f 0x11424948a39016 0xf041ff840711ee)))) (q (q (q (w 0x228e47b88a29283 0x2836045808f0011 0x241b983df1369 0x12f428e838906fe) (w 0x23e41b94a138ffe 0x284c48b83df10e6 0x132c28e8525040a 0x12f421f843d0866)) (q (w 0x245a50ac7ff1016 0x22c250bc7f711ee 0x1fb250cca1706fe 0x10f421984cb1426) (w 0x12f43ff8a19087e 0x191c3494a139016 0x15a21d7c3af0522 0x1faa323c5190d8a))) (q (q (w 0x137427384e9032e 0x139437a88e08d27 0x2415b88f30292 0x13342c982690182) (w 0x1cdc3de82cf0d26 0x182c236845908d6 0x3ec3ba80db142e 0x24b440583871282)) (q (w 0x65c3304693897a 0x1ef427282cf0b8e 0x16641b989910742 0x182c47485930766) (w 0x273c07d877501b6 0x2407487370182 0x250434987fd002a 0x12f4496880b070e)))))))) (q (q (q (q (q (q (q (w 0xecc45188368cc3 0x133426e83a106e6 0x285c4a086930cc2 0x202c25e8387125a) (w 0x11a445183fe8cc3 0x1a4e25e880b1282 0x9c43b3834b0f01 0x1b1615c82b70342)) (q (w 0x13a42e486fd0cd2 0x17263de87b50c16 0x36c33086c50f69 0x1dd44c887bd059e) (w 0x1cdc234894101f6 0x12f434983b30fce 0x243c3df47eb9016 0x144c2e385270b36))) (q (q (w 0x199c0a488bf0dea 0x1fac30786110c16 0x1ef416783a70f6e 0x250407d87751322) (w 0xecc3f3873708d2 0x285c43087bb0d26 0x19843da84bd1016 0x149c2b987b88fd7)) (q (w 0x22fc37a8513114e 0x183c30886670292 0x17243f587fb0d8a 0x19843da87bb10c2) (w 0xe9c06d8a170f6e 0x1dd44c887bd059e 0x1cdc234894101f6 0x12f434983b30fce)))) (q (q (q (w 0x5400440fb9016 0x25c42cb87fd0182 0x11a4264894101f6 0x198440584bd142e) (w 0x13242cc876c81f7 0x1e042cb8593062e 0x1d140048141018a 0x12741ee876b11de)) (q (w 0x22c424881170f7e 0x182c1d9891b1336 0xdfc1c486610c1e 0x172640584bd01f6) (w 0x17241b989a91015 0x1a4e25e80fb06fe 0xdcc34984c912e1 0x3ec1bf86610b92))) (q (q (w 0x129445a45c9897a 0x202c23687370eb2 0xc2c46385188d27 0xd0c3b3879103ba) (w 0x9440998745069e 0x12541d38781022e 0x18443498491117a 0x21843db880b0c1e)) (q (w 0x2433087b50b92 0x1a4e25e80fb0712 0x129442683170e89 0x12943a246c5893a) (w 0x1db608b81190926 0x76413684ef0d3d 0xbdc17a84d1016e 0xc5c31987d70dc6))))) (q (q (q (q (w 0x1b143a287090e06 0x183c308860b094a 0x166c223880b08f6 0x1db423587bd0fb2) (w 0x22c43df86af0f02 0x1edc43086930782 0xdd433087b51016 0x1eec25e80fb06fe)) (q (w 0x202c4d487590b92 0x10bc3fb40b7897a 0x15dc497442f8766 0x10bc3db87bf06ea) (w 0x19842e484cb1162 0x1dac3a281171336 0x944062840300d6 0x23bc00481410f02))) (q (q (w 0x126c1c4849107ba 0xdfc05b83730766 0x111e40584bd01f6 0x1ee429488c1125d) (w 0x5041288781088e 0x1dac47787450012 0x126c248811707ba 0x21843db87bf0712)) (q (w 0xdcc1d988b1085e 0x132c07d837f016e 0x1ed42e484bd1016 0x1f400440b78cc2) (w 0x223c455858081f7 0x1eec214860f0ca6 0x50640580b7087a 0x7743ba83490f01)))) (q (q (q (w 0x50410f821d0342 0x1f3c3b386110f7e 0x77c0eb83ae8283 0x24a42c385810336) (w 0x21d4371821f043a 0x23ac37086d9108a 0x1fb43db88610282 0x184430584cf0996)) (q (w 0x10a423d83eb0c1e 0x1024035843d0f76 0xe6c1b983df07a2 0x1f3c3b3848f07fe) (w 0x114004808f0106 0x202c21987fd087e 0x50625e80b708c2 0x74c0ebc8450439))) (q (q (w 0x13342b485210dc2 0x1ed427284e709d2 0xf7c3b387cf0282 0xdcc04780170106) (w 0x114204839b0012 0x123c3fe83ff00d6 0x10fc25e86110c16 0x11844058433087a)) (q (w 0x1ffc24b408f816e 0x196c10f41419016 0x8543e786110c16 0x77c045876683bf) (w 0xecc1ff84130812 0x65c00b89910012 0x137427389bb09d2 0x10fc25e87fd00d6)))))) (q (q (q (q (q (w 0x2dc230880b0866 0x28343fe41df8abe 0x202c219843f097a 0x12f2128c0b708c2) (w 0xebe047880b0c9e 0x2dc21987fb092d 0x1dd2217c08f1016 0x1ef43c088090692)) (q (w 0xecc44d899103ba 0x12f421783ff074e 0x21843db876708c2 0x10f426681df0f6a) (w 0x23c0a0880b016e 0x1cda047c2510f9e 0xffc1d987e702fe 0x20c393808f0812))) (q (q (w 0x10fc25e83af0012 0x202c05b875908c2 0x10cc25e87fd00d6 0x23e05b84611016) (w 0x243fd887b116d 0x1f9c39b843f0782 0x1d6421984bd0766 0x206a0a0c80b016e)) (q (w 0x5040bfc3ff11f2 0x12f4230808f0f72 0x23e40580b70866 0x87c11587cf1121) (w 0x68426b86c1108a 0x1f41b9876707c6 0xdd41bf806b0116 0x24fc1ff84030012)))) (q (q (q (w 0x1ed4219843f0c22 0x23c24484bd106e 0x28520a0c80b016e 0x20c07d41df9426) (w 0x202c05b843f097a 0xd0c0c1879084a3 0x5043ba82510e4e 0x1ed421e81df10c2)) (q (w 0x23c24484bd106e 0x100c3ac880b016e 0x2dc0478489097a 0x1d9404741419016) (w 0x50440580b70866 0x2de1ea8420811f 0x21243a283170f7d 0x220a0c8870ed6))) (q (q (w 0x11444d041838182 0xa120efc49b092e 0x9462cb858f0542 0x11a21d7c8250809) (w 0x10f42cb442f91f6 0x9c4223c7bb0867 0xa842cb447b84d2 0x2222244c43d0b1e)) (q (w 0xa142cb44bd83f2 0x2262244c43d0912 0x221c04784ef827a 0x172648d89028aef) (w 0x6b2327c353011d 0x71626e84e7038a 0x207447e83d90805 0x86c33782f68cb7))))) (q (q (q (q (w 0x13a42bd87b88cc3 0x1a7e0ee87b68d27 0x1d12357c347011d 0x61c3a246c5830a) (w 0x1dd2384c7270dc3 0x11044c347659422 0x9c40c487bb0e6e 0x1d143b282b504d2)) (q (w 0x87c32a862d030e 0x1e041a887750c22 0x5cc03580f3069a 0x221c04287270472) (w 0x1d9c3578791011e 0x21a4374476d8c9e 0x10442c384090f72 0x13341b982711382))) (q (q (w 0x110427483a10f76 0x139422784bf0852 0x1ed41c381c5125a 0x8e43b681970342) (w 0x184430580850e4e 0x193c3b388870c1e 0xd443ba86af0f22 0x3cc002834d0f02)) (q (w 0x1f743dc476d811e 0x11cc3f384d50cb6 0x19f439b87d708da 0x1844305835d030a) (w 0x193c3b381a1000a 0x1a232dc3750616 0x100c05583d90422 0x1ee439384190af2)))) (q (q (q (w 0x196c115823b0472 0x1d1423489190eca 0x273c09580c70f6a 0x1c079876d02ee) (w 0x1e443278767110e 0x1e041a887750d5e 0x2232dc08f069a 0x1db620c887b11de)) (q (w 0x8ec11c87b90e4e 0x23bc1c480088faf 0x113c4804389880a 0x2409686e08fb3) (w 0x1c9c20883730fb2 0xe6c35787910eda 0x236404781770712 0x1cda3b6c8870cb6))) (q (q (w 0x1adc3ee8473030a 0x12dc09683750e8a 0x102435787910fae 0x196c46c81770712) (w 0x1d9c0d084cf110e 0x23c1a887750c9e 0x1ed21c4c76d0f72 0x2425b8389070e)) (q (w 0x2364443808f13f2 0x62439343898cb6 0x1ade2328388896f 0x1ee43b6c4190e4d) (w 0x24123ebc23b0472 0x6243b647eb8c22 0x232c36d85690f72 0x139425f84e90a32))))))) (q (q (q (q (q (q (w 0x65c0d087b5038a 0x1edc0ee87d70fd6 0x101c20483a70786 0x1cdc16386b7080a) (w 0x36c07b80ed0012 0x1e0432d88d90712 0x1e441a8834d0eea 0x182c44387670d5e)) (q (w 0x193c047860f0c22 0x1ee41d386468313 0x182c0428419080e 0x1024047860f0c22) (w 0x12fc27484b70713 0x1d9c3eb84e709ca 0x5bc20346478c9e 0x191c3db83bf03be))) (q (q (w 0x24840c4808f070e 0x2404686ee82df 0xefc0ef813d0276 0x13bc0bb465b811e) (w 0x5bc323838b07f6 0x248432d87b7011e 0x13bc0ef416f8312 0x624047838b07ee)) (q (w 0x3ac073800887ef 0x77c1e083f902ee 0x1b821fdc189011e 0x1cda323c08f025e) (w 0x1c9c32383fb02de 0x139425f84e90712 0x196c3db83f709ce 0x6240d087b51242)))) (q (q (q (w 0x193c3b387d7032e 0xe261a8808e82df 0x7741fbc34d0f01 0x5bc490865b0f6e) (w 0x1ed40cb8189011e 0x1d9c1c487750342 0x1a7c3c0416f8c9e 0xf8c21d83728c8f)) (q (w 0x148424b849b0702 0x7743db83bf122e 0xe5c424443b83a6 0xc3425f815d0f7e) (w 0x9c41798587060a 0x10a422180bd0f76 0x1462221c1890c1e 0x1edc273865b897e))) (q (q (w 0x126c1d383bf07fa 0x223c0c387450886 0x874329882f1196 0x8e41a687810876) (w 0x2140468727107a 0x23c307861100d6 0x1ed40cb83eb0312 0x1d9c1c487750342)) (q (w 0x1b121fec16f0c9e 0x30c39b84950ed6 0xe041e0800901ce 0x5dc20284030716) (w 0x1ed40c4808f07fa 0x1d9c1c487750342 0x21e2061c16f0c9e 0x5bc06184ef011a))))) (q (q (q (q (w 0x62404781a10f6a 0xe243ba864f0ece 0x8ac11d86928187 0x20ec3f7821b09aa) (w 0x1edc0ee82f70ce6 0x24fc20283bf06ea 0x193c3b3860f0c22 0x1d1418581170186)) (q (w 0x1ed409f8781025e 0x624277808d10f2 0x26a43db416f811e 0x1984327876703ba) (w 0x1c9c209841706e6 0xc2c0b787d7030e 0x4fc09787810e8a 0x23c3078611022e))) (q (q (w 0x30c32787670312 0x1cdc23b83fa827f 0x1dd41ab863d058e 0x233a0b7c13f0712) (w 0x52410f82b900d6 0x3ac06b41498ca2 0x115415681770012 0x18041e083f9017a)) (q (w 0x12ac24a849702ba 0xc1418587bf0e8a 0x52433e835d0c32 0x184430587d702de) (w 0x193c3b38189011e 0x4fc06183890eea 0xb412f80ac82df 0x6540338545011a)))) (q (q (q (w 0x844004837301ae 0xf0405e8455055a 0x57c3008603077e 0x12ac24a849702ba) (w 0xc2c3df87451072 0x182c1ae8619060a 0x5bc09f8189011e 0x39c1e08008855b)) (q (w 0x23c0bb840301d6 0x12a424b40e78312 0x61c3a284750766 0x1cdc07380850e4e) (w 0x23c156863d058e 0xe243ba83570312 0x1cda075c16f027e 0x87c163806b01ce))) (q (q (w 0x3ac33e86510292 0x193c3b3808f0c22 0x4fc06183890eea 0x39c1cc40c382de) (w 0x21405681cf080a 0x8e43dc87270af6 0x5bc061822b0476 0x4fc3278767011e)) (q (w 0x30e047834d0f02 0x10fc073c9190b91 0x1fc03c800901d7 0x22ba09fc08f02ea) (w 0x14943dd8429097e 0x5be30788e90936 0x1ed2156c13f096d 0x161c0d084bf09ce)))))) (q (q (q (q (q (w 0x183c30886e30292 0x5263278767011e 0xc140a088bb0f7d 0x1bd41ae86190b8e) (w 0x1ef413881490cfa 0x10f43b284730f76 0x1f9c234836d0852 0xd5c30580170032)) (q (w 0xd343c083510eea 0x1c9c11c808f02ea 0x1cdc3278767027e 0x5260c480c3055a) (w 0x1d141c4c4710ed5 0x24c0248497030e 0x1c9c15687370292 0x30c3278189027e))) (q (q (w 0xc3429987be827f 0x5bc0e982f31222 0x13043db83c50a3a 0x161c25f81c50f6a) (w 0xadc331882f111e 0x10f423387bb04e2 0x1e04327860f0852 0x3cc00480db069a)) (q (w 0x3b439b82c701ee 0x52604783510eea 0x5043da83830389 0x20bc28c82f30982) (w 0xadc3338663117e 0x18443dd84cd04e2 0x7741a887750c1e 0x1e0432787670f6e)))) (q (q (q (w 0xd720a0c08f069a 0x189c116818d0612 0x6640cf826f04d6 0x19fc33482b9056e) (w 0x122425f85190d9e 0xf143db81dd0282 0x52424d8495074e 0x1cdc00482c7006a)) (q (w 0x36c07b80ed01e6 0x1844305813f02ee 0x193c3b381890c1e 0x1e0406183510eea) (w 0x189a09fc08f069a 0xd7417b822d03b6 0x9bc135867f0c66 0x182c26b862f0d82))) (q (q (w 0x5060d0860f0c22 0x12fc23d885105e9 0x1d943da81a10282 0x183c2348375071a) (w 0x1dd41ab864f0ece 0xe3427341418016 0x65c0d087b50293 0x5bc3b282b482df)) (q (w 0x18b443e8587097e 0x1eec13882f50ce2 0xc2c0a08429087a 0x4bc2bb81710e8a) (w 0x1dd43c0813f022e 0x23c3078351069a 0xd5c32787670312 0x19bc17940c38186))))) (q (q (q (q (w 0x14944d5851c827f 0x30c1a387908283 0x1b1c28b408f811e 0x5be1d084e48187) (w 0x77a0b8c38709cd 0x61e20384030726 0x12ca0c4c3870389 0x8b630085ff07c6)) (q (w 0xdea156c23d0e3d 0xf74213436b86d6 0xe6644785848717 0xad21d9c8450435) (w 0xebc49643f984e2 0x13921d7c38711da 0x68426143fb870e 0x105e46586b887fb))) (q (q (w 0x109e234801911f5 0x139a09fc13f0441 0x125a21dc0170032 0x1ed2221c12f0956) (w 0xc4417944558342 0x21944d2447784d6 0x15de27f857288f7 0x161640f8a030ba5)) (q (w 0xa7429182ff0509 0x14e42fe85ff07ae 0x16442c780c91322 0x15ec2a442ff8b4a) (w 0x174c172818f038e 0x11d41b987fb0742 0x9f41a0851f0a4a 0x32417f85850602)))) (q (q (q (w 0x9f64b885910b1e 0xb9628f83d90a49 0x7c40a4c1a90291 0xc0414281930012) (w 0x11840e241a98192 0x14240d4800303da 0xa140c8836d0a6a 0x6a606482e50602)) (q (w 0x8a42bc84e70a11 0xf540f884610446 0x174c0d4851d077a 0xa1440f81910326) (w 0x9f41b682e50602 0x6a62c8858f0192 0x88e03880770e31 0x88c3aa806d0e45))) (q (q (w 0x9f622a87748447 0x1d9a17fc061015d 0x14dc28f445591b6 0x161630f87cc8a47) (w 0x1d4a2e3c8d30c25 0x11122e4c78d00ee 0x139a245c48b08a2 0x131c26f460b898e)) (q (w 0x16dc46e85b88c1f 0x184603180ae8b6f 0x1312317c3a10a15 0xfba315c62b0d6a) (w 0x1104217464f8752 0xb7417081948ca3 0x19be2d285fe8cc3 0x29c05683e100d1))))))))) (q (q (q (q (q (q (q (q (w 0x15161f1854480d3 0x1802349c59910d5 0x12ca2a2c5ff0a8a 0x11744b283dd1092) (w 0x1ad609b84968d5f 0xdb421246b7878a 0xdc421044238846 0xa9c14d8590884b)) (q (w 0x1b6e27585648d8b 0x1b860e081bf06cd 0x180a326c64d0c49 0x15d2357c5ff0d5e) (w 0x1340a246e389ee 0x1bbe2f389f2828b 0xc962d883250bfd 0x17fa391c87d0b0d))) (q (q (w 0x16c42fe47558a66 0x1fae1d484848f9b 0x14323f6c41d06e5 0x77428a47ff8742) (w 0xe841ca87e49013 0x78c286895e9017 0xe3400441e3831e 0x20762ed87129037)) (q (w 0x209629a84f906e5 0x53241cc4410b2d 0xefc201483d809a 0x214642c87be909b) (w 0x1c4a418c8310f21 0x1fc62ee84c10fe2 0x180c01f83e700cd 0x652430c15d02c2)))) (q (q (q (w 0x21ae12e886984ae 0x22042e9845908f5 0x21e6280888088f7 0x1f9a407c80f0eb1) (w 0x96c0ca488780c2 0xf7c290488984aa 0x16cc1b9489187aa 0x20362ab880c9133)) (q (w 0x1abc30083df11fd 0x19ea44dc39b11ee 0x31c245467b8416 0x228e02189f08917) (w 0x1e42453c3430ee9 0x16a44aa480f901e 0x1da62ae87689157 0x11da25dc4bb129d))) (q (q (w 0x10542bb44778bb6 0x22be30a89b68aef 0x1bea45ec61711c9 0xd5c3b246fb8736) (w 0x20262f288088ecb 0x21e2450c6171141 0x186c3fa4879831e 0x230630a891c8feb)) (q (w 0x247a365c4b90d95 0x154c3f848c78bc6 0x25400180968fe3 0x25e2ab8808812b) (w 0x1b2a404c5d51181 0x12e446346cb8aaa 0x1bcc2de85909183 0x233e00a8960918f))))) (q (q (q (q (w 0x2452469c4c109a5 0xf541e448d98006 0x2376274888091b7 0xe5e26f83970a19) (w 0xb5e322866b05ad 0x147c28e804f03e1 0x1c9c207879e8c8b 0x147c17285488cd7)) (q (w 0xe9c1d489068a93 0x23961d4848691c3 0x267a475c3a90a31 0x125a2dbc53f0b6e) (w 0xe5447a48f38272 0x8f438c48fb88d2 0x175438288ae91ff 0x1a4c2f847058c2a))) (q (q (w 0x1aac38186938906 0x240e2ec87150c6a 0x16ee17084fd0b75 0xada482c2e10ba5) (w 0xb740ca42b784e2 0xfd2482c5d3120a 0x211a483c9670d36 0x249430048478342)) (q (w 0xdae225836a921f 0x24462e985f70ae9 0x174a48ac25d06cd 0x87a48ec5ff0ada) (w 0x155c3e0491f8fb6 0x4643a149258ab6 0x774061880c8e87 0xd9a061c5570bca)))) (q (q (q (w 0x1b9c2c1491d923a 0x9c42f084c1012e 0x24a627b895e8dcf 0x1b962c186e50435) (w 0x245448e85b10329 0x65248ac36704ae 0x245448ec32f0666 0x253e2d285d29283)) (q (w 0x17940ee85571191 0x1e7c1d487a89193 0x25862f282f692ab 0x24423a1c1250e85) (w 0x24544a0825d0a02 0xd942e885749223 0x17342ff43659222 0x24561b185748b9b))) (q (q (w 0xd9648883650b9a 0x68404b88cd0569 0xb8429f81948b9b 0x1732466c91105ba) (w 0x1b0a2e6c2710982 0x6ec27a83d30896 0x14642c385830722 0x173410d84d309ae)) (q (w 0x156c2ee84c103ba 0x199c45f87ef1076 0x9c415a8663111e 0x23341b241bb8342) (w 0x17842ee878486cb 0x57401f806689eb 0x49439d406782c2 0x155432745cd823a)))))) (q (q (q (q (q (w 0x87441483f08c9f 0xece1d986128d87 0x10642bd473b8342 0x39e21e80e69053) (w 0x12f240ec6171039 0x86e10f821b006e 0x204c26985991215 0x1be431686bb0b8a)) (q (w 0x1d640c08736897b 0x6dc14a818c8303 0x20c42d8885e836f 0x20ee03b879e852b) (w 0x2082466c4590b69 0x1e5a2dac5b5113e 0x1f02121c8e30486 0x87c40687770342))) (q (q (w 0x1f2430c879491c7 0x18642c2835c9217 0x15742ab87a28b0b 0x187c30e87ca9223) (w 0x259e29480969283 0x9924c3c0070509 0x266e05580a90392 0x26862f389dd0909)) (q (w 0x2696108820b0155 0x13124d5c49d02bd 0x167c31549b78d66 0x17042f7462b8b36) (w 0x22fc28a45c18aca 0x175c2a586d693bb 0x27c60df895e8daf 0x27ce03e83c10805)))) (q (q (q (w 0x174a501c1210c41 0x278c3094a0d89ee 0x1c36274870c93c7 0x284629a83b50a41) (w 0x1a4e42588550d25 0x2122509c0e30c41 0x112c2d14a15873a 0x1af62f086bc8b47)) (q (w 0x100a50bc5a50c01 0x20a21c5c7d10716 0xf8c1b94a1989d2 0x2862432c57910ca) (w 0x9844144a1984c2 0x8840b582ba9053 0x280e08f8a0282d7 0x189250dc80b06e5))) (q (q (w 0xc540cf81991406 0x24f4179847702d6 0x184c3198669108a 0x38450944778bb6) (w 0x67c0cc88409427 0x171a50ec1d503b6 0x161a2e3c55703ba 0x24122d1c5830b46)) (q (w 0x1cc313490589fa 0x14cc2bc407380ea 0x219622b8864943f 0x137a510c39509c9) (w 0x12c0c34a23899a 0x1482452c525114a 0x263a512c2010416 0x263e2bc857b0a82))))) (q (q (q (q (w 0x263c3f6c41b0fd9 0x28a60ee82f2944f 0x28ae15382a30bfd 0x28b624e83050c09) (w 0x253c50b83a112c9 0x1b5636a8530929f 0x2312517c37709a1 0x23162ae85e70752)) (q (w 0x1eb223dc47b0ae9 0x1cf2518c5d70bb2 0x197413b473d8592 0x19762ec869284ef) (w 0x1b8a05ac0b504ed 0x1e7a13bc20f040e 0x152c3d246938aba 0xe940184a338aaa))) (q (q (w 0x15742ad87a0874b 0x28de30b87b8946b 0x1064280825f0af5 0x1ce43bd87329473) (w 0x1ce447387348e67 0x156c0d088428e6b 0x1dee2f187b68e73 0x184a421c23b0f71)) (q (w 0x15443d248e78bbe 0xb2438e4a3b8aba 0xf74210472f8e5e 0x1b4631086d0947b) (w 0x24ea48fc91f09a9 0x176c3d94a3f84d2 0x290e0df85749483 0x532522c1d30441)))) (q (q (q (w 0x20f2523c003000a 0x56a41ec3e90172 0x452252c4a501aa 0x179c5204a4981a6) (w 0x1dbe3b787c69483 0x19ba525c1bf0159 0xaea29dc53b0672 0x1540544885910a)) (q (w 0x20f641e815e949b 0x1eda527c2711275 0xac08a4a5192aa 0x1ecc2f187c894a7) (w 0x14a43d24a319462 0x23dc0ad4a558f46 0x1cf639e874a94af 0x1d2e19c83370329))) (q (q (w 0x2966115806b0155 0x296e2ba820f1101 0x83619e820d02b5 0x297609381290c4d) (w 0x253252fc5a70ba5 0x684469494d83ba 0x298e19985b694c3 0x1d4223fc47f0b0d)) (q (w 0x1512532c75b0bca 0xe5a533c193065e 0x23fc3ae4397835a 0x23fe2ed87848ebb) (w 0x29a62f285d70f15 0x29ae3c381dd0f89 0x1e1a09fc1dd027d 0x178452742ad855a))))))) (q (q (q (q (q (q (w 0x1d7e2f0875e949f 0x1d5a416ca411059 0x1d123abc7510bce 0x271a445c7591116) (w 0x178c3f54a418a66 0x1e7403887248fd7 0x29b627287828e4b 0x29be3d38a550be5)) (q (w 0x23fa538c25506cd 0x64c53148ff94d2 0x29ce299864494c7 0x23fe53488ff0f91) (w 0x142534c46f0a11 0xcc45384a7587ae 0x1e2c09287b294e3 0x29e61d1803294ef))) (q (q (w 0xd9a53dc37108f1 0x7bc2924a7d863e 0x27a64f4854494ff 0x11e24d7c333135d) (w 0x1fca540c469072a 0xe1c3fe4a8389d6 0x220627d8880950b 0xd9a543c18f04ba)) (q (w 0x6f416b4a8993fe 0x7e00f81b0837b 0x39a0d8c0cf0229 0xe7c01942d7827a) (w 0x90a019c0a70156 0x12e43274243842a 0x193e1b28a62873f 0x16ea365c5e30d95)))) (q (q (q (w 0x186c36d45bb8322 0x28a62f28a288db7 0x171a2dbc1930b6d 0x178c4a645c78bca) (w 0x1b0e2ae86c2929b 0x241a09fc557027d 0x187c4c549078972 0x1b7e2a686de9317)) (q (w 0x1faa36dc54d0db5 0x249447144b98972 0x1b5e30b86d68fd7 0x4fa471c259144d) (w 0xdbc212413f8bca 0x289e4e688ce884b 0x2262102c2050329 0x2266424860113a2))) (q (q (w 0x1eda531c11d0e8d 0x8f43954a8b8a52 0x1522546c1dd14d6 0x15643d24549841e) (w 0x1e7a38dc71b0f86 0x2a0a3d2c7b50ab2 0x1f3c3dc4a838a9a 0xdee348837a951f)) (q (w 0x89629082250805 0x1e82348c43d0921 0x1d7c3a847a18aaa 0x1e042f087ba8ebf) (w 0x1e042f287b69523 0x2a5608e84b89527 0x26fa54bc1371361 0xefc0a049bf80fa))))) (q (q (q (q (w 0x2a6e28d86029533 0x1e3254ec4ab0929 0x23963ca878f11ca 0x2a244ac8950229) (w 0x13c4d94a9f805a 0x2a864e6842e9367 0x29ca36ec6dd06e5 0x2852551c8a90406)) (q (w 0xa844fe4a158bf6 0x205e22e881693fb 0x1e8a3d0c7a10f81 0x1e863d085530ab2) (w 0x1f0606280c70b2d 0x12c2552c419137d 0x10644f946ed8dda 0x148451281f093e7))) (q (q (w 0x1f642228900954f 0x1451347d9800a 0x289e02484049203 0x1baa41cc2811071) (w 0xf5c1e641d783ae 0x2240bb4aa9906e 0x146e28d83fe9557 0x13dc26f81bf10f1)) (q (w 0x1cd43b949299252 0x1e9c25c87b28e6b 0x153c3e247a78f92 0x185c3e547b39466) (w 0x49424147c58c2a 0x22e439b47c9811e 0x12ec41988bc9173 0x1edc4aa8759061a)))) (q (q (q (w 0x20ce3c887b90f52 0x145c25c82ef1179 0x18d445f86ab0e06 0x14a430b881d0e2a) (w 0x96c0574aad811e 0x23c51f8902955f 0xdb41b784b09207 0x146438b8480947f)) (q (w 0x19b41d481dd1452 0x19b604788750d46 0x88225bc4b70e6d 0x195e04781a10cae) (w 0x260c26383e30dd9 0x1ab61ee86ac8d47 0x1bb63cf85550f6d 0x281a38bc3450ecd))) (q (q (w 0x281e258887587ba 0x2ac61eb8a250d59 0x29ba559c2610d59 0x1e523c6c78d061a) (w 0x215448184b9061a 0x2ab2537c08f1272 0x1e5c3ca8aad8752 0x240c5378676956b)) (q (w 0x29be14685bc8cef 0x1e8e51987b30f45 0x1ece18b811d1205 0x1eac34383770071) (w 0x14bc2cf8983031a 0x17c41b4840b0a4e 0x1a6c4c4898b0be6 0x24e438a867f1096)))))) (q (q (q (q (q (w 0x153c287849d0c26 0x20b4047830d0f3a 0x1ec43d787c505d6 0xda609289028073) (w 0x143e45e866d0e05 0x242a343c30d0f21 0x1e543e387770592 0x5dc3b3806b101a)) (q (w 0x1dde1a9835101da 0x211408b81250eb2 0x20b430986770cfe 0x1274047883105d6) (w 0x8ac51f84790d46 0x115c25883dd10ca 0x1eae1a987668f3b 0x1e7635186ed0f39))) (q (q (w 0x8cc3e5862b0a31 0x14a429583a903ba 0x17c42f987b70eee 0x212c33f8845022e) (w 0x184c33b830d1196 0x20c44168ab51272 0xd4c3b387a3099e 0x1e74419808f05d6)) (q (w 0x11e4351849d0f3e 0x14ae3d48a3f08ae 0x1eda33bca8b0f71 0x1e8c34387b90a1e) (w 0x1e7c41987a90f56 0x1274351852b0d4a 0x12c41ee82eb105a 0x23f43c6450f88ae)))) (q (q (q (w 0xbac41689391096 0x14ae04787a11062 0x23f43dc8aad0f6d 0x1ea43d082eb105a) (w 0xd443b2452b8a56 0x1ed43dc8a830d4b 0x1ef4418808f0f22 0xda43ac477791fa)) (q (w 0x20c43c8830d06d3 0xf7424e87770f4a 0x23f401c477787c6 0x127429587770f1e) (w 0xf7451f82eb105a 0x143c22b84b107c6 0x120433a8a288073 0x163c2c8842904d2))) (q (q (w 0x19b438185f10b32 0x1e443db830d0752 0x20c41a98767011e 0x20b4264879f0f42) (w 0x1ea424e850f05d6 0x6060c087908a57 0x14ae01c84730a56 0x74c115873b0ee9)) (q (w 0x148443283510ece 0x16122f8c08f06a6 0x1d9c11d86a50d62 0xc342f887b906a6) (w 0x20c43c887b50f4a 0x143c295882d011e 0x12c41ee83e307ae 0x602287c2eb08ae))))) (q (q (q (q (w 0xe4287852b88e6 0xd1c4de87588073 0x1edc1d48555093a 0x22e2287c08f0f3e) (w 0x1ee42398ab3068e 0x1ea4287861710b2 0x115c25882eb105a 0x161655988b88a1f)) (q (w 0x62a287c50f0071 0x190c509816d00de 0x12fc0ce86490c4a 0xc541d5842912a6) (w 0x49425d87c90622 0x1aec1a3875906d2 0x1c5438888550c62 0x1e943de87751272))) (q (q (w 0x20b43d4879f0f6a 0xd0c07f835705d6 0x53c23c808f10a2 0x2ac127876680df) (w 0x22dc0b6806b00ee 0x1dd406f87150c62 0xf741a1808f024a 0x6763ac873707ca)) (q (w 0x67430b85850f71 0x1ea43cf87a5068e 0x1bc23982eb105a 0x28fc258850f0d46) (w 0xe424e8457096a 0x25043cb40398f7e 0x2a543a2406f90ae 0x47418589a0833b)))) (q (q (q (w 0x1edc3a2895503ba 0x5f43c84369811e 0x255425d875882fb 0x1bb437f44b58f6e) (w 0x23c175845f096a 0xf8c4b984b28977 0x1a3a287c983098e 0x179c3e4458586da)) (q (w 0x1d1437f86ee8be3 0x1e42321c08f0bce 0x9844454649896e 0x19d634f87668cdb) (w 0x1d62347c2570af9 0x5b234fc745113a 0x1cdc092807701be 0x1a9604787750eb2))) (q (q (w 0x5f2358c2611171 0xda43c846ef86a6 0xda624e86ef0ece 0x16162c2850f10e9) (w 0x12cc2c283690f51 0x196a1b4c03908ae 0x16643b3858f03ba 0x1c2c46583530852)) (q (w 0x179c49c84bb1182 0x1edc4aa879f0dda 0x1f9c39b82d5011e 0x12bc24e87bd0f22) (w 0x1ea401c836910be 0xe41b484af1386 0x1edc0ce879e86d3 0x179c24e893910aa)))))))) (q (q (q (q (q (q (q (w 0x1bc0cec7a3011e 0x24d449d465b86d2 0x47418584290fea 0x1d143dc86430f6a) (w 0x179c03787bd0f22 0x196c287871b011e 0x1ea401c8369093a 0x9a434087748cb7)) (q (w 0x23ec2c980db01f2 0x230438584290b32 0x1e7c2f3849d0976 0x153c07cc08f0f6e) (w 0x1ef439b82d50f3e 0x202c54187b48977 0x1f9c39b82d50976 0x1ef43c887b912ca))) (q (q (w 0x196c257836900de 0x1ea404785e70072 0x65412b857880df 0x231436a81b505ab) (w 0x1aa411688bf0b56 0x12e41828313061e 0xf441f1811d1342 0x12cc3a2867512aa)) (q (w 0x1d9c47b879f0f6e 0x115c2f4849d068a 0x23c2af803900de 0x3e41678774845b) (w 0x3e637687bd0686 0xd1c25a863b0d49 0xda61a287670f3e 0xda225ac53f0d1d)))) (q (q (q (w 0x12bc3f3849d0686 0x8b601c806f045a 0x676116885b0339 0x12bc23880f90e6d) (w 0x8b442d819d12ca 0x161207cc03900de 0x28ba0cec9c3095e 0x1aec2c785a1097e)) (q (w 0x1c442cc844b0dea 0xf4421487f50c6a 0x12cc32187b50fba 0x17a42bf849d0a1e) (w 0x216c3de85e708ae 0x1e7c0ce87b90a9e 0x8b6047803901f2 0x1ed454182cf114d))) (q (q (w 0x25943f3880b0e6e 0x216c3dc822d095e 0x1bc07c87bd033a 0x1ea404785e70072) (w 0x3e61a2817c80df 0x1cdc3a281850f21 0x1d620cec473030b 0x1cdc3a2834702f2)) (q (w 0x25940378473033a 0xe601c806f08de 0x1be39481a10e39 0x17243c986570ee5) (w 0xda60c78880845b 0xd2c225c0390f01 0x2d422b8a6e8977 0xae4134819f0b26))))) (q (q (q (q (w 0x1d640b281230d02 0x18b421484b9069a 0x24e438888c110aa 0x1e7c3db87750c7a) (w 0x1e04418857f093a 0x28c404787671222 0x1e041a484bb0072 0xd04225450f8072)) (q (w 0x16861a087808b0b 0x60231dc6770f7d 0x1e04321c473069a 0x16843d480390a1e) (w 0xb7c53e450f8072 0x28fc22b8a068cb7 0x1efa33ac50f0d46 0xb2425e468f8bb2))) (q (q (w 0x1a9622a87b4897b 0x2401d800b0169 0x10a422084810906 0x15fc2cc82910b26) (w 0xb2438586a5011e 0x14840f783010f7a 0x24e442a849d0eea 0x1c6c42887110c5a)) (q (w 0x268c269403b811e 0x8b427581a103a6 0x1e5c3c987990ee6 0x214438886bb0076) (w 0x23c1a687670e36 0x12c41f183d70d1e 0x1a8c225803908ae 0xd0425d86750a1e)))) (q (q (q (w 0xee22583490896 0x2d63e181a10ef1 0xee22586430075 0xea116ca370f7d) (w 0x5f201dc7a90b0a 0x602148c44b069a 0x112c1a6830188e2 0xd0401d829112ca)) (q (w 0x29c407403b8896 0x5b6047816c8523 0x120a225c08f0909 0x23c2404483811e) (w 0x121604784868903 0xfca1f8c08f07e1 0x23c1f743f3811e 0xfd604783f487df))) (q (q (w 0x1a02243c08f1011 0x23c31a44bb811e 0x1616047870a8a1f 0x1c42309c08f0c25) (w 0x23c49c4635811e 0x19d604787148c87 0x24f2340c08f0e25 0x23c3f8468f811e)) (q (w 0x1a9604789928d47 0x1b0a354c08f0fe9 0x23c2f646c3811e 0x1bfe04787048bdb) (w 0x2072382c08f1275 0x23c2e3470b811e 0x1b5e04786d68b8f 0x11da32ec08f0cb9)))))) (q (q (q (q (q (w 0x23c1d94477811e 0x1c4604788e68767 0x278a389c08f0e71 0x23c5274715811e) (w 0x1ca60478a828e3b 0x239239cc08f0fe5 0xaf440f408f811e 0x1cee0d08884857b)) (q (w 0x263a3b9c3a90185 0x28942bc477784ae 0x1540ad478d8a6e 0xea40ee86c28f3b) (w 0x1e9603e84048f43 0x28123d5c07707e5 0xc1c1ae47af8a7e 0x76c313818d0586))) (q (q (w 0x8740cc819f03aa 0xb0e33f8845043e 0x44c183c8f7015d 0x1f0e08b816c8f63) (w 0x1f160b6863f0c25 0x1f260ad810f015d 0x4b40ad47f180c2 0x64428647f380aa)) (q (w 0x20260ee868e8feb 0x20761cd8395122d 0x1f562a8823d0fa9 0x1a9e2c386a70909) (w 0x2234bc69707e1 0x234240fc0f701e6 0x14c2419c6090c0e 0xf5c1e446d18da2)))) (q (q (q (w 0x1ee430f879090af 0x98c3d7899e8c3f 0x203c2e5850106a6 0x227c29e85790ae6) (w 0x187c23588311322 0x17fc194819484c7 0x217a42cc831064a 0x140442c426384c6)) (q (w 0x230c3d7819490b3 0x221641888818c06 0x1eb63d68a2914c5 0x221444ec53d1321) (w 0x98c30f8a391062 0x106430f488590be 0x9ec18148bd84c6 0x205400480c30f02))) (q (q (w 0xe9c246806b0106 0x1bec0bf87fd0f4a 0x17ec1b987b7072a 0x20c4293853d0a66) (w 0x115c47181950456 0x94c3b3885f1472 0x98c45e888510ca 0xafc1aa40c38c3e)) (q (w 0x100c232801f010a 0x17fc4dc829d07fe 0x15dc4ac8a2b064a 0x94c0ca82950186) (w 0x28e422b886511c6 0x98c418885f0c3e 0x1e7c00fc8bd110a 0x1a1420687268187))))) (q (q (q (q (w 0xbc425c84850892 0x197c0ca828d0b46 0x1d9c36982530492 0x23ac0ec81dd0a62) (w 0x1aac465888f073e 0x134435f86b90d36 0x20c42f486090c0e 0x187c2af885f0b7e)) (q (w 0x98e26080c30752 0x181c21682750d4d 0x7840ec86d084eb 0x258451684b883b3) (w 0x1b3431986ab04f7 0x9d40ec88eb0d9e 0xea42f486090c0e 0x21f42268580852b))) (q (q (w 0x23ac21586c90d96 0x49c31081d90d06 0xddc1bc82950252 0x17a4304860704c6) (w 0x30c30f855f1062 0x113441941d98982 0x1b2443e847d135a 0x98e30486070a26)) (q (w 0x4a609481e104f5 0x1202093c12704e9 0x1a2c215848504c6 0x4a409386290de2) (w 0x134c268800d06ee 0x1b3431986bb0d56 0x76428986cf0d92 0x15cc27485cb0a02)))) (q (q (q (w 0x26441e8853d0af2 0x17a430486070982 0x217c2df861f1062 0x2632006c0c30752) (w 0x1eec2d289910072 0x7c41887a9001a 0x15ca006c61f10be 0x20c442f861f113a)) (q (w 0x21244f383ca8073 0x49c1d08038824f 0x7c41887b7001a 0x363da861f10be) (w 0x270c4f384af0339 0x187c42f8831001a 0x15cc2e58858801b 0x1e0444e861f10be))) (q (q (w 0x187c42f8831001a 0x3444e8958801b 0x3630f885f1062 0x181c0d082710dc9) (w 0x1c439340398c12 0x203a094c0c3024f 0x211c34e419d86a2 0xea426f83f10f6a)) (q (w 0x1ea429087b7099a 0xbf40df849705f6 0x18243578207032a 0x252411584090186) (w 0x20c447b856f0f9a 0x2dc42f861f0ae2 0x1dd400f800d0736 0x75c2c141bf833a))))))) (q (q (q (q (q (q (w 0x29cc29084bf03a6 0x110c3d487a10f6e 0x81c2cc833b06aa 0x1e0413886af0bfa) (w 0x2dc0ce8775037e 0x30c00f86090c0e 0x8ac10a839b0812 0x15bc4a487bb0f9a)) (q (w 0x23dc418885f0c3e 0x9640ca40c3801a 0x15bc3e680c304be 0x23dc30f885f1062) (w 0x11ac3f640c3801a 0x676006861f10be 0xf7c2fe85cb0ae9 0x20c4061819d0842))) (q (q (w 0x23dc30f885f003e 0x4a2061c00d0736 0x652061c0c3033a 0x20c4124824d0f9a) (w 0x2632094c61f10be 0xf7c09485750b96 0x30c3b3819d0842 0x187c00688f70736)) (q (w 0x3600f883110be 0x24a00fc7330e69 0xe2049c17706a6 0xdd446b40c38982) (w 0x67629f89948253 0x1fac3c187130ee1 0x75e1eb893e837f 0x1aba0ecc7090f21)))) (q (q (q (w 0xf544ab41e18a66 0x80c30142498a3a 0x93629f88a91562 0x141a131c8670d01) (w 0x12843d942758396 0x1e8c263871a84f7 0xbc6250865c852b 0x5b217ec3990c85)) (q (w 0x10642bc432580ee 0xd5627d857a8677 0xdde030841b015d 0x9921bcc0cf02b5) (w 0x297a1ccc1910326 0x143c38743cb85ba 0x10362eb85290c2e 0x1512215c0170365))) (q (q (w 0x19d2216c1930b62 0x89c20244438d36 0x156c402422789c2 0x12361d48484889b) (w 0x87c1108a8d0559 0x17542cd85ec8943 0x10141ca89b889a3 0x51424a44e18806)) (q (w 0x3432141458922 0x1e24164877c8a0f 0x83c2fd85468a63 0x151e4a186128a8b) (w 0x22922afc2710d1d 0x1a5c2b3456f877e 0xec61ea83b08acf 0x72e50f81cb1041))))) (q (q (q (q (w 0x23d22bbc1d30d85 0x5622c0c1150746 0x177c3d445a38262 0x177e47b88648bab) (w 0x19d2019c0570065 0xef429045ed801a 0x203c09a879c8bf7 0x19ac3dc461782fa)) (q (w 0xce00180328c3f 0x1ea2310c8b50e6d 0xf5420245e78bce 0x16944f44407880e) (w 0x110407a84688cbb 0x17743db40f5870e 0xc0c1a581f48bbb 0x16a421c859283eb))) (q (q (w 0x197e3d281568873 0xd9a341ca9d02f9 0x125a342c25b05be 0x4e4255860303ea) (w 0xd040be41f58656 0x7d654981f5069a 0x7d434bc77b0f51 0x1edc2eb87be83eb)) (q (w 0x1a9e2d2858e8baf 0x1eaa253c4a713a1 0x178c47546b98aba 0x1b2e1b687e68bc7) (w 0x195a019c18f0065 0xdb443a46578ab6 0x1b4e2a98a608da3 0x197a2b3c54f0acd)))) (q (q (q (w 0x176413d465f8006 0x12f630e84bc84f7 0x1ca22f1c5550bc5 0x156c39d461b8c36) (w 0x134630a84d08c3b 0x175a206c54b0819 0xf8c33741f583ea 0x4ec40d454b8c02)) (q (w 0x10f416b80e708d2 0x175e400887a85af 0x18560c4843b1509 0x19be3e889d50805) (w 0x1b9628b86c70441 0x15e2378c11d0e89 0xcbc4c245418a82 0x120408b89aa8df7))) (q (q (w 0x176c3c04481890a 0xf541e347098f7e 0x1ca64fe81948e1f 0x1ef416780df0975) (w 0x1e9a399c7590e6e 0x58239ac76314ee 0x51e0a68147007e 0x137a106c20d02b9)) (q (w 0x123239dc4fb1486 0x1ccc3ba448d824a 0x1d8e4c381f08e67 0xa0e22082830b2d) (w 0x5323bdc05f015d 0x1241e74789808a 0x1e9609287a88f47 0x1dc23d5c15f02f9)))))) (q (q (q (q (q (w 0xb243e545318a62 0x10823bcc7790f2e 0x15ec29e87ed0726 0x11642de44218aea) (w 0x19ae33583f08f67 0x144c3e5c9e107e1 0x6c607481b08f9b 0x32a3e8c83b0eb1)) (q (w 0xc643c547eb81d2 0x57218cc74d0e7e 0x8142924147828e 0xf0454b42058a3a) (w 0x1e2e2ab88088e9b 0x2792402c5391321 0x179a404c45711ee 0x205623787811092))) (q (q (w 0x2602306c60d123d 0x205438443c5878a 0x169c4a381a8902b 0x1a441dc89909037) (w 0x23fc41688151522 0x20c44ce845e9063 0x179c3c0445f9522 0x2524402845e8bcf)) (q (w 0x117e40a8a911062 0xdfc44f8a2711f1 0xdcc29e8602902b 0x33c2d1483192ca) (w 0x3d426485968b47 0x141a07ac2810882 0x149c37b42819096 0x1bde2bd857909d2)))) (q (q (q (w 0x1e5c3c989d90f31 0xea41f84799801a 0x46c2e6873e9067 0x1c5208dc7430efe) (w 0x9741aa45cd83ba 0x1dfe474803a8e87 0x24aa328c0050ca1 0x1f02371c6e307be)) (q (w 0xf3401d483b898e 0x211e5438868879b 0xecc33e82b30c31 0xc340ee850f0b8e) (w 0x18660ee844c8567 0xdca253c4a71385 0x233a40ec9a9103a 0x287438a4859887a))) (q (q (w 0x73c1d2485f8e0a 0x21964e98a1a874b 0x15406b82a902bd 0x16942a540d7800e) (w 0x75e1ee81d68a97 0x292200ac0150039 0xd0c0be401d85b2 0xf0c4d9852085b3)) (q (w 0xf741f1857c90cf 0x1644d9805090d3 0x16603e88ef076e 0x147a43ac5370a41) (w 0x1cc4db45498a92 0x22160ee880d089a 0x192c03986570989 0x8c411b8625031a))))) (q (q (q (q (w 0x13160ee8967110a 0x17e64e285f90b25 0x192e096807902ed 0x26421d7c085075d) (w 0x27c426f46e38dc6 0x13944bf83cc910b 0xf361f1856d0cf6 0x624120801b13f1)) (q (w 0x101c1b9417182e2 0x2aa440589b88483 0x23dc01d838707fe 0x2276237876a8cf7) (w 0x1e342bc822503e1 0x104450883b50a6a 0x16562208594844b 0x11a2120c3870481))) (q (q (w 0x163c2c984d90182 0xd4c3b0458f8b96 0x15bc54c47618ede 0x287c4e481e08f1b) (w 0x5b6092816c83c3 0x26ea452c2770679 0x10f441f48a9897e 0x166c206483f8f76)) (q (w 0xdbe1b78814881b 0x22f622e84510b25 0xe7e2aa8443073d 0xbf2221c49d0be1) (w 0x9c437f871d08fa 0x1eea23ec5db0b36 0xd641d9460b8c16 0x35c3f948c18e2a)))) (q (q (q (w 0x1fcc22d80d691a3 0x18434440d7825a 0x101e209840708b7 0x20041b9837f1265) (w 0xfe410b82f28fe7 0x12ac41148d784e2 0x155c0ee84769047 0x9ac13784c491cb)) (q (w 0x239442288bf04e2 0x13162ab86130d02 0x191a473c2dd055d 0x32323c00d0682) (w 0x1f6c36948eb8682 0x229c00647db889a 0x23e648687da914f 0x37c481c3470eb1))) (q (q (w 0x18b415d84730e6e 0x229c22681a10caa 0xb741508a0d0f6a 0x8ac1348851032a) (w 0x242e006825704ba 0x14f406f85810e6d 0xd1c39485ff0eb2 0xd0c3ba825704ba)) (q (w 0xa7c15080db001a 0x65414d86471216 0xa7e006825d04ae 0x288a332c6090cc9) (w 0x1ca42ff856d079a 0x19940cb81a10f6a 0x1dd40ca82a1053e 0x9a432383431216)))))))))) (q (q (w 0x3412b825d0456 0x216a1e6c22d053f 0x27a415082870cba 0xd0c14f83cd0682) (w 0xa6c1b3429f801a 0x30406488fa8543 0xa1c1428a170a96 0xd041a1885b085a)) (w 0x3cd801a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1572993),(7,62871522110316104501043340),(10,114363102060679),(14,6752323568832181616776),(15,1116998272919207993),(25,6494033120253912924299),(28,21436154476303134535663187721095340074),(29,133605495619790),(44,936862535705043083),(51,66498447197157976588845200),(52,53199082445646305766228104),(55,8486322008206566809616),(57,1823983689688825871),(71,7018293144695921616968264259731482),(73,62265546468405657786728582),(74,927837191354318991),(75,13355929156955920621615),(90,8855473083357954695207),(91,941365585442832528),(92,990895282651816076),(97,21436154476304343645950243087365562410),(107,8117283551094819135627),(108,121508719665298),(115,133605360877718),(117,120406859235475),(122,1094503366204514451),(124,11745345692),(125,932325396946477190),(141,8043618172539943247899),(147,79170139185167),(148,1044962122310148135),(159,32340979549720044529565710),(160,8670987639222433071242),(162,66499000698567076326113426),(163,544759510679549846363074363538),(164,127008761045127),(171,62871780463815627174445190),(181,51513710396729226097180016930447417371),(182,10551947470165627813902),(183,127007083511974),(184,8523413689381267292328),(190,12886196380),(191,1085484072322023622),(192,12886196376),(193,98416425255046),(194,12886179992),(195,986402131404865678),(196,8523413689381267292294),(198,222104838832168),(206,1139543211641249949),(212,9187577560622870315190),(216,828748653367812232),(219,1819518574713471015),(221,2434173912501107104681488659439663),(222,31736664204860319722733592),(223,50183103494236468530076297548616032270),(226,8523413684433464967302),(229,1139543212648169641),(235,121509928083591),(236,12886179984),(239,986403230916870298),(240,1139543212648005808),(241,5030631863957386563715866889134251),(243,76171182131347189529133243),(250,15704932475),(258,1058470170803470504),(262,623988277804297955955510034580),(269,50180588056981378485435856691575013382),(273,927828394320977935),(274,8892389103253648261258),(275,574474002033364376239985836209),(278,16913399937),(287,1842034374364004401),(288,1040448076048302222),(289,1080969473349263407),(292,8707921672962785812686),(294,9335137998015013953709),(296,8966135548799832473746),(305,202868486258798),(314,1117024664621465777),(315,1121528813870096557),(317,73446966471082024676843549),(318,126456051392551),(320,209469850992750),(321,133605830910099),(328,7084342444709834227848),(330,1094506666081763439),(332,127243722429311588778786836),(335,8633923001644185821231),(336,869298094323687600),(342,8855274904080005603375),(345,21270183535849729418832093937494523951),(347,11437499272096421175318),(350,102266997989522),(353,71947061692654294899048745656400363534),(362,8892393607402226090152),(363,1094501717742182550),(364,12282216604),(370,129207784546474),(372,1116994424628682904),(376,8458366497383761163933457907425306),(382,38690127755702904797413426),(383,7674768869354344947848),(384,13490454686),(387,995392284404056200),(396,1135009371148263485),(402,10551893420373029634070),(413,1085497266461343889),(426,1085494517749383337),(434,139104932995265),(436,9298244509318174343337),(437,35364142734566696354897926),(439,132505044328587),(443,8892253978219175354504),(444,8117274542246364078220),(445,1837511533753065478),(452,121510732996761),(453,8855432564711244300430),(459,614090803558139169737283010694),(460,1080969475833340078),(462,132506990485680),(463,38690127715157311998255174),(466,128102769434758),(471,1040445324047597713),(472,923349533773119624),(473,38690127728644469165473830),(482,1094503916765421707),(485,1121529913448865973),(486,9335133493863080419457),(503,12322920481182758551622),(504,12322920481182758551566),(505,12322920481182758518798),(506,12322920480632667160590),(507,1302586),(508,11437499272096421175334),(509,127558852665510),(510,13060772240176380764199),(515,7637875370761229836430),(518,4612231017211802509372),(523,2974055),(528,76473450466220498912600240),(529,131955422773392),(530,117112015798416),(531,1035943376841785487),(533,1035927981531652239),(534,9335174029561348718773),(535,1035943376841785478),(536,4206317070399232958482),(537,133605831172274),(540,1139544311086096562),(541,127008760782983),(545,12766142244557941071903),(547,124259512238194),(549,12765696388745191309338),(550,11142297321521979711530),(554,11437765008663691845682),(557,62871706681333585712128142),(559,16711630971),(570,16711778457),(571,2596457947524872162262443427708959),(573,76171514199765411257778348),(574,2596457950851484449259449494233143),(575,916112505551872189364672282651),(576,856711332491913247970353102922),(577,12765696388745191374874),(578,12765696388194831515674),(579,563016481593212984),(580,8966135553747634798738),(581,133055739748507),(582,856691383370994500845236084767),(592,6125881982250684735394070776823822),(594,8080633257327412322444),(595,9335169527061703123163),(602,9335137996364538454189),(603,10201727041),(604,12765628834750780792858),(605,38690127728648867748921366),(606,8539496118570510738765132859891750),(610,2596457951153642103658420545904671),(616,4612231017211601191004),(624,121509995208846),(631,120407194820742),(634,128655343706227),(643,228711304478830),(647,227057742069870),(653,8744815161659289624774),(657,1085496717980573866),(661,16711680158),(662,37783101318056363772248104),(664,9150449853955188408377),(669,9335174031210683146397),(672,1085481873164337325),(674,130307833176253),(675,38690127728648317657464854),(676,9298240006267967348906),(677,1139547611231527100),(687,316949526537802161915496316954),(691,316946806196318514975489785870),(695,1058470171944542347),(699,51684530623402246461054990),(704,8154379716068944035988),(706,4722915988552423424056),(711,9187573051525416239251),(714,1099011914909261971),(720,1581114),(721,6936818031167041331340),(730,614092315121309640780722897103),(731,9335169527061702738093),(733,9298280542513239957673),(736,4237642504635109554163058745624980222785298480),(739,4722848401019082522671),(740,7600923336362504347663),(742,316949526353321210929542979610),(746,14630740083),(747,116562125267079),(750,15704481907),(751,16175046832),(753,13355924648408021327914),(755,14631256187),(758,235308374245486),(760,12765561280206010277919),(764,614091709883496945490031198354),(765,1062978718434410635),(773,1058472919313989746),(774,304564685535858085533243981838),(775,1094503917638443174),(776,7674768869355418689672),(777,237503102533742),(778,8523413692131724148910),(779,8117432186375599456395),(780,91277847448039477437923375),(781,549505682576826424),(782,31131869222130632009891854),(783,131955220938833),(784,10470227999),(785,2941243),(786,213308745809960),(787,222652312666118),(788,224851335921670),(789,37783396502000237560561704),(790,3449143),(791,136355080093864),(792,3514655),(793,3547451),(794,230906032767086),(797,138554573144173),(798,136352328237113),(799,3547423),(801,228707009511534),(802,8707921672960638042284),(803,128651517878315),(804,12886147216),(805,716158662482206859),(806,179773641162792),(807,1139543762806513837),(808,1094501167113879699),(811,38690127697123120064577550),(813,7121285482350571135129),(815,7674777888649368551563),(816,136902151184556),(820,3547447),(821,827006211235515437499797815310),(822,1085473624947933340),(823,1067469673812541582),(826,235304079278190),(827,131957099831405),(829,133606166733018),(831,3547457),(832,233105056022638),(833,9335038905077034369178),(834,869298093518168209),(835,105561505374267),(836,7674741834561635860620),(837,224306009833544),(838,132506990543049),(839,38690127728650516680753178),(840,133605428519114),(841,13825335343),(842,1090000867430719627),(843,15705260155),(844,3481935),(845,3514703),(847,10604478616),(848,114363101438023),(849,4722884455657577693222),(850,38690127755702904797544530),(851,1139547611231699154),(852,549505682778234983),(853,3514715),(854,132505983885488),(855,1139540462124204220),(856,1085473624947933336),(858,990912328102027403),(859,1058466873409249419),(860,12322785372643577421855),(861,3449191),(862,11585073225236054728730),(865,24181431311148993462222862),(866,133605830893749),(867,2973999),(869,1646745),(872,1117025214175879373),(873,108203104088588605979025455),(874,37480832969660159670714408),(875,563012083009585200),(877,13577348635934797389872),(878,76473708761179823500034248),(879,13208413754460270772294),(880,106115489931431),(881,136905372786864),(882,2474726351099091641501017792888846),(883,287236849716500806075570118703),(886,15705161839),(887,12886335644),(888,85768014356507),(889,133605831123122),(891,40047212550011734285592417727461163064),(892,3449209),(893,1139544311153041589),(895,4612231017211601059900),(896,574474001369277081037401473168),(898,38690127728651067040612378),(899,6789090952341408063623),(900,16912957563),(901,1909594969066029115),(902,132502963200105),(903,1053962173599563979),(904,1945625415486652507),(905,38690127697123120131727374),(906,38690127728651067040546842),(907,1581102),(909,131956832059503),(910,38689869474234035106930714),(913,15532708012446477598770),(914,8043708236831480209423),(919,9150404794861318774800),(921,614073271440196826789925732402),(922,7018337715373481954060030612308060),(924,4722915988552020721720),(925,1085497268072366249),(926,9150404801458388541468),(928,7084252354570109820987),(929,1085494517749522601),(933,139100905865373),(934,986402131270672523),(938,1139544862318485692),(939,981886983952359454),(942,8855148803289835233310),(943,1089973375009251358),(944,9150639005135377096734),(945,56221766037669437796352171),(946,12214345785),(948,9334989360532122624079),(949,121510733349021),(950,132505178595344),(951,9150639005139001606187),(953,267427390608980068933149515790),(955,9187564032779745763501),(956,9150666030035837517881),(957,7674638263315883761800),(959,1094496219311980698),(964,8043618172539877081231),(965,38690127715139717798682650),(966,8670987648569691291822),(972,7464540824947335808532202278879280),(974,8117274542246028517515),(976,264946674421302480245042307086),(977,1053962173398212751),(978,119850727104539),(979,856730678146176996341057290266),(981,8117432186925355319436),(982,52176945458194211648724393209652174875),(983,1139543210836074669),(984,8154294143277977444492),(985,138555110105268),(992,133605830647955),(993,1288114707659669518),(994,38690127728635121907187726),(996,544756487922148345432622899340),(997,13392831637457912545294),(998,2474726351099091749605553274961934),(999,95667176218673),(1000,113260301246479),(1001,131956831797359),(1002,11142342353119804121105),(1003,941366125936386095),(1004,1089990970483851399),(1005,284758551638698822890219233322),(1006,136354877808745),(1007,6420237140058287759494),(1008,1058459725644046478),(1009,932357836364963985),(1010,1094503917638443206),(1011,1671321),(1012,37783396492999086157127754),(1013,7748434236364347834515),(1014,132505379938449),(1015,3481959),(1016,544756488992145071750031548561),(1017,954876934147530897),(1018,1117024664621220021),(1019,1058466873409683663),(1020,9150666051479267770566),(1021,14228791499),(1022,116562125701262),(1023,136355549880488),(1024,116562259992721),(1025,954876934080757899),(1026,139104932962539),(1027,3023151),(1028,132506722214088),(1029,133606435250377),(1030,11142315338119512449038),(1031,12886196368),(1032,1094477525801844870),(1033,11437526296992653131814),(1034,1085484072322015371),(1035,1135043461982691513),(1036,132506722082992),(1037,1121529913650462901),(1038,129207314800844),(1039,10671546506),(1040,1139543212648366288),(1041,9335038895728836690060),(1042,8892398125847945208020),(1043,1139547611231568050),(1044,1085495067438227601),(1045,120407060603014),(1046,138553096355963),(1047,3416379),(1048,9335137985368885264541),(1049,100949364703452945466384398),(1050,9335169527061367455956),(1051,127007553347786),(1052,133605830877331),(1053,1094503917570711699),(1054,39216688545572550453213186462703657100),(1055,777500097263769052844764135483),(1056,17833685210871661313736710),(1057,131945757810735),(1058,3547439),(1059,76171219020334485361557681),(1060,139103053766856),(1061,3416445),(1062,1058466322915647630),(1063,7084265876919165763648),(1064,16913465473),(1065,1094504467595583658),(1066,3416411),(1067,995415378242396298),(1068,133605360787591),(1069,16644964481),(1070,1139543210634641553),(1071,2596450519884673361486088740593690),(1072,76472675504789025985822864),(1073,8080597228530393317516),(1074,133606435250380),(1075,1062978718636040331),(1076,1085495068377850032),(1077,132504104632497),(1078,15704899695),(1079,138553096110173),(1080,129206173802669),(1081,1135039063399211180),(1082,1085496716369961130),(1083,66498742345067553988214924),(1084,9298280541963685331113),(1085,114363102011527),(1086,3449203),(1087,792727552393306248),(1088,9335137998564367138984),(1089,113813010628743),(1090,8560329705972183736494),(1091,86321931624589),(1092,106114953126033),(1093,10604478608),(1094,9298275992726473170974),(1095,3416435),(1096,129206643695786),(1097,91277958146518317667762190),(1098,55616786497414924738887814),(1099,9150639008432972570679),(1100,626472622208528145703354466485),(1101,16980254908),(1102,136904030511261),(1103,132505379938511),(1104,309519165923766777377276010522),(1105,111611974123661),(1106,623997044324473749823011897524),(1107,1056822),(1108,1117024664486985827),(1109,1139544312226996437),(1110,1139544862318485724),(1111,14020088512500852293692),(1112,1139531116342493384),(1113,136355885498548),(1114,10469236761),(1115,9663930393),(1116,10604445840),(1117,139102986403957),(1118,133605495578802),(1119,3481963),(1120,2596450519884857828922427454046234),(1121,139104060407989),(1122,109411771653779054783848495),(1123,9298276039463032750258),(1124,32644945066126123295170586),(1125,3416427),(1126,138555110105330),(1127,14094033031),(1128,544757696220778661555605741707),(1129,108203104102101054196080678),(1130,1085497268072218825),(1131,52178486683627208446127590441239322671),(1132,981886983818403975),(1133,981899631557959818),(1134,9298244509314483322985),(1135,1058466323049865370),(1136,71333707672649395509747776),(1137,1121528812594897041),(1138,316950432936789281927669866527),(1139,75264635151416730710327444),(1140,133605361270938),(1141,1532033),(1142,127007486197902),(1143,114363102093451),(1144,116562125750471),(1145,990912328102273181),(1146,14832730312),(1147,1810641),(1148,41377170732345492574115432407444611114),(1149,121510129402006),(1150,9150670557827942711496),(1151,138554170097787),(1152,133055537864839),(1153,1581086),(1154,9187577554022981533865),(1155,316947410733064838180816601102),(1156,1135043461982617789),(1159,139104597278893),(1160,128656685785135),(1161,1139539913039519898),(1162,1085497268139204793),(1164,14094508182),(1165,120410617782426),(1166,139101174472872),(1168,127007620407462),(1169,1099011915513651410),(1170,128658296397871),(1171,1085497268139204777),(1172,623997044324487282064853745838),(1173,1121528813870252208),(1174,127007687565462),(1175,1499182),(1176,1139539913509396685),(1179,61057026490673648194666635),(1185,1950088878576943126),(1186,1121523315976364201),(1187,1121529913046130869),(1188,1139547611231781084),(1189,129758143275051),(1190,94904624852840169098043423),(1191,9335174031207529119901),(1192,9150539939143084458167),(1194,119860592730187),(1196,1121528814205984976),(1197,127007687098503),(1198,1139544860908806301),(1199,8560329705972183711912),(1201,132506990542953),(1202,139103053611165),(1204,1139547061408858332),(1205,132506655146185),(1206,76171477315286115515269330),(1207,1094504467595583690),(1208,16309305557),(1209,139104530219221),(1210,1139544311555596466),(1211,869298643475431581),(1212,115462009725063),(1213,1085473625686343825),(1214,139103053766809),(1222,1139544862318362829),(1224,2040012),(1227,7084346957107501006992),(1228,8892393620597372199057),(1229,594274090083935937876026572940),(1234,1067467472507117710),(1235,127558852821199),(1236,129207314849999),(1239,1139544861915488429),(1240,986399382491603098),(1242,1058470171206344843),(1244,14832722120),(1245,1117024664487215302),(1247,1058460275534078091),(1248,1058460275534569670),(1250,851282596369686674),(1251,1085497268072095913),(1252,1139543212648112304),(1253,896305464738879200474060775435),(1254,133055538421906),(1255,127007485812883),(1256,9335169527061703000269),(1257,133606435250389),(1259,716158662482223246),(1261,114912857890961),(1262,128452869835063674763231274),(1263,1139544312226742453),(1269,13208891134371571752998),(1270,8117414170877511278732),(1271,136355549880497),(1273,1085487920612253835),(1274,74962367014719950362837190),(1275,1094503917571096746),(1276,113809520967815),(1277,1058459725644292241),(1278,139102986346675),(1279,106115557032093),(1280,139102986313901),(1281,1751932692720738310),(1282,1085497266528559277),(1284,869296444989079705),(1285,106115288629401),(1286,1121530463808970936),(1287,2039832),(1289,1751930493697449994),(1290,9335137990317962666160),(1291,1139547611231649980),(1292,1085481322602963049),(1295,1139543212648169648),(1296,127558852616358),(1306,126457662529583),(1308,1121528812259319953),(1309,131955220668463),(1310,995410430440046736),(1311,138553297944777),(1312,9335137998015349399721),(1314,11142603596533143486478),(1315,981886983952621703),(1316,6789217056979600720008),(1317,7674606734819151954056),(1318,7674552679528794251400),(1320,128657491869771),(1321,6789163011584847675537),(1322,8855491110951476633678),(1323,941338644119191692),(1324,936828446481719311),(1325,9298244509318241558704),(1326,1824007880823758854),(1330,1053944577990287390),(1331,9335151511563211907253),(1332,1121528264248836264),(1333,8855491099955487432747),(1334,8560181065193173598266),(1336,869295894763380881),(1338,66800715464475091397607563),(1340,92369178402950),(1341,136353200799896),(1342,869297544769175709),(1343,1058470170803527819),(1344,1117009269914534038),(1346,127007821783182),(1347,9298244509318174482601),(1348,869295894964797597),(1351,131953073455153),(1352,16241868923),(1353,15704998011),(1357,9335110972018800550076),(1359,7674750842310646415500),(1360,73148498570856949995421830),(1361,76473450479738993235148974),(1362,1085496716705276043),(1363,71335294236807155986841738),(1365,932332544376094859),(1367,7674714822309720457352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2001132,get4 s2001132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2001132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32406088fb0c01 0x19760068343050a 0x16a4332c91906e5 0xa1406480c10cba) (w 0x197600683430682 0xdb429e86af0af1 0x1ca4150865c8e53 0xf3600683cd053e)) (q (w 0xd041e682a1050d 0xa8614f800d0686 0x2ec31085df02b9 0xd0415e82e3018a) (w 0x341a3875910a2 0xf3614f82a1045a 0x24a4506858b0999 0x187406f8a0e8b17))) (q (q (w 0xd0c1e6858b0f6a 0x8b41348647042a 0xa843ac88a710a2 0x145a1e6c00d068e) (w 0xe9c0d084d5082e 0x149c27487b506ea 0x20a449584050806 0x1e7c39384190676)) (q (w 0xf34035807700da 0x1edc42888a70eb2 0x191c3048607045a 0x341a382a1053e) (w 0x3412e8194853f 0x140c4b986dc8543 0xa841aa84c90af6 0xccc1b28287032a)))) (q (q (q (w 0xa7400683430642 0x83c0ca42a1853e 0x1c9c1308a390676 0x1d6403b806d0f3e) (w 0x1e7a1e6c00d10a2 0x101603b806d0eda 0xa741e682a10eb2 0xb7c52942a1853e)) (q (w 0x30405d86211116 0xccc4e281950eb2 0x341a18321066a 0x1ed21e6c29f053a) (w 0x4fc19f81a104ee 0x229c428830505d6 0x1ed45438194882f 0x4fc20b81a10662))) (q (q (w 0xf3445388eb0f02 0xc14134800d0542 0xa863db829f053a 0x1a9c26489050329) (w 0x271414380c90b4a 0x216c11683210666 0x32614e800d0686 0xa7c06483470541)) (q (w 0xd1c00640c9801a 0x24a41e584cc853f 0xbe2150c34309ee 0x2114334863302d6) (w 0x14520b5c6090c0e 0x1b0436788d30e1a 0xd043c0827102d6 0x182430387bb0982))))) (q (q (q (q (w 0x1d643db8647001a 0xf3645381a1053e 0x1e7c1f8843314a1 0x1c9c204889f00da) (w 0x169c0ca88e30eee 0x18242c886f310f2 0x1d6442880c9001a 0x105e26784c9053e)) (q (w 0x238c281c06d0e4d 0x169c42281950442 0x164437988790d3a 0x3243238609082e) (w 0x68414f875910a2 0xf3426784c9114e 0x169c06187ba879b 0x22e406988e70b32))) (q (q (w 0x23ac3c0817b0e8a 0x98412b8727032a 0x341e6822b04ba 0x21443db80c90c8e) (w 0x30e14f8759114e 0x3415088470dc5 0xcc443c819482f7 0x1ed4061800d0c42)) (q (w 0x1d6410a885102f6 0xcb445a42a1853e 0x1ac415043cd801a 0x30c0068737079a) (w 0xa7c3ac817b0f6a 0x2144239821510a2 0x5ee2cb87ba8187 0xdcc19785b30c01)))) (q (q (q (w 0x3429f853d032a 0xf3610381948543 0x1bec2bd84cd044d 0xa840ca84f90702) (w 0xd0c3a188810a7e 0x13043dd4227801a 0x65429386fb0a2a 0x181c12e82571102)) (q (w 0x1b9220bc00d0c12 0x13a429384d50d42 0x1aec20b857b0af2 0x88432986551196) (w 0x181c11387b50342 0x1dd43db86470c12 0x1e7c00683430186 0x13564618194882f))) (q (q (w 0x13a4293864f124e 0x1eec26086d30a2a 0x195446586bb12e6 0x1ed40d082210ca6) (w 0x191c30486070992 0x1b41a187750f6e 0x3406187590e4e 0x344e384d48b17)) (q (w 0xcd406a886089ab 0x165e006888b1172 0x193c26a856b134d 0x105c44f858b099a) (w 0x343ac872700da 0x165a2b5c79f0186 0x227c2b585a9121e 0x1d64393806d082e)))))) (q (q (q (q (q (w 0x13522b5c79f0186 0x89c3da44d58542 0x18043dd85990dce 0xd0c3ba87b70df6) (w 0xd043c085270832 0xcbc3cf82610676 0x89e2b5800d0186 0x73c20b806b0159)) (q (w 0x106429f8227032a 0x15ac13088290676 0x89e3cf800d0186 0x9c4469862305e5) (w 0x3220bc6090c0e 0xd1c113456b923a 0x28643694227801a 0x5ac03686c10e4e))) (q (q (w 0x1dd413881a10c3a 0x5c22c5c00d0686 0x5c60068343042a 0x161c1c883d306d5) (w 0x135c28a85190b06 0x1b0436786eb0da6 0x13042c5816b01c6 0x9c40b887b50342)) (q (w 0xd0c3ba86090c0e 0x13342d0879f001a 0x1d643db86470afe 0xb520b5c00d053e) (w 0x16444ba889f0bea 0x1c020b8c00d0de6 0x227c27c83811052 0x164c29e845106e6)))) (q (q (q (w 0xb521b5c00d0bfe 0x17d422e85ab113e 0x1eec0b884c906d6 0x8542b5829f02d6) (w 0x34061879f0192 0x17d41b5416b844e 0x341a389c70a8a 0x227c2fa857882e3)) (q (w 0x5c426488bd0b22 0x1e020b8c00d04ba 0xd040d08305082e 0xe7427487b50d5e) (w 0x1dd449389c70af2 0xa7e006825d0686 0x240a16ac4fb134d 0x13a4414872700da))) (q (q (w 0x211435d82210da6 0x130428a86cf0d92 0x149c16a87b50342 0x1dd43db86090c0e) (w 0x13343dd800d0686 0x1e7c113816b02e2 0x85432380c90186 0x5ac0b887bb053e)) (q (w 0x8543db879f044e 0x5ae06180c90c8e 0x5c62bc839d0d5d 0x1ea2113c00d04ba) (w 0x20cc08b83a711d2 0x20bc34d82f707e2 0x1c411086530cb2 0x181c20487ed0e4e))))) (q (q (q (q (w 0xd0c3ba81a10c12 0xa7c3dd86f3001a 0xc1419087810af2 0x271c26487b5044e) (w 0x5ac06180c90c8e 0x89e006825d0f6e 0x3414fc0771205 0xea421987a885ab)) (q (w 0x181c16a86e506d7 0x5ac06486470c12 0x68411385270f6e 0x132400683430eea) (w 0x125c3d44381899e 0x1f321cec3a70752 0xbdc08b839d053e 0x12fc28a86cf0c66))) (q (q (w 0x181c2a285f70b22 0x5ac06486470c12 0x102411385270f6e 0x23ac3c0825d06aa) (w 0x30c00683810f6a 0x181c3e58516873b 0x1b8449043d38c12 0xea43d4843906e6)) (q (w 0x32432382d507a6 0x14f429387b702d6 0x1ed41aa8409044e 0x3412e80c30702) (w 0xe04182839c8703 0x4fc09483f28703 0x13ec1aa8409053e 0x22fc28a84c10f6a)))) (q (q (q (w 0x9c417986730d32 0x181c18283210f02 0x9741a187750c12 0x1f0c24c4129801a) (w 0x1cdc3ac845301be 0x1a141a386010c7e 0xfcc21284a30d3a 0xfac30483750842)) (q (w 0x3412e83430eea 0x8843638514827f 0x182430381a10982 0xea409f87a88443) (w 0x137420483d3074e 0x8843da84fb06aa 0x1eec266812905aa 0x97411385270702))) (q (q (w 0x1dd43db816b0c8e 0x4a600683430186 0x15ac35788490541 0xf4c1d487a90736) (w 0x1edc0b586470812 0x1eea09fc0c30252 0x68411086e506d6 0x182430384c90f6a)) (q (w 0x1edc0b580c90c8e 0x88600683430eea 0x232c28a84bf12d5 0x15ec115821d0ca6) (w 0x191c304860709f2 0x89e110813f0f6e 0x1a6c1fa837509cd 0x145c37286cd032e))))))) (q (q (q (q (q (q (w 0xa7e30486070752 0x1ea4424864f09a9 0x191c2bf84cd053e 0x3406187b702d6) (w 0x88611082270252 0xdcc0ca82570e51 0x342b586f312ea 0xa8445e8372853f)) (q (w 0x87411585790e52 0x12fc28a86cf108a 0x89c11087bb053e 0x191c3048607027e) (w 0x4a42b587b70192 0x4742d0413f8186 0x12744b284b90e8a 0x277c44c87a90c06))) (q (q (w 0x1edc46a800d06ca 0x342b58257032a 0x1ed44b187da8443 0xd0c3ba87b70442) (w 0x8ac10e865310aa 0x277c3dd86090c8e 0x4fc2938257032a 0x4a42b5816b05aa)) (q (w 0x1682110c0c3001a 0x1664113c58304e2 0x102436185110bfe 0x223c4ef87bb0442) (w 0x95c10e81950ca6 0x191c30486070456 0x149c1a187750f6e 0x4a42b582d5027e)))) (q (q (q (w 0x5c400680c302d6 0x15ac16a813f0a4e 0x30e0b580c30252 0x10b2094c84105e5) (w 0x140c3ac413f865e 0x5c6444800c82d7 0xe4160859911f1 0x232c28a85610376)) (q (w 0x113426087db0ca6 0xe62df86090c0e 0x4643d484ab0e89 0x65417c894d1402) (w 0x221432984fd105e 0xe40b587b5043a 0x1824303822b02e2 0x4fc32382150686))) (q (q (w 0x9c426683470eb2 0x341a087810f76 0x84430140398186 0x45c3d484ab1046) (w 0x5e417c894d0e8a 0x37c15b8663105e 0xb8417181950e6e 0x9c401c83670582)) (q (w 0x4fc32386070f76 0xd1c3ac83410f02 0xdca01cc0c3001a 0x285c2a5845108de) (w 0x1edc0648039104e 0x5e45074039914e 0xcd43a283470eb2 0x216a01cc00d0072))))) (q (q (q (q (w 0x299a01cc0390186 0xe411640c98b56 0x9b417a40398186 0x131c32240c3861e) (w 0xd04322413f8682 0x147c1d3857682d7 0x27ac29141718a3a 0x187433381d30fde)) (q (w 0x68401c86090576 0x1d1453888b68377 0x6544d785cf02f2 0xd1c3ac822d0072) (w 0x8462398737001a 0x18041d0853911e9 0xcbc2d885d30bfe 0xea110c00d05ba))) (q (q (w 0x148426581f110ce 0x26e442485390a3a 0x174c1d084fd1322 0x2592136c8f7031e) (w 0xaec3a281971442 0x160c375866902f2 0x5ac13884bf0996 0x172c2d285f50f76)) (q (w 0x1e04303826d0b32 0x1dd41a3875901be 0x63c23987370686 0x8b4110821105c2) (w 0x3401c82150682 0x180c19a88b48423 0x341a38759045a 0x8b42398737100a)))) (q (q (q (w 0x1eea108c2110072 0x14d44c84221904e 0x22e2116c2110072 0x238c4bb426d92f6) (w 0x164c22788b904da 0x5e415d874504d2 0x140426986c10cd2 0x37c30484e90ba2)) (q (w 0x11cc39b83470eb2 0x131c3da81a1097e 0x229c01c83430352 0x174a0bcc00d0422) (w 0x15e214fc00d122a 0x9c410081bb080a 0x132c3dd851f02d6 0x13a427b81790f6a))) (q (q (w 0xe410a822d053e 0x1d6406f83410f02 0x3410888a7068e 0x9b20bcc4730e6e) (w 0xd1c2ba81bb86c2 0x6ec23d422d801a 0x173c2e5822d0a6e 0x11cc108836502f2)) (q (w 0x5e601c800d068e 0x7820ddc03b1291 0x1d5422e88310cda 0x34520856b0c06) (w 0x5e4428885b0a66 0x84600683470072 0x1a6410e894b07e1 0x182437586e9108a)))))) (q (q (q (q (q (w 0xb5446a84090456 0x84427c85b50f3e 0x6544ef860308ba 0x1d5429981e104ae) (w 0x3401c8a410ad6 0x8b60bc885b10a2 0xd0c3ba8607044d 0x277c3dd87550b32)) (q (w 0x15ac0f08257032a 0x2144299800d1482 0x8b40bc885b0072 0x89c25f8170844f) (w 0x16d4204879f05aa 0x277c10884f911aa 0x8ac12b845d032a 0x15ac30181e10eaa))) (q (q (w 0x2144299800d1482 0x5c60bc885b0072 0x8540f0825702d5 0x214442d8533001a) (w 0x2a8a108c03902f2 0x85400682110642 0x5e4428885b0072 0xbdc4a5844a8423)) (q (w 0x127450a87a9023a 0xc1447587810c0e 0x1aac360863304ba 0x249c27484d30d7e) (w 0x216c01c8533123a 0x18241a187750342 0x5c43da8211097e 0x5e442883350e8a)))) (q (q (q (w 0x2914290411d801a 0x1c9c3cf80b700e2 0x22b42d487ed113e 0x134c3608845023a) (w 0x72c49389c909d2 0x14cc304891d04ba 0x68442d803910a2 0xd0c0bc87750f6a)) (q (w 0x84426584bf001a 0x277c43540b782e2 0x84426580b703c2 0x216c428853302e2) (w 0x1c5c006803902f2 0x19443dd400d801a 0x15a41ad87388073 0x143c36c84f10816))) (q (q (w 0x14b42e040b7801a 0x341ae82d105a6 0x5c6345823f023b 0x15a20bcc34b0ecd) (w 0x72e006854f04c6 0x846104820710ed 0x48e09183ab0909 0x8564b685ad1245)) (q (w 0x1c7a113c07b126d 0x8642a3407180e2 0x8b6006855f04e2 0x206a11fc8530f75) (w 0x10f43dd4263898e 0x9e613c87ba84db 0x1eea13fc27f0f75 0x16ac3dd429f8b4e))))) (q (q (q (q (w 0xb462c887ba8543 0x1eea169c5930f75 0x15fc2dc42d5898e 0xbe640887ba85ef) (w 0x1eea190c57f0999 0x16243dd43558b1a 0xd76006835c86d7 0x1112144c57f0511)) (q (w 0x16943dd43818afe 0xeae2d487ba873b 0x17121e9c00d0b85 0x10d43dd43f1801a) (w 0x101622087ba87eb 0x1592205c00d0be5 0x342f74417801a 0xa2e2bf828a8843))) (q (q (w 0x1a52143c57f050d 0x23a43dd44258afe 0x10d62bf84ca8867 0x12ea21cc57f1165) (w 0x25b43dd443d801a 0x11162bf88348883 0x143a229c7e50f75 0x342c2445d801a)) (q (w 0x12e600686128933 0x190a25dc00d0c69 0x3433a44c7801a 0x133600686808997) (w 0x1eea26ac00d0d1d 0x25bc3dd44dd9156 0x13c62bf896889cf 0x1eea27bc57f13a1)))) (q (q (q (w 0x25c43dd44f993ea 0x140e4e987ba8a03 0x1eea244c4890f75 0x15fc24541a98352) (w 0x143e00686a28917 0x1eea288c00d0d49 0x231c3dd45178d8a 0x14762bf85b68a33)) (q (w 0x1eea28fc57f0b75 0x34382425184a2 0x39e07387ba8a47 0x171a296c00d120d) (w 0x253c3dd4537801a 0x151e4a387ba8a8b 0x1eea23bc00d08ed 0x341d9454b93ee))) (q (q (w 0x158600687108767 0x1c522b2c00d0e25 0x3438e4569801a 0x15de49187ba8ad7) (w 0x1ce22c2c57f0c9d 0x15fc5484587801a 0x162e41c87ba8b13 0x1f622c6c57f1201)) (q (w 0x15fc55045918afe 0x165e2bf875e8b27 0x1eea2d2c7c10f75 0x3432b403b8076) (w 0x16a634887ba8b4f 0x1eea29dc53b0f75 0x3413d44bd897a 0x34161427b8f76)))))))) (q (q (q (q (q (q (q (w 0x6fe00681be8587 0x1eea2afc00d0abd 0x342b345ab8c1e 0xf2e1e587ba8acf) (w 0x23322d6c00d0f89 0x3417845b18afe 0x15fc4e642f18f76 0xbf600682fc8b67)) (q (w 0x1eea2dac77f0f75 0x3437b45b78df6 0x16ee006878a8b73 0x1eea2e0c00d0e65) (w 0x3d43dd43c5878a 0xa0e14187ba81eb 0x1eea2e1c67b0f75 0x16543dd45c59016))) (q (q (w 0x171e00685cc8b2b 0x1eea2e6c00d10bd 0x20ec3dd42d785ae 0x174643287ba8b9f) (w 0xaca2f7c5f90f75 0x15fc25342b3801a 0x15fe2c787ba894f 0x1eea2c7c8590f75)) (q (w 0x341cf45f3917a 0x11f6006847c873f 0x23922fac00d1181 0x3426245f7801a) (w 0x13164ef87ba801b 0x1eea064c0c90f75 0x6ec3dd413f827e 0xa5614a87ba8377)))) (q (q (q (w 0x1eea10ac2150f75 0x1cbc390426384c6 0x11841d180208bf3 0x178a23cca8108f2) (w 0x91c0ca45e38982 0x13044ee424b8496 0x155c3b34607899a 0x2e40a6815e8c13)) (q (w 0x1e0c36987708c1f 0x9c421e46138f0a 0x188e13885ba8c3b 0x2a231ac36d14f5) (w 0x314169463f821e 0x191e103833c8c87 0x159a151c2a305cd 0xb4a173c5290752))) (q (q (w 0xee4479456784d2 0x19463f681d88c9f 0x12d42be825903b1 0x14fc42483a10736) (w 0x19443d744b58956 0x12d4301819d0666 0x266225ac53f09ba 0x13fc0ec841d883a)) (q (w 0x1614255853f1092 0x172c48744dd896a 0x19442be465389ba 0x243c10385af0ca6) (w 0x14fc26e8603033a 0xd7226ec4b50b0a 0x1d9c3b782c911ae 0x18cc17986690cfe))))) (q (q (q (q (w 0x1d622d7c5dd04e2 0x15ac15b816506a6 0x19a426e851d060a 0x1d8215bc4b50972) (w 0xadc164873d0232 0x15ac31982f30b5e 0xca418282b10972 0x177426e851d0672)) (q (w 0x1bba15bc4b504e2 0x137428e83390b0a 0x16641f84651896a 0x1f1c50a82c9121e) (w 0x19442d786090dfa 0x13a41948305056e 0x1474103853f0aea 0x1d9a15bc4b509ba))) (q (q (w 0xadc3ca85370dde 0xce4182858504e2 0x1e0425a84dd0a3a 0x12d426e851d0652) (w 0xade25a84dd094e 0x612253c06b0ac9 0x764502841b0fce 0x106e19983390a7e)) (q (w 0xeac44f868d11f9 0x180c2ff803b0b86 0xadc20d853f0a3a 0x2ac01686ae8757) (w 0x96403c8057014e 0x14dc3d640578a7e 0x10d4138856b1546 0x12e431987810376)))) (q (q (q (w 0xd4c3cf87670aba 0xadc29f81d90676 0xce413b830506ca 0xeac194845f040e) (w 0xeac1b2833902fa 0x84c03187e684ef 0xd4c02b834d03ee 0x9640f0818502fa)) (q (w 0xeac1b2827703b2 0x13fc20e40578a7e 0x18c4b2819c80c7 0x12bc23a40638a7e) (w 0x18c3c884b7033a 0x15e1d5836500ae 0x632031c06d0ac9 0x6e40cf878f14ba))) (q (q (w 0x155c10e88930472 0x1bc43d4419d83ba 0x7863f381808373 0x9643bd41f7895e) (w 0x9de13085de8427 0x22e215bc17d1116 0x7dc15b427784ee 0x7dc238827683ef)) (q (w 0xadc25784ad06e6 0x5be1ca816e83ef 0x8b62a8822d0b59 0x1ee409283450ece) (w 0x6043d485890f02 0xd040b184ab03ee 0x6041a1877501be 0x7de39b81630c42)))))) (q (q (q (q (q (w 0x240a13bc3a30151 0x157421e41f783ee 0xd4c325876701b6 0x207c1c08918856f) (w 0xd961ac88d68653 0x12e433486330586 0xe6c3b3806b0ed2 0x2c4095835302ee)) (q (w 0x9c415b881f0652 0x1dd215bc5d5058e 0x1e7c15b832986a2 0xdcc1a687f30f02) (w 0x60439b8791096e 0x12b425584af03ee 0x1ed20fbc1f7030a 0x153c2a6879f106e))) (q (q (w 0x66411b821e856f 0x15440b48a130c4a 0xc3c0ed822d046f 0x15ac2af88450626) (w 0xd143b385510972 0x1ee42c487810232 0xc3e1a083430eea 0xa4c18d81fb0439)) (q (w 0x6dc2c141fb85de 0xbcc29b81d50986 0x189c359867903f6 0x59c08f81a1033e) (w 0x8b421e82bb0242 0x18cc334884504e2 0x154425d887d0972 0xff42c1411f8bc2)))) (q (q (q (w 0x1acc149829707f2 0x7540ed8627046e 0x5942dd856b0abe 0x21f408f80e301c2) (w 0x12e425d88450cd2 0x47e13885e10aa2 0xc3c39f87490e2e 0xd0c3ba83570bd2)) (q (w 0x30407341218682 0x30624484470b4a 0xa1a0b3c5990acd 0xa408a41b7853a) (w 0x12e433f835c8053 0xc643a0879a83f7 0x5ae1a2816a850f 0x18a149c22b0ac9))) (q (q (w 0x3ec4074063847a 0xdbc401817e81f7 0x1f4400840085e7 0x10c026815a861f) (w 0xa1c18c877c8627 0x1d740b682ac850f 0x21bc08d848282db 0xab6255888a8237)) (q (w 0x1cc2189c31302f9 0xc6638f872b001a 0xedc0218a9f06e5 0x10e400807d061e) (w 0x7d447f89fd0509 0x119423687fc861f 0xf0409b849a8637 0xaec138878086bb))))) (q (q (q (q (w 0x18b43da87750342 0x17bc1b7c5d50976 0x295c18f88370fa6 0x1d9c1a1815902b6) (w 0xd7602e83b706ba 0xbcc1ae80450635 0x41c23987e708da 0x36c231834508ca)) (q (w 0xbce1a1800301fa 0xcd44e2890905a5 0xc6e1a1803b028e 0xf7412d8977028d) (w 0x17453880a9014e 0xd7609a8137008a 0xfa419a83310a85 0x13443de4395828e))) (q (q (w 0x12744b287350cee 0x132c3558525072a 0x1754211871b086a 0x17ec19089ba872b) (w 0x1d421d5c04b07c6 0x28ec111856b0b5a 0xeac0a383050e2e 0xc6c3ba85d5072a)) (q (w 0x13408b805d0686 0xd7409a804b026e 0x1f9c238846d08e6 0x8740b687a88637) (w 0x12e40e98631108a 0x28ec11180510996 0x26e41a28767012a 0xcd4416815b08e2)))) (q (q (q (w 0x1740ac831f10c6 0xcc40ca8aaf0fce 0xc6c0ac8a57065a 0x43408587e700ba) (w 0x36c2328463020e 0xbcc1a1800301fa 0x5b61c0803a821b 0x57a18dc8450971)) (q (w 0x20b21aec05d14ea 0x1f521cac1f50d6e 0x14205ac0b5042e 0xeae35b83bb03e6) (w 0x16b421e82710ea1 0x4140a3803b0baa 0x1f9a1dbc0db0582 0xcd44938a5b0a6a))) (q (q (w 0xff616f825d06ce 0x74c3ba85a70f69 0x14d41de83950a42 0x4dc1d543958da2) (w 0x1ab4264851906de 0xddc04a8223072a 0x73c51a87e700ba 0xcd423983fd09f6)) (q (w 0x9741a0828506ce 0xd0c0c8818f05be 0xea04ac3450ece 0x5640b08425026e) (w 0x11c4285805d038a 0x15b423284730fce 0x58212ec0d30006 0x34c3f3880900ba))))))) (q (q (q (q (q (q (w 0x95c0ca825d08e2 0x27fc1a283431512 0x24441db877484bb 0x12c053822310ea) (w 0x45c022804d026e 0x95c1a0805b02b2 0x97408281091416 0xd143b3809513fe)) (q (w 0xc07e82f3021a 0x187202dc0db0686 0x12a40b640958b12 0x95c2a040fd86e2) (w 0x42608c856a820b 0x20dc2bc83d90fcd 0x1dac099815c821b 0xe1c4d4817e82db))) (q (q (w 0x140430a417f877e 0x26344c8425785aa 0x23dc41b425d873a 0x139c1ef81e685e7) (w 0x172c0d441e785aa 0x64413c895e8353 0x694142436f85aa 0xb542d5836f040a)) (q (w 0x8161a882d8834b 0x21ea16cc3bf0865 0x24b43da436f8832 0x1ee42a7854d0f3e) (w 0x12c422888fa872b 0xeae16a8518873b 0x50c02688b111fd 0x11a4062838d0012)))) (q (q (q (w 0x7d413680e71232 0x24c42e843b78d2e 0x15742c343fd85aa 0x100631e87bd0f3e) (w 0x41629a8105027d 0x4141d889970af1 0x13e429a84e70492 0x9b40d482d505ca)) (q (w 0x11a40d58011034e 0x174454284530c16 0x10ec0a485c50a06 0x652008c2d5071a) (w 0x20840f186450346 0x9340f1410589b6 0x73408a413f86da 0x16ac09f8195039e))) (q (q (w 0x11a413f80bb020a 0x1014141858b02f6 0xef40dd80090c6a 0x14e427383d5076a) (w 0xff42e8836d05ca 0x1102082c01105aa 0x4fe16a84050a02 0x52614287f50349)) (q (w 0x52428c8191072d 0xdb417283d903da 0x4fc00482d50ba2 0x241ec8a7f0022) (w 0x4fc2e882d50a6a 0xcf43d541498022 0x24243d541a38686 0xd440d1827905a2))))) (q (q (q (q (w 0x1042da81490686 0x7bc27383df136a 0x24025804f03d2 0xb941b88011027e) (w 0x652020c2d50ba2 0x13e16a89450a8e 0x13c0e2846104a1 0x1c0f681e903de)) (q (w 0xb542e882e50022 0x1d8a027c1050082 0x9fc11481ad031e 0x162c2bf817b0b56) (w 0x13c00484050506 0x174417280110082 0x302020c10505aa 0xa842bb404f8992))) (q (q (w 0x119c0bd4105842a 0x4fe02082d508a6 0xec25983dd00b1 0x5ee40089be8293) (w 0x4400d838d0c15 0x1fdc1ee884c8023 0x111c01c84c9103a 0x6e06380c5017e)) (q (w 0x203205fc55d02f1 0x3a447d41798636 0xb0c1ad83648347 0x5dc1a9806b0ece) (w 0x6a60428176834b 0x1faa0ddc0f30081 0x59c21e41c5880a 0x1c02d41678932)))) (q (q (q (w 0x73e2aa883280b7 0x8420f1c5530c0d 0x15543e641e98326 0x8461f5866a83db) (w 0x1d341bf839b07fd 0x1f425042158782 0x854102422980d6 0x4dc09e80f8840b)) (q (w 0x22e04583c1030e 0x1c6207cc3c1030d 0xc820c3c72d0632 0xc17981890d6e) (w 0x85604582050782 0x1dac40a827d0451 0x249425c8845092e 0x162410a84350f1a))) (q (q (w 0x22e44458341094a 0x1d9c003800301f6 0x22401e807d0116 0x8141e0843301f2) (w 0x1d7405a806e81f3 0x2494044807d0452 0x1f64f9888a80df 0x17cc142819310e6)) (q (w 0x10d433785a90946 0x1c2b78521109a 0x4dc02582050782 0x3e409e8143008a) (w 0x4f409b807c8113 0xdec287407d81f2 0x184c0d0862909da 0x13d431187870f06)))))) (q (q (q (q (q (w 0x299431180c0816b 0x13243a7875b0ea2 0x50c044804e842b 0xaea027c20501f2) (w 0x1d40d080b504e6 0x8b42d687830f0a 0x12ec35d84b90cd2 0x8da03ac92509ea)) (q (w 0x1e143a382310186 0x38c0b480b5037e 0x18cc35d807501c2 0x13d425c84bb108a) (w 0x8543ba87b9009e 0xfac044892500fa 0x22c3b38205006a 0x4f40a18137022e))) (q (q (w 0x3e402288ed01f2 0x9b424a40358782 0x13e01283b0808b 0x89203ac5d508b9) (w 0x1f6208853510ce 0x272a044c8f71381 0x157438b408b875a 0x542c08066816b)) (q (w 0x191426c81571382 0x19a00ac5710ada 0x34c20884151012 0x91c122880e80cf) (w 0x10fc09988de8187 0x21ec53c80ae81c3 0x3e4235880081f3 0xfe408082ba81f3)))) (q (q (q (w 0x4f6334810184e2 0xea04ac2eb0129 0x50e2358877113a 0x211418881db046d) (w 0x8b425c856b0abe 0x1dd41ab8551023e 0xc542b541578686 0xd5c2a8811f02ae)) (q (w 0x29c20abc3430eea 0xb4a0b4c34305d2 0x2102102c2a70536 0xbd42b481d503b6) (w 0xae210ac4b90c66 0x110c0a3422584fa 0x10a4202826d0f52 0x25426582050d56))) (q (q (w 0x1e043ac886d03ea 0x8920fac29b054a 0xb44334822585aa 0x622114c0950972) (w 0xcec1c384190a36 0x1e7c3dc87b506de 0x1d9c2ae85510ab6 0x81413685e6845b)) (q (w 0x7d411680950452 0xcb41b382a70536 0x1ef40b482cf032a 0x1d6406f87670686) (w 0x5a61a087810e6e 0x2400780e1147d 0x21dc2eb817b1002 0x11ac02f853b0286))))) (q (q (q (q (w 0xb741af8095032a 0x1cdc3ac80df0582 0x8b40b483410f02 0x29c44bb400f8686) (w 0x3e40a140e186ce 0x654436805f012a 0xb0416e835f001e 0xd043c0816901c2)) (q (w 0xd1c3ac80df068a 0x3e1a187750e6e 0x8740fe82ed0251 0x1f4428a83250116) (w 0x137c1fd84bf0f3e 0x22fc15c827d033e 0x18c442286690c66 0x170426584b9099a))) (q (q (w 0xd043c08a9303ba 0x1cdc3ac80df0686 0xb8443687670f6e 0x6d416081cd0382) (w 0x14641b484c88117 0x170400682690f72 0x1edc0c887590686 0x343dc40e18f7e)) (q (w 0x1d641a1877510f2 0x38207cc7bf0f6e 0xcd407c85c104e2 0x29f41b387811526) (w 0xd0c3ba886d0116 0x3c1a28767068e 0x19a411285188117 0x12e4167826904e2)))) (q (q (q (w 0x37c1a187bd0b82 0x1cc0c640e18eb2 0x10842b1852f0aca 0x11ec2e987b90b32) (w 0x1082039c7bf09d2 0x5ac16885270b32 0x9f403984d281f3 0x3e425f82d50f6a)) (q (w 0x117425d87030d76 0x4fa039c7bf0686 0x9ac03940f989fa 0x63c134827104de) (w 0x250c25c4073836a 0x16c0c1412984fa 0x147c008804101f2 0x1d9c07080730252))) (q (q (w 0xd1c3ac80df068a 0x6441a187750e6e 0x8b41b38335060a 0xd9c3c083350e12) (w 0x3c1a2834314fa 0xfec3da40738116 0x3862ae855b0f3e 0x12ac2d48a9b0181)) (q (w 0x12e438485e7066a 0x16ac13e82b90cd2 0x3841a182eb012a 0x7340e085a10183) (w 0x3c04580730582 0xd0c3ba875901be 0xd143b383470e6e 0x19a454984b8801f))))))))) (q (q (q (q (q (q (q (q (w 0x9d40d782b90182 0x1ee42a8834304fa 0x1efa039c7810ece 0x2a4c064800d801a) (w 0x1cc008808b8f6e 0x1ee42a88781012a 0x201c40640c18ece 0x19dc3e887b7082e)) (q (w 0x14243df85d70022 0x1514235846f09d2 0x25406086610796 0x1ee42a887590456) (w 0x654196876704c2 0x3063c0825504b6 0x1ee43db842d0019 0x280c0ea86248193))) (q (q (w 0x47c138815708ee 0x15441a1877506ae 0xf2c0088a6881f3 0x1ef422f80c901f2) (w 0x2c06082cf0596 0x1d6406f87b9029e 0x1e040ca832d051a 0x98412d82550682)) (q (w 0xd1c1a28767001e 0x461a187750e6e 0x3061e5826314d1 0x3e425c819f0279) (w 0x1ef422f80c90182 0xd0c3ba82cf0596 0x15441a387590e6e 0xa341a287670f72)))) (q (q (q (w 0x343db40c98f02 0x117c16e80c10a8a 0xcb43b387b90eb2 0x22c3dc400d8f02) (w 0x119c305408b8f02 0x1cc04581050082 0x6b40648095001a 0xcb41a087810022)) (q (w 0x1ee40ca80df0aa2 0x98412d82550eb2 0xd0c3ba814f001e 0xd143b383470e6e) (w 0xd1c45c83470d3e 0x3e02d8008801b 0x1ae452a401181de 0x1d64381869b0842))) (q (q (w 0x1efc22e84cb0b36 0x21fc3b385fb1476 0x11a4004837500f6 0xf540ef85b30b1a) (w 0x2bc204841307be 0x1f9c0308377014e 0x16243de802b08e2 0x284c2d6405b88e6)) (q (w 0x1904091812500e7 0x62c3c0879f0f52 0x10a43ac84cb0d56 0x20b416882d3052a) (w 0x77c035805b0f66 0x29c20983d50fda 0x1f2423984710fce 0x54406a80d902aa))))) (q (q (q (q (w 0x6c41428011022a 0xb7c32d8305066a 0x64412d86850056 0x53c04d80ff06ae) (w 0x16e1a18775001a 0x27fa045c05f13d9 0x16c0ca409b80b6 0x3404d836705b6)) (q (w 0x1b2c3b5808a8193 0x26c1b3800d0192 0x17c3d8860e8117 0xbfa04dc007032a) (w 0x51c3f3811311ee 0xd9c16d809b0222 0x27fc045805b001a 0x1c1a045c34100b6))) (q (q (w 0x138401d409b81de 0x12bc06282af0b62 0x1f9c0b680b902b2 0x28405180a508e6) (w 0x28606981b1005a 0x28e47b88ef0075 0x28c14585b1055d 0x11cc238813712ca)) (q (w 0x2402a815902c2 0xb6c069809b0142 0x341a081950686 0x27fc045825500b6) (w 0x8b43db405b80b6 0x176c3b385f70a46 0x9c420282d28117 0xc5c2de808b04d2)))) (q (q (q (w 0x1842050c1190bd2 0x28e3f381131136 0x1dd423680a10f7e 0x9541b382e30686) (w 0xd043c08345001a 0xd9c051800c8143 0x8b443640a384aa 0x51440b82d2814b)) (q (w 0x29413d87a904da 0x1efc18b808b04e2 0x46405082bd0146 0x1dd41a283410f02) (w 0x9541b382e30686 0x3402d8685032a 0x2862cc84988117 0x1ea2051c27105f9))) (q (q (w 0x1d12064c26d0236 0x22e3ac805b0116 0x1d641a08121067d 0x1f9a06fc05b0116) (w 0xd0407cc33f10ba 0x340ca825b01be 0x42206fc08b00b6 0x1dd43a287810dda)) (q (w 0x2d42b541098686 0x1d143c0879f0232 0x1dd43ac83050676 0x83c18e82550686) (w 0x2d604580df00b6 0x15ac089c5510e2d 0x1d143dc87810232 0x1dd406f831d016a)))))) (q (q (q (q (q (w 0x22c182805b0686 0xc03440b58eb2 0x14140e8842b0366 0x14e416a816a80d3) (w 0x46e2e387b681bf 0x1f9c03480df1526 0xcfc015847308e2 0x4641828343032a)) (q (w 0x15443ac87450f02 0x16c05a83450ece 0x1ee41b0835f001a 0xe9c2d440698116) (w 0x2284464849d10de 0x1ee43a287b70c76 0x26443ee40df8f7e 0x1fbc3d484d30772))) (q (q (w 0x1ed413e870b04f6 0x21c42a4823f097e 0x80c10787bf01be 0x1d9c2a880690666) (w 0x1ee43c08119068a 0xc1402d83430e8a 0xd0405a87590116 0x15e423687ec80d3)) (q (w 0x1a4130808b041e 0x9841a080f9001a 0x16c006808b00d2 0x1c0c488845c80d3) (w 0x18bc205810d05aa 0x1fb42bc857b0a4e 0x9b41fa886f105a 0x22e23982d105a6)))) (q (q (q (w 0x43441281090eb1 0x1fb42bc857b0c5e 0x1d9c3df84730116 0xc14155829d068a) (w 0xd9c197805b0322 0x1a400682db04c2 0x1ea2045c00d08da 0x15ac17882d304da)) (q (w 0x1d143c08119098e 0xc141a187750eb2 0xa741a280a50f7e 0xd0c1b3832f0556) (w 0x3403482db00b6 0x2d621480c8814b 0x16dc26283e30fcd 0x3419780c98242))) (q (q (w 0x220c00d800881f3 0xd41df82d9020a 0x1ea405a806b0fa2 0x9ec3558845043e) (w 0x30426584b90b9a 0x1efc18b856b01be 0x1d143c0811901f2 0x1a40c883430eea)) (q (w 0x22c3dc85510456 0x294127876700b6 0x22c064401b8eb2 0x1c240068069065e) (w 0x16da02dc05b0036 0x16c2cb875712fa 0x34034801b0e12 0x16e13e83b28037))))) (q (q (q (q (w 0x16da00dc3410035 0x162438485e7055a 0x1894501807280d3 0x76c0ea8199033e) (w 0x12e4422821d043e 0x1f9c03389c080e7 0x21b43cf8387002a 0x15943da80730aba)) (q (w 0x1e04393806d00d2 0xa341a187750eb2 0xd043b3822b01a6 0xd9c0c9819104ce) (w 0x6c44582db065a 0x65200ac345001a 0xa60778a0b0052 0x222c00680e9001d))) (q (q (w 0xd04523400f8036 0x4540e4836680cf 0x1943f3406985be 0x3c034819500cb) (w 0x340ae816100ce 0x22e00a801b1116 0x18dc04e823d0f71 0x2444111861f08ba)) (q (w 0x15f42908403030e 0x14c45183e107ce 0x3842b5878080a7 0x45c06380c505a6) (w 0x1f9c3d9805302b6 0x2440e181c908e6 0x1dd400389ff03e2 0xc141a287670686)))) (q (q (q (w 0x8c18f8335105a 0x22c1988029074a 0x3400a801b1116 0x1b407185ac8047) (w 0x1d643c08727042a 0x56c08b80e100a7 0x6d40e187e700ba 0xe94011800913fe)) (q (w 0xd143b383430eea 0xc7c19a882d060a 0x222c04583310052 0x8e00680150036) (w 0x3c011835f0229 0x3404583310052 0x8e00a801b1116 0x26c202ec82b1115))) (q (q (w 0xbc02e815b1146 0x3c1af8895022a 0x222c00683310052 0xbe01180150036) (w 0x58402e80650051 0x34011802f02ba 0x8e00a801b1116 0x6c44583890019)) (q (w 0x22bc3df402f8046 0x19624e803b00bb 0x244290806f037d 0xe2c179806b0fbe) (w 0x12e4381884500ca 0x21a43de80e108ba 0x26e43b3882d07c6 0x29f42c0830508e6))))))) (q (q (q (q (q (q (w 0x1a40e181c9068a 0x11c4018896505be 0x222c0068343074a 0x3c01780230036) (w 0xe2c47780908063 0x11c44dc88f7068a 0x8c3f383e502b2 0xc408a835f1116)) (q (w 0x196006801b001e 0x6b407084870f7d 0x19401d83450ece 0xb7c160802f0afa) (w 0xf8c238896511ee 0x1f9c1a182e30f7a 0xc408a888b0046 0x196006801b001e))) (q (q (w 0xb7c03285790ffd 0xf8c47b811505c6 0x3400780310fce 0xc408a83630046) (w 0x562018c00d001e 0xcc4017820900ce 0x6c44580150052 0x121a032c00d0062)) (q (w 0x108c01d8857056e 0x1f9a033c7b90006 0xb04033406983ae 0x25943df802f00d2) (w 0xb8c3de802308e2 0xa4198806506ce 0x3444580150062 0x28f42dc40678036)))) (q (q (q (w 0xec2ea859b00ce 0xb0417187bd00d2 0x25943df806506ce 0xc401484710662) (w 0x34011849d005e 0x8e00a801b1116 0x197a014c11106cd 0x1e7c3da889f070e)) (q (w 0xbe3b3855d0ab6 0x5941f8822911b9 0x1dd422e80530dea 0x22018c7810eb2) (w 0x1ed4020817f0b22 0x156c436802f0f3e 0xd9c18280310aba 0x6540da82df0022))) (q (q (w 0xd0414283450ece 0x16f4067834310d6 0x222c006802301aa 0x4600a85bf0036) (w 0x8c00883310051 0x6c445801510d6 0x14a008c5e9001a 0x18cc11a883f0f4a)) (q (w 0x1b43c084b900e6 0x1ed2014c7590e4e 0x156c436879f04ae 0x1d9c014802f8aba) (w 0xbe01787668053 0x67c2f58a030429 0xeac3db8893012e 0x17a42df84cf0c56))))) (q (q (q (q (w 0x22fc25c88450b36 0xc62cf8625099a 0x169c15c81db1425 0x189401887b504fa) (w 0x1cc3348235045e 0x1e04036802f0972 0x166c2cf87590e4e 0xa141a287670022)) (q (w 0xd0c3ba80cf0682 0x6c445800d0046 0x85c15d4011802a 0x1cc23b866902ca) (w 0x17a438484b900a6 0x1d64393806d0f02 0x1ed444f810c8063 0xc42ae855b0f3e))) (q (q (w 0x3643c0802904e2 0xb341628367060a 0x16f438480110582 0x8c06780d50bd2) (w 0x21ac1a287670682 0x3400d888b002a 0x461a187750b7e 0xcd402b8a0906cd)) (q (w 0x21ac44583430eea 0x4423987bc8053 0x3400a80290f7e 0x11cc00640118036) (w 0x34077800e802b 0x167c1888298801b 0x1cc25d82c504d6 0x1d643dc87810aa2)))) (q (q (q (w 0x1dd43ac872700da 0x2a3c2f487090686 0xd041a287670f7a 0x8c0668011002a) (w 0x47c3c0400f8036 0x1dd41ab80410682 0x34445814f0686 0x1d9c00887b90eb2)) (q (w 0x8e00d800f068a 0x1edc54981790f01 0x1d9c3e7806d0053 0x11a2018c727068a) (w 0x18342f3837504da 0x8f403181a1023e 0x340a7835700da 0x1f743da87810e4e))) (q (q (w 0x1d6408980310046 0x1dd4445800f0682 0x443dc801b0686 0x190a006c717002a) (w 0xd1c006400f880a 0x7e4326837c801b 0x12640fd8391052e 0x87416481990b0e)) (q (w 0x21141f98791043e 0x15942f684b90d36 0x462ae806b0016 0x8cc1ac82150e3d) (w 0x14d40df40158472 0x102430f84e50ae6 0x542c3801109d2 0x1ac00587910592)))))) (q (q (q (q (q (w 0x12e44228019002e 0x1dd43cf855d0bce 0x13a453640118f7a 0xb240fd858705de) (w 0x1ac2b2821d0f22 0x12e44228019002e 0x161c27488188037 0x8ac12187910592)) (q (w 0x1ef42f380110036 0x343cf855d0eea 0x121c2bc87788023 0x1efc06986470422) (w 0x13c40ad815f0d36 0xf641ed87fb0bda 0x39c4d88589074e 0x1ef42ae80fd0022))) (q (q (w 0x233c236879f03b2 0x5cc1a686cb0fce 0x1fc046847306a2 0x3dc002800d00d6) (w 0x11a2008c3530ece 0x7ec3cc401b8b66 0x1804121861f060a 0x16643df896509ee)) (q (w 0x1ef431e8499090e 0x6c1c684730fce 0xd44002845d0db2 0x27e43cf855d0d96) (w 0x4bc2f383530ece 0x441a6817703b2 0xa12011c00d01ee 0x1262018c2bd1492)))) (q (q (q (w 0x11cc2cc87bd0c7a 0x343cf855d05a6 0x14009803108c2 0xc600685e703b2) (w 0x49c29a822b037d 0x102430f88fd0af6 0x157425c884506e6 0x14c09383f280a7)) (q (w 0x1a6c31e858709d2 0x179c3cf855d0bda 0x77403840538f7a 0x65c00a83b3043e) (w 0x104272808f0f6e 0x18f42c384e900a6 0x11a421487750016 0x12e442285ed0d56))) (q (q (w 0x1ef43cf855d0bce 0x49c10f4053801a 0x161c27484e5032e 0x10404782c9002a) (w 0x17b435584690852 0x15742f384b9108a 0x238202bc00d0f3e 0x1e3c04784850a6a)) (q (w 0x169c121801503a6 0x15742f686ab0aca 0x1c941f68484802b 0x14c02b87b5002a) (w 0x10a43de85ed0d56 0xdcc018846908e6 0x4bc2f3802308da 0x343cf81d90aba))))) (q (q (q (q (w 0x1dd41a987670016 0x5dc08b834d06a2 0x3dc00889f90d96 0x431c80e4802b) (w 0x68422a82b90166 0x113401b863d0ece 0x19a4422800d0aca 0x1d9c51a87750972)) (q (w 0x2b41f080a68003 0x2c00087b48047 0xc3a000c0230456 0xc1ef83dd154e) (w 0x16a446c4031800a 0xc4054806107ca 0xec401180010b12 0x3fc0b184730fce))) (q (q (w 0x5dc1a6835106a6 0x444fc8015004a 0x1041db400181ee 0x86a01bc5890063) (w 0x7ec14780b309e6 0x204c2c38a6b0572 0x1dbc3f6808f0592 0x2a435588450cd2)) (q (w 0x1842f684b90766 0xb5c020814b1222 0x2c0028003001a 0x5dc08b83530ece) (w 0xd443ba847308da 0x840cb84690852 0x94011822b071a 0x1f9c01b89f9002a)))) (q (q (q (w 0x3dc008834d0002 0xc1445d82868017 0x1574138856b05fa 0x122c097879f0f02) (w 0x10a401b800b0036 0x27e4000838d08d2 0x5dc3ba834d022e 0xd4c3b3801106a2)) (q (w 0x607b8005001a 0x340bb812f0309 0x4603f86488017 0x6c000800d0016) (w 0x2e00280f7071a 0x1e3c3ca840f0f41 0x213c3be87210f2e 0x131a00ac24300d6))) (q (q (w 0x1ea44aa848510aa 0x1d9c029c7b71222 0x45c1a9817313f2 0x11a413680410852) (w 0x2e00580f7071a 0x34005801102ed 0xfda005c00101ee 0x3dc00580310bc2)) (q (w 0x3400080108017 0x1e0431187b68023 0xd341a887750bba 0xd4c3b38177022e) (w 0x192202bc0f70022 0xf22031c001001a 0x4bc00d88db08b6 0x15c0a08063030a)))))))) (q (q (q (q (q (w 0x5dc1a9834d13f2 0xc00684350022 0x2c00080f7000a 0x10a424287a88023) (w 0xf24030868908d2 0x45c00183a711b6 0x4bc2f384cb0d56 0x5dc000800d030a)) (q (w 0x1fc4fc8a35069a 0x2c1a9876701ee 0x132428b85d280af 0x99414f85350ada) (w 0xfa401381e9032a 0x18431a80a90156 0xe8c52581ae804f 0x9c4c8837308f2))) (q (q (w 0xec1a983510016 0x40068185025e 0x15c03f89f902ee 0x3dc0088469089e) (w 0x80c0c98876804f 0xf7c029852103e2 0x1fb41cd841f00c2 0x11a4214844f004e)) (q (w 0x45c1a987670006 0x614097803b0bce 0x5dc000800d069a 0x4407b807f13f2) (w 0xc1408d402780ae 0xe640f888770a42 0x1841ef802303d2 0x6143b3841f06e2)))) (q (q (q (w 0x37416140538f02 0x10f410c82170f26 0x9a426a82b508aa 0x11ac00f845905a6) (w 0x12e4334876707ea 0x2a43f68052803f 0xe1400f837300c2 0xec02b80270026)) (q (w 0x6143c0812f0bce 0x1d9c08b8a350e6e 0xd340bb877513f2 0x3403f835106a6) (w 0x2c00080f70006 0x3400086490022 0x203c02787e68003 0x400685a90302))) (q (q (w 0xc043b5400b8b1e 0x340be800b0023 0xe240be400b8002 0x4e000800d0302) (w 0xfa429386db0f69 0x5c46784e5091e 0x740ca401f8032 0x1ee40a0825f037e)) (q (w 0xc272801f086a 0x1b6400c801701de 0x123c1f4820b08ba 0x157425c8845119e) (w 0x11cc3de80830f3e 0x1d9c09c800b0b12 0x2a4035822b0102 0x1f9c03080af0026))))) (q (w 0x203c0c0802502fa 0x27ba00fc00d0002 0x123c1f4801f0ada 0x2bc2398013119e) (w 0x5f43f380610152 0x344078181004a 0x1f8002 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1302663),(5,14697947250),(6,193),(7,134150821666930),(8,995415927058317469),(9,14832853127),(10,326709956585018352506189132237489018765359),(13,981893580485443699),(14,6752323568832181616776),(15,120410483155079),(17,923334690366144648),(20,8633913956503122206734),(23,100067236003951),(24,127003660345458),(25,6494033120253912924299),(26,14698537099),(27,127006076485755),(28,1035941174060408946),(29,121510666289266),(32,129208119640178),(33,7822351841237635571851),(34,120960977158258),(44,936862535705043083),(45,69519949792183638722732074),(46,14020660469653528346684),(57,2474726336287831790759502898520078),(58,227063781810286),(62,1085496716705767610),(68,1058467422360150214),(73,62265546468405657786728582),(74,4243246565351559192598),(77,828746454008995975),(80,1103448987036139576),(81,36876517660845726235058231),(91,36876702119279263874621505),(92,990895282651816076),(95,12550266959),(97,97318524526750),(107,8117283551094819135627),(115,120406859235442),(117,120406859235475),(122,1053956124540297330),(125,7637816824515427164294),(126,8154411253364453253266),(128,11437499272096353927193),(141,70726661948438740170301466),(142,34714767659307675262984517184031428412861701390384),(160,8670987639222433071242),(163,544759510679549846363074363538),(164,66801195268973291908456562),(179,519971693201983498319590514710),(183,15503794342),(184,284383376665048475754369164771585461576181304925847604),(189,1058462474557333643),(190,12886196380),(192,12886196376),(194,12886179992),(196,8523413689381267292294),(206,27588274447202069835544650205059128736855940538382),(209,995410980061257875),(210,39555389699240286043962859641335295578097326678034),(212,932332544376094865),(216,828748653367812232),(219,851282596369686643),(220,119857236893723),(221,1058472916696588402),(222,31736664204860319722733592),(223,6125867125761287662359525789655054),(226,6567734528705788272754),(229,4501514517922997461040),(231,12322906976431257542670),(236,12886179984),(240,13691781278),(241,4501523527323087593514),(243,623994324020018697369575448690),(246,302090014530807010586197049358),(251,139103053217907),(253,4501500985682296242224),(262,623988277804297955955510034580),(265,8892267487368790024328),(272,1139547609016713330),(275,61057211016662830317445259),(288,1040448076048302222),(289,1080969473349263407),(292,8707921672962785812686),(293,98967926202513),(302,1139547611097432178),(310,14698569842),(315,936859233143603340),(318,126456051392551),(320,209469850992750),(323,1135012671697158205),(324,819754100241612915),(328,7084342444709834227848),(329,6530696897876260675598),(337,9150449855604658192552),(345,2535603291075452371180973009010735),(362,129208120270962),(370,129207784546474),(371,309519165923762285324668370958),(377,127008425763018),(379,1117027411990839411),(380,842271545871089778),(387,995392284404056200),(393,8117481728720279601291),(400,15705333875),(404,1302582),(426,124808731189362),(430,61964384996719718646792331),(437,134705409843314),(443,8892253978219175354504),(444,8117274542246364078220),(448,981901281160478835),(452,121510732996761),(458,131955489423471),(460,1080969475833340078),(462,1135028616763637910),(463,4501487489178407657542),(471,1040445324047597713),(482,1058466319492538482),(486,103915929870504),(489,206716307144808),(503,12322920481182758551622),(505,12322920481182758518798),(512,74961001739456569368444975),(514,14161174642),(515,7637875370761229836430),(517,14020088513050138345532),(518,4612231017211802509372),(528,14020088513050675347516),(529,131955422773392),(531,1035943376841785487),(535,1035943376841785478),(536,4206317070399232958482),(537,120410080493682),(538,15436898419),(540,136355884990579),(546,9335169523761758765171),(549,12765696388745191309338),(558,27716960366),(574,309521584070634994201329623095),(575,916112505551872189364672282651),(576,856711332491913247970353102922),(578,12765696388194831515674),(579,563016481593212984),(582,856691383370994500845236084767),(588,549505682778210360),(595,5276318300864011173935),(604,28992028782),(605,28186722414),(606,8539194059085304921652456417845286),(613,28723593326),(616,4612231017211601191004),(624,121509995208846),(631,120407194820742),(632,1139547061006073971),(643,228711304478830),(647,517972787932479526),(648,4501528034771206946898),(661,16711680158),(662,34760676007487806640799758),(664,9150449853955188408377),(667,481918149437308975),(677,1058472919582457970),(687,36876480744811541320515610),(688,237502230020187),(690,4501469454986541129742),(693,4243246565901516333082),(708,12483256435),(710,119856365101171),(713,69521278336081311319507059),(714,1099002566040248434),(721,6936818031167041331340),(723,4501469454986473979918),(724,120960977551474),(729,119860928594035),(739,36876296263860555367178266),(740,7600923336362504347663),(743,1058472916428152946),(751,16175046832),(753,109412029908202684592807978),(755,14631256187),(760,12765561280206010277919),(762,302090617444014657179289436186),(764,9150449851753615007760),(775,544759510679549846363074297994),(779,8117432186375599456395),(780,91277847448039477437923375),(781,549505682576826424),(783,131955220938833),(785,36876480731300742438445082),(793,3547451),(794,16644677784),(798,136352328237113),(799,7674534667329509376140),(802,8707921672960638042284),(803,9298023808194401697969),(804,12886147216),(805,716158662482206859),(807,8670960626971792859293),(818,116562327077014),(820,3547447),(831,3547457),(833,9335038905077034369178),(835,105561505374267),(841,13825335343),(845,3514703),(852,549505682778234983),(853,3514715),(858,990912328102027403),(861,3449191),(862,11585073225236054728730),(865,24181431311148993462222862),(874,37480832969660159670714408),(875,563012083009585200),(877,13577348635934797389872),(879,13208413754460270772294),(892,3449209),(895,4612231017211601059900),(903,1053962173599563979),(913,15532708012446477598770),(925,1085497268072366249),(933,139100905865373),(946,12214345785),(949,121510733349021),(953,267427390608980068933149515790),(964,8043618172539877081231),(974,8117274542246028517515),(977,1053962173398212751),(979,856730678146176996341057290266),(981,8117432186925355319436),(1000,113260301246479),(1003,941366125936386095),(1006,136354877808745),(1008,1058459725644046478),(1009,932357836364963985),(1011,1671321),(1012,37783396492999086157127754),(1013,7748434236364347834515),(1014,132505379938449),(1016,544756488992145071750031548561),(1017,954876934147530897),(1020,9150666051479267770566),(1021,14228791499),(1024,116562259992721),(1030,11142315338119512449038),(1031,12886196368),(1039,10671546506),(1045,120407060603014),(1046,138553096355963),(1047,3416379),(1051,127007553347786),(1054,39216688545572550453213186462703657100),(1057,131945757810735),(1058,3547439),(1061,3416445),(1073,8080597228530393317516),(1078,15704899695),(1079,138553096110173),(1086,3449203),(1087,792727552393306248),(1091,86321931624589),(1094,9298275992726473170974),(1095,3416435),(1096,129206643695786),(1097,91277958146518317667762190),(1099,9150639008432972570679),(1106,623997044324473749823011897524),(1108,1117024664486985827),(1122,109411771653779054783848495),(1124,32644945066126123295170586),(1125,3416427),(1127,14094033031),(1128,544757696220778661555605741707),(1142,127007486197902),(1144,116562125750471),(1145,990912328102273181),(1147,1810641),(1156,1135043461982617789),(1160,128656685785135),(1161,1139539913039519898),(1164,14094508182),(1165,120410617782426),(1174,127007687565462),(1175,1499182),(1190,94904624852840169098043423),(1192,9150539939143084458167),(1194,119860592730187),(1196,1121528814205984976),(1197,127007687098503),(1198,1139544860908806301),(1202,139103053611165),(1212,115462009725063),(1222,1139544862318362829),(1229,594274090083935937876026572940),(1234,1067467472507117710),(1240,986399382491603098),(1244,14832722120),(1247,1058460275534078091),(1248,1058460275534569670),(1255,127007485812883),(1259,716158662482223246),(1261,114912857890961),(1271,136355549880497),(1277,1058459725644292241),(1295,1139543212648169648),(1309,131955220668463),(1310,995410430440046736),(1311,138553297944777),(1318,7674552679528794251400),(1323,941338644119191692),(1324,936828446481719311),(1362,1085496716705276043),(1365,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2001132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ee43db840d0f7d 0x40be864f0656 0xa2013c305001a 0x97c01386471226) (w 0x57c0698207032a 0x1e7c2ae801f10c6 0x204041822b0ece 0x18405480af00d6)) (q (w 0x2c23987e70f7a 0x203c012817d0026 0x2e00680010302 0x2bc0af81c70799) (w 0x26c15181608027 0x97c0ca80d3003a 0x2bc23980ef0426 0x5f43f38061004a))) (q (q (w 0x760068001101e 0x7c41aa82e50051 0x183c0098207057e 0x140018349029a) (w 0x1574115801700d6 0xe64041879f0ece 0x1840548081015e 0x1952009c80f02fa)) (q (w 0x6843c8821f097a 0x1e0200fc06b09d6 0x82c2a1880d12ba 0x12e41b583e9108a) (w 0xc427187b7079e 0x1dd400f87b50082 0x744f787b90026 0xc467858d01fa)))) (q (q (q (w 0x1ef4077800b000a 0x6400b806b08e6 0x1d9c2ae80af0456 0x2a4041879f0102) (w 0x5f43f38061004a 0x604000800d101e 0x203a005c001001a 0x760008013801a)) (q (w 0x3400e80250301 0x1244416401d8002 0x8ac27581cb0bfa 0xe3423080230f6a) (w 0x23dc00e84090032 0xf7c3fd84730f7a 0x1ee4400879f0fce 0x203c0c0846d0fda))) (q (q (w 0x6600680010016 0x3400089790301 0x961ad8790803f 0x9e275861b0396) (w 0x9c2c4826d1059 0x1e7c23987bd0812 0x11b43f687b91002 0x4005880f0302)) (q (w 0x25540f64029801a 0x5c28684e3097e 0xcf4011818f00d6 0x1edc06985290c8e) (w 0xe040a6804102b6 0xe6c0be801d0812 0x20043cf83e108e6 0x203c23687ed0f72))))) (q (q (q (q (w 0x1ed401b80030f7e 0x23dc1ef85fd0052 0x6400f80050016 0x40c080ef0fce) (w 0x22a42884017801a 0xdc00b85a90b36 0x17f43df80290f6a 0x3bc00c801f0852)) (q (w 0x1fec23987bd11ee 0x1ee42a787e707be 0x11b4400879f0fda 0x34005880f0302) (w 0x1bd41e940178002 0x69c27184e908ba 0x11cc3de80ef006e 0x1e7c3f687b90a9e))) (q (q (w 0x203c0c0846d1002 0xdac000800d0016 0x1aa43da838d08d2 0xce42d481950bce) (w 0x1664155890905ee 0x23dc077817d002e 0x1ee43fd84730f7a 0x203c0c0846d0fda)) (q (w 0x5e00680010016 0x1a6c11d81cf0f1d 0x1d9c03584cb0dae 0x69c1a587b70042) (w 0x9c3da838d03ce 0x11cc3de801d0812 0x1e7c3f687b90a9e 0x23dc479880f1002)))) (q (q (q (w 0x1efc005846d0ff6 0x6540c080ef0656 0x5f400b8323064e 0x256a00cc001001a) (w 0x9c00c87b50b66 0xcac3df87a90bb2 0x1024002801711e6 0x1ef447b80ef02fa)) (q (w 0x20043cf87fb08e6 0x60423687ed0f72 0x34000800b101e 0x132c3558480802f) (w 0xe040f387b70752 0x1ed41c684690852 0x1efc3d485d9004e 0x1024002860311e6))) (q (q (w 0x1fec23987bd01de 0x1fb43dc854f07be 0x203c23688010f3e 0x1f9c1f088f7002e) (w 0x40c0817d0016 0x28c2984005801a 0x7c0d584290eea 0x1ed4274838d09ca)) (q (w 0x121c2cd802707a6 0x181422e87bf0dea 0x183c2d484390b12 0x5c0b080d3000a) (w 0xf7c3cf87b90a9e 0x1fb440087fb07c2 0x11cc23687e70f7a 0x6040be880f11ee)))))) (q (q (q (q (q (w 0xc000800b0812 0x4cc2494001801a 0x1ad40044003887e 0x340be80010006) (w 0xe006817d0022 0x10fc09986830f7d 0x1f9a002c00d02fa 0x14004800b8776)) (q (w 0xc00681810002 0x57c06986468023 0x60200bc0550f3a 0x832005c00d0016) (w 0x1fac1c4815d053a 0x2c00480cf087e 0x340be81810002 0xc008882b0bd2))) (q (q (w 0xe000800d02fa 0x2e079813b01d5 0xc00580010011 0x12423889b08023) (w 0x35a00cc0ed02ee 0x6843c9816f0ed6 0xb1c3348101032e 0x192c06d80950972)) (q (w 0x1d9c39b86930c92 0x9da00ec03506a6 0x74022876b0736 0xd4403c80550eea) (w 0x4400c86490f02 0x22008c003001a 0x764076817700f2 0x40068011030a)))) (q (q (q (w 0xc27780030016 0x1f843cf40038002 0x188c2b587b70aba 0xbc050800e8017) (w 0x11cc3b287bd0016 0x1dd448c846d06e6 0x3b41a9876706a2 0x343c880c7022e)) (q (w 0xe42e7811a8017 0x15ac194400f822e 0x2143cf855d001e 0x1e443a2830b0016) (w 0x1e0400181170296 0x3b40ec83530ece 0xe2005c00d030a 0x171c2b587b70082))) (q (q (w 0x243a281b90616 0x1e7c2ae80010f22 0x61407683530ece 0xd440d48775001a) (w 0x7643c080030016 0x2e006818501da 0x1e9a007c8010805 0x21bc38186ab0816)) (q (w 0x14f422e84cb050e 0x149c4d2899b0a6a 0x2a4016837307d2 0xf7c290811a8023) (w 0x524008839b06e6 0x3c3cf855d0ad6 0x1dd41a987670006 0xfc026811706a2))))) (q (q (q (q (w 0x2c03c81770096 0xc2c0c280ed03b2 0x343c087910e8a 0x2e006818508da) (w 0x1ee41d78aa5103d 0x156c2a8879f0f6a 0x275c004400f8aba 0x17d200cc81f0023)) (q (w 0x14447681d304fa 0x6409680550786 0x1e041a88001010a 0x1d9c007800d0f22) (w 0x35a00ec00b06a6 0x1cdc16380950076 0x1dd432580db01da 0x343c8878106a2))) (q (q (w 0x7e1a98767001e 0x57406581b70375 0x10dc0688457084e 0x207c00480190256) (w 0x7e1a88001003e 0x23b43eb81d300b5 0x1541e189bf00a2 0x21400e8019022e)) (q (w 0xc000800f003e 0x1d9c006879106a2 0x1ef2007c00b06a6 0xb1c04a846b02ce) (w 0x36c07684630e6e 0x404280190c96 0x1e443c083510eea 0xd4c007886d001a)))) (q (q (q (w 0x80401940198016 0x154076805103e6 0x76096864b00f2 0x32c18282690a6d) (w 0x10dc068845702ba 0x7440f80090256 0x3c3db8019078e 0x43c083530ece)) (q (w 0x3e1b8800b0006 0x214000864b0021 0x6609688d08023 0x69200ec12b06f1) (w 0x7e25c86690c66 0x9c429b89110f2a 0x12ec25f87228043 0x15ec0108a3b0282))) (q (q (w 0x56c0ae809f060a 0x10a420280bd04e2 0x24641cd83a10ece 0x275c095837306a6) (w 0xd443ba800d0162 0x8632580030792 0x28fc202847103ed 0xc1b986650042)) (q (w 0x2400780110f02 0x8600580010c96 0x1efc45288430565 0xaa405d82210f6e) (w 0x2e40ad86350082 0xec2028039003a 0x15740108061003e 0x243cf80b10256))))))) (q (q (q (q (q (q (w 0xc000864b0022 0x1e443c083510eea 0x2c1a98767001a 0x1a4c04a803a8023) (w 0x7c20387f2803f 0x5d439b8019058e 0x4406d80ed103e 0x1e043c883530ece)) (q (w 0x341a88775001e 0x2aaa007c00b0006 0x2243f34011825a 0x6241c384050642) (w 0xac42b287b5125a 0x1d9c00686490002 0x4ac0bb806b0652 0x1e4439382390012))) (q (q (w 0x441a987670002 0x66006864901da 0x24000812b0125 0x3432480ed0002) (w 0x18f42cd8498803f 0xf8c30f89590f7a 0x1a6c3df839d07e6 0xe0c2658a3d12ca)) (q (w 0x1ac2c9801b06ea 0x1d9c1a881770aba 0x7c0038353025a 0x400c803b0f3e) (w 0x66006864901da 0x11cc3de82c903f5 0x14e429e8243002a 0x1574003820f067a)))) (q (q (q (w 0x1dd43cf83530ece 0x57c154830506a2 0x3b40bb803d02b6 0xc00c800d0c92) (w 0x2c007801f025a 0x8bc0ce85c6802b 0x14c41628897037e 0xdac24c873b0bf2)) (q (w 0x21141f9837508d2 0x166426584b90d36 0x9744c681950f7a 0xd4c3b3855d0672) (w 0x1ac1a887750f3e 0x56c0af82a9060a 0x108c20480470a42 0xf4024801507d2))) (q (q (w 0x1924076812d02ee 0x2c00c801f001a 0x100200dc00f0006 0x13a4006864908e6) (w 0xd4c3b386470aea 0x56c0af82a906a2 0x12400a83e90846 0x3b40968177007a)) (q (w 0x6400f800d0c92 0x8600780030016 0x263400d84730871 0x541f484230042) (w 0x56c0af82a90092 0x19240768177007a 0x4b40018019001a 0x1f9c005800f003e))))) (q (q (q (q (w 0x56007800d0c92 0x6e11585790485 0x1ed400d84a70805 0xf6c1f383e1106e) (w 0x1dd43f38009003a 0xd4c008876706a2 0x19240768019002a 0x4006800b001e)) (q (w 0xde41c0400b8006 0x3e1b883dd07c2 0xc3d48409073d 0x472008c3750f3e) (w 0x1b64381835b093e 0x117424386ff0cfe 0x1ee42a780b70ac2 0x10427887bf061a))) (q (q (w 0xf7c3de80110f6e 0x11b43f384730fda 0x203c0c080f111ee 0x1e7c00187a90f02) (w 0x41c7800b001a 0x11f402040118726 0x1ee41cf854f0f6e 0x11cc23287ed0f7a)) (q (w 0x203c0c0840908da 0x41c783750f3e 0x5600687bf0726 0x3e00780c70701) (w 0x1e043df830d0029 0x1dd400580030f52 0x153c3dc40158022 0xf7c299841e8033)))) (q (q (q (w 0x21f423f83ee8037 0x132c25d855f0d36 0x1fb444881d3072a 0x11b43f3846508c2) (w 0x92425f82d504e2 0x541cf87b70036 0xe4c1c780110eea 0x604204800106ea)) (q (w 0xc3d48781101e 0x46005800d0f3e 0x19f436c870302e1 0x117405b859f0b3a) (w 0x11cc3de82c90932 0x56186800d0302 0x1d6409288c9125d 0x1043db83a90a52))) (q (q (w 0x543ba87bf0f52 0xc343dc80270f6a 0x60423987bd0f7e 0xd6c0e5401b801a) (w 0x1ed43dc861b0fba 0x340c084730f7a 0x17f41b587f8803b 0x11a4007801b003a)) (q (w 0x11cc238817d0812 0x11b440787ed11ee 0x6043f383df07a2 0x8ac148400f801a) (w 0xb24182878903f6 0x41c3ba814702b6 0x3c08580f101d2 0x1e7c3c0817d0006)))))) (q (q (q (q (q (w 0x23dc23987bd0022 0x2c0c087e707c2 0x203c3f68019001a 0x2c0c0846d0f3e) (w 0x3e0068791001a 0x340c089db101d 0x1b52007c00f0016 0x66c184830d0dbe)) (q (w 0x171c26081e3051e 0x3d40ee894d0a1e 0x34283882f0f6e 0x4942ad84bb0d76) (w 0x1b7c03e87b88023 0x441da8141097e 0x25443ac879106ea 0xf4400187a90f02))) (q (q (w 0x3c00980590012 0x4238846d06e6 0x1d9c2ad84bb0d76 0x3400587b50f7a) (w 0x74c25f82e48023 0x1ac1ba85a709ae 0x12ec35d87e11382 0x224a00cc1a10ab6)) (q (w 0x643db861914b2 0x211400887750342 0x1e043b3855b0972 0x11b41b980610f6a) (w 0x5f4007801308e2 0x1ee2008c00b001a 0xaac2ca87bf0fd2 0x30c3078195066e)))) (q (q (q (w 0x13241d3802b04a6 0x2a405584e10f6e 0x4404389fb0fc6 0xc00080590012) (w 0xdcc03087bd0f6a 0x3c009847108da 0x46005800d02fa 0x259435585f11119)) (q (w 0x56c2658511093a 0x101406385530982 0x270400487b7019e 0x4421484610086) (w 0x1ea43da837300c2 0x11b4238817d0f02 0x4c0018001001a 0x340c0800b001e))) (q (q (w 0x340c040118016 0x108200cc00b0027 0x1dd200dc59b0d0e 0x7741388767069e) (w 0x1edc26085e30b06 0x1564283888f1196 0x7600687bd0b36 0x15f412982590c89)) (q (w 0xf4c35484e90f72 0x166c4078435001e 0x1c0c00d801d0a4e 0x1d437a87bf0f7a) (w 0x443cf87b50ab2 0x343c080030f52 0x92c055401d8016 0x20f41f483370f46))))) (q (q (q (q (w 0x144c0ee85270ece 0x1edc26083a90bc6 0x1e7c2ac87a90f02 0x7e0be880f00c2) (w 0x259400f85390889 0x7423684710fce 0x1ed42ac85071196 0xc006817d0f3e)) (q (w 0x64008800f0016 0x7e0748038803b 0x1ee430d80250db5 0xef41f485270a6a) (w 0x1ef42ac845d0db2 0x1edc24687588043 0x132c35587e70042 0x203c02a87b50ab2))) (q (q (w 0x3c2178429001a 0xc3d487810076 0x6400f80090f3e 0x740be80010022) (w 0x1d9a010c00d0016 0x8ac125806b0aca 0x34c08180af0152 0x42c054402380aa)) (q (w 0x1dd4011815b0f12 0x2402a802101e2 0x3c000880f0f6a 0xec005800d02fa) (w 0x6400e801f0006 0x2c29540118022 0x1e42008c011001a 0x56006854f002a)))) (q (q (q (w 0x543dc82530bbd 0xbcc3cf834f0eea 0x1cc0de40158f7e 0x1bd43a985c907a6) (w 0x8ac0ff8311061a 0x121c26886ff08ba 0x1d9c04c855d0156 0x11cc3de859b002a)) (q (w 0xf5c179879f0076 0x1e043df83d100c2 0x4006896506e6 0x3fc007800b0006) (w 0x1274008846d000e 0x144c22484308033 0x1aac465844b090a 0xfa429384cb0a0e))) (q (q (w 0x1edc1e785550752 0x2c400384cf0b9e 0x763cf87a9022e 0x15541ca85350f6d) (w 0x1efc29e899a803f 0x212c1a7801b0132 0x7c2b585070eea 0xc140008527041e)) (q (w 0x14b2010c00d0f3e 0xf4a011c55d0fa2 0x15f43df84e90b36 0xe5437c8253143e) (w 0x1dd435e856b0ce2 0xf3c0118767069e 0x7401083e9074e 0x1ef4234879f06ea)))))))) (q (q (q (q (q (q (w 0x273c18287810f52 0x5842398117018e 0xdcc00c806102b6 0x2c001800d08e2) (w 0x11b40748007001e 0x3440780cf0022 0x2c006817d0016 0x232412987668033)) (q (w 0x5843c4863e803b 0x86407817d0f56 0x1d9c2ae86870dfd 0x12741e8880f002a) (w 0xbcc3cf846d06e6 0x11c44b287bf1372 0x3423987bd02fa 0x844dc82f30076))) (q (q (w 0x1e042388011001e 0x6400480550006 0x2c407817d0002 0x259402e4021801a) (w 0x1eda011c17d093a 0x5c2938539118a 0x212c01183e90fe2 0x1543c085071196)) (q (w 0x5e2ae880f02fa 0x1edc293822b0ee5 0xec2a583e90fe2 0x1e243cf8767002e) (w 0x3ec024804700f6 0x1e04008800f00d6 0x11c41b980030f52 0x15423987bd08da)))) (q (q (q (w 0x5f400080190012 0xc14006800b101e 0x742a140238042 0x45c1f483a90a4e) (w 0x1043ce83130f6e 0x5f402a87a90076 0x76006879f101e 0x149c00f82810035)) (q (w 0xc4c1f4401b801a 0x7e407817d00aa 0x54c00a80170ecd 0x16cc00d801f1372) (w 0x81c3a587bf003a 0x1e7c015810b021e 0x8c12080a90156 0x1541e88021060a))) (q (q (w 0x1ea400483730f7a 0x11cc0be880f0f02 0x3400c846d08e2 0x3c00580030002) (w 0x3400581810022 0x11425587be8007 0x1e0409785890bb6 0x3400985e7030a)) (q (w 0x13bc073400b8006 0x3b400185e70002 0x2e00185890016 0x143db83c50011) (w 0x1e042f385db0bca 0xc005858902fa 0x2932001c001001a 0x24016839b0092))))) (q (q (q (q (w 0x10cc48d81a30ed6 0x409c826d008a 0x34407817d0302 0xec0af40058006) (w 0xc09a817b00aa 0x4c406781c48017 0xc000800905f2 0x3e006817d0302)) (q (w 0x2ba008c00d03c1 0xf7c03587b50526 0xef429080510a96 0x1541a587670022) (w 0x4d41a4877503de 0x1ea419587bf0bb2 0xc9c19181950056 0x5f4002800f0016))) (q (q (w 0x3440781810006 0x2e006818108da 0x3ec01d83e90fcd 0x14003800100a2) (w 0x5f40078055026a 0x3440781810006 0xb9c11d87908023 0x1ee42a180110812)) (q (w 0x1d9c00587b70f52 0xc9c3cf806b044e 0xec3d5832b0f7e 0x1c000805101f6) (w 0x3c02a8135000a 0x340be8003101e 0x1fb412f80ae8023 0x3540ca802b0022)))) (q (q (q (w 0x1eac30b83270646 0x402880fb0076 0x4d400380050302 0x5f400780550006) (w 0x562008c00d101e 0x1d62009c0d30646 0x1e7c1d486c300ee 0x102452b80d51002)) (q (w 0xac43f80a90456 0x7ac0238767032a 0x143d481d303ca 0x154009800b0f6e) (w 0x5f40078135101e 0x56001800d0302 0x1c3c40080d514ad 0x10a00bc02b0152))) (q (q (w 0xd7401d80d511e2 0x654193815f02b2 0x540088049002e 0x4d402a800b0026) (w 0x6040018005001e 0x16006880f02fa 0x2e1a482890605 0x168c004813503ca)) (q (w 0x40c9805f064e 0x203c0be81810006 0x2a007c005001a 0xa005c0030026) (w 0x97c1bb40118692 0x121c3b28790802b 0x1edc0bd879f017e 0x4400a87b9081a)))))) (q (q (q (w 0x11b423987e70f7a 0x3c0ca802b000a 0x1efc182880f0302 0x340be80030656) (w 0x4c00380050016 0x340c0817d026a 0xbec3d540058006 0x3541cd837307ba)) (q (w 0x1402380a914ae 0x4d400981950056 0x203c0be81810006 0xc1a002c00f001a) (w 0x65401581b1038e 0x4c4067801302b6 0xc00080050012 0x34407817d0302))) (q (w 0x5f44078887001e 0xc1a6800d0302 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h43 h48 h59 h95 h97 h108 h112 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u107 := (R (R (R Z4115 u43 43) u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2001132 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128)⟩,⟨Z332,Z1277,Z2297,Z3620⟩,⟨(R u16 Z571 16),(R u95 Z1484 95),Z2691,Z3868⟩,⟨(R u16 Z783 16),Z1778,(R Z2933 u59 59),(R (R Z4056 u48 48) u112 112)⟩⟩,⟨⟨Z139,(R Z1155 u31 31),(R Z2059 u112 112),Z3317⟩,⟨Z385,(R u82 Z1323 82),Z2339,Z3704⟩,⟨Z632,Z1530,(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨Z935,(R u108 (R u98 Z1839 98) 108),(R Z2990 u50 50),Z4108⟩⟩,⟨⟨(R u65 Z226 65),Z1200,(R u107 Z2106 107),Z3469⟩,⟨(R u65 Z446 65),Z1394,Z2499,Z3792⟩,⟨Z663,(R u127 (R u95 Z1583 95) 127),Z2795,Z3946⟩,⟨(R u82 Z998 82),Z1893,Z3086,Z4153⟩⟩,⟨⟨Z288,Z1228,(R u108 (R u107 Z2198 107) 108),Z3572⟩,⟨Z524,Z1438,(R Z2643 u119 119),Z3832⟩,⟨(R Z723 u80 80),(R u95 Z1634 95),Z2870,Z3979⟩,⟨Z1043,(R u98 Z1944 98),(R u63 Z3137 63),Z1043⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),Z2011,(R u63 Z3234 63)⟩,⟨Z341,(R Z1285 u81 81),Z2307,Z3639⟩,⟨Z599,Z1502,(R Z2696 u114 114),Z3879⟩,⟨(R u16 Z794 16),(R u107 Z1790 107),Z2946,Z4063⟩⟩,⟨⟨Z175,(R u95 Z1166 95),Z2064,Z3327⟩,⟨(R Z401 u80 80),(R u82 Z1331 82),Z2364,Z3738⟩,⟨Z638,Z1535,Z2755,Z3912⟩,⟨Z962,Z1866,Z2997,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u34 Z2122 34),Z3491⟩,⟨(R u65 Z452 65),Z1401,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨Z668,(R u127 (R u95 Z1592 95) 127),(R Z2805 u114 114),Z3957⟩,⟨(R u82 Z1008 82),(R Z1900 u97 97),(R (R Z3096 u44 44) u59 59),Z4161⟩⟩,⟨⟨(R Z298 u66 66),Z1235,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3579⟩,⟨(R u107 Z542 107),Z1444,Z2647,Z3839⟩,⟨(R u16 Z729 16),(R u34 Z1719 34),Z2884,Z4028⟩,⟨Z1059,Z1955,Z3177,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1121 82),Z2040,(R u63 Z3244 63)⟩,⟨Z347,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R u108 Z607 108),Z1507,Z2706,Z3883⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1186,(R (R Z2088 u33 33) u43 43),Z3337⟩,⟨Z406,Z1341,(R Z2376 u112 112),Z3765⟩,⟨Z650,Z1540,(R Z2779 u50 50),Z3917⟩,⟨(R Z966 u81 81),(R Z1877 u33 33),Z3004,Z4131⟩⟩,⟨⟨Z244,Z1217,(R u98 Z2148 98),Z3536⟩,⟨Z492,Z1407,(R Z2615 u59 59),Z3810⟩,⟨Z703,(R u127 (R u95 Z1598 95) 127),(R u63 Z2815 63),Z3965⟩,⟨Z1021,Z1905,(R u108 Z3117 108),Z1021⟩⟩,⟨⟨Z310,Z1248,(R u108 (R u107 Z2258 107) 108),Z3593⟩,⟨(R u107 Z548 107),Z1464,Z2664,Z3849⟩,⟨(R u95 Z762 95),(R u98 Z1739 98),Z2904,Z4034⟩,⟨(R Z1070 u81 81),Z1982,Z3200,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1141,Z2047,(R u63 Z3268 63)⟩,⟨Z352,Z1311,(R Z2327 u125 125),Z3684⟩,⟨Z621,Z1516,Z2726,Z3897⟩,⟨Z922,(R u98 Z1829 98),Z2965,Z4077⟩⟩,⟨⟨(R u1 Z207 1),Z1190,Z2096,Z3427⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2396 63),Z3786⟩,⟨Z654,Z1546,Z2787,Z3938⟩,⟨(R u18 Z981 18),Z1886,(R Z3015 u114 114),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨Z277,Z1224,(R u108 (R u98 Z2157 98) 108),Z3542⟩,⟨(R Z510 u66 66),Z1423,Z2623,Z3826⟩,⟨(R Z718 u80 80),(R u16 Z1620 16),(R u63 Z2823 63),(R (R Z3972 u48 48) u112 112)⟩,⟨Z1032,(R u98 Z1937 98),(R u63 Z3127 63),Z1032⟩⟩,⟨⟨Z328,Z1265,(R (R u108 Z2275 108) u112 112),Z3603⟩,⟨(R u107 Z557 107),(R Z1473 u31 31),Z2679,Z3860⟩,⟨(R u16 Z778 16),Z1765,(R (R Z2909 u119 119) u128 128),Z4046⟩,⟨(R u18 Z1081 18),Z1988,Z3222,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨Z333,Z1280,Z2299,Z3632⟩,⟨Z593,(R Z1498 u125 125),Z2692,Z3873⟩,⟨(R u16 Z785 16),(R u107 Z1780 107),(R Z2934 u59 59),Z4059⟩⟩,⟨⟨Z141,(R u95 Z1157 95),(R Z2061 u112 112),Z3318⟩,⟨Z391,(R u82 Z1325 82),Z2361,Z3733⟩,⟨Z633,Z1532,(R Z2751 u125 125),Z3906⟩,⟨Z950,(R u108 (R u98 Z1840 98) 108),(R Z2991 u50 50),Z4109⟩⟩,⟨⟨(R u65 Z227 65),Z1202,Z2109,Z3472⟩,⟨(R u65 Z447 65),Z1395,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨Z664,(R u127 (R u95 Z1586 95) 127),(R Z2801 u114 114),Z3951⟩,⟨(R u82 Z999 82),Z1894,(R (R Z3092 u44 44) u59 59),Z4154⟩⟩,⟨⟨Z289,Z1229,(R u108 (R u107 Z2200 107) 108),Z3574⟩,⟨Z529,Z1439,(R Z2644 u123 123),Z3833⟩,⟨Z724,(R u95 Z1637 95),Z2872,Z3980⟩,⟨Z1053,(R u98 Z1948 98),(R u63 Z3138 63),Z1053⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),Z2017,(R u63 Z3235 63)⟩,⟨Z342,(R Z1287 u81 81),Z2309,Z3641⟩,⟨(R u108 Z600 108),Z1503,(R Z2697 u114 114),Z3880⟩,⟨(R (R u16 Z803 16) u48 48),Z1791,Z2947,Z4064⟩⟩,⟨⟨Z184,Z1182,Z2070,Z3328⟩,⟨(R Z403 u80 80),(R u82 Z1332 82),Z2365,Z3739⟩,⟨Z645,Z1536,Z2762,Z3913⟩,⟨Z963,Z1867,Z2998,Z4127⟩⟩,⟨⟨(R u65 Z237 65),Z1214,(R u34 Z2125 34),Z3493⟩,⟨Z455,Z1402,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨Z669,(R u127 (R u95 Z1594 95) 127),(R u63 Z2808 63),Z3959⟩,⟨(R u82 Z1009 82),(R Z1901 u97 97),(R u108 Z3111 108),Z4163⟩⟩,⟨⟨Z300,Z1236,(R u108 (R u107 Z2252 107) 108),Z3582⟩,⟨Z543,Z1447,Z2652,Z3841⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2897,Z4029⟩,⟨Z1063,Z1958,Z3195,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1126,Z2041,(R u63 (R (R Z3247 u31 31) u59 59) 63)⟩,⟨Z349,(R u18 Z1299 18),(R Z2324 u111 111),Z3665⟩,⟨(R u108 Z611 108),Z1508,Z2721,Z3884⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R Z191 u66 66),Z1187,(R u107 Z2091 107),Z3339⟩,⟨(R u1 Z420 1),Z1343,(R Z2377 u112 112),Z3773⟩,⟨Z651,Z1541,Z2781,Z3923⟩,⟨(R Z969 u81 81),Z1880,Z3010,Z4132⟩⟩,⟨⟨Z247,Z1218,(R u98 Z2151 98),Z3538⟩,⟨Z497,Z1412,(R Z2616 u59 59),Z3813⟩,⟨Z707,(R u127 (R u95 Z1599 95) 127),(R u63 Z2817 63),Z3966⟩,⟨Z1023,(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z1023⟩⟩,⟨⟨Z314,Z1251,(R u108 (R u107 Z2259 107) 108),Z3594⟩,⟨(R u107 Z551 107),(R Z1469 u31 31),Z2665,Z3854⟩,⟨(R u95 Z764 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R Z1071 u81 81),Z1983,Z3201,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1151 u31 31),Z2053,(R u63 Z3269 63)⟩,⟨Z353,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z622,Z1526,Z2732,Z3900⟩,⟨Z924,(R u108 (R u98 Z1836 98) 108),Z2966,Z4078⟩⟩,⟨⟨(R u1 Z212 1),Z1191,Z2097,Z3462⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3787⟩,⟨Z657,Z1547,Z2788,Z3940⟩,⟨(R u18 Z983 18),Z1887,(R Z3016 u114 114),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨Z281,Z1225,(R u108 (R u98 Z2158 98) 108),Z3543⟩,⟨Z512,Z1432,Z2630,Z3827⟩,⟨(R Z719 u80 80),(R u16 Z1623 16),(R u63 Z2824 63),Z3976⟩,⟨Z1037,(R u98 Z1938 98),(R u63 Z3128 63),Z1037⟩⟩,⟨⟨Z329,Z1267,Z2276,Z3613⟩,⟨(R u107 Z558 107),(R u95 Z1475 95),Z2680,Z3861⟩,⟨(R u16 Z779 16),(R (R Z1768 u33 33) u43 43),(R (R Z2910 u119 119) u128 128),Z4048⟩,⟨(R u18 Z1087 18),Z1991,Z3223,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨Z335,(R Z1282 u81 81),Z2300,Z3633⟩,⟨Z594,Z1500,(R Z2694 u114 114),Z3874⟩,⟨(R u16 Z789 16),(R u107 Z1781 107),(R Z2935 u59 59),Z4060⟩⟩,⟨⟨Z172,Z1158,(R Z2062 u112 112),Z3323⟩,⟨Z398,(R u82 Z1328 82),Z2362,Z3735⟩,⟨Z634,Z1533,(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨Z952,(R u98 Z1841 98),Z2992,Z4110⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R Z2115 u97 97),Z3488⟩,⟨(R u65 Z449 65),Z1398,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3801⟩,⟨Z665,(R u127 (R u95 Z1588 95) 127),(R Z2802 u114 114),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),Z1898,(R Z3093 u59 59),Z4158⟩⟩,⟨⟨Z293,Z1230,(R u108 (R u107 Z2205 107) 108),Z3575⟩,⟨(R Z534 u43 43),Z1441,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨(R u16 Z725 16),Z1643,Z2881,Z4019⟩,⟨Z1057,(R u98 Z1949 98),(R u63 Z3139 63),Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1119 82),Z2018,(R u63 Z3238 63)⟩,⟨Z344,Z1288,Z2311,Z3642⟩,⟨(R u108 Z601 108),Z1504,(R Z2699 u114 114),Z3881⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u107 Z1792 107),Z2958,Z4067⟩⟩,⟨⟨Z185,Z1184,Z2083,Z3333⟩,⟨(R Z404 u80 80),(R u82 Z1334 82),Z2374,Z3756⟩,⟨Z646,Z1538,Z2767,Z3914⟩,⟨(R Z964 u81 81),Z1868,Z3001,Z4128⟩⟩,⟨⟨(R u65 Z238 65),Z1215,(R u34 Z2134 34),Z3495⟩,⟨Z459,Z1403,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨Z670,(R u127 (R u95 Z1595 95) 127),(R u63 Z2811 63),Z3960⟩,⟨(R u82 Z1011 82),(R Z1903 u97 97),Z3112,Z4164⟩⟩,⟨⟨Z308,Z1242,(R u108 (R u107 Z2253 107) 108),Z3589⟩,⟨(R u107 Z545 107),Z1453,Z2653,Z3845⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),Z2898,Z4030⟩,⟨Z1065,Z1971,Z3198,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,Z2043,(R u63 Z3265 63)⟩,⟨Z350,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3668⟩,⟨(R Z612 u80 80),Z1509,Z2722,Z3885⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u108 (R u98 Z1827 98) 108),(R Z2962 u123 123),Z4074⟩⟩,⟨⟨Z194,Z1188,(R u107 Z2093 107),Z3341⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),(R Z2378 u112 112),Z3774⟩,⟨Z652,Z1542,Z2782,Z3925⟩,⟨Z970,Z1881,(R Z3012 u114 114),(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨Z275,Z1222,(R u98 Z2152 98),Z3539⟩,⟨Z498,Z1413,(R Z2619 u59 59),Z3817⟩,⟨Z714,(R u95 Z1600 95),(R u63 Z2820 63),Z3969⟩,⟨Z1025,(R u98 Z1932 98),(R u63 Z3125 63),Z1025⟩⟩,⟨⟨Z317,Z1254,(R u108 Z2265 108),Z3595⟩,⟨(R u107 Z554 107),(R Z1470 u31 31),(R Z2673 u50 50),Z3858⟩,⟨(R u95 Z767 95),Z1746,(R (R Z2907 u119 119) u128 128),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z1072 u81 81),Z1984,Z3220,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1153 u31 31),Z2056,(R u63 Z3271 63)⟩,⟨Z376,(R u82 Z1319 82),Z2329,Z3688⟩,⟨Z628,Z1528,(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨Z926,(R u98 Z1837 98),Z2977,Z4104⟩⟩,⟨⟨(R u65 Z221 65),Z1192,(R u107 Z2102 107),Z3465⟩,⟨(R u65 Z441 65),(R u95 Z1368 95),(R u63 Z2402 63),Z3789⟩,⟨Z659,Z1548,Z2793,Z3944⟩,⟨(R u18 Z985 18),Z1888,(R Z3017 u114 114),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z282,Z1226,(R u98 Z2160 98),Z3560⟩,⟨Z515,Z1433,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R Z720 u80 80),(R Z1628 u31 31),(R u63 Z2826 63),Z3977⟩,⟨Z1038,(R u98 Z1942 98),(R u63 Z3135 63),Z1038⟩⟩,⟨⟨Z330,Z1268,Z2283,Z3614⟩,⟨Z559,(R u95 Z1476 95),Z2682,Z3864⟩,⟨(R u16 Z780 16),(R (R Z1770 u33 33) u43 43),(R Z2911 u128 128),Z4050⟩,⟨(R u18 Z1089 18),Z1997,(R (R Z3224 u125 125) u128 128),(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3232 63)⟩,⟨Z336,(R Z1283 u81 81),Z2302,Z3635⟩,⟨(R u108 Z595 108),Z1501,(R Z2695 u114 114),Z3875⟩,⟨(R u16 Z791 16),(R u107 Z1789 107),(R Z2938 u59 59),Z4061⟩⟩,⟨⟨Z173,Z1161,(R Z2063 u112 112),Z3325⟩,⟨(R Z400 u80 80),(R u82 Z1329 82),Z2363,Z3737⟩,⟨Z637,Z1534,Z2753,(R (R Z3909 u48 48) u112 112)⟩,⟨Z953,Z1852,Z2995,Z4113⟩⟩,⟨⟨(R u65 Z232 65),Z1211,Z2117,Z3489⟩,⟨(R u65 Z450 65),Z1400,Z2525,Z3803⟩,⟨Z667,(R u127 (R u95 Z1589 95) 127),(R Z2804 u114 114),Z3956⟩,⟨(R u82 Z1007 82),(R Z1899 u97 97),(R (R Z3094 u44 44) u59 59),Z4160⟩⟩,⟨⟨(R Z296 u66 66),Z1231,(R u107 Z2211 107),Z3577⟩,⟨Z539,Z1442,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨(R u16 Z726 16),(R (R Z1658 u80 80) u128 128),Z2883,(R (R Z4025 u48 48) u112 112)⟩,⟨Z1058,(R u98 Z1950 98),(R u63 Z3140 63),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1120 82),Z2021,(R u63 Z3239 63)⟩,⟨Z345,(R u18 Z1293 18),Z2320,Z3644⟩,⟨(R u108 Z606 108),Z1506,Z2700,Z3882⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),(R (R Z2959 u123 123) u125 125),Z4069⟩⟩,⟨⟨Z187,Z1185,(R (R Z2086 u33 33) u43 43),Z3335⟩,⟨(R Z405 u80 80),Z1337,Z2375,Z3763⟩,⟨Z648,Z1539,Z2768,Z3916⟩,⟨(R Z965 u81 81),(R Z1874 u33 33),Z3003,Z4129⟩⟩,⟨⟨(R u65 Z239 65),Z1216,(R u108 (R u98 Z2145 98) 108),Z3496⟩,⟨Z486,Z1404,Z2594,Z3809⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),(R u63 Z2814 63),Z3964⟩,⟨(R u82 Z1012 82),(R Z1904 u97 97),(R u108 Z3113 108),(R u82 Z1012 82)⟩⟩,⟨⟨Z309,Z1247,(R u108 (R u107 Z2257 107) 108),Z3591⟩,⟨(R u107 Z547 107),Z1455,Z2656,Z3848⟩,⟨Z761,(R u98 Z1736 98),Z2901,Z4032⟩,⟨Z1069,Z1979,Z3199,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1130,Z2044,(R u63 Z3266 63)⟩,⟨Z351,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨Z618,Z1510,Z2724,Z3886⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u1 Z206 1),Z1189,(R u107 Z2094 107),Z3392⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u59 59),(R Z2379 u112 112),Z3784⟩,⟨Z653,Z1545,Z2783,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u18 Z972 18),Z1882,(R Z3013 u114 114),(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨Z276,Z1223,(R u108 (R u98 Z2154 98) 108),Z3540⟩,⟨(R Z509 u66 66),Z1415,(R Z2620 u59 59),Z3823⟩,⟨Z716,Z1606,(R u63 Z2821 63),Z3971⟩,⟨Z1027,(R u98 Z1936 98),(R u63 Z3126 63),Z1027⟩⟩,⟨⟨Z320,(R Z1260 u17 17),(R u108 Z2269 108),Z3596⟩,⟨(R u107 Z556 107),(R Z1471 u31 31),Z2678,Z3859⟩,⟨(R (R Z772 u80 80) u111 111),Z1752,(R Z2908 u119 119),Z4045⟩,⟨(R Z1075 u81 81),Z1985,Z3221,(R Z1075 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1154 u31 31),(R Z2058 u112 112),(R u63 Z3273 63)⟩,⟨Z382,(R u82 Z1322 82),Z2335,Z3697⟩,⟨Z630,Z1529,(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨Z934,(R u98 Z1838 98),Z2978,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1197,(R u107 Z2103 107),Z3467⟩,⟨(R u65 Z443 65),(R Z1391 u123 123),Z2488,Z3791⟩,⟨Z660,Z1551,Z2794,Z3945⟩,⟨(R u82 Z997 82),Z1892,Z3071,(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z287,Z1227,(R u98 Z2161 98),Z3566⟩,⟨Z518,Z1437,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R Z721 u80 80),(R u95 Z1633 95),Z2859,Z3978⟩,⟨Z1039,(R u98 Z1943 98),(R u63 Z3136 63),Z1039⟩⟩,⟨⟨Z331,Z1271,Z2294,Z3619⟩,⟨Z565,Z1478,Z2690,Z3866⟩,⟨(R u16 Z782 16),(R u107 Z1777 107),Z2912,Z4055⟩,⟨(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
