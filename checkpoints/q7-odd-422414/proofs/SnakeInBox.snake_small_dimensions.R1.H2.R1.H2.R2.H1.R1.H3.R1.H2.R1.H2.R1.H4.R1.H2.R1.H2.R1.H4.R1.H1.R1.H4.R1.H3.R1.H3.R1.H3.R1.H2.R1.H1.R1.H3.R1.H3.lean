import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704752156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293657) (lf 614467) (lf 130307900137643)) (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416589993) (lf 7315628109) (lf 1711436585663037532)) (node (node (lf 30238650327059) (lf 1884389) (lf 30238650327059) (lf 30238650327059)) (lf 837769598262853778) (lf 53332287348821) (lf 3277113)) (node (lf 120407060603019) (lf 33539064422427) (lf 139103322218715) (lf 3375481))) (node (node (node (lf 79187223900077411688054791) (lf 15436333086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123705863905425) (lf 127008023060679) (lf 139104396091597)) (node (node (lf 1187857) (lf 15436611648) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 53331750363153) (lf 3293443)) (node (node (lf 118208171532435) (lf 16644964472) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 136904298930391) (lf 3195205)) (node (lf 121506840682651) (lf 68723570860085) (lf 9298154428528259072156) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 14630469667) (lf 92919001391241) (lf 92919001391241)) (lf 1384611) (lf 5436416009) (lf 203417436438578)) (node (node (lf 3422724115) (lf 15034073184) (lf 3422724115) (lf 3422724115)) (lf 3288686631) (lf 1744981) (lf 3522841)) (node (lf 119307817394327) (lf 35737953558581) (lf 51133398278171) (lf 3359067)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 126459139874978) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (lf 819747502366670982) (lf 120410282221707) (lf 2039929)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 16443416725) (lf 3326245)) (node (lf 50029859676187) (lf 106115288719513) (lf 53332555817045) (lf 3342691)) (node (lf 35736342749213) (lf 1532087) (lf 127558852591782) (lf 15704719384)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 123705863954589) (lf 11953940565911115726914) (lf 129758144315562)) (node (node (lf 2080514063) (lf 15436562490) (lf 2080514063) (lf 2080514063)) (lf 15637881001) (lf 13758980237) (lf 139104664527069)) (node (node (lf 47830836371463) (lf 1966309) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 66526963769431) (lf 3473723)) (node (lf 102815008776331) (lf 1414163272302936090) (lf 139103053766861) (lf 3506553))) (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 8265006124671624741008) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 97316511015049) (lf 138551351017536) (lf 97316511015049) (lf 97316511015049)) (lf 7315365933) (lf 6107619411) (lf 3449251)) (node (lf 6715326495144419672198) (lf 1499191) (lf 136903762043033) (lf 3342661)) (node (lf 103914386186381) (lf 68723839311925) (lf 1585320401323098192) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 1884195) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 15638012103) (lf 8121131093)) (node (node (lf 3422773267) (lf 1917134) (lf 3422773267) (lf 3422773267)) (lf 352295) (lf 7852499029) (lf 3490077)) (node (lf 119307280490633) (lf 66524816023607) (lf 1558295504352788506) (lf 3539291)) (node (lf 1288047087694594070) (lf 106115557073053) (lf 893029) (lf 10939990040))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (lf 3825541159) (lf 129206509461643) (lf 1693419988130136120)) (node (node (lf 99516339626131) (lf 15436824666) (lf 99516339626131) (lf 99516339626131)) (lf 864788446778294416) (lf 1540279456911474758) (lf 3440943)) (node (lf 32437673615371) (lf 136901614297241) (lf 68725718605909) (lf 3178861)) (node (lf 53328528793625) (lf 1581121) (lf 136905372803303) (lf 86871887822876)))) (node (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 123708011454623) (lf 1745101) (lf 68726792233005)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 3959791659) (lf 1062970472097464460) (lf 139104597410012)) (node (node (lf 100615582834835) (lf 16913309820) (lf 100615582834835) (lf 100615582834835)) (lf 4094074901) (lf 66526426882073) (lf 3350935)) (node (lf 6862900449933387776138) (lf 12550758555) (lf 123709890928797) (lf 3375485))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 417827) (lf 1035945575462789254) (lf 132506990739632)) (node (node (lf 720655664502898824) (lf 15033172035) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906218155) (lf 118211795902611) (lf 3383707)) (node (lf 1253401) (lf 1396146674501828646) (lf 136904298930377) (lf 3342667)) (node (lf 121506572181645) (lf 68723570810909) (lf 15101296856) (lf 117657408552976))) (node (node (node (lf 1812062219) (lf 1966115) (lf 1812062219) (lf 1812062219)) (lf 1876149) (lf 15638012041) (lf 139104933028053)) (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 14832804051) (lf 3473695)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 120410684874907) (lf 3408225)) (node (lf 10805829787) (lf 139100905906333) (lf 1941733) (lf 10201096216))) (node (node (node (lf 86321394720907) (lf 15704965174) (lf 86321394720907) (lf 86321394720907)) (lf 7046832169) (lf 1053962173263995018) (lf 136905641107641)) (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 119311441748119) (lf 3277107)) (node (lf 50031738707979) (lf 106115288604825) (lf 53332555767837) (lf 3285391)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 136904835915945) (lf 105563585773596)))) (node (node (node (node (lf 2617368583) (lf 119857371365406) (lf 2617368583) (lf 2617368583)) (lf 106113677893777) (lf 1630279) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 119859653066816) (lf 113810124955787) (lf 113810124955787)) (lf 129205167038635) (lf 13893189774) (lf 3162371)) (node (node (lf 118208171548823) (lf 16913318012) (lf 118208171548823) (lf 118208171548823)) (lf 16443154611) (lf 123709622509781) (lf 3506497)) (node (lf 8043618172539877081226) (lf 35738222026797) (lf 139103053717661) (lf 3506557))) (node (node (node (lf 9740205152083657228297) (lf 1687587) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 1466531) (lf 7047028807) (lf 132506990739632)) (node (node (lf 792721505079361672) (lf 16643981379) (lf 792721505079361672) (lf 792721505079361672)) (lf 12684992653) (lf 981902380739747986) (lf 3227925)) (node (lf 84628054252200188107210760) (lf 12416639143) (lf 9150593986187843240136) (lf 3408215)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 15101264032) (lf 15436218384))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 3691307015) (lf 120410416455883) (lf 1135043461982748884)) (node (node (lf 14161207443) (lf 15436791894) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 16443449557) (lf 3195173)) (node (lf 7969822190145161576584) (lf 94298575369917379513745432) (lf 120960977551514) (lf 3539297)) (node (lf 720663361889681550) (lf 9298023808193998979228) (lf 127008828350631) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582280) (lf 7315497035) (lf 136904768684216)) (node (node (lf 17044108140563) (lf 16107962464) (lf 17044108140563) (lf 17044108140563)) (lf 102816619585683) (lf 118761685926038) (lf 3424567)) (node (lf 120407194837147) (lf 7084382990303170461848) (lf 105181121517887267174711324) (lf 3424627)) (node (lf 53328528777233) (lf 12953526449) (lf 9150634525732254580904) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 16107405340) (lf 1138823) (lf 1138823)) (lf 53330676293649) (lf 680003) (lf 129758144512202)) (node (node (lf 1171471) (lf 123157785346106) (lf 1171471) (lf 1171471)) (lf 11879653513) (lf 7315496973) (lf 1711436585663037500)) (node (node (lf 47830836371475) (lf 1917029) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 66526426882133) (lf 3359035)) (node (lf 120409073885339) (lf 32439015923739) (lf 123709890977949) (lf 3408249))) (node (node (node (lf 9597689991) (lf 15704768542) (lf 9597689991) (lf 9597689991)) (lf 123708011454617) (lf 118210990497927) (lf 139104396091565)) (node (node (lf 79724190736521) (lf 15705047104) (lf 79724190736521) (lf 79724190736521)) (lf 4094042157) (lf 1728595) (lf 3326211)) (node (node (lf 118209782145171) (lf 16913399932) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 123709622509721) (lf 3227973)) (node (lf 86322065875085) (lf 33539064438813) (lf 9298167940976408625308) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 14631067738) (lf 110511187435657) (lf 110511187435657)) (lf 1417379) (lf 7047159881) (lf 203416228479026)) (node (node (lf 1812127763) (lf 1687653) (lf 1812127763) (lf 1812127763)) (lf 401451) (lf 5973385299) (lf 3244315)) (node (lf 101715094462601) (lf 66524279136309) (lf 1558296054712647754) (lf 3391835)) (node (lf 1302559) (lf 139100906021021) (lf 128658163130530) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 13825916982) (lf 10403045515) (lf 10403045515)) (lf 1035920284480454790) (lf 129206375243915) (lf 66528305946681)) (node (node (lf 10182981059645553156114) (lf 123159932829786) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607913) (lf 9003002018649834406036) (lf 3408169)) (node (lf 50031738724379) (lf 136902151184567) (lf 53332555817037) (lf 3211625)) (node (lf 53328528793629) (lf 1532063) (lf 127008761233574) (lf 16107372568)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 88521357598865) (lf 1679561) (lf 1062978719843958954)) (node (node (lf 2080497675) (lf 15704997946) (lf 2080497675) (lf 2080497675)) (lf 15637749897) (lf 15906611405) (lf 139104664527037)) (node (node (lf 47832447049751) (lf 16643981413) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 53332287348761) (lf 3506491)) (node (lf 120407194820747) (lf 1414162721943142426) (lf 121510733389981) (lf 3539321))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 1335331) (lf 127008023044231) (lf 9298240007367613317292)) (node (node (lf 97317584773263) (lf 1687619) (lf 97317584773263) (lf 97317584773263)) (lf 7315234829) (lf 6107586579) (lf 3482023)) (node (lf 7895918115861830975622) (lf 31339772796967) (lf 136904298930389) (lf 3211591)) (node (lf 121506572230797) (lf 35738221912093) (lf 1585320401323098144) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 1884323) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 13490512009) (lf 8121131061)) (node (node (lf 5570256915) (lf 1966286) (lf 5570256915) (lf 5570256915)) (lf 352271) (lf 6241820693) (lf 3359007)) (node (lf 119309428007061) (lf 31339772715033) (lf 121510733439179) (lf 3244381)) (node (lf 1288047087694594062) (lf 139101174472877) (lf 958565) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 7046766631) (lf 129207314768011) (lf 1693419987324829752)) (node (node (lf 117108525670547) (lf 15705260122) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 1540279456911474710) (lf 3457327)) (node (lf 50029859659787) (lf 106115288703129) (lf 68725718605901) (lf 3244397)) (node (lf 35736342749201) (lf 35738222010417) (lf 132506789404873) (lf 10940022812)))) (node (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (lf 88521223381137) (lf 1876173) (lf 1639370194458083372)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 3959775243) (lf 113813078204559) (lf 139104597409980)) (node (node (lf 118207768879251) (lf 1917158) (lf 118207768879251) (lf 118207768879251)) (lf 7852236853) (lf 66526963769429) (lf 3375425)) (node (lf 8043618172539944263826) (lf 846779546229620890) (lf 139103322218701) (lf 3391869))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 811043) (lf 1646665) (lf 132506990739632)) (node (node (lf 792713258540826760) (lf 1884227) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685025453) (lf 120410819158163) (lf 3522823)) (node (lf 48932092911641) (lf 1396146674501828630) (lf 123709622395033) (lf 3162451)) (node (lf 121508719730837) (lf 68723570745373) (lf 123709823844512) (lf 119856431841296))) (node (node (node (lf 2885804043) (lf 1966243) (lf 2885804043) (lf 2885804043)) (lf 1026919682631073954) (lf 1044953874296258696) (lf 139104933028021)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 4362477613) (lf 16443416787) (lf 3490079)) (node (lf 7969714099905612644488) (lf 66524816023593) (lf 120960977617098) (lf 3440993)) (node (lf 87421577519247) (lf 7084401006900703232156) (lf 2007269) (lf 13825671192))) (node (node (node (lf 112709673787531) (lf 16107618358) (lf 112709673787531) (lf 112709673787531)) (lf 3825541129) (lf 1679437) (lf 136905574121688)) (node (node (lf 954862087250813074) (lf 15369764960) (lf 954862087250813074) (lf 954862087250813074)) (lf 3691405331) (lf 119311441649815) (lf 3326259)) (node (lf 85232590957988797898440714) (lf 136902151184553) (lf 68725987057741) (lf 3482023)) (node (lf 35736342732825) (lf 1441187618644951072) (lf 136905372803273) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (lf 123705863938193) (lf 1468213065706651654) (lf 139104127639757)) (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (lf 129204227498123) (lf 13893157006) (lf 3187075)) (node (node (lf 100615582834823) (lf 1966314) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 136903762043093) (lf 3522881)) (node (lf 1286173) (lf 35738222026781) (lf 139103053652125) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 1687715) (lf 84122371432583) (lf 84122371432583)) (lf 1859747) (lf 4899528713) (lf 7852417075)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 117661972979858) (lf 3277077)) (node (lf 84122774184073) (lf 12282290327) (lf 8265118743802991411352) (lf 3424599)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 123709823844512) (lf 15704653840))) (node (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (lf 100616656707719) (lf 129206509478091) (lf 1135043461982748852)) (node (node (lf 12013756563) (lf 15705227350) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 14564368533) (lf 3227941)) (node (lf 7969822190145161560200) (lf 94300641436780481642561560) (lf 990912328639266970) (lf 3162467)) (node (lf 1318945) (lf 1581243) (lf 127558852821190) (lf 10201374744))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 11879653543) (lf 6241787981) (lf 1121530463204868280)) (node (node (lf 30238650343447) (lf 136354475212896) (lf 30238650343447) (lf 30238650343447)) (lf 837769598330101922) (lf 118761685827734) (lf 3506487)) (node (lf 102814874558611) (lf 9150449853405433594024) (lf 105181121531399715324264476) (lf 3506547)) (node (lf 53330676293661) (lf 12953460897) (lf 9150666052578913616040) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 811075) (lf 129758144512170)) (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 15637815465) (lf 14832738507) (lf 1711436585662906428)) (node (node (lf 47832446984211) (lf 1917157) (lf 47832446984211) (lf 47832446984211)) (lf 3825639475) (lf 48934106603545) (lf 3391803)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 139103053766869) (lf 3424633))) (node (node (node (lf 11208302727) (lf 16107421726) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 97316511015053) (lf 16107700288) (lf 97316511015053) (lf 97316511015053)) (lf 3288702989) (lf 5839167571) (lf 3350935)) (node (node (lf 118208171532423) (lf 138555109113976) (lf 118208171532423) (lf 118208171532423)) (lf 16443154581) (lf 136903762043081) (lf 3260741)) (node (lf 103914386186389) (lf 68723570860077) (lf 1843297) (lf 10939924496))) (node (node (node (lf 110512261243017) (lf 15033720928) (lf 110512261243017) (lf 110512261243017)) (lf 1482915) (lf 7047028745) (lf 2007157)) (node (node (lf 3422740499) (lf 1876174) (lf 3422740499) (lf 3422740499)) (lf 401447) (lf 6241820755) (lf 3375389)) (node (lf 119307280507017) (lf 35737953558569) (lf 1558296054712647706) (lf 3440987)) (node (lf 18144022454295) (lf 106115557138589) (lf 827491) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 129207314800843) (lf 1693419988130267224)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 1761367) (lf 3309867)) (node (lf 32437673615379) (lf 101717107875993) (lf 68725987057755) (lf 3309929)) (node (lf 18144022437905) (lf 1499295) (lf 1908841) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 100066161770526) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 1745097) (lf 129207784521898)) (node (node (lf 2080497671) (lf 16107651130) (lf 2080497671) (lf 2080497671)) (lf 8560118009301034123400) (lf 14832738445) (lf 139104664395965)) (node (node (lf 47832446984199) (lf 16644874360) (lf 47832446984199) (lf 47832446984199)) (lf 3825639445) (lf 66526426882121) (lf 3522875)) (node (lf 120409073868947) (lf 12685107371) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 963883583378350214) (lf 132507057856689)) (node (node (lf 97316510998665) (lf 14362001475) (lf 97316510998665) (lf 97316510998665)) (lf 11879686315) (lf 102157552558725185994768402) (lf 3514795)) (node (lf 7896026202252887867526) (lf 31339772698647) (lf 123709622493337) (lf 3342663)) (node (lf 103914654638221) (lf 68723839311917) (lf 1585320401323032608) (lf 9664225296))) (node (node (node (lf 1138699) (lf 1916963) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 15638143177) (lf 8389566549)) (node (node (lf 5570453523) (lf 16644685944) (lf 5570453523) (lf 5570453523)) (lf 319503) (lf 7852433429) (lf 3408159)) (node (lf 101715631349897) (lf 66524279136297) (lf 121510733439131) (lf 3318163)) (node (lf 1288047087694561294) (lf 139101174472861) (lf 1876195) (lf 102264782405656))) (node (node (node (lf 13624500363) (lf 15369420854) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 981897982156300426) (lf 136905641238745)) (node (node (lf 99516339658901) (lf 16107913306) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 1540279456911376406) (lf 3522863)) (node (lf 50031738740763) (lf 136902151184565) (lf 68725718605853) (lf 3309933)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 132506789404841) (lf 100066027552796)))) (node (node (node (node (lf 2617319431) (lf 13825720350) (lf 2617319431) (lf 2617319431)) (lf 106113677893785) (lf 1876181) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 13825998912) (lf 113809185431687) (lf 113809185431687)) (lf 10994520700901422022666) (lf 13893189830) (lf 139104597278908)) (node (node (lf 87421443301511) (lf 1966310) (lf 87421443301511) (lf 87421443301511)) (lf 12416622771) (lf 66526963769417) (lf 3408193)) (node (lf 8043618172539944263818) (lf 1548349) (lf 123709890863261) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 5436416071) (lf 16175169712)) (node (node (lf 792721505079378060) (lf 1916995) (lf 792721505079378060) (lf 792721505079378060)) (lf 11879686285) (lf 120410953375891) (lf 3293449)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 136904298930329) (lf 3342675)) (node (lf 121508719730829) (lf 95509714816837451367415836) (lf 123709823844512) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 16643981347) (lf 5033287691) (lf 5033287691)) (lf 1368103) (lf 1663051) (lf 136905641074869)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 4362477609) (lf 14295916693) (lf 3522847)) (node (lf 7969822190145161576596) (lf 66524816023577) (lf 990912328639266970) (lf 3490145)) (node (lf 10671579279) (lf 9298023808194401697964) (lf 128108608643271) (lf 117657945423896))) (node (node (node (lf 95118293049483) (lf 136351656640566) (lf 95118293049483) (lf 95118293049483)) (lf 7046897705) (lf 5436448843) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 15436873824) (lf 954862087519248530) (lf 954862087519248530)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3359031)) (node (lf 87421711769747) (lf 136902151184537) (lf 53332555702301) (lf 3359091)) (node (lf 53328528777241) (lf 12953559225) (lf 136905372803241) (lf 13825703964)))) (node (node (node (node (lf 2617434119) (lf 10604027934) (lf 2617434119) (lf 2617434119)) (lf 123708011454621) (lf 118211393167559) (lf 139104127639725)) (node (node (lf 711647915559436422) (lf 12885729344) (lf 711647915559436422) (lf 711647915559436422)) (lf 837764100167843978) (lf 113813011087502) (lf 3195139)) (node (node (lf 118207768879239) (lf 16644915320) (lf 118207768879239) (lf 118207768879239)) (lf 12416622741) (lf 119311441764505) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 9298167940976811344076) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 14362001443) (lf 92919001325703) (lf 92919001325703)) (lf 368681) (lf 5973352521) (lf 203417436569682)) (node (node (lf 1543675923) (lf 14362984534) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 119860996235410) (lf 3375385)) (node (lf 101715094462613) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3490135)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1859683) (lf 16107307024))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 127005875314855) (lf 113813212455051) (lf 1117027413064843444)) (node (node (lf 14161240211) (lf 16107880534) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 16443482325) (lf 3260709)) (node (lf 1269787) (lf 101717107974297) (lf 120410617757850) (lf 3260771)) (node (lf 18144022470681) (lf 1581239) (lf 127558852821158) (lf 15369175064))) (node (node (node (lf 112711552966797) (lf 13825949754) (lf 112711552966797) (lf 112711552966797)) (lf 12416524455) (lf 7315529805) (lf 2072701)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 819754100241744018) (lf 118211594469526) (lf 3522871)) (node (lf 120407060603027) (lf 1531963) (lf 123709890978005) (lf 3539315)) (node (lf 35736342700049) (lf 869298094524989600) (lf 130307900334283) (lf 15369207836))))) (node (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 88521357631633) (lf 630857) (lf 1062978719843958954)) (node (node (lf 17043571204103) (lf 15369453626) (lf 17043571204103) (lf 17043571204103)) (lf 12416524425) (lf 15906480331) (lf 1711436585126035516)) (node (node (lf 30238650327047) (lf 1966181) (lf 30238650327047) (lf 30238650327047)) (lf 4094074931) (lf 53332287348809) (lf 3440955)) (node (lf 120407194820755) (lf 1414163272303001626) (lf 121510733455517) (lf 3449251))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 118211393151111) (lf 8855504637150434525356)) (node (node (lf 88520417992841) (lf 136352327729216) (lf 88520417992841) (lf 88520417992841)) (lf 7315267629) (lf 6107603027) (lf 3416479)) (node (lf 118209782145159) (lf 9002857885867424759956) (lf 119311441666201) (lf 3293509)) (node (lf 121506572230805) (lf 68723570860061) (lf 53332555800609) (lf 100065222246416))) (node (node (node (lf 756688309946753158) (lf 1876131) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417385) (lf 14564270279) (lf 8389599349)) (node (node (lf 5570224147) (lf 1884366) (lf 5570224147) (lf 5570224147)) (lf 401423) (lf 5973385237) (lf 3391773)) (node (lf 101715094446217) (lf 35737953558553) (lf 1558296054712582170) (lf 3490139)) (node (lf 17044242358287) (lf 139101174472885) (lf 860261) (lf 10200834072))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 3288670247) (lf 120410416439435) (lf 1693419988130267192)) (node (node (lf 117108257235091) (lf 15369715802) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 48934106587159) (lf 3359023)) (node (lf 50029859659795) (lf 136901614297257) (lf 53332555816989) (lf 3342697)) (node (lf 35736342749209) (lf 105565600006302) (lf 1621353596925313064) (lf 138548666662936)))) (node (node (node (node (lf 89070240874630) (lf 102265185058846) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954577) (lf 1876169) (lf 1941613)) (node (node (lf 87420906365067) (lf 136351925076026) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 15906480269) (lf 139104127525053)) (node (node (lf 87421443301523) (lf 16912449637) (lf 87421443301523) (lf 87421443301523)) (lf 7852204085) (lf 48934106505241) (lf 3277117)) (node (lf 120409073868939) (lf 12685107355) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 352291) (lf 1035941177416278150) (lf 16175169768)) (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 120410953392339) (lf 3547567)) (node (lf 7896026205551422750854) (lf 30239992635415) (lf 136903762026649) (lf 3162443)) (node (lf 103914386137229) (lf 68723839311901) (lf 1585320401054597152) (lf 13825605648))) (node (node (node (lf 1006739467) (lf 1917091) (lf 1006739467) (lf 1006739467)) (lf 1876141) (lf 14564270217) (lf 8389566517)) (node (node (lf 10134659219) (lf 16913121404) (lf 10134659219) (lf 10134659219)) (lf 1360113478563840014) (lf 14564368595) (lf 3440927)) (node (lf 119309428007049) (lf 66524279136281) (lf 121510733373595) (lf 3375457)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 1908965) (lf 105563317338136))) (node (node (node (lf 7453250302387237781643) (lf 15436529718) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670217) (lf 1053955576194228362) (lf 136905641238713)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 1540278906820018198) (lf 3162419)) (node (lf 50031738707987) (lf 136901614280857) (lf 68725987057749) (lf 3342701)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 136904835915977) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (lf 123705863938201) (lf 125358554317000) (lf 132507057873101)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 102815948431499) (lf 113813011087502) (lf 139104060407996)) (node (node (lf 100615985504407) (lf 16644882552) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 66526963769369) (lf 3440961)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 139103322218653) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 1335363) (lf 40134926082057) (lf 40134926082057)) (lf 1400995) (lf 5973286983) (lf 16175136944)) (node (node (lf 792721505079378056) (lf 1966147) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906250925) (lf 119861130461395) (lf 3178773)) (node (lf 84628054252196339615170568) (lf 1396146124410372118) (lf 136903761928345) (lf 3359063)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 15101296800) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 3691323431) (lf 1486229663507824650) (lf 139104664330421)) (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 4362477585) (lf 14832836821) (lf 3178789)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 120960977617050) (lf 3514795)) (node (lf 10671546511) (lf 9298010295745849426076) (lf 128108608413863) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 138550679928886) (lf 112710479093899) (lf 112710479093899)) (lf 7046766601) (lf 6241755211) (lf 136905573990584)) (node (node (lf 1237015) (lf 15705309280) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 118761685926086) (lf 3408183)) (node (lf 87421711769739) (lf 136901614182553) (lf 68725987057693) (lf 3391859)) (node (lf 35736342732817) (lf 12953559217) (lf 132506789159081) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 15369224222) (lf 4764917767) (lf 4764917767)) (lf 106113677861009) (lf 127007486189767) (lf 130307900154029)) (node (node (lf 927828394254614662) (lf 15369502784) (lf 927828394254614662) (lf 927828394254614662)) (lf 1417261) (lf 53331750395921) (lf 3227907)) (node (node (lf 118209782161559) (lf 16913350780) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 123709622509769) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 8265136760400524181660) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 14362632278) (lf 110511187370119) (lf 110511187370119)) (lf 10773348927599370633250) (lf 7047094345) (lf 203417436569650)) (node (node (lf 1812111379) (lf 14631419994) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 119861130453138) (lf 3490073)) (node (lf 119307280507029) (lf 1515577) (lf 1794139) (lf 3539287)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 1594329250314862626) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 105565330604086) (lf 11476770955) (lf 11476770955)) (lf 127005875298439) (lf 129207314784459) (lf 1135041811574325428)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 14832803989) (lf 3309861)) (node (lf 32437673631771) (lf 136901614297269) (lf 1810525) (lf 3309923)) (node (lf 18144022470673) (lf 1581215) (lf 1044962122311188646) (lf 15436283928))) (node (node (node (lf 918828891648401546) (lf 117660227125306) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749927) (lf 5436448781) (lf 68727329235005)) (node (node (lf 47832447000599) (lf 1884261) (lf 47832447000599) (lf 47832447000599)) (lf 837768498751226002) (lf 1777753) (lf 3211577)) (node (lf 102814874558603) (lf 33539064487979) (lf 123709890977997) (lf 3252619)) (node (lf 53328528744465) (lf 581699) (lf 130307900334251) (lf 15436316700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c4c493c79d0d95 0x1ba2495c1c91253 0x24a41f846e98f0e 0x24be0b681c8925b) (w 0x1c6a498c0650139 0x24ce1f9871b8d5e 0x1b4c1f986ad0e31 0x24de3c38784926b)) (q (w 0x24ee33389398e2e 0x5b4441493d87e6 0x25062938416927f 0x1d4a373c79d0dcd) (w 0x25163c289438f0e 0x251e474816d1111 0x1e024a4c9270e9d 0x1e14334494b8f3a))) (q (q (w 0x1e74381494d8d52 0x252e4a586f4929f 0x17ea4a8c4650aa5 0xa424d495384fe) (w 0x255e22e841692ab 0x200a36ac6af0da9 0x1b424acc8ed0ace 0x24ba3b9c6eb0ee6)) (q (w 0xe6c401495b8216 0x257e20c849a92bb 0x72a4b0c11d09f5 0x7ac3da496382da) (w 0x1e34377496583de 0x259e1a483308ddf 0x175e22485d70bf1 0x7324b4c39d07d9)))) (q (q (q (w 0x1a4a4b5c1e901f6 0x1c4a4b6c2af0562 0x25c61c2896f929e 0x25ce10a82171135) (w 0x226444d85811151 0x25de30a862e92eb 0x1fe43fa84651001 0x1ae63bf86b892f3)) (q (w 0x10243a5877f0e45 0x25f6294867892f7 0x25fe1f889290399 0x260645483b91121) (w 0x21e24c1c5330b71 0x26064c083cd0786 0x26163c987950ea1 0x1e424c3c83f001d))) (q (q (w 0x1d5c3aa49898d62 0x16b44c5c7190eab 0xdd429a867a931b 0x263e2e785d3121a) (w 0xcd44c8c6a90df1 0x1b2e4c486ca9327 0x26563c987950e29 0x1e743a0499787e2)) (q (w 0x1c2a4ccc74f0e83 0x1e54382499b8d5a 0x1d1a4cec6cd0e0b 0x210c007499b9336) (w 0x267e3a087909087 0x3a4d0c85b001d 0x21140074835906a 0x20c6418800e908b))))) (q (q (q (q (w 0x16da4d1c4250929 0x14cc29684170b26 0x163c20b49a58b72 0x11642ac49a78b26) (w 0x14744a049a98b12 0x26ae4c583f09283 0x64a355c6ab0dd5 0x3a0c9c1950012)) (q (w 0x1bd20cac417108e 0x24e433446eb8f3a 0x26b63758712908f 0x1ab437d49af866a) (w 0x26ce36983351363 0x1b3c4dac7870e75 0x1cda4dcc4ed136f 0x26ee3c087378f3a))) (q (q (w 0xcda4dec9910d9d 0x3a4dfc6d31362 0x1abc376482d905a 0x21941a488de8ddb) (w 0x162420b49c1912e 0x271617883369387 0x21a4432850910e9 0x27263ca8792938f)) (q (w 0x19da356c6ad0da5 0xd2447d46d38a52 0x1b624e5c8691136 0x273611f86ff0f1e) (w 0x20fe46b883f04a5 0x1a4a4e7c71f0811 0x94a4e8c5d10ba6 0x1b8242dc91110b6)))) (q (q (q (w 0x1ca4352c23f0d4a 0x1902186c409061a 0x1b8639c86a70eee 0x20d24e9c0d90aad) (w 0x1bda4eac8950132 0xcdc1c389d78e0a 0x276e178838693b3 0x1d0a4eec187001d)) (q (w 0x278639c89df8f2a 0x17a449149e38a8a 0x107424d49e59232 0x23742f488d893cf) (w 0x27ae310863493d3 0x3d2374c6e90df1 0x6ce19084df0366 0x125437cc0670139))) (q (q (w 0x26e40e649ed8936 0x27c6233855293df 0x201a4f9c4a911d1 0x247a4fac39d0736) (w 0x7324fbc801075e 0x69c07a49f9926a 0x3a4fdc0d109be 0x12c427c483b9076)) (q (w 0x8d413149fd8a3a 0x9ec13f863684c7 0xc6618c82fe93ff 0x28062e785d30ce9) (w 0x170a501c44d0c6d 0x238a502c06b0c12 0x281e3fd88fd0ada 0x1822504c5eb08a5)))))) (q (q (q (q (q (w 0x19a2505c2af0576 0x10a424d4a0d8c8e 0x28363c08a0c941f 0x1de2508c2d707e5) (w 0x1e1e38387798f0e 0x1c4c3cec79d0ee9 0x91c126837a9427 0x285e3238684942b)) (q (w 0xba2353c6a70f26 0x26541f747938502 0x1bda50dc6851433 0x287e3bb8a1d8f2a) (w 0x114a3bac9890ee9 0x1aa43cb49898512 0x18a2354c7850d0a 0x27243c147858ba2))) (q (q (w 0x288e33386811443 0xe1a512c6eb0f21 0x289e17883ef12de 0x1a62374c6e90661) (w 0x436b8a298f1a 0x17943334a2b847e 0x19263248668945b 0x209a517c5170cd1)) (q (w 0x1e543bb4a318c8e 0x28ce3ce87808eef 0x12251ac2d10c69 0xd244514a37889e) (w 0x28c44144a39923a 0x1a6c34c80009463 0x1a6e018849a8d33 0x211251dc6470c81)))) (q (q (q (w 0x252c3354a3d830e 0x1c0c4ed4a3f866a 0x168a381c7130d62 0xbc41994a4189a2) (w 0x1ac635886f51487 0xd243f246f58e26 0x25bc1c44a45868e 0x1abe357870c948f)) (q (w 0x1702386c34f145d 0x1e422e0c23b0b9a 0x1ac3064a2f929e 0x119424e4a4980d2) (w 0x194033860c9497 0x293e1a483f2949b 0x18fa528c6150c09 0x29563498a538c8a))) (q (q (w 0x295e32283950d29 0x1a4252cc9d70661 0xd244084a5b8c2a 0x297e178864294bb) (w 0x19724e1c5851385 0x275c1c24a6189b2 0x1a5c191869093af 0x299626984ba94c7)) (q (w 0x18ba533c6af0709 0x183c3174a698bd6 0x29b6168863694d7 0x1cca537c4dd0d2d) (w 0x29c638f87338f1a 0x233a397c78d0e5d 0x27744774a738c8e 0x29d6232855c93bb))))) (q (q (q (q (w 0x1ef253bc5e50bbd 0xd3c4534a7985ae 0x29f620f849a94f7 0x13e420e8519082d) (w 0x107427d4a7f89fa 0x109424e4a818a3e 0x2a162bf85589507 0x105a543c0630931)) (q (w 0x15fc2a94a898afe 0x2a361d387f09517 0x1252547c4d7082d 0x26c4ea4a91883a) (w 0x111c27c49d5912a 0x2a5624285569527 0x17e254bc459082d 0x2a663178635050a))) (q (q (w 0x146628c851f082d 0x16da54dc42709f9 0x154427c4a9d8412 0x105c26b85568aa3) (w 0x2a862988416953f 0x1d0a551c447082d 0x134420b4a1d943a 0x19e418f865e954b)) (q (w 0x15f45444aa78ce6 0x2aae28886689553 0x3a556c4d10979 0x28a438f47c98f92) (w 0x3a514c4090002 0x174c55342418482 0x14f42dc4aaf8ce6 0x1a5a558c40b0822)))) (q (q (q (w 0x13643484ab3872a 0x2ade2678552956b 0x2ae646881630fed 0x16aa55dc4470859) (w 0x1ac24e49ab9356 0x258255ec09903b2 0x119424a49619282 0x19cc1448676957f)) (q (w 0x2a4e54984fc9583 0x13aa561c0890f4d 0x25242d54ac5936e 0x1572564c1c9158f) (w 0x3f40e44a95952a 0x17662ec85c09597 0x16da566c7950d99 0x28741994acf844a))) (q (q (w 0x287625482f10a8a 0x155c2a9806b08dd 0xccc4de81cc88df 0x2b4e1d783ee95a3) (w 0x18a2423c84707dd 0xb8c31846298916 0x9c225804a95ab 0x2b662f4863695af)) (q (w 0x24bc3a1cacd0e85 0x105a566c16d0a8e 0x18da56dc5330a5a 0x2b7e1688add8bca) (w 0xd541f98ae18cd6 0x2a862958aa095c7 0x18dc31782b70c51 0x2b9e4a485ae95cb))))))) (q (q (q (q (q (q (w 0x26e2574c15f0391 0x2bae56580fd0a16 0x2bb620b84af08d9 0x2bbe3cf81df0f85) (w 0x2e405a80230095 0x2bce21284fc95e3 0x27b257ac5650a8d 0x2a1a57bc49b0056)) (q (w 0x26642d54af980d6 0x1d5c3bd4afb8a8a 0x12257ec7470c7a 0x1c443984aff850e) (w 0x1cc600084570d46 0x116c580c61b0c05 0x26c64d8873c9607 0x26f41994b058666))) (q (q (w 0x16aa584c1c9160f 0x73239dc73b1286 0x7224a1c4eb136e 0x26e40e44ae795ce) (w 0x17b42ee49b98216 0x1ca42044b0b84ba 0x2c3601d81508e53 0x2692587c9950d0d)) (q (w 0x1d5c39e4b118446 0x1bf638e86fc8e7b 0x13e2589c2210139 0x125258ac4f70062) (w 0xb424a4b178832 0xe9c1c34b198932 0x2c760ed85b69637 0x2c7e58a842f09ed)))) (q (q (q (w 0x2c8624a8b190861 0x16c2591c9490395 0x42c0e44b258a42 0x1d6c3c6871e964f) (w 0x26d4275471f8812 0x19e2595c7531653 0x2cb62f885dd04fa 0x2cbe2f8825d0bb9)) (q (w 0x10b2391c7230811 0x10b62ed85dd0066 0x178a598c4290bc5 0x19ca4a9c5db12a6) (w 0xac24d4b338bd2 0xa3c22a8608966b 0x2ce622d8b20966f 0x151a545c45f1515))) (q (q (w 0x1c9c2044b3b82da 0x29c653884088e4f 0x15723a3c7570e8d 0x42c1994b3d831e) (w 0x180c036846c967f 0x135c2dc4b418c0a 0x17943324b438b6e 0x2d1e21284f6968b)) (q (w 0x18ba5a4ca2f0d09 0x8e417f4b4b8bd2 0x98611a826085ff 0x197232cc5d30cb1) (w 0x174c32f465d8ba6 0x170e11d85c28cbf 0xa7217ec23905f9 0x8e4180429d846e))))) (q (q (q (q (w 0x175e2e785d68603 0xbea32dc5d30cb5 0x174431342fb8472 0x17ee2e785fa8c4f) (w 0x17e2315c5d10c55 0x8e418c45f98b9e 0x29862e98a608633 0x115a2f3c5c70bcd)) (q (w 0x8bc14a44578802 0xa5611882f4845f 0x12b217ac5c90c25 0xffc20d44ad8806) (w 0x16fe11985be8837 0x2822309c11313f9 0x215c4ee49fd883e 0x1cc6200873093bb))) (q (q (w 0x2502c23b1409 0x1a8c00046a18d42 0x1a7634e80008d47 0x82000c69f0001) (w 0x1b5c11f40218d66 0x1ace36c823e8d3f 0x8fa36bc6db047d 0x1b7c11f46d98dba)) (q (w 0x9e63718278847f 0x102236dc7210811 0x1e5436344098e4a 0x1afe3ab86be8d8f) (w 0x1b02364c7570d91 0x1c7401046c18e3a 0x1b763c6875a8043 0x1aca34ec78f0d39)))) (q (q (q (w 0x1e3c36d46b38f1e 0x63bf80008db7 0x1c8a36bc77f0dad 0x1dc43ae46df8efe) (w 0x1b663b886d88dc7 0x1ad2204c7710811 0x1d3435046b58e9a 0x1c763a687268d43)) (q (w 0x1a8a379c7110de5 0x8d400746a38e22 0x916122800e846b 0x3a11dc23b001d) (w 0x8dc007422b8456 0x8e611c800e846f 0x3a121c243001d 0x202c0074711906e))) (q (q (w 0x1c8e425800e8e43 0x3a392c853001d 0x215c00747278fd6 0x1d5e427800e8e9b) (w 0x94a007c7a5001d 0x2c1294007800e 0x3600682528017 0x94e2e284050b7d)) (q (w 0x175a2dfc5cd0b85 0x1a450245c384fe 0x1d6e0f48aea8baf 0x2c6a3aec2dd0539) (w 0xe6c1f7477182c6 0x1e3624586348eff 0xfc23c7c35507e5 0x1d0c0e547958e36)))))) (q (q (q (q (q (w 0x19a44dd84ea8f4b 0x202e22c8b208fd7 0x2c9a41bc6fd0665 0x19c238484b82c2) (w 0x214e24d8495109f 0x18bc31b82b70f09 0x28161d686a490af 0x28261ce835507dd)) (q (w 0xfc2575c4a315e5 0x36425c4b1b961e 0x2d3635187608973 0x16545a7c21b0b6d) (w 0x1a1c36581ca96a3 0xfcc49c866a8d97 0x18d431782d10bca 0x183c1688b1a96a7))) (q (q (w 0x2c6e2f4862f0c6e 0x2ca636785111651 0x13aa5aac99f0a89 0x3f45abc54513c2) (w 0x1faa5acc4a90a22 0x1d0c2a247eb81fe 0x58c5aa868496b7 0x18ec2a24b55874e)) (q (w 0x18d25aec6850ee2 0x265c3424b5f8c32 0x265e323856d075e 0x2ca25b0c2b10c55) (w 0x3fc2754b2981fa 0x2d961788b0496c7 0x19a23f5c34f0fd5 0x191431e46a98d52)))) (q (q (q (w 0x18545a04b678b7a 0xfbc52b866896d3 0x1cfc39b871b0f02 0xbd438e876c96d7) (w 0x1acc3b185e696db 0x2d365a6825296df 0x19a24afc08312bd 0x2b8a5b8c3330c76)) (q (w 0x1b3c49389370e26 0x2dd623c873096e7 0x155a5aac56d16a9 0x5742ac4b7782ba) (w 0x2dee328869096f3 0x10b25bec15d164d 0x128c27c4b7f8bd2 0xcfc32286769703))) (q (q (w 0x15b40b18b5c9707 0x5842b6854496bb 0x2e1e1918696970b 0x1d125c4c3230cb9) (w 0x2bf42a14b8b8ef2 0x6f406880f295fb 0x17943174b8d8382 0x1a445c48696971f)) (q (w 0x2e4624286029713 0x179a5c9c1fb1355 0x46427c4b9584ea 0x16642cd8416972f) (w 0x18ba5cdc6971733 0x11543018b9d8baa 0x16f43214b9f8a86 0x2ad626b8ab49743))))) (q (q (q (q (w 0x8041f74ba39712 0x13dc06c84bc974b 0x2ea62108ba789f6 0x1a0434282a905e9) (w 0x2eb63b582f49757 0x10845d7c5eb0bb5 0x1a042f28a6a9763 0x10345d44bb38cca)) (q (w 0x5843d285469753 0x2ede129863e976b 0x18ba5dcc4210bb5 0xb9c31b4bbb8892) (w 0x47e08f84fa977b 0x15625dfc4210bc1 0x2e543344bc182f2 0x1d2c2bc4b958cca))) (q (q (w 0x33425645798dbe 0x180a066c63f0c7a 0x2a256c61708be 0x101c5ca46df878a) (w 0x2e5617383fc8e97 0x2eaa5e1c9850b55 0x3325e2c71d0eda 0xabc14e4a7194e2)) (q (w 0x2f262358558978f 0x1772146c0410519 0x16aa5e5c5e30892 0xe6c5c94b2b9656) (w 0x2f3621584fa9727 0x12ea5e7c44d12ed 0x2a2c5e8c55901ba 0x2a2e208857f08be)))) (q (q (q (w 0x16e25e9c5190b61 0x17ac42b4bd58a3e 0x3dc5c04bd78816 0x272449b8bb297b3) (w 0x2f6e5e785b89767 0x17025eec6211711 0x18544bb8b410bd6 0x56c06780f49683)) (q (w 0x2f642a240cf82b2 0x2f66147838481eb 0x2f7e2c58587082d 0x180c306848b16c1) (w 0x2f860928bcc96c3 0x9825f1c6151695 0x2f962ee85db0066 0x2f9e210852509f5))) (q (q (w 0x2f925f4c5fd0c5d 0x177459686790672 0x2fae30b862e8673 0x105a5f6c6170c05) (w 0x146c20b4bef8be6 0x1a414e451b8a4a 0x180c306861f17e3 0x2fce2f785da8c3f)) (q (w 0x10b25dcc5ef1771 0x105a216c5db088e 0x2c9a5fac5370a5e 0x2a9a5fbc4a316ee) (w 0x17a45998bf989ba 0x10342f98aa697f7 0x1a145c183ee954f 0x2f442a94b83873a)))))))) (q (q (q (q (q (q (q (w 0x1874505869697a3 0x2ffe1ba867897fb 0xfc2600c39d07dd 0x17a419c4c03873a) (w 0x194c1af8674980b 0x2c0622f8b00980f 0x302630e83c10d2d 0x182a605c3bd0d29)) (q (w 0x16042d8460b8b82 0x303e1408636981b 0x197a07ac0f50391 0xf4434b4c118646) (w 0x19e260ac61d1827 0x30662f88c1786ce 0x17d431882810cf1 0xe744d54c1b8c2a))) (q (q (w 0x307e16f8638983b 0x722610c39d1635 0xda433b4c2381f6 0x1e445358680984b) (w 0x1e40574a6b8aca 0x30a63118692984f 0x2d7258bc455162d 0x2c5c2a14b5d874e)) (q (w 0x30ae39b874109d2 0x2544616c4cf17a1 0x30c621285da985f 0x2c8624a84471641) (w 0x2f42619c4cf12a1 0x116c20b4c3588b2 0x1cb4203841a986f 0x16406186a30e62)))) (q (q (q (w 0x13a42a18545003e 0xac414e405989d6 0x101e32a86768187 0x13ea300c6010c69) (w 0x12724aac42712aa 0x1cbc22b4c398122 0x18743494457939e 0x30ee16f86348e5f)) (q (w 0x30f626e84d312a1 0x30d25b1c50b16c5 0x2dec20b4c3f8822 0x2f7c2ac4b7b9386) (w 0x13a400f841a9883 0x186c5c44c4389d6 0x12a402c4c45882e 0x29ae5a28a6a80b3))) (q (q (w 0x2ece3a88bb30ea5 0x19424c4c478b56 0x11a4625c60d1893 0x2f3c55a8538989b) (w 0x1e045354c4f8c2a 0x30ce26b8c3294d7 0x268a628c41f0929 0x116c5f64c5388ca)) (q (w 0x315607380de97db 0x1caa4a2c9450b55 0x42c0e646db8db6 0x30ae2548c2a98af) (w 0x2a3a62cc02b04c1 0x11a424c4c5b890a 0x317e22d849898bb 0x268c630c4870c5d))))) (q (q (q (q (w 0x116c24a4c638bd2 0x105c2f9885698cb 0x2ce62058b3898cf 0x18545e78ab5082d) (w 0x268c427849a98d3 0x104429c484f884a 0x318442b4c6b8816 0x31b62f68ad498c3)) (q (w 0x162552c4851549 0x16ac3a787370e82 0x31c623a873098df 0x1782598c25f1661) (w 0x12f2639c25f0852 0x31de5798c75899e 0x109427d80d9168d 0x31ee13d85e098f3))) (q (q (w 0x31f606e80d515e5 0x254a63fc2130375 0x1992640c5db089a 0x1cf43bd4c838f02) (w 0x2f762088bdc990b 0x321e2f883770cf1 0x9825f9c41f17e5 0x12a42754c8984f6)) (q (w 0x32360ba81d89917 0x211a647c4a909d1 0x12a44a148478c8e 0x27842774c9181fa) (w 0x32562548c938a86 0x30d264bc99b0711 0x269c6224c358afe 0x326e22388529933)))) (q (q (q (w 0x102c2238bcf10a5 0x327e26c8674993b 0x269a650c4dd082d 0x328e2dc85b70a62) (w 0x18ba652c0fb15a1 0x2872653c4170916 0xdcc33c4ca981fe 0x16ac35387509957)) (q (w 0x32b626c865e8d4f 0x1512657c48900fd 0x36411a4cb182c6 0x109c27d402f805e) (w 0x219c23288709967 0x21dc1e187ec996b 0x307265bc5650ace 0x131c1864c1d8aca))) (q (q (w 0x67413682a508fe 0x5d441642a5833e 0x32e629184fa861b 0x1f2a65dc35510e9) (w 0x26346014cbd8232 0x145c65e498d8aca 0x32f62d28875138e 0x126a65fc49b10c5)) (q (w 0x5dc1864cc1884e 0x2c3e5878c02861b 0x1a8a661c64710e9 0xfba662c16502d2) (w 0x1a12663c3510752 0xea41f7830f861e 0xb4c16a869e9993 0xe745238c029997)))))) (q (q (q (q (q (w 0x59c0b586a0999b 0x16542c88416999f 0x2e4a668c5b10b23 0xb5411f4cd38ace) (w 0x2c4164cd585a6 0x1b6a66bc86d001a 0x164621856b0ad2 0x16625487410e6e)) (q (w 0x32222b4c6470c79 0x18dc43946db8056 0x126c43785e10db6 0x3226223844d10c6) (w 0x311e3238565188d 0x335a66cc56715f5 0x2e4452d4cd7800e 0x31a42f4866d0b82))) (q (q (w 0x21ba336c9770c2a 0x33763178cdb8bd2 0x7fc40680970f4d 0x30ac3a785ab03d2) (w 0x21942b288630936 0x2fd428d88690f96 0x21dc66e86171542 0x21c427f886d0cda)) (q (w 0x191c02c8a6a99bb 0x1e9c5de885e80b3 0x25043e581ff0402 0x179421f805910ca) (w 0x16a43cb89370cca 0x15946238bb30d02 0x21ac415886110da 0x218a02cc64709fe)))) (q (q (q (w 0x29ae34087911856 0x20346488083197d 0x29ac2b687ed0412 0x16dc3e5886503b6) (w 0x1644348adb0a32 0x105c43b84d70c8e 0x21b430786170c2a 0x29ae4388c8909fe)) (q (w 0x21a43f68a9d1019 0x157c2b2856d02d6 0x115435085430a92 0x94c06286030ebe) (w 0x18f4320801f0b7a 0x21842548c8f09d6 0x1e3c42f401f9056 0x148c10e81db0f96))) (q (q (w 0x15b443487ed0b6e 0x4da062c55f0aca 0x2d741ab803701c6 0x2f1414a86d701ee) (w 0x12ac253830709fa 0x94c31e863f0946 0x1dac36e86ef0d72 0x11cc3e58bab0ed2)) (q (w 0x218443685190a46 0xaa427f886b1056 0xde32386850d02 0xe743d382e710bd) (w 0xc1c5e282950942 0x18f431f84ab094e 0x1da436e86ef04a6 0x21a42d4847d1756))))) (q (q (q (q (w 0x3143408685006e 0x27243aa801f10ca 0x1abc39b87410f3a 0x1e0c3c4871b0d82) (w 0x191c332878b0f02 0x21c427f886b10c2 0x18d4168862f0bca 0x7e66e887514d6)) (q (w 0x2f74242849510c5 0x337400f887718d2 0x218a00fc87110da 0x21c400f8867157e) (w 0x32443e5401f90e6 0x3163238b44806f 0x4de2548ac5125d 0xda1abcc5d10e1))) (q (q (w 0x6e443a81db0a5e 0x2e1431e87ed0c8e 0x12a439c89df0eee 0x136c6198867191e) (w 0x185420b887709ae 0x313430485bd0c2e 0x11a420c8c8910da 0x16c031808310e2)) (q (w 0x21941ab8099101a 0x21cc00f886f084a 0x19b45ee403789fe 0x157c2b2887718d2) (w 0x20ac430886d18de 0xda1abc87109fe 0xde43884691892 0x128640683df10bd)))) (q (q (q (w 0x16a2255c1ed0406 0x282442f44db8aca 0x8740ed88750f96 0x135c2db852b0a5a) (w 0x2fb430b8b9c8b53 0x323c25489e28cdb 0x21bc33688728d73 0x314317466d803e)) (q (w 0x13fc4368aa110ea 0x21a42b28b9e818b 0x277c2548873018a 0x323c39b87810e72) (w 0x106427f8c3310ce 0x105c55a8877003e 0x3164368c890cda 0x7a41ab46ef90de))) (q (q (w 0x14ac29788690f96 0x16a4379829486af 0x21a412983050ec2 0x164320863d0cd2) (w 0x2ec1ab88750c8e 0xdc4378429105a 0x1e043bb873f0e36 0x1fb4377860f0e6e)) (q (w 0x1ce44ef84a9170a 0x106427f8865191e 0x105c6198867003e 0x21cc4368c890cda) (w 0x21dc6348872806f 0xde436866d006e 0xdc02cc42510dd 0x16400f4037803e))))))) (q (q (q (q (q (q (w 0x21a4550887480b3 0x1a1c34185650c8e 0x217c1ce80c50c1e 0x21dc1f183df10ba) (w 0x2724437887318d2 0x1644328c8f0e72 0x106427f8037101a 0x105c6198867003e)) (q (w 0x7e4368c890cda 0x2a2201bc465185d 0x3742a9405989ae 0xf7c40640c58ab2) (w 0x20c07e89ee860b 0x7e00f887086af 0x2d2a295cbeb1541 0xe74423452f8c2e))) (q (q (w 0x19b630b86348b53 0x218a377c3550b51 0x133c25c401f803e 0x16ac4cc85428973) (w 0x15244f084e88de7 0x1dae4368cd68ed3 0x6ea3c1cb5115b5 0xa0c56b478f82f6)) (q (w 0x1daa4ccc0b1016a 0x1e3a4f1c3c9078a 0x3440e0478f81d2 0x114457840d1837a) (w 0x20b24f7c0b90516 0x18d2504c0950122 0xae403f4a6b8566 0x1daa544c1b90376)))) (q (q (q (w 0x72a55ac36b06e2 0x107c20b4af182c2 0x16fc2f149a99352 0x2e7e0fc87e8973b) (w 0x126a5d5c09d0931 0x155a5d9c427012a 0x2fe43394bc59386 0x30be178863e97f3)) (q (w 0xcfc31e8a1f0669 0x311e33986790c8a 0x322627b802f09f5 0x178c2f28255147d) (w 0x291c1f84a3f8bb6 0x32464d783f2948f 0x8e265fcc7509f5 0x2a5454f40d781ae))) (q (q (w 0x2a561a38c908473 0x176c2f1827f04c1 0x32461788330953f 0xfc266bc17703b1) (w 0x13ea66ec39b03ee 0x109e2138a9b099e 0x283a51ec18b1479 0x2a4c11c4cdf8136)) (q (w 0x29641c3423989f2 0x30c3014a5985e2 0x11342f040c38c1a 0x1f5409087c899c3) (w 0x339621285e299c7 0x1832673c425153d 0x32fc27e4ce988ca 0x109c00284bc997f))))) (q (q (q (q (w 0x1e1c32044279536 0x33b6178864099d7 0x2402677ca011219 0x33c62e685cf1862) (w 0x126a679c4690b7d 0x17145154cf5884a 0x112427d4cf7880a 0x1bac1984cf9889a)) (q (w 0xb041c24cfb8e26 0x1a3460842c18662 0x33f614181568d1b 0xae015802d0bc5) (w 0x300a67fc4930185 0x134425d4d0185ae 0x2cf659e8d038ab2 0x341600180090259))) (q (q (w 0x1a0a681cd030ab9 0x17a42ee4a219442 0x34262ca85b69a0f 0x269a685cc5b0b6d) (w 0x111c2184d0d883e 0x343e56d85b88863 0x1832688c5f30c5d 0x1eba689c605090e)) (q (w 0x13aa68ac8150112 0x1ec05c4d178216 0x20440f687aa9a33 0x117c5424d1b9136) (w 0x20540af87f4950b 0x57c4014d1d90fa 0x16aa68fc88d104a 0x18643024d218aee)))) (q (q (q (w 0x2e44b28d1a9a47 0x42c5684d2583b6 0x2c00388309a4f 0x2ab2418c00d110e) (w 0x2c390454d8a9a 0x207c006881f000e 0x1a4c26e865c9a53 0x28843334d2b8d2e)) (q (w 0x2c00688349443 0x19a2696c89f000e 0x10a401a4945928a 0x29be537865c9a5f) (w 0x1812698c03f02a5 0x29bc32d4d338c3a 0x15942b388068cb7 0x23bc28b87d694df))) (q (q (w 0x220c2b387ee9a6b 0x34e630a86309a6f 0x32fa69dc4b1082d 0x12f427c4d3d805a) (w 0x1fe42bb88f09a7f 0x191c3e04a6f94de 0x1cee39d8c8a9a83 0x16826a1c5bd0bc5)) (q (w 0x281a6a2c40b081a 0x35142db4a0794de 0x283639b8a0c94df 0x156267dccfb07d9) (w 0x351e2358d458302 0x352604880950e41 0x352e16f82e51a51 0x87c6a6c04302a5)))))) (q (q (q (q (q (w 0x18545c38a5a9a9f 0x35462f48630970f 0x354e32983bd0d25 0x20426aac5f5181d) (w 0x303c33c4d5787b6 0x2b063288ac0981f 0x289e1cd8163144d 0x20826acc6150d25)) (q (w 0x25dc4114d5b8bd2 0x357e1b986749abb 0x24ca6adcd5b1ab9 0x272439c4d5d85a2) (w 0x358e0c185569ac3 0x12f45d38005085d 0x35962b28818885f 0x105a3f5c5110fd5))) (q (q (w 0x6626b3c6170bd6 0xcec27d4d6980d6 0x35ae23284988677 0x35b644785110f99) (w 0x35be43a85110f95 0x35c628485110fb1 0x35c43f2850b11f5 0x234c28b87d49ae7)) (q (w 0x35de6b988df1aeb 0x35e63e9850b1179 0x34a26bdc7750d05 0x1fa6bec3c9078a) (w 0x70434b805d091e 0xb746944d7f8376 0x32143214d8185c6 0x18da6c1c4a91916)))) (q (q (q (w 0x7746114d858bea 0x361e4e385aa9847 0x25943d182031035 0x3626173887292cb) (w 0x1daa6c5cd0915b5 0x1a5a6c6c2e305ba 0x336c4394d8f8c36 0x336e1fc801f0cf2)) (q (w 0x364616d82e10ed5 0x21ca6c9c5830b6d 0x14642dc4d8d9b1a 0x365e00f85b89b2b) (w 0x3b40ad4d9987f6 0x367624c88629b37 0x72c2a3808308aa 0x1d643a786d50e82))) (q (q (w 0x218c55284989b3f 0x72c07b808309f2 0x3672552c86d0392 0x13422b4d9d8106) (w 0x13e458a8113048a 0x15142a384a308ea 0x1f2c55286cd13be 0x145c4e385150a26)) (q (w 0x21846cf85ab0b5a 0x20346c6887510d6 0x3664434855f07be 0x19141934d9f99b6) (w 0xe1c34280e105d6 0x1b1c38289c9033a 0x2a946c34da1874e 0x21dc6d086cd0ea2))))) (q (q (q (q (w 0x219c5ef89c30fda 0xfdc1fc886d1b3e 0x20346c683db10ba 0x3664434855f07be) (w 0x36745914aa599b6 0x2a9427f8c5b0b56 0x157c1ef880d10da 0x2822552cd9910d2)) (q (w 0x13dc27d89ed01b2 0x218c20e89550936 0xf7c2d584ff138e 0x336c6cc88690abe) (w 0x56407e87ca9647 0x1074223844b10ca 0x3dc04188630936 0x1d6436a81c90396))) (q (q (w 0x20341fc8aa51646 0x2afa552c3fb07be 0x21c44318b23883e 0x1fb45ef8d8790de) (w 0x2a940b6815f10ce 0x20341ed885d10da 0x36243d34aa587be 0x36644348aa503da)) (q (w 0x2eaa552c3df101a 0x35a25d5c3df1632 0x70406880f1152e 0x218c57c8bab195e) (w 0x9341ef83db10da 0x2a941fb8d8d1b12 0x2eac4314a9787f6 0x105c244807b00ee)))) (q (q (q (w 0x2a5c0dd81bd01e2 0x2a946c683f710da 0x3d465a4a9787f6 0x367443184ff138e) (w 0x1b140e585ab0e82 0x36840ce86cd0ea2 0x1a5443b8577074e 0xfdc1fc80e1064a)) (q (w 0x21740af8cdb1b1a 0xf7c40681e307b6 0xfec55285b710d2 0x145c0aa87ca81c3) (w 0x7242d580f709fe 0x15dc6d086cd0ea2 0x21c207ac1e302be 0x21dc34a8657188a))) (q (q (w 0x2a5c3f680e101ea 0x21741fb83f910da 0x20346c6887507b6 0x2a942db886907be) (w 0x21c2362ccdb07f6 0x3d443b8873170e 0xf6c42e83f707f2 0xf7c4068d8d10ea)) (q (w 0xfec55285b710d2 0x1d6c43240f599b6 0x1d6e24d8419083a 0x70402e8d8900fd) (w 0xfdc07a87ed0376 0xfec5528d8d049a 0x219a07ac6c50816 0x16ac2b28a979b0e))))))))) (q (q (q (q (q (q (q (q (w 0x20c0e589270e9e 0x21dc36288630eb6 0x145c1fb83250d2a 0x1f2c0f48cdb10ea) (w 0x363407087ed01da 0x2a942db886901ea 0x3861ef880d07f6 0x1b14070816d152d)) (q (w 0xf7c40683db10ba 0x3d632b841681c3 0xfde5fa836f1b35 0x20b2362c51f00b1) (w 0x16da3adc10f022a 0x11440ad4a97841e 0x12e2552c5f9089a 0x137434644b989e2))) (q (q (w 0x153606e854c8d1b 0x18a2070c3dd01c1 0xd8455a46298ba2 0x25964b28d1a86c3) (w 0x352255acd711ae9 0x45c3ad4bab812e 0x1e3e1dd878e8eb7 0x2a9a2ebc5cd0bad)) (q (w 0x8cc67b4aa7881e 0x32be2e88d66988b 0x349222bc40108ad 0x9441fb4cb58386) (w 0x202e205880a87ef 0x201a5a0c40b1681 0x20c266dc8fd03c6 0x28346474831910e)))) (q (q (q (w 0x173c2e88630910f 0x106422a8768941b 0x7d43f84cf78932 0x17745e585fa9a37) (w 0x1acc37f83588bf7 0x180c036829c86b3 0x2eda692c6050dff 0x19d26a4c69f0dba)) (q (w 0xe9c50b4d678646 0x1814689862a9ad3 0x2c006874c9ae3 0x234a6bac90d000e) (w 0x23826c3c8e31916 0x123c42b4d898c8e 0x134c27c48578c5e 0x2e144cf86849b1b))) (q (q (w 0x366632c8326933f 0x30a26cec4a90c79 0x14626cfc6230cb6 0x15b45ac4da18b2a) (w 0x191c4884da382c2 0x191c4d04911921a 0x1c005800d0e9a 0x3411d49119222)) (q (w 0x17362e680070016 0x197a6d2c00d0469 0x191c49144d389a6 0x1b6636c870e8cbf) (w 0x1962387cd6f10c9 0x60c2ac4da789b2 0x36ae03187209b53 0x2a3a6d6c65d0d29))))) (q (q (q (q (w 0x36be27c84fd088e 0x29da6d8c5111915 0x135c33b4a778832 0x14d40954db38ca2) (w 0xa46d54db58a42 0x36de3ba8a169b57 0x36e633a8cad0cf1 0x17326bdcd7b0c7d)) (q (w 0x357e33a8d5f06da 0x36ee1af83670b99 0x36f61f88995142d 0x338e272812519c5) (w 0x1f74005800d0f91 0xe2a3e4c7dd000e 0x154c0ae84a319d6 0x1c3ab4ceb8ab2))) (q (q (w 0x2416482800d0016 0x36fe0068007046d 0x3400580071075 0x1a2c31848c5918a) (w 0xb8c6c2468b8cea 0x19444f584169b83 0x18846d984169b87 0x17cc6e186930d2a)) (q (w 0x36ce3308cef0c6e 0x370e349862d0ce9 0x36ca6e2c15f0ff1 0x17a45f24dc39b86) (w 0x8dc52889049b8f 0x1734006800b000e 0x370c2e986531b93 0x36ce6d982dd1b82)))) (q (q (q (w 0xf2c3308cef1b91 0x1b3a677cdb3078e 0x5b46e24dc38ef2 0xb8c2fa868a9b8b) (w 0x2412345cdb319de 0xdcc1b686150c46 0x24040034cef8d16 0x1a2c1b9836d0e46)) (q (w 0x36cc480800a9b67 0x36ce345836d06e6 0xdcc6d989010019 0xd8c6e3868b06da) (w 0x1a2c1b683730b9a 0x18c43378c2886c7 0xd8c1e582dd0d16 0x3294432436399de))) (q (q (w 0x3ec3ea43738faa 0x1c422466f8216 0x1fa345c00b001a 0x30a60e081bb00ba) (w 0x33be0b1816d0fd1 0x21fa6d9c1610fdd 0x37263e6880f01fa 0x19bc3e580fd10c9)) (q (w 0x373607d87de9b97 0x373e0f281e90f69 0x1a2a6e8c00b001d 0x1c391468b91e6) (w 0x24046e9c00b001a 0x2fa65f48ae49203 0x308a6eac10b0669 0xa646994c2382be)))))) (q (q (q (q (q (w 0xd1c0f383ee9a67 0x6dc24681ba9baf 0x376e3a18b849bb3 0x377616b808913f1) (w 0x1252676c4a919d9 0x18bc2fe86171546 0x19542f48dc70cf2 0x19626efc31f0492)) (q (w 0x17546324de192ee 0x1854534841717da 0x1a126f1c6591bc2 0x27241c386410a82) (w 0x19ca2a0c7050eee 0x2b6a6f2c5d30b9e 0x148c46b87f70b2a 0xebc2b6899e9bcf))) (q (q (w 0xdbc1bb88c4933f 0x37ae10689829bd3 0x72a64bcc970a8d 0x37be0b68ded8112) (w 0x76c10e8c03112d 0x111c31b85b905a2 0x258a6f8c4950892 0x23443898817124e)) (q (w 0x20c2c18df10412 0x111c2dc81db0932 0xfec44b4df1892a 0x1a1c3cd871b1806) (w 0x183c6f887f7074e 0x16c42af82d11776 0x18dc22385b903b6 0x235c24a84170892)))) (q (q (q (w 0x37c6044881687f7 0x1c723b6c76d05e9 0xd545d24df38ade 0x37d623288d0974b) (w 0x1ca2502c3a91409 0x37ca6fbc5730ade 0xd0c3524df38ae6 0x5ec4c34df9869a)) (q (w 0x37f603881b69bf7 0x20fa6ffc4a30c79 0x30ba700c3c1077a 0x2545074c2f9b12) (w 0x38164e083f29c07 0xe12703c4650189 0xba704c63f0f0e 0x119458c4e0b88ce))) (q (q (w 0x15cc3ce8a709c1b 0x1c4c28985150aca 0x29c61f788471436 0x11d421e82a716d9) (w 0x16b42d586870986 0x1d1c3aa87910a8a 0xe2464b870b129e 0xe742b2816d199a)) (q (w 0x5a434c44c383de 0x383e2f48674992f 0x2eb2708c5350ced 0x27a431b46d78dae) (w 0x11d43944bad91ba 0x23440b68af49c27 0x182270ac45508ca 0x20fa70bc61708b6))))) (q (q (q (q (w 0x2fec2d84e198c32 0x117c3044e1b8a56 0x29d44684e1d8c2e 0x19040ae816d0946) (w 0x387e4a7879d070e 0x1fdc3c1c7830b71 0x157c2d84e218f62 0x211c50d8e2389fe)) (q (w 0x234a712c67d1b12 0x7bc0f581e11c42 0x79c3ea88d703b6 0x389e10685b89c43) (w 0x73a61ac4111869 0x38ae1c48e29933a 0x28a2716c1070d31 0x133405e8017087a))) (q (q (w 0x16b4342847f009e 0x6740e581c90b56 0x1ab43aa8791033e 0xe1c385894f0d92) (w 0x2f61d3815f0aee 0x18da69cc5ed1a71 0x9c43334e2f8bee 0x159c6584e318f02)) (q (w 0x41c02786989c67 0x57c57481cb0202 0x38d62f98636809f 0x20fa71bc4d90d29) (w 0x10f44e74e398796 0x16b4263804f08fe 0x1d540ce819f0b56 0x13e0af86c90d5a)))) (q (q (q (w 0x1914341860f1695 0x67646c88dd1c1e 0x11fe32284ff1665 0x144c12985730e3d) (w 0x211c5388a1b0a2a 0x23544568d89098f 0x23841ce88d311c2 0x43c64646c990fe)) (q (w 0x25c24c8469130e 0x1fdc3ea87b11c06 0x76c0fd82010406 0x236c46c88bd0d92) (w 0xf9c46f89c111a6 0x11945e046c9912e 0x15942bb88d10fee 0x17f419c471f8abe))) (q (q (w 0x25c5fa8b4b0932 0x80c3ea87b117d6 0x22f438f8b1b0402 0x237446d88d913d2) (w 0x234c364839d11ae 0xf9c44b88e110fe 0x13fc2af86a88673 0x38940ed85b90b6e)) (q (w 0x225c46f89c11b12 0x27a470d46a991c2 0x237446d88d90d52 0x122c20b46a991ae) (w 0xce2364c6351406 0x238444b839d0d52 0x13c385433990fe 0x13e0af85770712))))))) (q (q (q (q (q (q (w 0xbc4354c9d70661 0xbc4568471f90ca 0x28b649b8a2c93af 0xe142de87070bba) (w 0x21946c482f11c12 0x29c646f88d910fe 0x29c258dc5150bcd 0x1c7e43f871f04aa)) (q (w 0x2344538c6d512c5 0x2f0670a84650e92 0x38560ae84a314e9 0x15044ed864111a2) (w 0x324437b87050eee 0x237c4708d8905e2 0x21fc432871f0592 0x1fda2a0c8bd11b6))) (q (q (w 0x22b40ed8215009e 0x13e469883d11aa 0x22c04681010d41 0x1aac4c882cf066e) (w 0x94c38487070ebe 0x36241788e09070a 0x21fc432883d115a 0x94c617470991be)) (q (w 0x1c1c66287790ec2 0xcac19683851c56 0x22b43848259059a 0x205c2a0887f107a) (w 0x1a12384c86511be 0x1e7417a87910ae6 0x362461782f11af6 0x37e43b0876f04a6)))) (q (q (q (w 0x23542a087090522 0x234c43f8865107a 0x275a17ac8df11c2 0x372c3d8834f0112) (w 0x76c10a82190faa 0xb3a2a0c8df10ca 0x2c6c33346e98dd2 0x30bc3ce87810cd2)) (q (w 0x1a943b0876704a6 0xe841d2883d11aa 0x2b72384cd8911c2 0x1e043d8866705ce) (w 0xcc437486eb0112 0x3624178870904ae 0x205c19c886510fe 0xbd446f88dd11a6))) (q (q (w 0xb3c19681cc8dd3 0x30bc3be86ed0daa 0x94c3d8808903da 0x37e41fe876105ce) (w 0x20f446a86e9067e 0x237c46e88d310ca 0x1fdc2a083a5072a 0x205c47082f5074e)) (q (w 0x2d32196c87f0672 0x73c6178101020e 0x1bec37b86ad0eee 0x28aa374c83d115a) (w 0x32440808107069a 0xe041bf86e9066e 0xcb416582c90526 0x22b417a83a50742))))) (q (q (q (q (w 0x219443f883d11aa 0xbd646f881711c2 0x150402783a70fed 0x1c22027c8e110ca) (w 0x324435486eb1c62 0xbc46c482c50586 0x1d841538df8865b 0x38243c882530d06)) (q (w 0x13c1fe83951c3e 0xcb419f834f0faa 0xb441618d8905e2 0x20f446a88df05ea) (w 0x205c19c887f10ca 0x22f446d88e111a6 0x19141ba8e0e809f 0x16f44b5863f0faa))) (q (q (w 0x1c1c2ee86ad0ef2 0xe1412a82cd0e16 0x23644f488dd0d52 0x377c65642f585e2) (w 0xdd45ff8e0f065b 0x383c196867886ff 0x236c46c82f5067e 0x22f44f4886511ae)) (q (w 0x19145db42f591ba 0x1a9470787770ec2 0x25ac1a5833f0d9a 0xe841bf87d506e6) (w 0x1ec40f68089074a 0x236417888d3177a 0x238443288d711b6 0x357a196c8d5107a)))) (q (q (q (w 0x18642de8d7b0c8a 0xa3c304860d0c1e 0x7b45e0832d05ea 0xbc45de87b10112) (w 0x236c45e804f13d2 0xce4432887f11ba 0x13e47088d3102e 0xbd61a682570661)) (q (w 0x2d12196c165192d 0x183c2d8862f09fe 0x1e4450b86830abe 0xe14383894f126e) (w 0x2fa457b85de8697 0xfec17385eb083e 0x379c2ca86c90a7a 0x8745a185b90b6e))) (q (q (w 0x236447088d70fee 0x31121b9c8dd117a 0x41c6178343069a 0x27643bc8c910202) (w 0xa4c14887070dd2 0xd2c4ed82cb0592 0x36241b983a702be 0x237440b88e111be)) (q (w 0x14ac33c429385e2 0xa4c4f48ad907f2 0x235c46e88db11b2 0x404716429390ca) (w 0x21fc149804e8697 0x2a842dc404f8672 0x16dc1b9c5950527 0xce41ef804e86ff)))))) (q (q (q (q (q (w 0x33ec16186a8809f 0xce6432887f05e2 0xb14164897107d9 0x219443f833905e2) (w 0x237219cc8971382 0xe0646d88d917c6 0x378219cc339009e 0x1a4c2cc8b990bd6)) (q (w 0x237446d86150d2e 0xe5402788d911ae 0x21fc19c839b0fee 0xce60278381112e) (w 0x378a1fdc3c71c71 0xfec34b869309ba 0x236c45e861518da 0xce402788d711ba))) (q (q (w 0xd8c46e43fb91b2 0x13e19c804f07f6 0xce6046808b0d41 0x23741fdc6150c69) (w 0x372c40b454185a2 0x1aa626b86c88bbf 0x13a364c4ff0b61 0x7bc26346e987ca)) (q (w 0x131c3748816898f 0x234c46a88ad1b12 0x237c43f88e1073a 0x130c1618dbc898f) (w 0x130e0f7839d0aca 0x16ac12985130199 0x1e743aa86dd0e66 0x36f43c887991996)))) (q (q (q (w 0x8c0ab46ed942e 0x261c214811b1496 0x31461980ef0302 0x1fdc2328bd10ab2) (w 0x2344376855f0aee 0x236c46c88bd0986 0x20f446a88ad03de 0x21fc1ce88d3009e)) (q (w 0xf9440b415791be 0x1f546c481570987 0x131c19f835506a2 0x55e470804f11be) (w 0x131e1af8367107d 0x1bb615682b70c11 0x18d431b862517dd 0xb9416f883e8c4b))) (q (q (w 0x1c7e03c80b48e13 0x6f42e0855f1841 0x5740af87f71a46 0x1ec411480890396) (w 0xb7c15682b3056a 0x55c0278369098e 0xfc43898927102e 0x21fc470839d05a2)) (q (w 0x1c544e4819d112e 0x23841ce82d107e2 0x237444b815710fe 0x236c44b8157175a) (w 0x67604b849882af 0x130a0abc6e902ad 0x13c0ab822983de 0x1a4a0abc8d3112e))))) (q (q (q (q (w 0x367a263c31f0636 0x2942374c83f0566 0x185412685c10dfe 0xabc6cf46ff82ae) (w 0x2944301806d053a 0x55c30a86ff0b82 0xe2459b85468dff 0xfc4389894f0e82)) (q (w 0x234455c87f70736 0x157c46b89c31732 0x185444b82d114d2 0x55c43f8b8707f6) (w 0x1dbe2f689768e67 0x1bfc39983fb0dd2 0x18da374c8dd02ae 0x1ba446d46ff8bd6))) (q (q (w 0x1cce22385e08dd3 0x55e0ab83810dd1 0x19e2374ca691735 0x1e661b485ef0a6e) (w 0x234c027822902ad 0x85c3ea4157912e 0x157c71285b706aa 0x27245ae8a170fee)) (q (w 0x1c4c38a894f0e82 0x2d0c6574229873a 0x1f5431a86370442 0xfbc16887b106aa) (w 0xe741148c031a02 0x119461685b08453 0x285c45e855f12a2 0x2d0a4b8c7151392)))) (q (q (q (w 0x1bfc3ea84170442 0xfbc16887b106aa 0x2a2c4b88c031a02 0xe7446b822911a2) (w 0x55c46c88dd11b6 0x237c44b887f11c2 0x25c62c18b4e8453 0x235c46c85e91c35)) (q (w 0x236c46e822902ae 0x165c10b85b68453 0xd543fb87d513af 0x27a61f883f30736) (w 0x157c2d88c6911b9 0x317c24c84551676 0x235c4b18083117a 0x1c4c2618741124e))) (q (q (w 0x55c027854113d2 0x21fc44b88df0452 0x2e8c2d8454191b6 0x55c2c088dd0c2a) (w 0x236c114854111a2 0x55c1c0822882af 0x8a611085b682af 0x55c0278e210985)) (q (w 0xd746cd4157912e 0x130e03c81c08703 0x15062b28ac71bdd 0x23ba4f4c3490fd9) (w 0x293a55cc9250aca 0x12a43204add85ae 0x2cde2f686369637 0x600086c302e5)))))))) (q (q (q (q (q (q (q (w 0x335438e847d0d0d 0x100c27741738682 0x127c39446c387fe 0x1a0224fc5070a02) (w 0xb641f94b4588fa 0x2c1c59342d9868a 0x1b641da4b078216 0x1b662b28684876b)) (q (w 0x1fd25cdc08912fd 0xacc6a84bc1875e 0x12a45c24be98576 0x2e6e16b8b9a97df) (w 0x122616cbef1009 0x5845644c2f88a2 0x17d42f889149593 0x17d41728636988b))) (q (q (w 0x33ee03d8416992f 0x32ee5228cbb0f95 0x29ee5228a7b0f9d 0x13946e580ff0f89) (w 0x36f60058dbe9abf 0x194c6dfc36f0ced 0x212c2b38ac69bbf 0x30de61b86029bc3)) (q (w 0x2f923b9c77318ad 0x18544514de384f6 0x18544114de7914a 0x10646474e09904a) (w 0x2b262b38ac89c37 0xb5c3df83490f4d 0x2aca70fc3f107de 0xb9469c4ab38abe)))) (q (q (q (w 0x232c46288c71c4b 0x10645ce4e2d9192 0x1f042b287b29c63 0x35966b288289c73) (w 0x38ee40183af1245 0x38f6401816111d9 0x15d62ba85710e51 0xcdc71fc2c90715)) (q (w 0xe2416183f09c83 0x1b3449387050e26 0xb1c1658ccc9c87 0xe740b68e4312c6) (w 0x39162f48678999b 0x391e468810b10cd 0x375224fc6a5093d 0xb7c38f4e49935a))) (q (q (w 0x392672483f28e3f 0xb144c94e4b83de 0x97c69749938d9e 0x34be01d811b012a) (w 0x6f26fdc17f1bf5 0x28146fb4e4d80f2 0x1c0068dd09c9f 0x39461ca82be9ba3)) (q (w 0x6e2729c16d10b9 0xf447264e5580f6 0x395e26e81ba9c9b 0x161e2c380ef0371) (w 0x6ea72cc0ed02a1 0x20ea72dc0ed079e 0x178272ec18102fa 0xb9459b4e5f8856))))) (q (q (q (q (w 0x38be1728e2e9cc3 0x398e0bf817b1089 0x1e414c8619057d 0x7ec10187a09ccb) (w 0x39a608887209ccf 0x39ae1a485090cd5 0x39b626b84df02a5 0x2012737c3bb107d)) (q (w 0xd2446649e993d2 0xd246ba4e7190c6 0x343934e738ed6 0x1c9273ac00b000e) (w 0x39de0058007001a 0x190a73cc1fb0fe9 0x31c273dc2f10952 0x1e4450b4c7182e2))) (q (q (w 0x23aa73fc94f1cfb 0x6e2740c91f0aca 0x2ba15cc3d50572 0x5c43504e83856e) (w 0x27341ad417182de 0x3a160f187f0939b 0x2d2a743c5670fe1 0x14bc5fa4e898c42)) (q (w 0x3a2e1b485e90cf2 0x12a464581c50a89 0xa141568dbc9d1b 0x3a460f187ee9d1f) (w 0x1fd2749c3cb1b3d 0x1eea74ac81503c6 0x37be44588231bde 0x3a5e1e583c70b99)))) (q (q (q (w 0x3a660f181ed0f41 0x20a266dccdb1051 0x1e8a74dc89112c6 0x2ba25cfce99173e) (w 0x77c3fd4e9983c6 0x37be6f788ea9d3b 0x1b3c38289911c81 0x78c6f04e9f8d9a)) (q (w 0x15060f685409bc3 0x3a860f781e90f9d 0x3a8e0f782010f89 0x3400580071085) (w 0x7a40f187c29d4b 0x1f140fa87e89d4f 0x18546364ea79d4e 0x39de4848e769d53))) (q (q (w 0x3aae3e985171199 0x223a752c8e71d49 0x1edc6e84ead8a2e 0x3ab675687cc9ba3) (w 0x233a757c5771009 0x1f12758c7f50aee 0xb9c73b4eb38a16 0x3abc4924eb585b6)) (q (w 0x7b40ff87c49d5f 0x1e8c0f4879e9d6f 0x7d44014eb79d6e 0x195429d4eb98fc6) (w 0x86416d83fc9d77 0x3afe23280c29d7b 0x3b061e483c51d49 0x3492749c24d1d25)))))) (q (q (q (q (q (w 0x31340614ec38c2a 0x3a6e74d88f0989b 0x13ea75ec3c91d79 0x5b43d44ec59902) (w 0x7340e480890f66 0x48c093823a9d8f 0x1b7e1e486de9d93 0x242c49280bd1009)) (q (w 0x3b2e44788b910aa 0x3b162128cf11d89 0x2d1c5d48e0b1345 0x10946788c8112a6) (w 0x121c2ac49538bf6 0x382e2e785da99e3 0x3692766c42509f5 0x22fa6d2c00b000e))) (q (q (w 0x724767c87d02da 0x196c1e5872e9da3 0x220232dc3cb0c3a 0x363432e472f9a6e) (w 0x8640dd4d3794c2 0x18d424388528433 0x2aea769c4251346 0xff255dc03109e6)) (q (w 0xd6276ac2150dbe 0xcc1314ed784ea 0x20140f18eca9db3 0x2ba449787f89d97) (w 0x97414285dc9db7 0x3b7e11b860c9dbb 0x237273ac7fd1ce9 0x21fa770c7e30a16)))) (q (q (q (w 0x36aa771c7cd0a16 0x46467141d383a6 0x357e1948d5e99c7 0x3a4a6d5c2e11d69) (w 0x93432d4e9386c6 0x399616f8e648cb7 0x2db26cfc24d1b3d 0x172436b4b6d8b92)) (q (w 0x1b5e10987828b93 0x37723c1c1eb1735 0x78c05e4b9b83d6 0x18961278624817b) (w 0x39920e9c0d503a5 0x28343544ddd877e 0x2b260f18ac88d53 0x3362158c2b11b79))) (q (q (w 0x2f7407a4cd982c6 0x399612889c30d2a 0x1e7a75ac2a10709 0x14f2772c7bf0a22) (w 0x201a773c5b91686 0x7943eb4ee982c6 0x1e82775c8190f66 0x2bbc3e24eed83ca)) (q (w 0x20a40ee880695df 0x20940ee88029ddf 0x3bce1e2868a9de3 0x3bb657781dd1dd9) (w 0x2ac42dc8c9b1dcd 0x326e36188ac9563 0x3bd63ff816311d1 0x220a77bc5810b6d))))) (q (q (q (q (w 0x206a43fc87f0a12 0x3a765cf87b51d3a 0x3be647e850911c1 0x1f8a77dc0890f75) (w 0x7743fd4ef19de2 0x3b1413f89529dfb 0xe1a13fcc3119ca 0x3b161d3895382be)) (q (w 0x2bc26b4c56d1ad1 0x22043f787a90112 0x1fa40f887a29dff 0x1a2a577ceed15de) (w 0x3bb641f8d750a12 0x2542780c0831495 0x23e2781c4a30abe 0x3c1649088dd0a12))) (q (q (w 0x203a783c87f111d 0x8dc6b84eff9dfe 0x3a8475188109ae3 0x7fe0ff87aa9e13) (w 0x2ce05b81ad0165 0x6b643c82010f99 0x2f0e2b28bc30db1 0x3c2e2328b610189)) (q (w 0x3102786c09118b9 0x84c6fe4f0f8302 0x45e08b8e689bfb 0x1564251855f1655) (w 0x7fc3e74b2b8aba 0x39410981509cd3 0x6ec1e7800c9e23 0x1040218b991c9a)))) (q (q (q (w 0x3a144084f1381ca 0x3c56020800a9d0b 0x226278bc213036d 0x7bc3f44e879d0e) (w 0x2052742ce8503f6 0x155a78cc89503de 0x7bc4104f1b8b1a 0x28dc0a84f1d9142)) (q (w 0x7bc3904a3782aa 0x10c0584f1f906a 0x8c411986429e43 0x8ce0368c488463) (w 0x3b0c52882af1b3d 0x104c2438a989893 0x3c8e42984950816 0x1a9a626c4651899))) (q (q (w 0xe9c3534f25873a 0x35766ae87589e4f 0x1e7a794c31b07a5 0x1c9a795c2030402) (w 0x7e43d54f2d83f6 0x227a733ce670fe2 0x2a82797c81f03de 0x10a42e04f3188b2)) (q (w 0xc2328a4b0186 0x3cd60f387d29e67 0x182479bc6ed0539 0x1469e4f398c6a) (w 0x3cee033849a9a7b 0x2cf6004818f1679 0x29fe5408d3b14fd 0x2a06208848717a1))))))) (q (q (q (q (q (q (w 0x34ee2e785d10c5d 0x3172640ce0b1901 0x8ec6724c5d8132 0x31e62128c791912) (w 0x20543fa8ec510f9 0x11bc23585529913 0x382e18c867688df 0x18f250cca190d05)) (q (w 0x1e1c4ed4f3d9426 0x2cf62338b3c8f0f 0x146279fc45b0a31 0x3cfc4d18a990c2e) (w 0x177a7a0c5b10a3e 0x11a463c45df9abe 0x9826afc9551346 0x178422989ff004a))) (q (q (w 0xb746de40258bd6 0x268c242884e9e87 0x3d1e4a58a429e8b 0x3327a4c1f70f3d) (w 0x76c2dc40cd84a6 0x3d3628887d29e97 0x3d3e0f981fd0f41 0x35c27a4cf490f85)) (q (w 0xc2384d718486 0x3d4e1f1804e9ea3 0x337c11a82410bf5 0x35c22fdccdf0476) (w 0x62c5e44d718476 0x2dc15a80809793 0x17f424a4f558162 0x10b62f4842c9eaf)))) (q (q (q (w 0x3612633cd3b18cd 0x371c2f485dd04f6 0x361629185b484f7 0x16d27acc20d0b69) (w 0x6243924f5b8422 0x2643924185830a 0x3d761f1888c8313 0x2d327afc4291495)) (q (w 0x3d3c7a44b4d880a 0x29ee53d885e9e93 0x13ea774cee911e1 0x1e827a7c02d0052) (w 0x15127b0c1eb03c2 0x24bc3a18f6382da 0x1f646e7881a9ecb 0x3c644604dcf9d6e))) (q (q (w 0x23dc0f788a29d6f 0x3d9e0f788989e33 0x230444a82030f5d 0x3dae10187ba9ed3) (w 0x208a7b3cf671031 0x7843fc4f199e32 0x7744084f6d9032 0x1f0a7b7c7f10f9e)) (q (w 0x8043f04f7183ce 0x3ec4954f739146 0x10342ce4f759bae 0x3dac47b4f778816) (w 0x1f640fe87b49ed7 0x3d9c4714f2b9e56 0xb9416f8ea49ecf 0x3dee2458a989ef3))))) (q (q (q (q (w 0x1d5a60bc5f5182d 0x12344f74f7d811e 0x3e0610e837e9eff 0x1b627b8c1e11ee1) (w 0x8842dc4f838f22 0x258621189609f0b 0x206a7b9cf7311ed 0x3a1444d87fb03c2)) (q (w 0x3e1e4d981c89d0b 0x3e26072811302a5 0x3e2e44c81fb0ff1 0x39a67958e691135) (w 0x2252112c2250b71 0x25744524e799cf2 0x3e3665d83f292bb 0x3dc43e281f30fd1))) (q (q (w 0x2f044674f6f9ede 0x201c0f088a89783 0x203c6ed8efe9ee3 0x376e44088910fde) (w 0x2c7a77fc5230b71 0x16e27c7c4d109ae 0x7dc3d14f91841e 0x39e44604f938fd2)) (q (w 0x23ec0f788269cf3 0x21a40f7880c9f2b 0x3d0e1718f429f2f 0x3e6644a89f91029) (w 0x10ba7b0cf611f25 0x2332217cb1f1f1e 0x28bc3b84a7394e6 0x36845d44d699ad2)))) (q (q (q (w 0x39fc1c34f8f8b22 0x10be554842e9cff 0x2032655c5f51955 0x3cc22efcdcb0bbe) (w 0x372e2908b211a76 0x1892798cb0509d5 0x1bb431a462585ba 0x26dc27746ed8c32)) (q (w 0x3e4e4cd8cb0936f 0x36ce0e4892f1b65 0x13a7cdc4550a85 0x37c43d84f9d87ba) (w 0x3e7e04481cc9be3 0x34f27d0c4591345 0x3d3c63c4d3d8052 0x391418f84d29f47))) (q (q (w 0x1c40dc4fa59666 0x3e3e2c18f8e9f4f 0x72a1bcc31f06f1 0x3ea60af8cdd1252) (w 0x3bfa7d5c0910935 0x49c6594fad8442 0x3ebe06981be9967 0x4aa7d8c15f0395)) (q (w 0x7027d9c0030012 0x105c0a0848f0916 0x32c51441418a76 0x2fc51440cb898a) (w 0x12d457944c58996 0x28a63118a6a8997 0x9742f683650519 0xd963288b32851b)))))) (q (q (q (q (q (w 0x29ae5a582b715b1 0xb7c7dac6191aa1 0x4d405f81c89f6f 0x4ec05840bf81f2) (w 0x3ee67908b9881f3 0x73a7ddc1ab0161 0x27ec0a94fbd82ba 0x165c2db49fb8b6a)) (q (w 0x24dc5c7866a9f7f 0x5dc0dc4b8f8e2e 0x2fdc68b4fc180e2 0x3f0e36a81cc97ef) (w 0x16ea7e2c61b0c11 0x116c7e245bb95b6 0x9f464f84169f8b 0x327e2f885dd17e6))) (q (q (w 0x3f1e36789911ba9 0x13e27e4c447157d 0x322c44c4aad955a 0x3f360f287ce9f97) (w 0x36c432389bb1555 0x3f4622a85489f9f 0x20d2555c6471555 0x73a7e9c1250242)) (q (w 0x57c5834fd5936e 0x12a42a44fd785e2 0x19dc18d86949fb3 0x32142774fdb8ca6) (w 0x1e1e3c38cec990b 0x15227eecd5b104d 0x14ac59947438e86 0x10641ab4fdf8bd2)))) (q (q (q (w 0x11b6242846c86af 0x214a4dec9bd1485 0x2d2c59c4d0d9a1a 0x22327f0cd11082e) (w 0x25ec2bd4fe385e2 0x1d0c425450f8a1e 0x3ebc2ab457b82c2 0x2ac24d497b82fa)) (q (w 0x3f9631a8bbb1f5f 0x146c2188f511641 0x3fc42f443190a6 0xa841c44b218f9e) (w 0x32ec53d4f518552 0x32ee2c98bdc94f7 0x1242798c2f11e61 0x16d202fc05f00da))) (q (q (w 0x16d2036c5970436 0x15127f3c5970412 0x29a44d34fe99716 0x269a344c5b10d12) (w 0x34425a0c5811682 0x17045b44feb8c46 0x304e3118c129fdb 0x306e5968c1b0b7d)) (q (w 0x3fbe0b6874312c5 0x194c60d8a6b1189 0x2fcc0ca4ff19666 0x3400580070c42) (w 0x3fc45358b4b0b9a 0xd9460d85d30ca6 0x194c6e941959666 0x19e433986231aaa))))) (q (q (q (q (w 0x374a1b2cd3b0c5e 0xd942fa8d3b0c46 0x17d469d8dd29fe3 0x2944489436586ca) (w 0x18d41568dd38b82 0x15121b2cff106ca 0x18544894ff18952 0x3fd64e186949fe7)) (q (w 0x194c33b8ff3098d 0x22020cac19506ca 0x2a521b2cedb1b66 0x3dd254ac0fb03ce) (w 0x39c444a4edb83ce 0x3fce0f38aca9eeb 0x205a7fbc1e10fe9 0x3e740ab4ff987c6))) (q (q (w 0x1c2470c86349ff7 0x37c40e54e199cc2 0x3fe40ab4ffd902e 0x3e720abc3e91c42) (w 0x55e0ab889707b6 0x16da710c5951ca9 0x3d4a7cec9830b22 0x15942d54f5387ca)) (q (w 0xb445fa8e049ff3 0x7046bf80b700f6 0x16ac7fc855f11c2 0x56c27f8d8b11a6) (w 0xe3c0c188d111ae 0x37ec014803d048e 0x724493874f0e26 0x5747a9881701ee)))) (q (q (q (w 0x3fec1ed889702ae 0x114c2fb88dc9aff 0x37ec0188dfb007a 0x11542484e05827e) (w 0x277c34b88e115ea 0x125c45e44918d9a 0x381420b8491090e 0x69c09f85b511a6)) (q (w 0x235c6bf80ef0346 0xa41c7818311a2 0x3dc0e48dfb0062 0x5747a988171ff6) (w 0xb147c3413f82ae 0xcfc1b8889707e6 0x7244938713027e 0x3d4c40b815701ee))) (q (q (w 0x237209fc86502ba 0x3e7446944918c6e 0x55c46b84ff1ff2 0x281470944978e9e) (w 0x237c28985150b5a 0x3fe42b28af507de 0x564469833f06ee 0x1c4c3a7849713f6)) (q (w 0x2354366892713be 0x5740ab88ad107a 0x994124818311a2 0x4fc7fd8dfb007a) (w 0xa2424849fb912e 0xa9c34344918502 0x332411f83ad07e2 0x15438d89c90d42)))))))))) (q (q (q (q (q (q (w 0x159457a87590ea2 0x1d042db88d31ff2 0x5640d384ff092e 0x724080849102a2) (w 0x235444b89fb0396 0x205c0ab88ad107a 0x2194008815d1ea6 0x4fc6fd803d04ca)) (q (w 0x12467fd818311a2 0x111c5cc8e370a71 0x35fe0ab8ffc93f7 0x2bc4fd81a302a5) (w 0x20c01a8d7f0dae 0x205c0ab88d70396 0xf47a9838f02ba 0x9f41408ffb1bf6))) (q (q (w 0x69c6d6403586ee 0x19a427f815301de 0xfcc15183b50626 0x249c49b871307de) (w 0xddc46f80350d9e 0x55c41e88d5067e 0x9241c7837d0336 0x4fc6fd803d04ca)) (q (w 0xf6c24888e1112e 0x25445e40359ff6 0x2fd431088dc8627 0x270433449fb91ae) (w 0x24dc4fdc9fb11be 0x55c04181cb0d9e 0x56427f815d102e 0x69c34b86950c8a)))) (q (q (q (w 0xf409f803502a2 0xf6c24888e11bf6 0x36b67fd8f53071e 0x27ee27f878113f5) (w 0x5744fd89271afd 0x1a54322869702b2 0x4fc01a8151034e 0x3d4c1c78dfb007a)) (q (w 0x3fec1ed849111c2 0x5440d18dad0162 0x37ec01e813f006a 0x3a0c41f40359ff6) (w 0xdea01ec0ed0346 0x2e209fc671063e 0x3b40d1883f056e 0x237c4e0894c856f))) (q (q (w 0x5040e485370d9e 0x4fc15b815101ee 0x55c46b864509b2 0x24ca0a0c4ff02ba) (w 0x2fd43ac82d11382 0x6ac2cd85ab0172 0x235c0a086950abe 0x234c6fd803b02ae)) (q (w 0xcc20a0c4ff112e 0x1a7c1f982670c76 0x5441a583ad067e 0x1a046648687007a) (w 0x272404180f700aa 0x72c0e485470e36 0x1bac3a087590ea2 0x125c7fc8afb124e))))) (q (q (q (q (w 0x13fc0a088e10aca 0x55c456883d11aa 0x60c468815d102e 0xd44328f53071e) (w 0x234c7fd8dfb0076 0x183c44b88d70dae 0x3dc01e81528283 0x55c0e581c90106)) (q (w 0xa40a9426782ba 0x2e405b81a3056f 0x24ce16884918076 0x5640ad80290079) (w 0x1c4c49983f3067e 0x55c0a08267124e 0xec01a8f53102e 0xf644b8ffb1bf6))) (q (q (w 0x2c20a0c0290161 0x1c4c49381cb0106 0x5040ac833f07e6 0xec0ae81570346) (w 0x24ac1f941419bf6 0x56c0a9833f01ee 0xec0ae81570282 0x1d547fc41419bf6)) (q (w 0xfcc349871911c2 0x225c0ab833f027e 0x6ac34b426789fe 0x249c24b80b111c2) (w 0x55c07b80290392 0x60c468815d102e 0x37ec01d8f53071e 0x1a7a0d5c03d1ff6)))) (q (q (q (w 0x1541f9834b068a 0x72c0e48af50e36 0x249c3a087590752 0x159424b8ff91356) (w 0x20fc34b829f11c2 0x6ac0a880ed034e 0x23540a084ff04ce 0x205c0ab88ad107a)) (q (w 0xe3c0c188d102ba 0xec01a88651ea6 0x1b5c4698ffb1bf6 0x50601e889711ae) (w 0x37ec01d81a30171 0x19ac46f426785a2 0x1ec34f8bf504e2 0x3324057834b075a))) (q (q (w 0x24dc041805507de 0x72457a871b1392 0x1d643a887530396 0x125c7fc89270e82) (w 0x4fc34988e10aca 0x13fc0d58151067e 0x55c456883d11aa 0x60c468815d102e)) (q (w 0x234c6fd803b10ca 0x99c16888d70dae 0xd444b803d0282 0x12447fd8f53071e) (w 0x3fec6fd814105a2 0x39ba01acffb07b6 0x235c36b403d877e 0x6ae10980348283)))))) (q (q (q (w 0x144c3238b450e51 0x157c2d585ad0a2a 0xa8c0dd83b50d4a 0x1d3c1f78395060e) (w 0x1b3449389c90e26 0x237c0e68ad113f2 0x54c19f837701ee 0x22b441e88d502b6)) (q (w 0x66c1be886502ae 0x13c1ed889704ca 0x2e2133c083102e 0x56403883078502) (w 0x99c072812f0482 0x50446980410356 0x114c67d438f8426 0x56414082890172))) (q (q (w 0x3bc1c78029005a 0x234c10988d704ce 0x99e0d580410282 0x11340a880ef0a71) (w 0x3f0c3c542898512 0x1794144866b01ee 0x2fd446f89c10c6e 0x84c0ab88d71a32)) (w 0x13c1ed80410282 0x205c13384ff0106 0x26791ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,14564114486),(16,130868802688602808906743815),(18,8892371093802672767158),(21,127008760782983),(23,116009685147786),(26,529893348842600477235247980630),(27,8670960626972598386895),(30,7896057746692873887830),(39,117660227911766),(44,8412728729038447386824),(47,1062970472097210507),(54,1139534415279661201),(89,6973661979718022447240),(94,2535548817783202240660741470543901),(95,708186330525489717430808944659),(97,1058470170803519626),(98,120960977551507),(101,16617236416925606785221221818539524102),(102,111838700131437836789006420),(103,534854176828936409132123234440),(104,8117414157133615882380),(107,98416425255046),(112,12953460790),(122,9335156008563756302517),(124,48362678168397189192204428),(139,6752197464743073595422),(143,972895730301067417),(155,27506309415035391927640086),(159,9039881982802352586920),(160,8301998689811487137878),(171,14362001441),(184,122407096840672632358789126),(185,284361177655804617240852458975203838012993990346285090),(194,1080966725577695366),(196,8855369487924423942278),(201,981886983952629915),(202,139104932995288),(206,113813010768017),(213,64684246671375855040733270),(214,7084387477404552478753),(217,121508719665298),(233,85222285762590),(255,7084198295981418356761),(268,66498041368780108440174737),(274,123709555220625),(276,123709823328401),(277,80273610948643),(279,1342104577746755594),(280,24830951459),(281,13892935819),(282,91819019944070),(283,94018043199622),(284,8412701704141543784598),(285,124804368777350),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(297,2900067),(304,100066833784966),(305,126455112851590),(307,35560540721600340978404848665443295318),(316,125732122414916735919767560),(317,1121528813870399670),(319,9150666051479267893455),(326,72846303851798961763590289),(329,1121521666641985696),(330,11289668611578937106450),(334,102266125508746),(338,212523165492200682788326650029407069528578917757329434),(344,1067478468093370536),(347,65287897906425678936473735),(348,41875144472763757057525538908229812372),(352,777520038636113978410867769393),(364,11806208971389213605905),(378,1396182408629731369),(381,102266796671155),(382,100067639189650),(383,102266662445202),(384,102266796662930),(386,106115086336030),(387,6826056503580221866120),(390,6715331001493094449206),(391,14020088496554242416693),(393,963850044447973462),(396,134702658117778),(406,117570471193471488694116358),(412,14942159955973921456143),(413,972895730301067431),(421,117570471175457090184601610),(427,60149335690997480485543961),(428,2028399433919380983149711151349784),(432,869296444452053046),(433,139104932995265),(434,86446239720617418101612566),(441,9187505493132287672477),(444,9039769388963176186008),(447,1121521666641625245),(448,65288746582760457151651976),(474,2515266397298923014271456770277404),(507,75263159357832243644145800),(509,139104396075184),(515,1121515068766748853),(516,14794739153262386675778),(525,179225227747334),(531,981902930159517831),(534,75264524642109967430238414),(535,569521335145023207765188395208),(536,616564870211096047189250138316),(555,3689727158897085054986),(566,995415378242396298),(567,8117553796213143863435),(575,1121528813869506649),(584,534843295611012576391082418311),(591,136129065463174158265326177157794008154129),(592,100059853537310),(597,819708462119526417),(598,1085496717980950733),(604,119861331779735),(609,66497856833787026402869393),(610,16617236399593237087901235419493253126),(611,139104060121269),(613,8523382168583599734931),(617,138554908500148),(621,12987070831177367224400),(647,168796671290074395025922142542957067337753),(652,1026944424662982860),(653,1121521666105204940),(661,75264524660127665212891353),(663,1121528814138876109),(672,37782510941183409924595729),(678,14832787611),(680,8080646800015419990166),(692,1666400589724794962),(698,123314123386407213708361757),(700,2515266406971510306941989988876316),(701,225331384312115152915699851293),(707,66196547657538609962229900),(712,1026944424931295389),(724,37783396371375504717447200),(733,8412728728487684472985),(735,1917155),(736,1884387),(737,136355079839911),(740,4021732510230617849890),(742,124806650757288),(747,129757607059595),(748,15235342503),(751,963870386419859479),(755,197919140020264),(764,1117020816129196200),(765,74962256293707713464123530),(768,1085496716437094571),(773,1062978720112394410),(777,118211795427475),(783,8670987640872774353051),(786,1121528812595060909),(787,1080994218401956012),(788,1135037413930541228),(789,1135039063399170220),(804,1693419986251063352),(812,138555110105300),(813,1139547060938743981),(814,136355885252788),(815,138554572218485),(822,132506923409584),(823,963853886832238615),(836,76473598080715932072419544),(837,1008905284121591904),(838,16443482301),(844,14351864145614343323654),(845,113809588076679),(846,14499438098204019736582),(847,14315123789751604543522),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,37783396411922746716946464),(852,132505983983792),(853,3481903),(854,3514655),(855,3547451),(856,1860019085455581206),(857,14499591230488700059682),(858,3318025),(860,3394610785512998879258),(863,3514649),(864,3547417),(865,188022327369750),(866,8412728729038447386839),(867,3416349),(868,15101296729),(869,309517654212945806846964482062),(873,1121530462063755417),(874,3547423),(875,1026944420635943057),(876,14020088509750865256508),(877,100067437764751),(878,3187043),(879,8412584596254762442891),(880,188574029463602),(881,3285347),(883,3383599),(884,76473450484245344258850973),(885,3383607),(886,132506923385005),(887,37783396371375504717250585),(889,29319845736440270149992480),(890,1445687919737495574),(892,914317595439652998),(894,3547447),(895,132506654941360),(897,1445688469694636058),(898,3416379),(900,8892294512816187121750),(902,13872496542762679066649),(903,9150548930945954291766),(904,80273610948675),(909,3547457),(910,14942313105852063088706),(911,8892109854235006476430),(912,711649014735487006),(913,126453636219014),(914,131951194357894),(915,702641815480746012),(916,15052993570294320398402),(919,8265123232005697019962),(920,2804242887868810346502),(921,1044962121707233446),(923,3383639),(925,29319845736440270485192726),(926,3514711),(928,3383643),(929,1292583126337929242),(931,3514715),(933,13873572905823675023437),(934,1116972981198831736),(938,3514721),(939,128652659474566),(941,716156463526002742),(942,8892199940522547437706),(948,27506309415048039130251290),(949,819754099772031030),(950,222108664299564),(951,1139543212648358057),(952,11585118278274758623261),(953,11179118752074287013902),(954,3121523),(955,3416435),(956,3449203),(959,11806208973589243494429),(961,292766963208470545),(962,1135037413930401964),(963,35062206468091818094813210),(966,132505983885488),(967,8117409665079062012051),(969,864792845160382608),(970,1950094376806252576),(972,1121523314298642585),(974,3383667),(978,1562766664964194318),(996,810742502202212376),(1013,4464634531228745654297),(1029,1035948325181448397),(1046,819735405792378934),(1048,837768498281513018),(1050,864771402066083904),(1051,1950089428668399638),(1053,113259496685702),(1055,963869287847886934),(1057,981864992377716826),(1058,1008886590141939808),(1059,37783396371375504784556064),(1061,86441553801710807428620317),(1063,8634116677871190270156),(1065,1053962173465329862),(1067,1135039612953886861),(1069,1135006073687965820),(1087,8265105217604838694970),(1091,37783396384898949862441016),(1122,113261778665640),(1152,126455918198952),(1154,128654941454504),(1160,9298276004824792498293),(1171,3383583),(1172,2629919),(1174,1292568831210160160),(1175,10551947470165694996502),(1176,770202407363797126),(1178,1292568830941724704),(1179,3449209),(1180,3088705),(1181,1445722008624889912),(1182,36574286156377732283760672),(1183,8264979067335235330075),(1184,1026940026482163865),(1185,26599578134303431016497166),(1186,36574286124867380446691360),(1187,1035947773545144347),(1188,2892063),(1189,3088695),(1191,3383611),(1192,1058466873409683663),(1193,11584825526706189361181),(1194,118761685901447),(1195,8412670174545636294795),(1196,1080983767806124125),(1197,86441553801713007995387935),(1198,1080969474154668091),(1199,13892116495),(1200,8412683683695116361863),(1201,10551947470165694996494),(1202,1008911880251637793),(1203,11437526296992653131814),(1204,11806479192865622130736),(1205,10551974489564368805902),(1206,139104596893867),(1207,2629947),(1208,123709756252305),(1209,725165861937872960),(1210,8154325639884241059904),(1211,139104396075240),(1212,111610899939356),(1213,8117553784115227156620),(1214,1121523864993988761),(1215,19647258394216945615552526),(1216,851266649557827642),(1217,123708548317337),(1218,3121505),(1219,963850593868234838),(1220,7969898772231695442056),(1221,2892097),(1222,309514329630138468605683433504),(1223,1031448022679232632),(1224,3449143),(1225,1292563883072299030),(1226,3121473),(1227,37783396384886302861164573),(1228,7342524800849396482188),(1229,2842939),(1230,2580767),(1231,37783211917454912755327005),(1232,1134987379708313724),(1233,127008023109834),(1234,1139536065151107225),(1235,1139536065151606984),(1236,626467483757186866425871523994),(1237,29319845722916825407553568),(1238,2629943),(1239,1445686270402805782),(1240,2810167),(1241,1292563883072208918),(1242,3449175),(1243,1292580927314640918),(1244,26599578080272879938953242),(1245,3088727),(1246,1292565532406898710),(1247,1292563332980850710),(1248,9150548936445525671993),(1249,1139536064883155144),(1250,1396148323769171990),(1251,9150593984536427307062),(1252,3416445),(1253,9150593972441799458873),(1254,2434136759790973803798492227059736),(1255,14315123807345938333762),(1256,16980418748),(1257,990912324880752787),(1258,864778549428609088),(1259,139103321694361),(1260,18136064257745605194104854),(1261,1414163272303042586),(1262,74959267578856266007511130),(1263,3416411),(1264,2842967),(1265,7121294492848293650486),(1266,138555177115772),(1267,118211393167502),(1268,9150404801458388541468),(1269,139104395829424),(1270,932353985121222790),(1271,8596975459854200217740),(1272,990912328639307915),(1273,126458467639379),(1274,1134992872366907451),(1275,1135035759427330109),(1276,19647110820264355939139598),(1278,8892371093803075444872),(1279,16174620839),(1280,16711983288),(1281,132505715417264),(1282,123617277192009961460531234),(1283,1135030266030686301),(1284,7637771781922016583734),(1285,129206173802669),(1286,16175112368),(1287,127007485706375),(1288,1441187618644819985),(1289,3039553),(1290,1116998273120780461),(1291,1711436585998450748),(1292,37783211994006760236449824),(1293,37783211921949166198521888),(1294,227808473500905415388657041430),(1295,3039543),(1296,37783396497499936803749944),(1297,37783396497499936804012088),(1298,3121463),(1299,27505460738705563997962269),(1300,139104395698349),(1301,2028404384168011861222355525255174),(1302,1896143544348737592),(1303,3121467),(1304,1135043456143368222),(1305,3088755),(1306,16175169585),(1307,455612715245090992391564951686),(1308,1117021363333701687),(1309,1666400589724663858),(1310,8265127720761850642528),(1311,571996609764109550677930729494),(1312,9298167940976341516444),(1313,1396148323836420118),(1314,1116976274834137143),(1315,19647258443765338347929626),(1316,129207784136843),(1317,1058466322848465038),(1318,129207784038539),(1319,11806461178466844147744),(1320,1139543212648317098),(1321,203426093613106),(1322,13651730155005782278194),(1323,139102985822269),(1324,2213875032013177929754),(1325,1139544862318485724),(1326,7084261359569871495198),(1327,1666385743700254775),(1328,136355885293748),(1329,139104060407989),(1330,134704537428114),(1331,1950091627960090666),(1332,132506990731465),(1333,136905372786861),(1334,16175136817),(1335,9298172442926029996188),(1336,15975290227836303171598),(1337,138555109785717),(1338,1058466323049865370),(1339,1040455769877454919),(1340,131951059542065),(1341,1116998272919207993),(1342,127007486189710),(1343,68917073721254765286047891),(1344,1067474072664457421),(1345,1040449725315760270),(1346,1058469622188712090),(1347,113813010735243),(1348,544755278406032920444406988938),(1349,1058469622188785869),(1350,7084252354570109820987),(1351,1026942225639637192),(1352,118211393175753),(1353,118211594494102),(1354,2398324453952576544793),(1355,123709823377553),(1356,9150670557827942875336),(1357,968389382498336903),(1358,123709823377565),(1359,1040455772025569414),(1360,1121521666642092236),(1361,1026940026280837319),(1362,614088687900872197106937569428),(1363,1135044011470029001),(1364,1026944424931451080),(1365,13872514559909296537625),(1366,8154442784060074016914),(1367,1135044010866049236),(1368,614088989948012807706387939480),(1369,139104059367485),(1370,1008923974476701785),(1371,990912329109119178),(1372,9298276025712023183453),(1373,119310837670039),(1374,7637843847213575487627),(1375,129207314800838),(1376,1139547609419653289),(1377,819734300642762767),(1378,1292581477406097430),(1379,1292586425544015904),(1380,3579078226246335963158),(1381,10551929440923711389721),(1382,27808651491856696322809878),(1383,123709823656081),(1384,16926990841650492131688462),(1385,11806479192865420607517),(1386,1085497268139204777),(1387,109412682498185),(1388,136905372786864),(1389,1026944424662892697),(1390,11806461178466844016657),(1391,16174096433),(1392,13873036977466138624049),(1393,931027632500050764523907579929),(1394,9298244509318241878237),(1395,29319698112917294823981078),(1396,10551803340134145040406),(1397,1040449725315334227),(1398,564565645462391544464620978314),(1399,711654513233231905),(1400,10551947455322220896270),(1401,1040449725517127830),(1402,12765709902292852490266),(1403,932353985725317264),(1404,13892804747),(1405,29319845736440270149648410),(1406,4280086028447740739658),(1407,900821639964467334),(1408,1139539913509396685),(1409,1139539913509298381),(1410,1544765462205054998),(1411,26296202859679909463449626),(1412,16926990841650492131721238),(1413,1085494518957400233),(1414,55616491349509745386070151),(1415,309517654212968340240143351840),(1416,1139536065151377561),(1417,68008017916567488914604166),(1418,118761685926023),(1419,13892149319),(1420,13893189767),(1421,1666395639909113906),(1422,15101296673),(1423,8486475169637500305608),(1424,7084369463005371957271),(1425,1058472920723611849),(1426,136904298954967),(1427,10551929453568162258970),(1428,10588976081698453446681),(1429,542278793642921171429886263318),(1430,1121523315976634537),(1431,1121523315976364201),(1432,1040455772629557383),(1433,1121530463808970968),(1434,113812742398087),(1435,132506654736553),(1436,1058472370632253645),(1437,12765561280205473407007),(1438,986405980031377547),(1439,11437373169657520209951),(1440,76473450479740095162982606),(1441,15101239456),(1443,1040450275608510671),(1444,1418702609883824188),(1445,136905372827879),(1446,445875056015392774),(1447,123709823361169),(1448,123708816728209),(1449,72846488039968136470396960),(1450,4612208486017445355549),(1451,27808651554922487624187926),(1452,36573400654127492019470361),(1453,1292583676697788442),(1454,114860719424487787185266717),(1455,132506923172013),(1456,9298240006267967611082),(1457,12618009843415447429145),(1458,1544767111539646486),(1459,203426094669906),(1460,76473450479738995181469900),(1461,849303339624973870246088081440),(1462,4021768552223655608364),(1463,31737992437986521172475938),(1464,931024605758134528723592339478),(1465,86749319432977109074837529),(1466,4021727996733640753158),(1467,120960977616923),(1468,120960977551387),(1469,76473745632148873740386504),(1470,10552235715936553009183),(1471,75264524642109967228846280),(1472,118761685434451),(1473,7708108006276379231926934898696224),(1474,12765709898993713274909),(1475,1139543212648267957),(1476,1139547061006074068),(1477,3039579),(1478,544757697290793403921059741836),(1479,11843895192582221398072),(1480,1062978719844114637),(1481,29319845722916825340444701),(1482,8892199941622528737425),(1483,972895731106177177),(1484,1139536064882999453),(1485,292764764185214993),(1486,128658364219558),(1487,711654512695975969),(1488,203424885522482),(1489,1139547061006074073),(1490,11806461196059701379097),(1491,981903480452710598),(1492,1040451375187288265),(1493,932325396946477086),(1494,136903560396886),(1495,1085494518957547718),(1496,1085494518957662409),(1497,118211392708743),(1498,27808651491841852848709646),(1499,203433408626738),(1500,1121523315976626377),(1501,132506990485703),(1502,132506721984657),(1503,1044962121573015718),(1504,1135020366264541245),(1505,37783211944481459865616416),(1506,9335079442422691332250),(1507,103916332474506),(1508,1058466873409265803),(1509,127008761258150),(1510,1040450275608019079),(1511,1139543212648243401),(1512,990912328907784394),(1513,1026944424864309452),(1514,123709488177312),(1515,1135039612953878729),(1516,1414224295265525810),(1517,9335137998014946812064),(1518,1139547061341618381),(1519,1026942225773822109),(1520,1040450275608092807),(1521,1139547611097555175),(1522,1044962122311057576),(1523,1121523315238314134),(1524,1121528813870096557),(1525,132506923630797),(1526,1085496717980852429),(1527,12765709898994048819229),(1528,102266125508763),(1529,1121523315976560841),(1530,1121521666105114777),(1531,6937292252650342671580691286982687),(1532,9298280537015480721624),(1533,76171514199764864455123160),(1534,1139539913106604205),(1535,1121523865061171353),(1536,11806479192865622130720),(1537,11806479192865622065184),(1538,1121528813870399704),(1539,1139547610493149365),(1540,1139539913106481325),(1541,1139544860908806325),(1542,139103322202328),(1543,1121528813937426601),(1544,138554908508349),(1545,1139543211641249949),(1546,1139539913106366621),(1547,1121528812863414441),(1548,1121523315305275561),(1549,9335174030110903435433),(1550,309514329630174497402702397472),(1551,1085497268139040913),(1552,616566985867709920896671506464),(1553,10551803352778528759833),(1554,1121530462130856089),(1555,53199119357155448965939336),(1556,544755279439118145865691332752),(1557,15237942900590597832791),(1558,856729466342246424166632448031),(1559,1049431081818857606),(1560,1044962122311327951),(1561,1058466323519676623),(1562,1013430327044595917),(1563,71335294353922738880110792),(1564,932356186828841099),(1565,132506990256273),(1566,1103511116020621519),(1567,990912328907743437),(1568,8412701696994047139994),(1569,12619041168280206852168),(1570,16712016041),(1571,616564265231091863081573466134),(1572,9335169526511544582330),(1573,1058470171139195019),(1574,1058470171944542394),(1575,76473708761182573084483798),(1576,127007486197961),(1577,1058472920723677391),(1578,64383048328715367900954771),(1579,10551929453568162258958),(1580,100066833784975),(1581,1026942225639629000),(1582,129206509101195),(1583,129206509478030),(1584,1135039612953886923),(1585,9187564043225576104141),(1586,129206509478086),(1587,9298280541963685626060),(1588,9335137998015148269772),(1589,1117015867454570701),(1590,1085497268072095913),(1591,240188176272918695816980611104),(1592,225329570665063748400385769478),(1593,1044962121035997319),(1594,119861331779730),(1595,69823509840560302735933586),(1596,8523368657784717525126),(1597,1044962120431968425),(1598,1040449725315375251),(1599,66497856761726133561622673),(1600,9150666051479267909830),(1601,1855549574715605080),(1602,1670883296013762582),(1603,1121523315305160857),(1604,94908277736063161129214002),(1605,1540281106246066198),(1606,5903674262249538740366),(1607,1540281106246066246),(1608,1396148323836420134),(1609,27808651550416138681237526),(1610,3394610784962370650134),(1611,136905372278929),(1612,76473708734157127096631496),(1613,188030850195478),(1614,9335137988668561154249),(1615,616563963442935352172849234089),(1616,1103507267864068296),(1617,1139547610225057952),(1618,16926990841650492131713038),(1619,8892375604000712196296),(1620,227808473500905415388657041433),(1621,1121528812863496361),(1622,138554908549300),(1623,8892398125847945208020),(1624,12765561280206010277917),(1625,972895730905047175),(1626,67706930240854047609593887),(1627,57128644878783260614418486),(1628,1013428126947156118),(1629,1139547061341659341),(1630,74960116147105199498666038),(1631,981902929555538066),(1632,118211392684167),(1633,1116992771535577142),(1634,123615100291544634567647238),(1635,11806479223652350337056),(1636,114859759342597481028821024),(1637,14315123796898967068706),(1638,4612095881731566207007),(1639,122407096840658888262115334),(1640,1026944424595751069),(1641,29319808829428677921341469),(1642,14905419607257672720418),(1643,5903674262249538699403),(1644,29319808829438023770046493),(1645,9298167906338033598497),(1646,11806208973588706598929),(1647,127007485845639),(1648,1040450824424702118),(1649,968361341193633816),(1650,1040455773166624934),(1651,8523413693780991590534),(1652,1058470171944542378),(1653,66499000662499789755531306),(1654,13651113082135461191735),(1655,711654509138894875),(1656,1067474072664383642),(1657,124808462950539),(1658,127008023109774),(1659,512567325562958454493633200154),(1660,128107534688406),(1662,65288783458239153595138196),(1663,71032730763035317487394954),(1664,11806479192865621934097),(1665,986405979695562898),(1666,963870386017198219),(1667,1121528813870399654),(1668,123708816752797),(1669,8412728726838350250144),(1670,5132029055486136986701180584976588),(1671,1026944423790117017),(1672,136905372827849),(1673,129207784546474),(1674,113260302041103),(1675,12617969311018801094687),(1676,7563957791726800871560),(1677,7084252339176946802713),(1678,927843788424183835),(1679,1080966175754780699),(1680,12987070831177165439005),(1681,1085496717980573866),(1682,1062978719843827884),(1683,26296202859679909463449614),(1684,810742502202261534),(1685,1139547061005811892),(1686,864790096045736000),(1687,8523328107792261324935),(1688,65289410570967669760229511),(1689,1139539913509134509),(1690,9150566928848098377817),(1691,1117027412192166038),(1692,9335137998015349260457),(1693,1974501),(1694,119861197004935),(1695,8043753311868604825746),(1696,1134986279055695888),(1697,127006881923171),(1698,990912328102027403),(1699,1058466873409249419),(1700,916110691609533257084695805986),(1701,8892141388778314014750),(1702,65289410570967669760229521),(1703,65289410719586457463455889),(1704,1121528814205984944),(1705,1139547610761617589),(1706,136905372410025),(1707,102814940921886),(1708,1139544862318485692),(1709,1139547611096924190),(1710,1589867979603378208),(1711,1058472920522350799),(1712,3121495),(1713,990912328639144093),(1714,9298140884736309698590),(1715,1121523863249158325),(1716,4612231004014038630429),(1717,129207314800782),(1718,9150422813659485626426),(1719,9150404799260976144438),(1720,9298240006262598221958),(1721,1117015863091470423),(1722,1116991675178483832),(1723,1117015867252736089),(1724,963883580156289113),(1725,4612208495364367941682),(1726,7121294485151041167390),(1728,8892199937224012447774),(1729,3615971714397513334806),(1730,1013430876867133593),(1731,103371422700298189270614038),(1732,1135024761962668118),(1733,8412728726835464216729),(1734,1103500670391722134),(1735,1139539913106628796),(1736,7121262966551994310710),(1737,123709756276893),(1738,1026944424528674976),(1739,123707273248822),(1740,623996741022914030708003848340),(1741,65288783476248604570755208),(1742,1666395640378908759),(1743,1139547061341356205),(1744,8412728729038313152669),(1745,37783396384898396348194841),(1746,1026919682631073959),(1747,138555110105305),(1748,990912328102273181),(1749,106114953126033),(1751,8412710711340798935190),(1752,12618117932005862875158),(1753,86445058993852977741291542),(1754,75263934283211826116313222),(1755,1670904189352116284),(1756,1135044010865787060),(1757,1121521114201645228),(1758,1026919682631098536),(1759,1121530462130839705),(1760,136905372475561),(1761,3039519),(1762,981870484633411611),(1763,9187564043226314096808),(1764,7896044219949998620695),(1765,75264524637605818181296335),(1766,1035911480870166551),(1767,1008893188151312417),(1768,810742502202146832),(1769,139104396034218),(1770,11437373169657520111647),(1771,11806208974138932191257),(1772,7564011834922329391252),(1773,5111707018198229858482824394784800),(1774,8892389092256384262289),(1775,1139547609419391129),(1776,29319808829440772280672285),(1777,8560329705972183736487),(1778,16711983320),(1779,139104127287360),(1780,1121509569329463449),(1781,123708548309145),(1782,1288047087694594065),(1783,86446830160559466014179360),(1784,963857191340261391),(1785,122408351372412926619615298),(1786,8670933598776823857238),(1787,123315045737123898500644930),(1788,123617129618052973334986786),(1789,7896048723000072126550),(1790,56825306493165181198278795),(1791,203423812059234),(1792,9335016375533689962582),(1793,127007485730951),(1795,1058466873409659027),(1796,139104127008798),(1797,9187451428493799612562),(1798,129207314800775),(1799,1121530463808970936),(1800,1121530462734844057),(1802,1058466322847522843),(1803,1085496716705767594),(1804,72846451641945225012846678),(1805,1540340480075300951),(1806,1085496717511073962),(1807,96723215973965195295293472),(1808,68009641239055374371422353),(1809,15100256345),(1810,9335137998015349203089),(1811,123709554942105),(1812,1418650926796947470),(1813,18136064199188363872485390),(1814,1139523967503401105),(1815,132504641413265),(1816,128658363957319),(1817,12765583798204147130397),(1818,136905372541104),(1820,9298140877039728304144),(1821,1135039057962213437),(1822,1080983767805583387),(1823,1414162721943117850),(1824,94912114086816708076716054),(1825,10588723865274370228250),(1826,1121528813870317752),(1827,8043744286519219970071),(1828,215421213946507966182341214239),(1829,240186664156269352916145717279),(1830,76472675437228434505547921),(1831,20771215915288153484462613428554760226),(1832,8707655931444491026493),(1833,6863008500583537827867),(1834,66498483964537087903039633),(1835,74054565611136138632970388),(1836,55617266144289887205113992),(1837,76472675473257231524511897),(1838,986401578629161094),(1839,1044962121572728967),(1840,132506654679185),(1841,8264983604474263158880),(1842,76473708761173775380611253),(1843,864776900026572833),(1844,1008911879848984609),(1845,113643491624268673533354039),(1846,8154420235271450837128),(1848,1117005969499889721),(1849,74960116241692341310070841),(1850,810742502202245148),(1851,131953476337832),(1852,1008919579114831905),(1853,13651032017342168522807),(1854,1855551774074306620),(1855,37783396389387154447810586),(1856,1135035763588341853),(1858,1008911880251736097),(1859,8043645193034236928064),(1860,1139547611097522381),(1861,75264524660127115456733337),(1862,856757873737670986537629917215),(1863,1049464069583937707),(1864,6862891410292029530143),(1865,139104395731117),(1866,927828395126693921),(1867,1139535513248047272),(1868,10551974491763392094230),(1869,708177872841491411418101317646),(1870,1008893188419747873),(1871,10588696840927222906902),(1872,864774697848676383),(1873,711652310518341665),(1874,981883686357368922),(1875,711654513232846881),(1876,9335137998015349399721),(1877,1117005967486885977),(1878,9150422813660022513722),(1879,9298275991627162722397),(1880,1135020366264803421),(1881,5829855727767865974814),(1882,11585046203638290464813),(1883,1008919579114848289),(1884,1080949682677227553),(1885,616568194535689516738900566168),(1886,869295894763380881),(1887,8670987648569691291786),(1888,8043649714780571410522),(1889,9335137998015013798060),(1890,11585118260681968443421),(1891,86446239720610821031845910),(1892,1022435325195247754),(1893,623996740063539188497021026335),(1894,1040450275608486038),(1895,981897980946931739),(1896,86446239810705903323439126),(1897,72846414748459278966317232),(1898,564558995374124356240726499467),(1899,2129900615736198756450881027457048),(1900,126457193234599),(1901,2398346975798534291481),(1902,1040455771018895529),(1903,8670987639219748421766),(1904,1080981568514433113),(1905,7896044216647773003834),(1906,9150269686874108518416),(1907,9150598488137263218840),(1908,9298140883638609731611),(1909,8043492068451037167649),(1910,74961665921321318558793817),(1911,9297870667660967288857),(1912,1080950782457741345),(1913,67706967192906584519057504),(1914,1035947771532107803),(1915,139103322202272),(1916,9298167937122211668057),(1917,128652524380175),(1918,8264843959342521901081),(1919,123709487841433),(1920,1058466322848464911),(1921,1058466322847604819),(1922,1117024664017354841),(1923,9150593984536695742522),(1924,864778000075071521),(1925,76171182131347190535807123),(1926,129206508986507),(1927,8412701696994047139979),(1928,55616380669045303061651592),(1929,5132014178744612506526785484234889),(1930,68915413320603656676008073),(1931,56825306493165181198278796),(1932,1053965470993203233),(1933,1139531116342124698),(1934,1035933478015475745),(1935,58034269170230913495998497),(1936,7416311777693990502540),(1937,74962293200719308108980422),(1938,309521583406471141105561198624),(1939,309521583406471141105158324253),(1940,7084401006901038776476),(1941,1008889889078911009),(1942,47153494035810483368894497),(1943,1031429878388105249),(1944,26599578134318276101464086),(1945,8670956116773820285063),(1946,927825090484379679),(1947,8670879544034679152778),(1948,8892393622246237094026),(1949,113813078196363),(1950,176479401689170),(1951,71032804631086303169601739),(1952,614091105937177056826095231183),(1953,8892357570357997478059),(1954,8634116679520659103951),(1955,1697889498870243350),(1956,702645114417717281),(1957,15101263905),(1958,927825094242934871),(1959,118761685377159),(1960,1414190210337841178),(1961,14362599510),(1962,61661120461090940959932552),(1963,1067482319538479302),(1964,1013430876934234265),(1965,1013430876934512799),(1966,16107429946),(1967,8671010166567827783815),(1968,711654512695713825),(1969,12765561280206010277919),(1970,27808651527885493341773846),(1971,8265123235304366096417),(1972,1008919579114733601),(1973,1053965467771215905),(1974,8043492070646436339745),(1975,864778000343957537),(1976,9298023790048297885727),(1977,1053965470993154081),(1978,1117005970171936825),(1979,1135030266232520905),(1980,8892312527214696603738),(1981,74962293182703810289180872),(1982,8633792379110902849670),(1983,70428083376767420421308561),(1984,1121521666641895581),(1985,15200680130468276559932),(1986,123709554892945),(1988,65289927079803932852248712),(1989,8043645193034236903457),(1990,96723215973969593341706272),(1991,8523422706478744264861),(1992,123709554942097),(1993,11621863147636018077725),(1994,9150593953745940783137),(1995,8264961087019841667105),(1996,510089330454341530720602865678),(1997,1558357077675171922),(1998,1026944420837302425),(1999,1288047087694561297),(2000,1040451924875927757),(2001,8523368657784717566090),(2002,9298280541963484332243),(2003,66496823744058005491163275),(2004,160950038533970314825782403086),(2005,113812742217867),(2006,123709487784081),(2007,932353986396430481),(2008,10551803340134145040398),(2009,963857191877664907),(2010,9187564045425672847533),(2011,9187564045425672822929),(2012,5132014197180841949625121403682956),(2013,66799055198962212339302536),(2014,1288114707659669518),(2015,139103321718941),(2016,66496823753066854013345931),(2018,1139539912234213546),(2019,10588822942266880737311),(2020,1058466323519627465),(2021,103371201222206444607635478),(2022,7084234306634415071249),(2023,37783396384898398025883670),(2024,1558357077607989274),(2025,7932964730244871307328),(2026,26297162157915291007500302),(2027,26296313544650700127199261),(2028,1558295504688332826),(2029,1139547609688113333),(2030,1139543207480066078),(2031,75264635367615354703216865),(2032,616566986052672832369568940239),(2033,131953878032435),(2034,8892393606853006991505),(2035,1139534415279677597),(2036,1670886045396910106),(2037,1139547611097276589),(2038,76473450479741194204725452),(2039,27506087995559712257204238),(2040,1558296054712688666),(2041,10551929459065653248025),(2042,9335151504965135564988),(2043,927827289507635231),(2044,12987070831177367224352),(2045,14362820694),(2046,86446092020557445412945946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2372144c0e50371 0x2da133c26705ca 0x92410988dd0e12 0x114a133c2670082) (w 0x3d4c133438f8062 0x125e790841684cf 0x261c14b806f090a 0x6dc0de80ef01ca)) (q (w 0x99c01e88d700f2 0x14e61098035009e 0x13fc2d58d5d016d 0xb3419a492b8abe) (w 0x27e438986eb1267 0xb4405b494d87e6 0x24ac0a980f7129a 0x21940ab83f71382))) (q (q (w 0x12347a9881711a6 0x6dc1ed88970376 0x50401a883f01da 0x13c133803d0426) (w 0x50c06f494d8a72 0x105c26e84d1064e 0x261c17b894d0086 0x6ec0db848d00e2)) (q (w 0x235c29c883f01da 0xd40278267007a 0x126c45e45398426 0x2c24a6c5390062) (w 0x84c076883f00f2 0xdac495889693f7 0x54c03c833f107e 0x27ec0dd81b702a2)))) (q (q (q (w 0x55c29c803b129a 0x13c133803d11a6 0xd61098141006a 0xfcc29cc2c50669) (w 0xf6c1fb88971382 0x123403c80a3107e 0x264438981bb036e 0x4bc367892701ca)) (q (w 0x3dc01481cd1bf6 0x205c109886502ae 0x13c133803d1ea6 0xed2495c0350106) (w 0x19ac15182710c8e 0x1c6c49b83f307de 0x16ac4a287590ea6 0x13fc19f88df112e))) (q (q (w 0x54418183f706d6 0x1e4051883f02a6 0x6ec0db855f091a 0xdf40ab883d11aa) (w 0x50446982130336 0xd40278267007a 0x24445e403d9256 0xf40728313130e)) (q (w 0x359a01ac0350356 0x1754339403d8636 0x6ae1688bac8283 0x19e2133c0350fa9) (w 0x13a189c67306f2 0xbcc19b437987b6 0x24ae10689a4876b 0x99e3fb834704cd))))) (q (q (q (q (w 0x269c4a6c5331f09 0x9c45b749878452 0x270449d8ad293f7 0x24ee3308157112e) (w 0x20fa5a2c2171f39 0x1a4c1de83c10ede 0x179449e476f8c2a 0x237c4e0893d85a2)) (q (w 0x19145a586350c5e 0x55c1ed88970ede 0x16fc30a804f0b82 0x24f4317476f91ba) (w 0x5747fe493d8c6a 0xd246c48a1896df 0xfc267dc8e102ae 0x55c3cd871b0356))) (q (q (w 0x133c0c1855a9abb 0x280c2b2853b11a2 0x2ccc469828106ee 0x157c3228fdf1c1e) (w 0x237c6ae86870d06 0x186441f83d919f6 0x16fc46b860f0bfa 0xe5444b88e10b82)) (q (w 0x383c6568e4487b3 0x2fa438487930ab7 0x24f2501c8df1aa2 0xf6450183491b12) (w 0xf6644b85c102ae 0x126458c804d0139 0x1ec45cd88bd0696 0x2cdc40b869f0e12)))) (q (q (q (w 0xeb41d483e304ca 0x17f430c8cfb107e 0xd246c4893d0c1e 0x55c456883d11aa) (w 0x225c47085bf0b82 0x219446e876f06f2 0xf8c5b74709809e 0x20f60ab804f0726)) (q (w 0xa642ff87931aa1 0x1e7431f82eb107a 0x1ec45088713124e 0x225c2df85bd02ae) (w 0x13c432837907b2 0x1dbc38488df0ab6 0x170470c88dd0b82 0xda1ecc8dd0b7e))) (q (q (w 0x3fe42d588d10abe 0x284438c8755117a 0x234c27f8e190f62 0xf643228fdf1666) (w 0x1c2446f855b067e 0x16fc46e88d702ae 0x225c3b788e10b82 0xba45d6403786f2)) (q (w 0xde401b824d0492 0x18dc516871687b3 0x237c4e08d8915ba 0x55c3d882e907b2) (w 0x225c3b788dd10ca 0xdc126824906f2 0x175424a88bc87b3 0x13fc2d88ab48ab7)))))) (q (q (q (q (q (w 0x24dc34086690abe 0xfcc38a87171392 0xd42ad863705a2 0x17f467d83af0fee) (w 0x27046c4893d0c1e 0x16fc432815711be 0x1dbc47085c111ba 0x156e1ec8379112e)) (q (w 0xe4c3fb8b191bf5 0x18fc34182eb075e 0x1c4c38a879d1392 0xfcc1d782668e13) (w 0x99e432815707e2 0x57440b867f1db5 0x1f541c983e30b56 0x234c1b7831509fe))) (q (q (w 0x19147ef8e0f1666 0x99c38c87090eaa 0x2d2c30785ff0bfa 0x235c4328157117a) (w 0x238402785bf0b7a 0xf641bc88970ede 0x17042ad85e9007a 0x156c0d5803711ba)) (q (w 0x23446d487f6806f 0x6ae2af85650aee 0x37d2133c6db0935 0x16c446981ab0aca) (w 0x1a04334855f09fe 0x1c5438b89c9126e 0x237c6c489c107e6 0x225c4708157009e)))) (q (q (q (w 0x371c64f8b2c8357 0x2fb44bb83790356 0x183c16888d911b6 0x237446b862f0c6e) (w 0x1a4a01bc8bd006e 0x24f43228d891c02 0x185446d437982ae 0xd41f185de87b3)) (q (w 0x2b7416287b1066a 0x236c38d86fd0356 0x24ec33387f70f16 0x183c1ec88e11b12) (w 0x13c44b89c106f2 0x179445e886502ae 0xdc2f488df0bda 0xd602783db11ba))) (q (q (w 0x236201bc0970935 0x1b8c3784035806a 0x290c3318cec809f 0x1d2437e810b1a2e) (w 0x12a43a28779136a 0x140428387288357 0x1c4c3c08ae286f3 0x156e35485b687b3)) (q (w 0x28aa2ffc64716a9 0x9bc00982a30622 0x4e41f980bf026a 0x111c62d426f839a) (w 0x2092188c4990936 0xe5471546e387be 0x8c0a680468de3 0x178424d827d014e))))) (q (q (q (q (w 0x107c2dc867908a6 0x1dfa011c5310bde 0xf0473b404783c2 0x9bc1f740a7877a) (w 0x48c0938724829b 0xf067b6889884df 0x2062188c3110b71 0x114e64784ed1c8e)) (q (w 0x14c6447834910f1 0x1c262dc85331a15 0x16e4114894d00b1 0x1dbe0f0899680b3) (w 0x229440188ed1242 0x17545f588251246 0x269459c8c65186e 0x253436b805905a2))) (q (q (w 0x122c29a85231686 0x25c11485b915b6 0x24743b788008f63 0x23ac451891f1046) (w 0x229c0f088048edf 0x26943d8876e8fab 0x14d436b805905a2 0x1c2424c80970b72)) (q (w 0x38f435c88ec8edf 0x25c24a8419104a 0x148c1ee80350932 0xb9c2dc855f09fe) (w 0x16436b876f159e 0x5b444640598e12 0x3a8444d46b991da 0x120624085c88e13)))) (q (q (q (w 0x18a615d868f0c51 0x308c3b7c99d1d89 0x2d9427647b185e2 0x3b140af8e28907b) (w 0x21966348194907f 0x22f652189ad1801 0x1812468c6171fc1 0x202469c697055e)) (q (w 0x119462548d780b6 0x238606a89d291bf 0x25da49dc2131a99 0x35aa4e0c3fb050a) (w 0x84c03f49d38106 0x258620589609407 0x28ae1a380fb13f1 0x28b61a381e71949))) (q (q (w 0x5440aa844f151d 0x2ad61688d38951f 0x3262571c17b036d 0x3eea596c52d0a66) (w 0x2a8c33c41a18342 0x3e7a33ac6750ca2 0x87c05c4aa383d6 0x42c4db8c5696ab)) (q (w 0x1564520855c96df 0x1b8637084ea9483 0x208447a81e90fbd 0x1c260f38708975b) (w 0x308e78487d91036 0x26561f889950db1 0x1e0a61bcfcb112d 0x24643ff87b9075e))))))) (q (q (q (q (q (q (w 0x3b8447c4c4b9142 0x229471d83f0993f 0x33ee2318608995b 0x23ca6a6cd651035) (w 0x2bc4b24d519e5e 0x33cc5414d5d83b6 0x1e0c3dc4a8399ca 0x19e2679c8a11042)) (q (w 0x2ba26b3c3690a6a 0x3b6459a476f8ede 0x3b946f8426384c6 0x32744d34d7f8112) (w 0x34ec2dc8ef70b6e 0x36a679a88149b13 0x3fd261fc589187d 0x16aa6d6c40d0ca2))) (q (q (w 0x14242d74df18a12 0x10342578bc49beb 0xac62e882b09bf7 0x3a122e8cfab13d9) (w 0xdc41fe4e019e36 0x77c3d54e0585c2 0x384e7b087f11022 0x1c2208bc11b022d)) (q (w 0xa6469147098262 0x87e10f8e049a47 0xa325eec58917b9 0x81c7e0428d85ca) (w 0x386610d8e209c0b 0x2a026d6c4151b59 0x27c42374a818916 0x166110805888df)))) (q (q (q (w 0x37ea4f8c1e71455 0x34ec5724415882a 0x2b9669d8a989457 0x3dea5fccde517f1) (w 0x7847d44de58816 0x171e2e389fa9bf7 0x2cb2248c2130921 0x70c6bf49fb8a6a)) (q (w 0x174600185d0965b 0x32a6bfc6210d2d 0x139422940cb8806 0x3e610980f888a7) (w 0x1a22710c2131f71 0xfac0b945d38ba6 0xfae207896082e7 0x72a209c4131bc9))) (q (q (w 0x1a2604482d7125a 0x24b61b8836b000d 0x20324b0c5091289 0x262c6f84a5d94ba) (w 0x37961a789449317 0xae673802b19e9 0x1fea715c21d0b69 0x12a451d4e3782c6)) (q (w 0x220a737c819104e 0x3bf43ec41ad835a 0x1e942a24e839d4e 0x18d4747862e8f4b) (w 0x219a747cd130c2e 0x702750c7d701f6 0x3b660cc819300ba 0x223a15cc2b90375))))) (q (q (q (q (w 0x205276dc7cd06aa 0x18c0cc4ecf9d9e 0x3bf67ca88a69dcb 0x2172784ca5d104d) (w 0xd2449045318a62 0x2da279ac873114a 0xd246004f539d1e 0x3c460898f109ec3)) (q (w 0x233a7b6c9411f11 0x44c06f4f7b8aca 0x1fbc1d788909f0b 0x3b640dd4f8793ea) (w 0x3dee7bd88be9db3 0x115a587c39d161d 0xac4306445788ea 0x342c2dc4f958c06))) (q (q (w 0x3c3a685ca6f033a 0x26c42774f0f88ce 0x32842d849b1866e 0x2fac7ef852b0046) (w 0x296c4544ca18bd2 0x25927cec55f0aca 0x34ec5a24fa987ca 0x2f1e5e386089f73)) (q (w 0x2ffa022c045019d 0x135c65340cf97ea 0x226c0fb87b4994f 0x19e2733ce670ff6) (w 0x82c0a94fbb9542 0xd544134fc18076 0x10f41524fc38f8a 0x107479d8a90854b)))) (q (q (q (w 0x2e646bf84169523 0x2b8e0728ae29aff 0x365279dc03b184d 0x3dbc5694fcb96a2) (w 0x2fea7efc8110fd2 0x20947f0c5e9194e 0x3f7a7fac81f134e 0x3f7e40887c506aa)) (q (w 0x76c3d182d7132d 0xf744088eff1f5a 0x94c02782949f5b 0x17fc2a2863d0192) (w 0x209c40c84a91cde 0x13c7d68816809f 0x1d04194881906a2 0x209c50b87910f3a))) (q (q (w 0x13e1ee8811075e 0x179416886371049 0x13c064c66707da 0x1e5c38d89371fbe) (w 0xebc5188a170f36 0x20a43f483dd1022 0x2aa42af8ff5104e 0x13e40f8591134e)) (q (w 0x16e214ac99b13b5 0x266e0ed8f6f0a6a 0x355a7d6c2f11ad1 0x3246ab4fdf875e) (w 0x20347d6880f1462 0x20642c887e9009e 0x24dc3cd871b1552 0x209c2af8a170f2e)))))) (q (q (q (q (q (w 0x269c41488251fc2 0xf6c78440c9903e 0x17943078a229aaf 0x1faa511c6370c6a) (w 0x3f7c0644ff58952 0x209c7d6880f1aae 0x13c40688251fc2 0x269c4148aa91032)) (q (w 0x208440f85910fd2 0x3261b48e10809f 0x269c22489771225 0x244a6abc9151a76) (w 0x3f7e2c085931fda 0x84417482b31b3d 0x20827f6c9c107f6 0x3fb447487ff176a))) (q (q (w 0x21946c481db1fca 0x185422a8083134e 0x214c24a849b1a76 0x164c2cb855f1fbe) (w 0x214e48a8d570b02 0x269a5dac36b07f9 0x92c1b88adb008a 0x164c2c785970492)) (q (w 0x21c4527891c808b 0xc740a94a4f9146 0x33bc3f74d5782b2 0x227c4d34cef82c2) (w 0x165c3fe89a69fbf 0x371467788809fcb 0x235e46b80b699df 0x22525adcb5b0391)))) (q (q (q (w 0xf626e2c7f50736 0xb8c59b4fed8a22 0x276c52b8cec9ffb 0x226252bc7770e0a) (w 0x1e9a7ffc7d7068e 0x12fa800c85f03d6 0x394c433500381b2 0x20940f088029ca7)) (q (w 0x209c28887c4a00b 0x40261118982a00f 0x31e2805c4ff1ff1 0x25544d1849b00ce) (w 0x36a66d4889492ab 0xfbc2d682a50b55 0x1b1c389874f07e2 0xa961cd86cd124e))) (q (q (w 0x12a464589e11961 0x1efc4c388fa93c3 0x7cc0fb81fb0fca 0x1874469490d921a) (w 0x234620888d091a7 0x1f3a71ace35082d 0x1f0e3e187d903f6 0x206a806c1f30ff5)) (q (w 0x31a2807c869160e 0x3f2420b501197ba 0x25dc4524c339866 0x19ac32385e51152) (w 0x3f2628b878b0e1a 0x22c809c4410989 0x4e409a83350032 0x1b0437e896b0392))))) (q (q (q (q (w 0x16ac23d8fc90daa 0x20cc449889d0b5e 0x3ec2d287090a2e 0x1bf4499896a9f93) (w 0x3ec7e487590daa 0x29ec42f88a70f9e 0x2d265a483889267 0xba254ec5911539)) (q (w 0x2aa27e4c3fb1382 0x2e445b45015929a 0xa2c6174b698c2a 0x1ef40f588249723) (w 0x40044064c2f914a 0x1eac5a28fcca003 0x1edc5a24fcd913e 0x3f340f381eb0f3e))) (q (q (w 0x12a40d58f629f9b 0x40663238ceca02f 0x2042533ca670eb1 0x4540ec49339266) (w 0xc840de501b8126 0x3ce004807101e6 0xf7404a8a0f1141 0x1522507c3dd106a)) (q (w 0x2c6441a501d82da 0x3f34709501f87ba 0x12a47f78fa91f9b 0x407c22a84651132) (w 0x2241f08879112e 0x283c1f288110f56 0x10a42f185bf07ba 0xf7441a88a104be)))) (q (q (q (w 0x407e2678152912f 0x208446c8ff30fbd 0x24641d787fe91b3 0x23946ce88d4a043) (w 0x13a22e2c5cb0b8a 0x22441245cb8a12 0x79c41348d58f7a 0x2cc44894d9d8fca)) (q (w 0x116c58c50238b7e 0x2fd47055023a046 0xcf450080052046 0x28061f083690236) (w 0x280412d825f04c5 0x1ae47f987e29403 0x17a46394e0b904a 0x408e44688891fe7))) (q (q (w 0x2cc42148abf0b7d 0xc7648426a04b 0xf946114ec99662 0x3f4562502787ba) (w 0x20943f18e0b0952 0x225c5008c9f11da 0x3fec1f28003000a 0x3fcc8128ec907c2)) (q (w 0x13740648226958b 0x2a845a185b119a2 0x2b146328e03082e 0x17bc2e785bf07ca) (w 0xf742148c731662 0xcf412d82628193 0xc641b4811b0192 0x89e00283691c22)))))))) (q (q (q (q (q (q (q (w 0x3fec7ec84551631 0x5b446c86cd13be 0x3240018005112e 0x89c064882111d2) (w 0x32ca113c0c91112 0xf94113425b8a42 0x32448a422784b6 0x202c2be8c6684c7)) (q (w 0x38346e585b1032a 0x96c1f0822704c6 0xa434d42278192 0x2c64232891284b7) (w 0x333447442638192 0x24642bec8210633 0x219421845cfa046 0x65464e853b0822))) (q (q (w 0x98c1f285cf1a76 0xf8444b8a01204e 0x89c06480050006 0x146c22c8c74844f) (w 0x32cc0938a9b1632 0x89e0028d3b044e 0xfcc1f782d11ca1 0x324113891484c7)) (q (w 0x89e1ae8e588193 0x1f415f848b0379 0x14ee26a901e8863 0x173e23482330c11) (w 0x1a6e06c80d514e9 0x1fc231cc48b0c71 0x7843fe480b97de 0x23662918f4a912f)))) (q (q (q (w 0x207a500ce851ede 0x280244bc89f112e 0x25347424a9b87ba 0x2b161ee8e131ede) (w 0xbe451d8cef1fd1 0x3d2c74242f985d6 0xf840c94bef87ba 0x12a40a482f901be)) (q (w 0x12dc3ea83c10172 0x14b429a8aa9091a 0x76c5f78ac515b6 0x1640888a9b02ae) (w 0x225c74289871ee2 0x157c1ee8e131ede 0x384c7428f6f0452 0x784393414987ba))) (q (q (w 0x8cc0374193941e 0x24457c845d00e6 0xec02c80b680df 0x18424c4073812a) (w 0x64c0488059016a 0x3a140ed814900e6 0xf7444b8e131ede 0x64e30c86088293)) (q (w 0x8ce20c808316dd 0x1c4c273879d1475 0xcfc50e42f9917a 0x1f562548f308a5b) (w 0x225e0bb808f03b1 0x341a507c09719e9 0x339250ecda50b9a 0xe2a133c42504ce))))) (q (q (q (q (w 0x31646604a9b851e 0x303a562cce519ce 0x81c44b4af98bea 0x5060a084f697df) (w 0x303e1e283c90019 0x31662af8b871571 0x3482633c21b1f95 0x2aa42db4c758a12)) (q (w 0x15fc1494d219306 0x156c2dc4dcb8b6e 0x16e402c86a88ab7 0x56a708c2210452) (w 0xacc34b4e518362 0xace30a83fb1f92 0x3f2472cca291b3d 0x3b144ce8fb09d93))) (q (q (w 0x3cc611185b69d8b 0x31ea7e4c3491c95 0x88c6874285850a 0x49c091883498f7) (w 0x2fa41ea412787ba 0x1f8c2098f4087ab 0x1f4c3f0845b1346 0x343e3ee85190a42)) (q (w 0x1f4c4aac42512a9 0x16d27f4cd0f0fbe 0x17f42ee4ff38b2e 0x18b4302501f8c5e) (w 0x2dc14e901f0baa 0x398456b826107c6 0x25c24c871f07ca 0x2b5e01b8f0d1c06)))) (q (q (q (w 0x1f8c3ef87d30fc2 0x13fc1898d72a047 0x3ce0798e049ae7 0x266624d807b1331) (w 0x409620b841d006d 0x1f0a813c5bd1cf5 0x3cac75183e92046 0xb023e1c7d903b6)) (q (w 0x314c3e942c185e2 0x23ea751c7e10fbe 0x408e41387bf03da 0x40a63f180ff10e5) (w 0x208a686c5811a19 0x13fc2dc502b87be 0x40be2df827aa05b 0x3ec7f4503187ba))) (q (q (w 0x40d62c08556a067 0x222a81bc0fb0f99 0x1124791503987b6 0x378c2ee44498bf2) (w 0xe7c17783869bc7 0x3c8e1ed8d24873f 0xd281dc55f14ad 0x370c0e7503d8216)) (q (w 0x40fe085816d1cf6 0x410612685c11e45 0x373a821c5e9155d 0x18d25cac1db172a) (w 0x17bc399504585ce 0x19be819866e8e67 0x3432819c4a90af5 0x369c1934d0d8b26)))))) (q (q (q (q (q (w 0x3fde7fb88949b4f 0x21f2823c04f0451 0x412646788bf199a 0x412e07f87c31641) (w 0x2292826c7c30f9d 0xa6c0cc4e0b9c16 0x413e06882bf037a 0x218c43e87b10fe9)) (q (w 0x1ec640a88cf0fa6 0x1e8e3d181e70f3d 0x1e8c0fe81eb0f89 0x29cc7bd89448f47) (w 0x8a680a8228a0a3 0x7fa4aec95d1119 0x183c34341ff8402 0x3e4e7c98770a02b))) (q (q (w 0x1a5c34a862101e9 0x142447740f584a2 0x28bc341505391c6 0x3a40df4a2f870a) (w 0x3440cc81bc81d3 0x23ec7198804837f 0x26fe4df81cea0ab 0x1f0a82bc2230cdd)) (q (w 0x78c41150598402 0x130c1b0505b9002 0x12a459444c3879a 0x164c6354b299596) (w 0x417e070885ea0bb 0x104420585211931 0x41860f183049933 0x2f4255bcab717a1)))) (q (q (q (w 0x2f42831c41108be 0x4196208845f0b12 0x29ea833c9870f4d 0xff2834c211041a) (w 0x8246c940e181c2 0x7c6228678a0d7 0x20340f187ed13c6 0x76c1ba83fd07be)) (q (w 0x7a410084a0988b 0x41b600f8f908943 0x7c40ee87a7101a 0x128443485970fda) (w 0x419c434506f8f96 0x21b40fd81f720cf 0x78c0ef9066a0e3 0x41c442f830510da))) (q (q (w 0x21a2838d06f20cf 0x41c43f685970956 0x24ec072882c8957 0x1c47104897912e) (w 0x2e6444b875b011e 0x69c49d489790da 0x2e6444b901b022a 0x1c43ad41a790da)) (q (w 0x69a44bc1d90162 0x1e45aa41a7803e 0x3841b583611b22 0x69c7cb885f079a) (w 0x165c25587a70086 0x41bc83887ed1732 0x23220d3c1db10da 0x39460a8c271412))))) (q (q (q (q (w 0x130c1b08d91028e 0x217c1e680e106d6 0x261c0d381db1f2e 0xa0409f44ab90da) (w 0x1d6c7e081510d2a 0x1c418681a30352 0xf7c05b80b1112e 0x130e04b8862827f)) (q (w 0x396c3b5413f827e 0xec020830d1c9a 0x69c0ed84ab027e 0x4fc83387ec827f) (w 0x20348368868827f 0x1f2c3f681dd03ea 0x7c03641f5827e 0xf7c42f820110d2))) (q (q (w 0x1b60fa813f0f96 0x20340f48fbf10d1 0x4fc3e581f500da 0x362c2da406d83b6) (w 0x7940f687cb10d2 0x69c0ed886d101a 0xf7c09fc06d0f4e 0x21a400f8fe683eb)) (q (w 0x4fc0fa885f0406 0x3d6209fc06d0f4e 0x20340fac869003e 0x7c40ef81f90f96) (w 0x1b43d3813f0fda 0x4184434406d834e 0x7c0ed85b90fda 0x69e0ed8d96827f)))) (q (q (q (w 0x4fc42f81fb10d2 0x137c547413f8fda 0x39442d941f98822 0x3e5c82f44ab95b6) (w 0x28260ed81510eb6 0x364444b8f9710bd 0x12ac50480ed0346 0x2c405b807b00e2)) (q (w 0x12ae09f81db10da 0x20b244bc01f02b5 0x20b2504c08f0126 0x362e03180d50052) (w 0x3e5a44bc1db112d 0x2e46c8885f1f96 0xa4097882d00e2 0x282407681db10da))) (q (q (w 0x12ac09f889701ca 0x12ac00f81588957 0xc6c3b544ab83b6 0x406c41648978502) (w 0x1d6c0a980e50346 0x4fc038801f03b6 0x365c36b8f969b2f 0x21b403c836110be)) (q (w 0x6da6cbc4ab027e 0x36444f180af1b16 0x4fc0ed836b06e2 0x225c05c40af827a) (w 0x3541bf8f17142a 0x21b43ad882d1f2e 0x217c09e813f03b6 0x2be2558d97015e))))))) (q (q (q (q (q (q (w 0xa4057809110c5 0x2be6cb81db0162 0x225e0ed8d970161 0x3e5c1bf830706f5) (w 0x21b41f488971412 0x3946ab8d970956 0x7c0ed80af02a6 0x364405c44ab827e)) (q (w 0x2bc6ab84ab10be 0x2be0ed801f1b2e 0x105c41680650861 0x21b40db80ef01ca) (w 0x21ca032c13f03b6 0x19603282bb0c6a 0xf1442f84c31f2d 0x1943b580ed1e2e))) (q (q (w 0x1d047464065827e 0x271c33487810e6e 0x157c27c8647006a 0x704433833f029e) (w 0x3740be89e307fa 0x20b442f80e501aa 0xc34031880d1f2e 0x21dc0ed887500ca)) (q (w 0xec021813f00da 0x2bc05180a90082 0x10c6505887080cb 0x7e436984b701bd) (w 0x1dac1b78323062e 0x6e45ef846d0862 0xc3408780e51e2e 0x3e5c504808f012e)))) (q (q (q (w 0x21a40328c4510be 0x10c09f81db10da 0x28c05480410076 0x4fc43686d7015e) (w 0xdee18d837a80cb 0x10c643686d7027d 0x10c2c8807b0b75 0x285c6b08c8a8957)) (q (w 0x1a3433b8875197a 0x38142af8bdf10ce 0x4ec08c875b006a 0x76407b81450286) (w 0x278c42f8f97061a 0x21dc0ed886d072a 0xec021813f00da 0x21a403280af0082))) (q (q (w 0x37f43ad41458862 0x76c18681d90276 0x194057803b027e 0x50c070413b828a) (w 0x10c409d8f9710be 0x386057814503b6 0x5541b082db0169 0x3e5c42f8065003e)) (q (w 0x76c07084310276 0x1e41b08a8e80cb 0x76c436806500f6 0x4ec7cb885f027e) (w 0xff2032c0e10862 0x76c07681471b22 0xd841fe40e1827e 0x1940e08079015a))))) (q (q (q (q (w 0x4ec7cb885f01c2 0x76c0578431028a 0x7c2da4065827e 0xf7c40681ed10d2) (w 0x38603287a703b6 0x217c800820303e9 0x38603287a701c2 0x80c4348deb0b21)) (q (w 0x4fc436885f2002 0x4ee07080650f4e 0x50e43481ed0609 0x4ec0a1859518f5) (w 0x1e9c09f886d01c2 0x1284434406580ca 0x38603287cb034e 0x16da09dc21b0b71))) (q (q (w 0x16546ca413f843a 0x21ba0a1c21d027e 0x3f3a0a2c01f12aa 0x1f2c0a280350bbe) (w 0x21dc2dc820910ce 0x7c43a85970b06 0x3b342ef414594f6 0x7c2d841a781ee)) (q (w 0x51410e85b883eb 0x8c0a2c01f03ea 0x21b42dc8cd1042e 0x7d6431886f003e) (w 0x5164368b450289 0x188c1278d111385 0x2fa41578dd2861b 0x396418686230d2e)))) (q (q (q (w 0xd8661d8e66861b 0x10c6453890d1009 0x105a250c3d11b3d 0x7ec44144c38b26) (w 0x328a2ddc8790fde 0xd8c1b0475b83b6 0x307a1b0c6231cb2 0x2e6460945f38be6)) (q (w 0x17ce311824f0be6 0x304c2cd8bf50329 0x93c100904d0ed7 0x1e9e72c836306c2) (w 0xd841278d111731 0x228a416ce590c46 0xd843d3882d182a 0x3caa3d3ce5906c6))) (q (q (w 0x17cc3d3889b0ed6 0x39641b1824f06c2 0xd861278e590eb6 0x304c1278feb1731) (w 0x378440744a18942 0x1fbc440888310fe 0x222a2f9c329006a 0x23ac40088a3144e)) (q (w 0x222469989128eb7 0x28d41f8476b8b82 0xe6c4ed894f0e26 0x188c77a87ff1142) (w 0xc3474984a106c2 0x188c5a5430d8ed6 0x128671b88e286c3 0xc3618683611cb1)))))) (q (q (q (q (q (w 0x18da1b0c6110d0d 0x6dc24c8449014a 0x32746ab89fd01aa 0x1a3c238800d07ee) (w 0x163400486150c46 0x38bc2cd804301ca 0x131c00644719732 0x18bc68882df154a)) (q (w 0x38bc2388a690c6a 0x25946a88b9903b6 0x11c675b8c2301ca 0x1dae16f80790171) (w 0x11243d3c09f016d 0x1bfc5de85f708a2 0xb9c50683fb1afe 0xf341b18009000a))) (q (q (w 0xdac1b8800c8893 0x3544e88451951e 0x373c03f80e5036e 0xd8c1e68e590892) (w 0x16642c6859b08e2 0x1ff2224c00903b6 0x11c6479881f03c6 0xb9c20b804316a9)) (q (w 0xf6c80b87ee8bef 0xd8c40281130fee 0x1fdc07384508fef 0x2042fb85850ff2) (w 0x27aa3fbc0090abe 0x405c2f9482d85ce 0x1144089815707b6 0x39c2c288e311f6)))) (q (q (q (w 0x3a0c3fb85f703c6 0x20b404084710abe 0x396400481db1d3a 0x3a141ee806d06c6) (w 0x14244f047f78892 0x44c0ab83db0be6 0x1614228881901ee 0x1fa475385f701ce)) (q (w 0x2043fb8fdd1036 0x1b472c8471105a 0x3a1474e83dd06c6 0x157c0ed80090892) (w 0x24b401d815a81cf 0xdac1b8800a8893 0x56c1e38f1488a3 0x1124390845107fa))) (q (q (w 0x235a26fc4d709be 0x137c20b85f70086 0x11c4073881b1d4e 0x76c74e882d05ce) (w 0x137e74283631cb2 0x2c145c28b02b5 0x6cc1e386a90c62 0x6ce22883fd0d1e)) (q (w 0x161642281e30e4d 0x17dc7368029016d 0x6cc04085850076 0x20b472c84df1d06) (w 0x3a74238836305ce 0x20607381db1d0a 0xfec1fe892d0ead 0x7b4007447185ce))))) (q (q (q (q (w 0xb8c1fe44df908a 0x3b426f892d000e 0x664238807f036e 0x166c2c680e703b6) (w 0x396404083db079a 0x112c5d3419986c6 0x2a3c097894102b6 0x105c171800b01da)) (q (w 0x66400184510366 0x16342cc80e703b6 0xd8c72c80810b36 0x1bfc489419987ba) (w 0x166c2cc841708e3 0x2046e782e707f6 0x3ada0ccc1990b0b 0x1c478f85f7812a))) (q (q (w 0x39c0ed8cb5016e 0x259461180430102 0x2f3c64e88c88d1f 0x56c6f384c68e4f) (w 0xb9469680ed0e4e 0x1dac2c681ef0d1e 0x2044b28c230086 0x474422468f83b6)) (q (w 0x6c403881530e4f 0x4747318ee48fef 0xf3c0768d57036e 0x32d471082e50d16) (w 0x10c3b5858d0fee 0x259434781db1846 0x16642cd80e7082e 0xe3a3fbc1990102)))) (q (q (q (w 0x366c263812f0c5a 0xb9434583811aae 0x204021876b01ce 0xa4422438183b6) (w 0x2dc0d8807102a6 0x76c3fb8381196a 0x25943478c230086 0x16642cd80e7082e)) (q (w 0x23da1c0c1990102 0x105c3478381179e 0x2042cd85990332 0xe0664e88148333) (w 0x16642cd84170b1a 0x27a1c7c1990102 0x6c40388bab056e 0x131a15bc0b9016e))) (q (q (w 0xadc6a58d9b1c12 0x25946118043071e 0x66420b80e703b6 0xade04085990b36) (w 0xfc2258ba7025d 0x3b41b58d9b151e 0xfe1ee84171b02 0x6cc1fe892d0e41)) (q (w 0x6cc1c0803e8367 0xd8c1e685851cb2 0x76c0cc8417056e 0x166c2c6859901ce) (w 0xf344e8403f8102 0x20401f88f31e5e 0x2062238ce0807f 0x70c2cb803f11f1))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc80b880481cf 0x27843eb41998ff2 0x13fc0cc81dd0f9a 0x2bbc0ed82251946) (w 0x3a0c1ee806d0cde 0x70c7b783db02ae 0x70c74185810abe 0x1f740ee87fc8333)) (q (w 0x6cc6ca81988367 0x70c0ed8e830b26 0x6640f480e68333 0x6642cb803f0fc6) (w 0xf7c82640e78386 0xf7c01f41998f8a 0x6ce07386e30b2e 0x16f445085ef0bb9))) (q (q (w 0x95444f8d83082e 0xd1c7ff8a7b0266 0xbc41948a43066e 0x30dc1008d8683bb) (w 0x23d45f988c0856f 0x238c20b8e7b0b7a 0xadc2858d7711e6 0x1bec37b873d0eee)) (q (w 0x55c194904b03ba 0xade1f280e083bb 0x166c0cc81ad03ba 0x308c07385990b1a) (w 0x308a0ccc5970366 0x165c0cc81b307c6 0x7fc81288948333 0x308c826889f1136)))) (q (q (q (w 0x6642cd85990b2e 0x23cc81288c0835b 0x41340d68f2b0402 0x166c0cc81b31846) (w 0x40320ccc5970b32 0x346c44d41ad8402 0x22520d6d04d035a 0x1eac7c88447006e)) (q (w 0x1fc43e78fdf03e2 0x6ce0cc81ad1ede 0x232c0eec9771191 0x341402e81d883ff) (w 0x7fa02ecf550162 0x1134194805d012e 0x1762dc86611dce 0x7fe3ee81f30ff9))) (q (q (w 0xa4c218844f00b9 0x6b47b781db0b72 0x3dbc15b81ff1e92 0x7fc4d38f910a32) (w 0x6b42c981b31e92 0x278202ec1991ede 0x58c07f8ca90266 0x6ce1ef805c8267)) (q (w 0x55c1ed8133101d 0x1f1440c87e91b2a 0x16042c981b3103e 0x664073855f03b6) (w 0x4ce02e83dd00da 0xf7c0d9cea71035 0x17407381990266 0x399c1ef8e9c81cf))))) (q (q (q (q (w 0x37440fb8e748267 0x260c26141999a5a 0x76c0cc824b03ff 0xf7c099858f01ce) (w 0x66412889a48333 0x6660ed80e70266 0x76c0cc824f03fd 0x666099858f01ce)) (q (w 0x269c02781df0f6d 0x103c63d41ff9fca 0x164c0cc8e1303fe 0x55a099c0e70266) (w 0xf6c41890171dfe 0x944127898f11ce 0x16042af8045130e 0x3f7c1ee806d03b6))) (q (q (w 0x39c4a68fe503c2 0x4cc073894d009e 0x1b62548b56808b 0x66640181e311f1) (w 0x20920ffc259066d 0x11401f824b8332 0x22840fd87fe808b 0x7dc402424f91ea)) (q (w 0x40d470042518f7e 0xe3e3388a608703 0xbea207c4cf096d 0x191c3f54431862e) (w 0x23345398ff4889b 0x3fc52144c3917e 0x163e1b788308b0b 0x16666488a1f1cf5)))) (q (q (q (w 0x12da338cdb72031 0x3cb441a468f89a2 0x223466c88028dc7 0x257414a8e328ed7) (w 0x1ede446880310e6 0x2d8a3eecd791181 0x2ae447d47eb8952 0x1ff61a483ee8fef)) (q (w 0x10b65bf842d154d 0x207e7c38a8d1151 0x2422416c98b0ff9 0x21fe4c3886d9a76) (w 0x20c07b8fbd03a5 0x227e78f8844912f 0x12fa46bc9650122 0x1c8403381d31a06))) (q (q (w 0x268a0e9c02901b2 0xa40e9872100ce 0x401a0e9c0d91042 0x239e39081170192) (w 0x19aa479cb3d097d 0x1794484c4eb1376 0x32463988271f86 0x3dc7d9812b11ce)) (q (w 0xf7440880d90946 0x1262473c821102e 0x45c801846703a6 0x74c24d411791ce) (w 0x125208bc11709ea 0x74e4368a9112ae 0x1c8a3a1c16d0e85 0x2a0a473c91308d2)))))) (q (q (q (q (q (w 0x12544738c790676 0xcee06c84f11966 0xcea3a1c743125d 0x12542788cb30df2) (w 0x31e4473433b9f56 0x13c465984950676 0x292c489433b81b2 0xcec06c812b0052)) (q (w 0x4ac08d87228257 0xcec06c84bf01b2 0x178c52585be8237 0x178c11d84bf0052) (w 0xbc19d80d90236 0x364c46b849c805f 0xc1ee84670292 0x390a08dc4bf03b6))) (q (q (w 0x228c44588010736 0x36419d84be8257 0x23dc28489428df3 0x127448e85b10106) (w 0x299426784d1184a 0x46c25180f70976 0x3fec23381171f66 0x36401786f911e6)) (q (w 0x18c681411b8676 0x1be4233811b1496 0xbe06c833b005e 0x119c07b8b790391) (w 0x46c78781488237 0x13bc39f86d510da 0x3fec25d840d09a2 0x45c25180f711e6)))) (q (q (q (w 0xbc27a80d90832 0x46e1098fa6822f 0x229219dc2210b65 0x29e41f846f983de) (w 0x36408b84be91e7 0x12fa08bc02f09ea 0x243606c802f09ea 0x8ec1f08ebf0ead)) (q (w 0xbc0188117121a 0x3e7c3dd402f81b2 0x3be449240319046 0x207c7c38878822f) (w 0x243612d812e903f 0x2a22017c02f01b2 0x6e2497c41109a2 0x7a43e64957842a))) (q (q (w 0x7a43eb4987901e 0x18424b498b9032 0x21b40488c3908ba 0xa47d18722892f) (w 0x126c01784f101b2 0x16e2278c02f09ea 0x13d42e8498f8446 0xf94017c02f09e2)) (q (w 0xbc0928ce689e3 0x96c09644f589e2 0x239a096c4f101b2 0x49406c85bf09ea) (w 0x400a096c02f025a 0x13d609684f188ca 0x13d40928c790e45 0x4b423284690972))))) (q (q (q (q (w 0x13c2096c02f01b2 0x12e6017812d0232 0xbc0968119097d 0x3643ab44bf81b2) (w 0x12e408a84bf08ce 0x1262096c02f025a 0xbe096802f03ae 0x2d1c2e08a4d1225)) (q (w 0x2d1c48a412d8932 0xf74001812f005e 0x4bc017812c8973 0x2b52096c3dd0006) (w 0x18a4228800b0516 0x6dc4ab83c50792 0x12e4548841701de 0x11a4035845d00c2))) (q (q (w 0x4bc0948215025a 0x18643683dd0006 0x184279851d03a5 0xf740018129025e) (w 0x1b7a096c8cb00c3 0x16346cc41d390da 0x21b4633428b8602 0x12e62fa897c88bb)) (q (w 0x231a25fc2e30c6d 0x6da278c4bf0bda 0x17e403b8a9f0bae 0x2aec29489410a4e) (w 0xc5c8862d1b36 0x702279c86d01da 0x366c4a08ca700ee 0x21b407680030092)))) (q (q (q (w 0x13dc14584bc80ef 0x149c614815b0896 0x25f403b840b081a 0xb7400580ed09e6) (w 0xf7476a83db05ce 0x1de43681d3042a 0x1ac03481931191 0x4f42288075036e)) (q (w 0x4b427881d300ee 0x4bc094821500c2 0x18643683dd0006 0x1a6030811d1075) (w 0x24b431a86191191 0x21b41ee8069025e 0x3394480407587f2 0x1c6d285cd025e))) (q (q (w 0x1de436836b07ba 0x45a094c11d0485 0x4b6333866b0c8e 0x1d403b81291219) (w 0x3a3a03ac06107ba 0x130c431407790da 0x41047a141298fa6 0x185c242878d0c16)) (q (w 0xdd45c6428b90da 0x36f41e4807d07fa 0x185c20890411e86 0xf7c0df444b90da) (w 0x118c3128901078a 0x112c70e860b0912 0xa2c30b84111956 0xf6c30b840b1532))))))) (q (q (q (q (q (q (w 0x116c462428b90da 0x31b46de85cd0c0e 0x418a225c86d0c2e 0xa6c1218075179a) (w 0xafc0688b8d209e 0x1f43c683fd07be 0x104422582dd0792 0x185c1458c6d07b6)) (q (w 0x182424481be80fb 0xa6e30b829d1c3a 0xf7c14d805f19f5 0x17e1e2824d0c2e) (w 0x31945d381290069 0xf6c02f807c8253 0x4a6208812880bf 0x4a42ea8bf10c0d))) (q (q (w 0xf741b5831d036e 0x28da14dc3c5049a 0xc004806101da 0x18242ea829d0252) (w 0x121414d83df1e46 0x17c2cd858b091a 0x93431a82e70c5e 0x31b41ed83dd00fa)) (q (w 0x410a02fc6170516 0x1044145805f06c6 0x1f6436841680bf 0x269a094c86d1349) (w 0x21b44a0428b90da 0xafe43689c28537 0x2bb218ec86d0a31 0x21b4550441790da)))) (q (q (q (w 0x118e4368ada8897 0x2a006c86d0019 0x21b4003400b90da 0x12364368bfa800f) (w 0x146a261c86d16f5 0x21b463444f190da 0x13d64368bde89e7 0x14aa28cc86d17e9)) (q (w 0x21b411c451b90da 0x14ae4368b988473 0x2c422e8c86d1789 0x21b44d445d790da) (w 0x182e4368c5a8bf3 0x1ba2312c86d1b5d 0x21b41b9462990da 0xdfe436837e86e7))) (q (q (w 0x36f236bc86d0dad 0x21b474546df90da 0x1e364368c408dd3 0x3d02473c86d14fd) (w 0x21b479f490d90da 0x255e4368aa89283 0x16424d2c86d1b41 0x21b4710459190da)) (q (w 0x10be436842e934f 0x2d124d4c86d1681 0x21b46ca49bb90da 0x16643680589387) (w 0x2a3a495c86d1255 0x21b443249d190da 0x27864368da490cb 0x27ea33ac86d0ce9))))) (q (q (q (q (w 0x21b449649e390da 0x33e43680ce925b 0x329a4f5c86d1c69 0x21b468549fb90da) (w 0x28264368fba93fb 0x2342505c86d1941 0x21b47a948d190da 0xc464368310941b)) (q (w 0x287250fc86d1fc1 0x21b46074a1d90da 0x28d64368a9c944f 0x1ca526c86d1c21) (w 0x21b4690407390da 0x29964368dca94c3 0x404253fc86d1865 0x21b41144a8390da))) (q (q (w 0x2a264368f8e8453 0x4092149c86d0525 0x21b46864a8d90da 0x2a464368c7a951f) (w 0x326254cc86d1e25 0x21b40fc4a9d90da 0x12ae43684aa83f3 0x3e020a1c86d0285)) (q (w 0x21b45e94aa190da 0x2aee4368f6c9553 0x1142224c86d0891 0x21b4362445190da) (w 0x11c4948ae88d8b 0x4e2436c1e10216 0x2b5623d81352026 0x15a620184050ad1)))) (q (q (q (w 0x268c31a84870535 0x2554456448792aa 0x2bb6278895495b7 0x375c3e84b1198c6) (w 0x22c431e89bb0cfe 0x159438d87770fe6 0x324c39f87390ada 0x10041ff810b0d86)) (q (w 0xfca59ec403080a 0x6ea5a0c347058e 0xfea5a2c4f502fa 0x2d1e1a483f305a2) (w 0x297e201840514bd 0x2d5e20184012039 0x73c53f810b15b5 0xe2c14782cb1c2e))) (q (q (w 0x1df435786d505e2 0x1d1c5ab88af1156 0x2b6e45a8a5f0ef6 0x15643f98c5109e9) (w 0x119456d815d02be 0x1d1c4558b57115e 0x2b6e45a8a5f0ef6 0x2dbc3f981e31161)) (q (w 0x107c45684f512ae 0x156404184951346 0x100c1ff84651ad6 0x3c047ea4b79916a) (w 0x22b4388810b0852 0x5740c78c53031a 0x100c1ff88ab16f2 0x63e56d887b116a)))))) (q (q (q (q (q (w 0x1f425bcc0830935 0x79444988b11e62 0x224a551caa303da 0x27045de88bb167a) (w 0x1c443c7800d0bda 0x1eb47868ddd1c06 0x2de40e681db1546 0x157c56d887b116a)) (q (w 0x1cfc36a83ff1926 0x277c2a481610fe6 0x13940858c9b0e72 0x63c45784030802) (w 0x1e3c730800c967b 0x1eb47868ddd0e22 0x2a8e2af81db1546 0xfc43e8839518fd))) (q (q (w 0xf6c07588931682 0x3c3462f871100fa 0x20c04482c70f5a 0x10a420f8aa316de) (w 0x5740b087f3167a 0x1c6c36a89df0a92 0x324c39f87390abe 0xffc272810b1936)) (q (w 0x2b6c43d84030802 0x1c460c788af116a 0x22c461185650de5 0x13cc14d831d1176) (w 0x319427f84030802 0x22b4212895507b6 0x21ec0e188b50e22 0x22ac0c788af15b6)))) (q (q (q (w 0x22bc2af8cb0831f 0x26ec5308f590fe6 0x22ea379c403041a 0x324418682c512d2) (w 0xcfc1b78a1d1126 0x17a47228c8717fe 0x1bcc45885091172 0x1b0c27f80ff0fa2)) (q (w 0x204c20183ff09d2 0x1df437e871b031e 0x297c3bd87470e7a 0x13cc6318ba28d87) (w 0x2432379c9550c2a 0x22ec2b288b10a42 0x22bc2a1855f0de6 0x22b44558c5312aa))) (q (q (w 0x22d420184010d86 0x1b0e52f877b0e8e 0x1854279905d1745 0x1ce43bb85691176) (w 0x100c1ff84ff09d2 0x21ea388c8ad1172 0x63c40986c307c6 0x18340ae8a9a831f)) (q (w 0x63e0c788b28d87 0x172a3d6c52112a9 0x22da2e5c40307fe 0xf94409418f831e) (w 0x297e54785b0921b 0x218254dd00b1705 0x22da551c18f07ca 0x22e43e883691c8a))))) (q (q (q (q (w 0x13a42e584ff0a16 0x218420183ff115a 0xe6c4a945cb831e 0x26d467a85ca8fa3) (w 0x2d5c7f787450106 0x204c0f784030802 0x21841ee88931546 0x254e45988b1031e)) (q (w 0x57456dcc510f19 0x274c7d881cb0fe6 0x314c2e5873f0daa 0x7bc4a988af08ca) (w 0xf744498aa31026 0x22cc458818f10c2 0x105c2ab45cb90f6 0x172c455441788be))) (q (q (w 0x22d40c7886107c2 0x165c02387f28b97 0x15a42d886631176 0x1c6c3bc84ff0c7a) (w 0x5b43a487450ed2 0x101420083ff16ae 0x21841ee88930806 0x16c2023c5cb031e)) (q (w 0x2afc388841f12ae 0x24321ffc5cb1416 0x13941ff88af008e 0xf8443d8a0b1172) (w 0x11e0c788610b96 0x63e6af89411345 0x22d44558047115a 0x11e45985cb116e)))) (q (q (q (w 0xffe20f845b00f9 0xfba189c5ef0625 0x72a200c1c91252 0x192c2e34403926a) (w 0x1f2202c66b0cd2 0x12d411c44e58caa 0x49409089a08473 0x156406281908ad3)) (q (w 0x171e04d8cc08323 0x20422e5c4b118a9 0x1e8c3e787ab03ca 0x3fe44c286808c97) (w 0x48c26546638aca 0x23f422e87c08247 0x20a477781e903ca 0x1de60f9877e8e23))) (q (q (w 0x22323d1c1fd1421 0x229443989211ec2 0x159457d47f39246 0x2092409c89b1132) (w 0x33d401a486187c6 0xfcc38986eb1baa 0x21ee04182cd058e 0x1094449cc650535)) (q (w 0x1f8c01a8ecd1157 0x21cc07b80fb0216 0x7344c989f8915b 0x246c43d88ad115f) (w 0x24541f48f3510e6 0x81e1038c8c90f7 0x22b63f181e710c1 0x103425784d9163d)))))))) (q (q (q (q (q (q (q (w 0x2da45c3440d9822 0x22ce2bb8f269163 0x2efa458c8b11419 0x109464048b599f2) (w 0x3e241438154916f 0xa1e0728523042e 0x20948028e3b0d95 0x120c2e446cb9246)) (q (w 0x2144365819f1992 0x1b344e486c71c76 0x200c4918ad304da 0x72c4938713195a) (w 0x1b2c15383e9104a 0x72c4938713195a 0x1db2136c82507d2 0x11e402a82ab0d42))) (q (q (w 0x67c34380c7002e 0x27240e48b850a8e 0x1c5449387410d8e 0x5e023856d0e26) (w 0xb1c063c2cb148d 0x20940ae8e431f62 0x6344ae8803111a 0x5f40c388a5200a)) (q (w 0x23e411487bc833f 0xaae74f8b26854f 0x21cc46e82f10216 0x67c46583dd0996) (w 0x61c41280d502ba 0x63648a818d111a 0x3bc40f181df054d 0x6340cfc803104a)))) (q (q (q (w 0x179a0c6c18702fa 0xf6c45242a78ece 0x229223cc82503de 0x1abc5ec448387be) (w 0x248c3be8609074e 0xafc32188031502 0x2c8c2de878d00fa 0x128c44680091d7e)) (q (w 0x268c0c6854b0966 0x246c703846514ea 0xe9e44682f1031a 0x1404e8d6b1235) (w 0x2afa265c3e30012 0x128c48d8d6b0466 0x3864231833a8467 0x67c45688f90b06))) (q (q (w 0xf8c412823308f2 0x34c0c683db114a 0xf8443984b511ba 0xe9c48a42338996) (w 0x27411983e510e6 0x24002891b1ad6 0x3afc1d385c088f3 0x9b21d3c2330012)) (q (w 0x1e34452819f1a3e 0x21cc2fc841f07ba 0x20c04b85c10abe 0x3afc70383a7157e) (w 0x11e448d84651ad6 0x63400484b30466 0x67c53a891a833f 0x67e465818d831a))))) (q (q (q (q (w 0x155c83184b300f9 0x26743e8423389ea 0x1bd43bf426d9d32 0x23e40b187b6874f) (w 0xdf4102820d1006 0x10c46ec851882c7 0x11e607280df02aa 0x16dc2dc85330b21)) (q (w 0x14ce67f8a9e8997 0x39ec0b185bd03b2 0x246c48a83e3111a 0x23b400480050952) (w 0x21cc08783df033e 0x7620b1c79d11ba 0x11e2105c20b012e 0xcfc79a81bb0d1e))) (q (q (w 0x80c1f88a11072a 0x200c07284cb11f2 0x22340b1871319ba 0x29e43de819f07c6) (w 0x43c1ef88a50416 0xd041d5849e88f3 0x23cc16c85ab0b5a 0x2144389874f1422)) (q (w 0x58c02387bd120e 0x83440188f912b2 0x82c23c81db040a 0x43c1ef88a5033e) (w 0x58e46588dd10e6 0xeae0878ecd1229 0x8140dc848f0d21 0x248c2af895901ca)))) (q (q (q (w 0x19a47fc85ab0c8a 0x1c5c38c89370eaa 0x248479a82031422 0x148c14d852911f2) (w 0x82c3de83ab09fe 0x67c47681631196 0xf9408783df114a 0x248c49588f882c7)) (q (w 0x67c476856d12b2 0xeae0b181751006 0x23b417884a91f25 0x245223cc88d033e) (w 0x11e424fc8dd18fa 0x83446581291246 0x5d44018005030a 0xeac1f2887302c6))) (q (q (w 0xeae24f81628253 0x23b41ef84a90f6d 0x140c2815d033e 0xf940b183ab02ea) (w 0x4a6465812911f2 0xbc439f8347106d 0xf7c4468b63114a 0xf941f188732052)) (q (w 0x237425481290fc6 0x322a0b1c19f11da 0x6161788347160a 0x16e444688a509fe) (w 0x21cc10483e307be 0x11e61a387a28757 0x23b41f290290755 0x23e409487e3033e)))))) (q (q (q (q (q (w 0xffa0b1c8dd02c6 0x232c0ce80371686 0xeae10789151236 0x327c75c83e30ed5) (w 0x12a409483ab11f2 0x58c0cf88ed11ba 0x120c1a383a68757 0x3d7443987bd03e2)) (q (w 0x4a43f183e52052 0x58c1d5880311ba 0x339c2518ba082c7 0x22921d5c91515e6) (w 0x1ef41ef871b08f2 0x24541d58a0f0efa 0x232c1f1888d05e2 0x58c09083e510e6))) (q (q (w 0x4a609487e3000a 0x2d20b1c3470ef1 0xeae02c80b70956 0x20944768ccd1119) (w 0x22940cf812907ff 0x100a241c3e107ba 0x127e4128a7911aa 0x1404e8cf51195)) (q (w 0x12ae48a80090252 0x11dc27585050a1d 0x1b3c7b28743136a 0x241c2548e0b01fa) (w 0x1f8c446882511da 0x11742554477808e 0x4a40cf847711ba 0xf841ee819b0b4a)))) (q (q (q (w 0x120c49189d70906 0x1f8c36b8c2e88ef 0x4a4412847703ce 0x1cc223bc3dd114a) (w 0x73c7ec8087010a 0x42c47688510d72 0xee479a8668810b 0x5ec7df81bb0cbe)) (q (w 0x1b544ef8781010a 0x345c39f87390e6e 0x248423985950952 0x148c29a846311ba) (w 0x67c47680bb09fe 0x11dc4398129104a 0x1b5c3de821701ca 0x2482042c2170b72))) (q (q (w 0x2f54024408786e6 0x16da024cf89050e 0x21a143c5b9134a 0x21cc2cb8923089a) (w 0x12a404287e308ee 0x67c476828711ba 0x2e6c3de40878b6e 0x87445283470436)) (q (w 0x21433780870fc6 0x4a4412847710e6 0x21e12a8e30810b 0x23b47f88e231915) (w 0x1b3c4da86cd13be 0x67c0428e3d0392 0x232a143c129104a 0x245448d8477831e))))) (q (q (q (q (w 0x2372143c28711ba 0x16e427f852300da 0x1ef443f89230ada 0xa1c0ed8ef103be) (w 0x21471e880311da 0xa1e0cf8129104a 0x148c4658c791229 0x42c46e80090cde)) (q (w 0x140948825050e 0x248c80283fe850f 0x67c09483dd114a 0x214143887307c2) (w 0x1f8c43f88d487ff 0x20945ad87a501fa 0x12a41ee88a5200a 0x40144ae86888907))) (q (q (w 0xa1c43983dd114a 0x1ef40cf80851c7a 0x209407e87e310fe 0x21cc1f083ff0252) (w 0x1b2464544ab850e 0x12ac0e486cf136a 0x38f447684830abe 0x2294802819f104a)) (q (w 0x214143887307ba 0x244a042c3ff0252 0x2a742df88c9116e 0x23741ff8521063a) (w 0x239c4654483810a 0x2374004826f0b26 0xffc1438873010a 0x3332042c4830b62)))) (q (q (q (w 0x11c35043ff83de 0x12ae02386a28907 0x1022265c0470af1 0x11c38e4409808e) (w 0x143e02389ce8a0b 0x1a62290c0470e51 0x11c34e4547808e 0x15e60238cce8a97)) (q (w 0x3312347c04718dd 0x11c5b64691808e 0x1a760238df28d33 0x2f2350c0471bed) (w 0x11c19c40bd808e 0xd2e023834a8673 0x15d2196c0470659 0x11c0b94575808e))) (q (q (w 0x6023800082e7 0x13120b8c04702e1 0x11c0a644c5808e 0xde60238378829b) (w 0x393a152c0470549 0x11c56a46a3808e 0x22940f78860808f 0xdf47fd46c791f2)) (q (w 0xc7e18f838e8d97 0x33ba1c7c1c31d05 0x2403046f58386 0x6ce1c781b280c3) (w 0x5221c7c5a520b1 0x31dc4aa41498386 0x1ca61638a468e3b 0x20a23a1cfcd12c9))))))) (q (q (q (w 0x1dae45487c10d12 0x22344018dfb0f79 0x26dc593476d914a 0x2adc7d247798216) (w 0x2bfc0aa47a38aa6 0x1ede26784d50a76 0x228c4458f611239 0x3b123e8c91f10e2)) (q (w 0x208c40082f11df6 0x218648f88711116 0x268c2e088df1225 0x119c0048d0308ce) (w 0x244a233c467150e 0x381c76f48ad989a 0x314233823b08ce 0x22e62a3850e916f))) (q (q (w 0xbce199864905e6 0x1f9a336c2e70cd9 0x22ee0ed87111dfe 0x1f0403d81db0169) (w 0x336c41488fd03da 0x22a4173892291bb 0x53c2a684f891bf 0x289c06883fd036e)) (q (w 0x25402089a101ca 0x76c46f88dd0172 0x336c0f788a900f6 0x7b43e081e90fce) (w 0x233c41488bb11fa 0x1f421189a09177 0x46ec0ef01a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222846737750257574251306500102),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,53337808857393428150824410414122745871),(15,14564114486),(16,130868802688602808906743815),(17,1121523315909451977),(18,8892371093802672767158),(21,1040455773166624950),(23,14161666199),(24,10552591539345750753302),(26,14362787926),(27,113812742332561),(30,136904768463029),(31,9335137991967364071457),(34,1139532212364083233),(35,25577393817150391245278141298661327990851740188678),(36,37388918914287727404696021911299293318),(39,1013431425616298014),(44,1013423727491358865),(46,1139532214645751841),(47,72846451574386283672502429),(48,869281600038428811),(50,100065826226209),(52,532376483693578539124063920274),(54,3394610785512998518806),(55,113813211979915),(57,8301967166263362986119),(58,4888538615254234703797827417596050),(59,1085496717980836020),(62,14228750536),(64,127008157278374),(66,16107970707),(67,128658363179047),(83,1139542659805175976),(87,6715303973296984735777),(89,6973661979718022447240),(94,309515236545769524621889232925),(95,708186330525489717430808944659),(97,1058470170803519626),(98,120960977551507),(99,19647258443765337676791823),(100,136903090692231),(101,2028471242300489109506482273075206),(102,111838700131437836789006420),(103,1121523864255864985),(104,8117414157133615882380),(107,98416425255046),(112,12214255649),(115,139103053217825),(116,66497856869814173953056908),(121,4462655047742924050855373231497355),(122,9335137989766931775669),(124,47455983803686217311174796),(139,9298276029016866521177),(141,66496713050082214595928203),(143,972895730301067417),(145,8523382168583600005267),(147,968374535333167168),(148,16107430035),(149,86749061498369532861087770),(150,931007081019835672894481694776),(153,1139532212229767201),(155,27506309415035391927640086),(157,123709554925713),(159,123709823656093),(160,75264635322574959376261330),(161,123709488111773),(162,9150598484287764537398),(164,932345738648887327),(166,29233222134314316329594321042099601097795785900042),(171,14362001441),(177,11806208973589176360985),(184,14942272559708702466054),(185,4237311745521495003116912528498490324432592930),(194,225331686727996967114009419798),(196,8855369487924423942278),(198,131956093870227),(199,1058472921126330575),(200,66499000662538279307149450),(201,1085496716369961130),(202,139104932995288),(204,1080987066340483103),(206,113813010768017),(207,16107921555),(208,8154168030943002083464),(211,69823436008529866393845783),(213,104878779373510317423648799),(214,1008911880117485601),(217,1008893188419813409),(223,4462669911486872350414054800588938),(233,869298643206905995),(238,139104396050638),(250,123707273224246),(252,8154420248466060157078),(255,1396146124410241031),(259,5866771763054372855950),(261,7637668203529170501777),(268,66498041368780108440174737),(271,869298093518168209),(274,123709555220625),(275,55315034689386229911437448),(276,123709756219537),(277,80273610948643),(279,1342104577746755594),(280,24830951459),(281,71032472540144030755012755),(282,91819019944070),(283,94018043199622),(284,986406526230118547),(285,124804368777350),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(293,1080987066475708449),(295,1035951072483704865),(296,9150287701274698194977),(297,2900067),(301,13892771975),(304,100066833784966),(305,792352958149339777467081490464),(307,8523413693780991590577),(310,29318849468124207614500886),(311,1080982120351064202),(316,125732122414916735919767560),(317,1121528813870399670),(319,9150666051479267893455),(322,127006882013353),(323,131956496031799),(324,66496823744058005826723980),(325,139103322218696),(326,8892371075658583056529),(329,136904298823840),(330,1562782060006268954),(333,119311441690777),(334,102266125508746),(338,47688082829932397421023843468236267546),(339,224307419086888),(341,215419400520862529296460365846),(344,130304208887976),(345,9335137998014611194000),(347,10670751777),(348,5111711971772808855189187672096916),(351,139103053766856),(352,94912114091322507130232881),(364,11806208971389213605905),(377,34348745257495273549095293139898930268573234446342),(378,1396182408629731369),(380,436943330768311068062866956005191537016864),(381,102266796671155),(382,100067639189650),(383,102266662445202),(384,102266796662930),(386,106115086336030),(387,6826056503580221866120),(390,139104395567159),(391,14020088496554242416693),(392,1013431426086076558),(393,616563963000100890667562369176),(396,69521277971243006419009567),(398,123709622509772),(399,16443449529),(406,14351832620417824284678),(412,1823976542863245327),(413,1013430876934185105),(421,14351814606019314769930),(427,60149335690997480485543961),(428,2028399433919380983149711151349784),(432,14020088496555383291949),(433,139104932995265),(434,86446239720617418101612566),(441,1121520017105748125),(444,15052993577442018517068),(445,9150449855604658192552),(447,136904298463389),(448,76472638710391065552306209),(455,83569393803297),(463,1414162722144362522),(467,19647221536770239666298902),(469,68009715026031669142495374),(474,1396146123604934675),(480,8043645194137707954209),(490,623997044324473749823011897524),(492,124528251295934270784405529),(501,118210990121095),(507,75263159357832243644145800),(509,139104396075184),(511,4612122917623384465439),(512,19647258430245742634549270),(513,19647110820264355939172366),(514,930967482795600556192342310946),(515,1121515068766748853),(516,1805998431794724936),(518,76171366576266080935329981),(519,119861331804371),(521,1117025214175879373),(522,1139531116678127770),(523,4766911016672049768654339180806282),(525,179225227747334),(531,981902930159517831),(534,76171514199764864320848078),(535,69521536658088626178605256),(536,103916332564659),(548,534848433988481306033139097735),(549,136904298930380),(550,4612231001816558919705),(552,869296444452053131),(553,103371201177208931308200006),(555,3689727161645864124426),(558,123709487816849),(561,123709622419609),(563,14698537099),(566,995415378242396298),(567,990912328639283339),(568,132506856267952),(571,1080993118689173719),(572,1441187618577653777),(575,1121528813869506649),(576,4021809071424283148322),(577,1823976541990764550),(579,8892371093253319426201),(582,9298280541963484373208),(584,65288488220254285113467015),(587,64080706283422559432220811),(591,72541378996559126928293914),(592,8265123215508995792923),(597,1841990940500246534),(598,1085496717980950733),(604,9187564034427402395801),(607,132506721984681),(609,9335174027361318961352),(610,2028471240184721180087657007497222),(611,139104060121269),(613,307039356319764441765379637276),(617,138554908500148),(621,12987070831177367224400),(623,67705232996282978609143839),(626,1121531011081502901),(632,136903762043084),(633,1139543212648243404),(634,121510733349021),(642,1824012830304206920),(647,1747451636638908488),(652,136903761952921),(653,9187564045425740357849),(656,1837523629186318408),(661,139103053611165),(662,458065623187141105205698052118),(663,1121528814138876109),(664,9150449853955188408377),(665,4766938253468238993357267419611270),(668,1396146674501820438),(669,7859263322892843270280),(672,37782510941183409924595729),(675,1751918947952836614),(677,1769933346462318598),(678,14832787611),(680,8080646800015419990166),(685,132506252083360),(692,9298127374490807648380),(698,15052993577442286829597),(700,14942272545964605792262),(701,225331384312115152915699851293),(702,69521278119894779873943584),(706,11437373171306854801433),(707,66196547657538609962229900),(711,75262495293066586417733690),(712,123709890822301),(716,29622040279825436851494950),(724,37783396371375504717447200),(733,8265006138415385100321),(735,1917155),(736,1884387),(737,136355079839911),(738,203424282624101),(739,118211392823431),(740,4021732510230617849890),(741,64987621918987124745617555),(742,124806650757288),(743,129758144356491),(744,1139531116342476954),(745,9335156015712394027224),(747,139103321989273),(748,15235342503),(751,963870386419859479),(755,197919140020264),(761,4543799557759496850596632258363447),(763,67706930159792003566592033),(764,76473081472792229632860314),(765,74962256293707713464123530),(767,4612231004015582208029),(768,1085496716437094571),(773,121510599155912),(777,118211795427475),(783,8670987640872774353051),(786,995413729243398294),(787,1080994218401956012),(788,9335137998565105172637),(789,1135039063399170220),(796,1085495068377850032),(804,1693419986251063352),(805,864778000075456545),(812,138555110105300),(813,1139547060938743981),(814,136355885252788),(815,138554572218485),(817,37783211994024354503131168),(822,1085496716571451537),(823,1013393482733314071),(824,309521583221999196218746953783),(826,9335174025161289031864),(836,2398346963154150572049),(837,1008905284121591904),(838,16443482301),(839,29319845736440270485209120),(840,15089702383366206349318),(844,490938543972614188),(845,1058466322848080019),(846,14942425704640249831496),(847,14315123789751604543522),(848,15053106169082507141192),(849,2535548817784198423395765091368994),(850,15089887040847405711394),(851,37783396411922746716946464),(852,132505983983792),(853,3481903),(854,3514655),(855,3547451),(856,1860019085455581206),(857,14499591230488700059682),(858,3318025),(860,1080983769818849307),(863,3514649),(864,3547417),(865,94909347827387610566189106),(866,1013431426891849943),(867,1080987068757663777),(868,15101296729),(869,14362001467),(873,1121530462063755417),(874,3547423),(875,123705595469969),(876,14020088509750865256508),(877,100067437764751),(878,3187043),(879,98967590625448),(880,4280040989702083723286),(881,58034195383254618657792033),(883,3383599),(884,9187564045425672904857),(885,3383607),(886,132506923385005),(887,37783396371375504717250585),(888,57123921881760154756759566),(889,76473450479741744094830799),(890,981886983817388059),(892,1080969470195015711),(894,3547447),(895,132506654941360),(897,1445688469694636058),(898,3416379),(900,1008911871862104089),(902,13872496542762679066649),(903,9150548930945954291766),(904,9298127373939239034905),(909,3547457),(910,8523377664983972364434),(911,8892109854235006476430),(912,711649014735487006),(913,126453636219014),(914,131951194357894),(915,67707778687504694805348448),(916,19647258443762039141908495),(919,8265123232005697019962),(920,2804242887868810346502),(921,1121523315372531878),(923,3383639),(925,29319845736440270485192726),(926,3514711),(928,3383643),(929,864777999537676319),(931,3514715),(933,13873572905823675023437),(934,1116972981198831736),(938,3514721),(939,128652659474566),(941,579421831927114445543635869728),(942,8892199940522547437706),(948,27506309415048039130251290),(949,623979814068992874561851883546),(950,594269254159215470281847201806),(951,37781108803955435071840278),(952,11585118278274758623261),(953,11179118752074287013902),(954,3121523),(955,3416435),(956,26297162157928485549760538),(959,11806208973589243494429),(961,292766963208470545),(962,1135037413930401964),(963,35062206468091818094813210),(966,986399382491603098),(967,8117409665079062012051),(969,864792845160382608),(970,1950094376806252576),(972,1121523314298642585),(974,3383667),(977,623997044324473765218188181706),(978,27808651527870649867649038),(979,510084494825309468994162458758),(982,1121523315909517519),(984,76169927532049603195273368),(987,527426234951974958342899630214),(993,1008889883777048600),(996,810742502202212376),(1000,792357796619918106011788296224),(1002,27506309415035393538449430),(1006,1008923978100834393),(1013,12618009845614806229017),(1017,792357796619945127609552519200),(1019,9298276029017134923869),(1022,11806461178467179749408),(1029,856712541380771803414999334943),(1033,4543799551108154024646519560601626),(1039,1135012671697158205),(1046,299610809352780439751368302624),(1048,837768498281513018),(1050,864771402066083904),(1051,1950089428668399638),(1053,113259496685702),(1054,26599578080275080573018134),(1055,37781108803954885181751310),(1057,981864992377716826),(1058,1008886590141939808),(1059,37783396371375504784556064),(1061,86441553801710807428620317),(1063,8634116677871190270156),(1065,139103657795805),(1067,1135039612953886861),(1069,1135006073687965820),(1072,623992508823287651779902308384),(1074,1139547611097555148),(1078,26296534919090934823247901),(1085,74962256185607572202717215),(1087,139103321661585),(1091,37783396384898949862441016),(1097,8670947113974021800089),(1099,157240565883023),(1103,67706930159792552986853409),(1109,8671010165468853559449),(1110,1035952173807689914),(1111,19647110851789553330733070),(1112,9335137998015014060238),(1113,37783396411920545747304477),(1114,1040449724912812182),(1115,8670960626971927199878),(1116,247613398103517339262421909510),(1117,623986767126512666301973889057),(1118,37781330205429911982964758),(1122,113261778665640),(1128,9187564045424532250829),(1129,1139539913509404845),(1130,131951999713295),(1131,554659706595276793534137548833),(1132,123709487783969),(1134,41875043107761994243353183753736372348),(1136,120960977133715),(1145,11806997150253881720864),(1152,126455918198952),(1154,128654941454504),(1156,36573843362474465589395478),(1160,9298276004824792498293),(1171,3383583),(1173,139103321710745),(1174,869296444452053127),(1175,527426233476221922196874985610),(1176,770202407363797126),(1177,614089290961820442122248790080),(1179,3449209),(1180,3088705),(1181,65289410557456870878118033),(1182,72846488039983529633185824),(1183,8264979067335235330075),(1185,26599578134303431016497166),(1186,36574286124867380446691360),(1187,1035947773545144347),(1188,2892063),(1189,3088695),(1190,123708548259985),(1191,3383611),(1192,1058466873409683663),(1194,127008090284239),(1195,123709890977992),(1197,86441553801713007995387935),(1198,1080969476168712253),(1199,13892116495),(1200,36574286124867380379582496),(1201,10551947470165694996494),(1202,1008911880251637793),(1203,11437526296992653131814),(1204,11806479192865622130736),(1205,10551974489564368805902),(1206,139104596893867),(1207,2629947),(1208,123709756252305),(1209,725165861937872960),(1210,8154325639884241059904),(1211,139104396075240),(1212,111610899939356),(1213,8117553784115227156620),(1214,1121523864993988761),(1215,19647258394216945615552526),(1216,851266649557827642),(1217,123708548317337),(1219,6862900447730471485473),(1220,7969898772231695442056),(1221,8043492068447883051041),(1222,309514329630138468605683433504),(1223,123709555220633),(1224,3449143),(1226,309520072249192106574746091552),(1227,37783396384886302861164573),(1228,62569475050789542951002254),(1229,9187491964187235811361),(1231,37783211917454912755327005),(1232,1134987379708313724),(1233,127008023109834),(1234,1013431426757615773),(1235,76472712258655138790621324),(1236,9335137998014946975950),(1237,29319845722916825407553568),(1238,2629943),(1239,1445686270402805782),(1240,26297162157928486757777430),(1241,1292563883072208918),(1242,3449175),(1244,26599578080272879938953242),(1245,15100780697),(1246,1292565532406898710),(1247,16624574865262352122691598),(1248,139104396075177),(1249,123709488201888),(1250,1396148323769171990),(1251,9150593984536427307062),(1252,3416445),(1253,9150593972441799458873),(1254,2434136759790973803798492227059736),(1256,66800678634040638034854036),(1257,129207314800655),(1258,864778549428609088),(1260,18136064257745605194104854),(1261,1414163272303042586),(1262,74959267578856266007511130),(1263,3416411),(1264,98967590600871),(1265,1139539913442271385),(1266,138555177115772),(1267,118211393167502),(1268,9150404801458388541468),(1269,1121528812595151024),(1270,932353985121222790),(1271,8596975459854200217740),(1272,2398324453952106733582),(1273,126458467639379),(1274,1134992872366907451),(1275,1135035759427330109),(1276,19647110820264355939139598),(1277,1085495068377948360),(1278,623989789920897730672067838097),(1279,16174620839),(1280,968379483605401633),(1281,61661563205473305934012554),(1282,123617277192009961460531234),(1283,1135030266030686301),(1284,1121523865665241272),(1285,9187564045425673248975),(1287,1040449725315408017),(1289,3039553),(1290,1116998273120780461),(1291,1711436585998450748),(1292,37783211994006760236449824),(1293,37783211921949166198521888),(1294,9187564043223227007144),(1295,9298280541963484373192),(1296,37783396497499936803749944),(1297,72844274448711835198390328),(1298,3121463),(1299,869298643206906003),(1300,139104395698349),(1301,1135039612953886941),(1302,2398324455051618361358),(1303,37783211994004011390222378),(1304,1135043456143368222),(1305,3088755),(1306,123708481200285),(1307,455612715245090992391564951686),(1308,1117021363333701687),(1309,1666400589724663858),(1310,8265127720761850642528),(1311,571996609764109550677930729494),(1312,76170591763467142023053466),(1313,1396148323836420118),(1314,1116976274834137143),(1315,19647258443765338347929626),(1316,129207784136843),(1317,1058466322848465038),(1318,1085491219147202705),(1319,96723216208178772049264672),(1320,1139543212648317098),(1321,203426093613106),(1322,13651730155005782278194),(1323,1032518465439075042392178876442),(1324,2213875032013177929754),(1325,1139544862318485724),(1326,7084369466306188484638),(1327,9335106470618532085967),(1328,123709756276889),(1329,139104060407989),(1330,136904298946720),(1331,1589803657770450986),(1332,132506990731465),(1333,136905372786861),(1334,16175136817),(1335,9298172442926029996188),(1336,15975290227836303171598),(1337,138555109785717),(1338,1058466323049865370),(1339,1040455769877454919),(1340,131951059542065),(1341,1116998272919207993),(1342,127007486189710),(1343,1058466323519627468),(1344,130306826485965),(1345,9335169526511544525017),(1346,1058469622188712090),(1348,1040455223813529757),(1349,1058469622188785869),(1350,7933054828629254725777),(1351,9335106470618532126927),(1352,123708749914265),(1353,118211594494102),(1354,2398324453952576544793),(1355,123709823377553),(1356,626446022704158281875865084041),(1357,517287690242628605853346771535619414253600),(1359,1040455772025569414),(1360,136904298733725),(1362,614088687900872197106937569428),(1363,1135044011470029001),(1364,123709823836364),(1365,13872514559909296537625),(1366,8154442784060074016914),(1367,1135044010866049236),(1368,614088989948012807706387939480),(1369,139104059367485),(1370,9335137998015349202993),(1371,990912329109127370),(1372,9298276025712023183453),(1373,64987289796530653948436616),(1374,7637843847213575487627),(1375,129207314800838),(1376,1139547609419653289),(1377,819734300642762767),(1378,8523413693780991590568),(1379,1292586425544015904),(1380,3579078226246335963158),(1381,10551929440923711389721),(1382,27808651491856696322809878),(1383,123709823656081),(1384,16926990841650492131688462),(1385,11806479192865420607517),(1387,4888642616121620456355202832990353),(1388,136905372786864),(1389,8523382164185217736858),(1390,11806461178466844016657),(1391,16174096433),(1392,13873036977466138624049),(1393,56826413324833400894414988),(1394,1117025214578606280),(1395,29319698112917294823981078),(1396,10551803340134145040406),(1397,1040449725315334227),(1398,1121523315238363340),(1399,711654513233231905),(1400,10551947455322220896270),(1401,1040449725517127830),(1402,12765709902292852490266),(1403,932353985725317264),(1404,136905372663977),(1405,29319845736440270149648410),(1406,4280086028447740739658),(1408,1139539913509396685),(1409,1139539913509298381),(1411,26296202859679909463449626),(1412,16926990841650492131721238),(1413,1085494518957400233),(1414,55616491349509745386070151),(1415,37782916774043986778521632),(1416,1121528813870309583),(1417,68008017916567488914604166),(1418,118761685926023),(1419,13892149319),(1420,13893189767),(1421,1666395639909113906),(1422,15101296673),(1424,7084369463005371957271),(1425,1058472920723611849),(1426,136904298954967),(1427,10551929453568162258970),(1428,36573363742594709521121305),(1429,542278793642921171429886263318),(1430,74961296707196870690332687),(1431,1121523315976364201),(1432,1040455772629557383),(1433,1121530463808970968),(1434,113812742398087),(1435,132506654736553),(1436,1058472370632253645),(1437,12765561280205473407007),(1439,11437373169657520209951),(1441,15101239456),(1442,66196068168295132548989075),(1443,792358098593123057195991621664),(1444,37783211921946417352228890),(1445,136905372827879),(1446,445875056015392774),(1447,123709823361169),(1448,123708816728209),(1449,72846488039968136470396960),(1450,7121235930108675588232),(1452,36573400654127492019470361),(1453,27808651527870649867649046),(1454,114860719424487787185266717),(1455,132506923172013),(1456,9298240006267967611082),(1457,12618009843415447429145),(1458,1544767111539646486),(1459,203426094669906),(1461,849303339624973870246088081440),(1463,26297162157928485549760526),(1464,931024605758134528723592339478),(1465,86749319432977109074837529),(1466,4021727996733640753158),(1467,120960977616923),(1468,13893156879),(1470,10552235715936553009183),(1472,118761685434451),(1474,12765709898993713274909),(1475,1139543212648267957),(1476,1139547061006074068),(1477,3039579),(1479,11843895192582221398072),(1480,128102769434758),(1481,29319845722916825340444701),(1482,596754805902741702082668199969),(1483,972895731106177177),(1486,128658364219558),(1487,711654512695975969),(1489,1139547061006074073),(1490,11806461196059701379097),(1492,1040451375187288265),(1494,1035951070201970721),(1495,1085494518957547718),(1496,1085494518957662409),(1497,118211392708743),(1498,7121289988699447361689),(1499,203433408626738),(1500,1121523315976626377),(1501,132506990485703),(1502,132506721984657),(1504,1135020366264541245),(1505,37783211944481459865616416),(1507,8707921659766699933834),(1508,1058466873409265803),(1509,127008761258150),(1510,1040450275608019079),(1511,1139543212648243401),(1512,990912328907784394),(1515,1135039612953878729),(1517,9335137998014946812064),(1518,1139547061341610189),(1520,1040450275608092807),(1521,1139547611097555175),(1522,1044962122311057576),(1523,1121523315238314134),(1524,1121528813870096557),(1525,132506923630797),(1526,1085496717980852429),(1527,716158662482206859),(1529,1121523315976560841),(1531,6937292252650342671580691286982687),(1532,1135044010866090200),(1534,1139539913106604205),(1535,1121523865061171353),(1536,11806479192865622130720),(1537,11806479192865622065184),(1538,1121528813870399704),(1539,1139547610493149365),(1540,1139539913106481325),(1541,1139544860908806325),(1542,139103322202328),(1544,138554908508349),(1545,1139543211641249949),(1546,1139539913106366621),(1547,1121528812863414441),(1548,1121523315305275561),(1549,9335174030110903435433),(1550,309514329630174497402702397472),(1552,616566985867709920896671506464),(1553,1008911880251703329),(1555,53199119357155448965939336),(1556,544755279439118145865691332752),(1557,15237942900590597832791),(1558,856729466342246424166632448031),(1559,1080969474289565729),(1560,1044962122311327951),(1562,1013430327044595917),(1563,103371201321342811081539606),(1566,1103511116020621519),(1567,1139531116610969805),(1569,12619041168280206852168),(1571,616564265231091863081573466134),(1572,9335169526511544582330),(1573,76170813002772444426264598),(1574,1058470171944542394),(1575,76473708761182573084483798),(1576,127007486197961),(1577,1058472920723677391),(1579,10551929453568162258958),(1580,614091105937131996633853861981),(1582,129206509101195),(1583,129206509478030),(1584,1135039612953886923),(1586,129206509478086),(1589,1117015867454570701),(1590,1085497268072095913),(1592,225329570665063748400385769478),(1593,1044962121035997319),(1594,106390084357094681826557981),(1598,1040449725315375251),(1601,1855549574715605080),(1602,1670883296013762582),(1603,1121523315305160857),(1604,94908277736063161129214002),(1605,1540281106246066198),(1607,1540281106246066246),(1608,1396148323836420134),(1609,27808651550416138681237526),(1610,3394610784962370650134),(1611,136905372278929),(1615,1080987070233772121),(1618,16926990841650492131713038),(1623,8892398125847945208020),(1627,57128644878783260614418486),(1628,1013428126947156118),(1629,1139547061341659341),(1631,981902929555538066),(1632,118211392684167),(1633,1116992771535577142),(1635,11806479223652350337056),(1637,14315123796898967068706),(1638,4612095881731566207007),(1641,29319808829428677921341469),(1642,14905419607257672720418),(1643,5903674262249538699403),(1644,29319808829438023770046493),(1645,9298167906338033598497),(1647,127007485845639),(1649,968361341193633816),(1650,1040455773166624934),(1651,8523413693780991590534),(1652,1058470171944542378),(1653,66499000662499789755531306),(1654,13651113082135461191735),(1656,1067474072664383642),(1657,8486367051905931640854),(1658,127008023109774),(1659,512567325562958454493633200154),(1660,128107534688406),(1662,65288783458239153595138196),(1664,11806479192865621934097),(1665,986405979695562898),(1667,1121528813870399654),(1668,123708816752797),(1671,1013429227599626264),(1673,129207784546474),(1674,113260302041103),(1675,12617969311018801094687),(1676,7563957791726800871560),(1678,927843788424183835),(1681,1085496717980688557),(1682,1062978719843827884),(1683,26296202859679909463449614),(1684,810742502202261534),(1685,1139547061005811892),(1686,864790096045736000),(1687,8523328107792261324935),(1688,65289410570967669760229511),(1690,9150566928848098377817),(1691,1117027412192166038),(1692,9335137998015349260457),(1694,119861197004935),(1695,8043753311868604825746),(1696,1134986279055695888),(1697,127006881923171),(1698,990912328102027403),(1699,1058466873409249419),(1700,916110691609533257084695805986),(1702,9298167939323516395550),(1703,65289410719586457463455889),(1705,1139547610761617589),(1706,136905372410025),(1707,7969808679346279465096),(1708,1139544862318485692),(1709,1139547611096924190),(1710,554655172533157426116802183201),(1713,990912328639144093),(1714,9298140884736309698590),(1715,1121523865665069209),(1716,4612231004014038630429),(1717,129207314800782),(1718,9150422813659485626426),(1719,9150404799260976144438),(1720,9298240006262598221958),(1721,574471885158684338592804446295),(1722,1116991675178483832),(1723,1117015867252736089),(1725,4612208495364367941682),(1726,7121294485151041167390),(1728,8892199937224012447774),(1730,1013430876867133593),(1732,1139543211977072800),(1734,1103500670391722134),(1735,1139539913106628796),(1737,123709756276893),(1742,9150296712871999447073),(1743,1139547061341356205),(1745,37783396384898396348194841),(1747,623996741207381471445099364500),(1748,927847086959034401),(1749,106114953126033),(1750,1139547609620979900),(1752,12618117932005862875158),(1753,86445058993852977741291542),(1754,75263934283211826116313222),(1756,1135044010865787060),(1757,1121521114201645228),(1759,1121530462130839705),(1760,136905372475561),(1761,3039519),(1762,927847086824071227),(1763,9187564043226314096808),(1764,7896044219949998620695),(1766,1035911480870166551),(1767,1008893188151312417),(1768,810742502202146832),(1770,11437373169657520111647),(1773,5111707018198229858482824394784800),(1774,8892389092256384262289),(1775,1139547609419391129),(1777,1044962122311057585),(1778,299616551934913580619228512281),(1779,139104127287360),(1780,1121509569329463449),(1782,1288047087694594065),(1783,86446830160559466014179360),(1784,12987052816778924843040),(1786,12987052816778589241376),(1788,123617129618052973334986786),(1791,203423812059234),(1793,127007485730951),(1795,1058466873409659027),(1798,129207314800775),(1799,1121530463808970936),(1801,864778000343892001),(1802,1058466322847522843),(1803,1085496716705767594),(1805,1540340480075300951),(1806,1085496717511073962),(1807,96723215973965195295293472),(1809,15100256345),(1810,9335137998015349203089),(1811,123709554942105),(1812,1418650926796947470),(1813,1013430876934512797),(1814,1139523967503401105),(1817,12765583798204147130397),(1820,9298140877039728304144),(1821,1135039057962213437),(1822,1080983767805583387),(1823,1414162721943117850),(1824,94912114086816708076716054),(1825,10588723865274370228250),(1826,1121528813870317752),(1827,8043744286519219970071),(1828,215421213946507966182341214239),(1829,240186664156269352916145717279),(1830,76472675437228434505547921),(1833,8043618185727237677083),(1834,66498483964537087903039633),(1835,74054565611136138632970388),(1836,139104865886381),(1837,76472675473257231524511897),(1838,986401578629161094),(1839,1044962121572728967),(1840,132506654679185),(1842,76473708761173775380611253),(1843,1008911880117420065),(1844,1008911879848984609),(1845,113643491624268673533354039),(1847,916150590515489564037988368414),(1848,1117005969499889721),(1849,74960116241692341310070841),(1850,810742502202245148),(1851,131953476337832),(1852,1008919579114831905),(1853,13651032017342168522807),(1854,1855551774074306620),(1855,37783396389387154447810586),(1856,1135035763588341853),(1858,1008911880251736097),(1859,8043645193034236928064),(1860,1139547611097522381),(1864,6862891410292029530143),(1866,927828395126693921),(1867,1139535513248047272),(1868,10551974491763392094230),(1869,708177872841491411418101317646),(1870,1008893188419747873),(1871,10588696840927222906902),(1872,8043600154838469697559),(1873,120410952892440),(1874,981883686357368922),(1875,711654513232846881),(1876,9335137998015349399721),(1877,1117005967486885977),(1878,9150422813660022513722),(1879,9298275991627162722397),(1880,1135020366264803421),(1881,5829855727767865974814),(1882,11585046203638290464813),(1883,1008919579114848289),(1885,616568194535689516738900566168),(1886,869295894763380881),(1888,8043649714780571410522),(1889,9335137998015013798060),(1891,86446239720610821031845910),(1892,9335169526511544303760),(1893,623996740063539188497021026335),(1895,981897980947972123),(1896,86446239810705903323439126),(1897,72846414748459278966317232),(1899,2129900615736198756450881027457048),(1900,4462669911486872350414054800654482),(1901,9150422813657874776121),(1902,1040455771018895529),(1904,1080981568514433113),(1905,7896044216647773003834),(1906,8043618172539877081231),(1907,9150598488137263218840),(1908,9298140883638609731611),(1909,8043492068451037167649),(1910,74961665921321318558793817),(1912,1080950782457741345),(1913,67706967192906584519057504),(1914,1035947771532107803),(1915,139103322202272),(1917,128652524380175),(1918,9150593972440189042721),(1919,123709487841433),(1921,1058466322847604819),(1922,1117024664017354841),(1923,9150593984536695742522),(1924,9150449851754554531870),(1925,76171182131347190535807123),(1926,129206508986507),(1928,64986551913254707258335368),(1931,56825306493165181198278796),(1932,1053965470993203233),(1933,1139531116342124698),(1934,1035933478015475745),(1936,7416311777693990502540),(1937,1062978719843885228),(1938,309521583406471141105561198624),(1940,7084401006901038776476),(1944,123709823656089),(1945,8670956116773820285063),(1946,1117024661869609017),(1947,8670879544034679152778),(1948,8892393622246237094026),(1949,435807185773817442327222927495),(1950,176479401689170),(1954,8634116679520659103951),(1955,1697889498870243350),(1956,702645114417717281),(1957,15101263905),(1958,927825094242934871),(1959,118761685377159),(1960,1414190210337841178),(1962,61661120461090940959932552),(1963,1067482319538479302),(1964,1013430876934234265),(1965,1013430876934512799),(1967,8671010166567827783815),(1968,96718677800160054364004384),(1969,12765561280206010277919),(1970,27808651527885493341773846),(1971,8265123235304366096417),(1972,1008919579114733601),(1973,1053965467771215905),(1975,864778000343957537),(1976,9298023790048297885727),(1977,1053965470993154081),(1978,1117005970171936825),(1979,1135030266232520905),(1980,8892312527214696603738),(1981,1135026966690013277),(1982,8633792379110902849670),(1983,70428083376767420421308561),(1985,15200680130468276559932),(1986,64987511238522682488291475),(1989,8043645193034236903457),(1990,96723215973969593341706272),(1993,37782326473739374294351901),(1994,1058470170803470504),(1996,510089330454341530720602865678),(1997,1558357077675171922),(1998,604187585622731814663048880192),(2000,1040451924875927757),(2002,9298280541963484332243),(2004,1008911881929359393),(2005,113812742217867),(2006,4612231004014038671389),(2007,932353986396430481),(2008,10551803340134145040398),(2010,9187564045425672847533),(2011,9187564045425672822929),(2012,132506251927705),(2017,9150296712868308394014),(2018,1139539912234213546),(2019,10588822942266880737311),(2020,299610809168213914324107051039),(2023,37783396384898398025883670),(2024,1558357077607989274),(2025,7932964730244871307328),(2026,26297162157915291007500302),(2027,26296313544650700127199261),(2028,1558295504688332826),(2029,1139547609688113333),(2030,1139543207480066078),(2033,131953878032435),(2035,1139534415279677597),(2036,123709487775768),(2038,124528251295933721028591641),(2039,27506087995559712257204238),(2040,1558296054712688666),(2041,1139534415279685789),(2042,4464634533428104454169),(2043,927847086823841823),(2044,12987070831177367224352),(2045,14362820694),(2046,132506654875817),(2047,8043645190834743615543),(2050,1080950782457028641),(2051,9150296712869919252510),(2052,123708548587673),(2055,4543710409148386094868209466605594),(2058,1711498158918041660),(2059,36573400654127493898756127),(2060,111830250545357214578073655),(2061,5903674260600472608903),(2063,8892389116999288578214),(2064,1135033560404074557),(2065,9150593953747551846433),(2067,13651612981694099316791),(2068,1080963976328306711),(2069,15705055262),(2070,15100805209),(2071,1121528814071767222),(2072,1121528814071767233),(2073,27506272462998250329464861),(2075,6862873374452841963543),(2076,15705055290),(2077,1032518460753602047669952765978),(2078,963870379506655255),(2079,29622040279825436784189454),(2082,132506990420113),(2083,8301935639966459764766),(2084,76170370343981557553037343),(2086,1008911879848075288),(2088,5111781304273764267995602778259488),(2089,9150593986729276547159),(2090,856729468851143229779579912251),(2091,8301904116411758010391),(2093,1053929184693067809),(2097,1058466873409716429),(2098,1139539913039593677),(2100,9150598470542459920441),(2101,123709756268701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f401386131341 0x13e446e893b02a6 0xa6c0ed8cdb09f6 0x9e45d8a911176) (w 0x3dc40f7813b11f9 0xa6c41480271152 0x9e45d87110fce 0x7b44548a9111f9)) (q (w 0x1f9c01387c103d6 0x9e41488bb0e22 0x2dc209dca4903b1 0x8041f941eb8692) (w 0x216c38d836d1152 0x323c19f8d550e7e 0x13643f388f11c1e 0x29ac27f851914fe))) (q (q (w 0x2b641688a0b11fa 0x136620f807d0832 0x2ccc57c865510b5 0x29ac20f807d09b2) (w 0x13647ab85da89b3 0x247c49189e51696 0x1c4618885b689b3 0xe1a106c20d14c1)) (q (w 0x1f8a45dc38500ae 0x7bc0f388f90dae 0x22944129005185e 0x1c0e38183f08daf) (w 0x1a1a46eccf51ff5 0x2343c3a51ea2 0x14409c80bf0026 0x4c2b184c48003)))) (q (q (q (w 0x4d42d585af0882 0x1bec35f87550272 0x32941998b0900a2 0x11a05fc0fb03d2) (w 0x16ac2d7801302d6 0x1d5409c81c912d6 0x3ec0f486bf0d5a 0x158c31d8afa8027)) (q (w 0x1aec2a3840902d6 0x30426680e30d6e 0x4e409a8445002a 0xbca00ac30903d2) (w 0x5ac00c8563087e 0x7244b585ab0b5e 0x1af436089270eb2 0x1c343358335002a))) (q (q (w 0x2fc00987890df6 0x4e28b81e901f6 0x56466834f0fa5 0x3834023c465116d) (w 0x3063e987e1017f 0x288c1228b451a99 0x1c4078834f1c06 0x34a45188829104e)) (q (w 0x27bc30c8caf1afa 0x38437f83fb15b2 0x2ef417386351cc2 0x20544128bad07ba) (w 0x308c6e781b31046 0xf7c071c13103b6 0x2282078c5a503d2 0x6b44528f7315ae))))) (q (q (q (q (w 0x4c40ed80f1112a 0x16940f480e30402 0x3c41ef8e6881e3 0x169409881e901c6) (w 0x1ef40f6882481c7 0x35472b865881e3 0x18406b84df064e 0xf14076836b146e)) (q (w 0x374206bcdcf03b6 0x34a209ac36b06e2 0x373c1b583f916be 0x6da179c3df1046) (w 0x1c8470b80d500fe 0x3b451b8061053a 0xbcc1fe82dd1b02 0x20546e783db03b6))) (q (q (w 0x1fe1ef8d7d1046 0x356614825b13a1 0x360414e80ed1c2e 0xe00183fd05ba) (w 0xc49683f916bd 0x373c0ed8d7d00fe 0xf7c1ed8823102a 0x30c473780348007)) (q (w 0x1e442de879d189a 0xff41ca86831af6 0x37044148a310c1e 0x17b469c8c6d06e2) (w 0x203c178800305c6 0x76c40a88231042 0x373c1ed83dd01c2 0x3ff43dc400387be)))) (q (q (q (w 0xf241e28dd080ff 0x27b463280d484b7 0x3563168d250baa 0x17f40678b1901ad) (w 0x2f944bb862f0c2e 0xb746e880ed01aa 0x373c1ee81db07fa 0x28cc33340d584b6)) (q (w 0x16f41788d410c7e 0x38e480b803481af 0x35c6268ac50f66 0xfec30c86310bca) (w 0xdd41fc81352046 0x1ea403f80d5067e 0x7b43dd87b90f5e 0xf6c6e780f10006))) (q (q (w 0xf7407085a507be 0x1fe16483848007 0xe00183df173d 0xc45282030f79) (w 0xf8c1f2853281ab 0x1bb43c9863681af 0x1aa2078c4930baa 0x28540a981bb0f26)) (q (w 0x17842f48b9106f6 0x4d61308a3701e2 0x27fc040841f0049 0x37c70b892f00fa) (w 0x92412382fb053a 0x3940ec80d7026a 0xf94007810f02ea 0x12a4642402587c6)))))) (q (q (q (q (q (w 0x1eea040c5bd1cf6 0xc4b287af18ba 0x2e2c7ec425b8b4a 0x337c01242dd9cf6) (w 0x1eec3d787b904b6 0x2594071904d03b6 0x3542d280031cce 0x226422a82dc804b)) (q (w 0x3ccc24e815702ba 0x76c04d85c703b2 0xa1459b425b90f2 0x5d407281d9026a) (w 0x3842de825b0476 0x399c4b281db157a 0x259444a8fa907c6 0x5441418b3684b7))) (q (q (w 0x3940ec813501e2 0x76c4b28e6702ea 0x275466b40f18852 0x96c21480f1106a) (w 0x25940ed88951f52 0x26409d40f19cce 0x5d406b81d8826b 0x76c2148135106a)) (q (w 0x35c66f8a9e81af 0x259407888951f52 0x317444a40d79cce 0x35c08a810f106a) (w 0x9410188a11146 0xc826896501aa 0x3c42012c0e30b4a 0x3c5c31a837b0152)))) (q (q (q (w 0x2fac03d86170bd2 0x39445a861300fa 0x3c5c21880de81ab 0x104403d8233096e) (w 0xf5206bc0e50816 0x274418d837b10ca 0x37a078cf170372 0x54c18a8233081e)) (q (w 0x28c00686ff02a2 0x35c0788079014a 0x3984072826101aa 0x1fd40ba83e5040e) (w 0x285a06ac10f07c6 0x3dd44668a43144a 0x383c5f48de881af 0x157c1ca868d01ae))) (q (q (w 0x3dc4d3887d119e 0x3e40db81b907c6 0x1fd40bb807117de 0x23c0ed83e501c2) (w 0x41340ed80d51076 0x3dec1ce8e7e81ab 0x37a46ac88cd119e 0x355c0a8831f0636)) (q (w 0xb7c00382f101da 0x2dc43e803b05ca 0xf8c0ae87f502f2 0xec1f2901b015e) (w 0x7ec06a8093022a 0x1694071904d112a 0x2be46581db004a 0x4a47868e030e49))))) (q (q (q (q (w 0x249206ac0af004a 0x312435788050ee2 0x3f643b487490a12 0x17a42ea84a905e2) (w 0x82c2dd815d203e 0x984371810f07c6 0x317c7aa8f8b0082 0x76c78683e501c2)) (q (w 0x337c2d280e3209a 0x126422a84191ad6 0xdc2128157012e 0x35e057802501aa) (w 0x2682078c10f040d 0x3b0c7768e73110e 0x90411d8a1d1aea 0x3c441a82451086))) (q (q (w 0x55c06b871f07c6 0xdc6b58419084a 0xf9406a8f0d19be 0x940ed80af012e) (w 0x2be2d280e3209a 0x203a06ac6f91049 0x22a206bc87903de 0x70208ac82903de)) (q (w 0x56a09ac07907a2 0x1cea09dc3770a32 0x38a41c5425b8aca 0xb767a38668850b) (w 0x17943238c31119d 0x1bac3c0866b0cd2 0x3f8c43942e38b7e 0x157c34b8d4c85e7)))) (q (q (q (w 0xd3c07d8b0885f7 0x1ff218ac2f10613 0x22e218dc9db12de 0x11d402a84a70a2a) (w 0x2cec71985ab0b5a 0x1ab43a387550396 0x37943e640558ace 0x4a18fc88f1d5a)) (q (w 0x3d2009c0fb1592 0x3a92193c3cf0a56 0x21e21afc35f06ce 0x1c9a1b3c89902da) (w 0xec6ab437b8226 0x3a4440743d5823a 0x1f845af87e287f3 0xf145ca440f85b6))) (q (q (w 0x1f8c6e087c906da 0x3a9c2d28dcf081e 0x159473f436d81c6 0x1f343f3816d05e2) (w 0x103e1ca83b9079a 0x103c2d28b950fc5 0xf740708ea70f8a 0x15943238a22881f)) (q (w 0xb9c3f083fb0fce 0x103c19f8dcf0fc6 0x3a8c3eb836d0fca 0xdb61ef80e30b4a) (w 0x339a207cfe90fb1 0x2ecc31a84251eae 0x111646088f911ea 0x3af4779447587ba))))))) (q (q (q (q (q (q (w 0x11d447b449387fa 0x23e223ac45d06da 0xdb423a82e708ba 0x270c7bf863886db) (w 0x6cc5678ef105ce 0x6ce1ef81db06da 0x2bbc0ed85951385 0x16dc1ef81b31b9e)) (q (w 0x76c1ef81b31b9e 0xdb60ed8eff0367 0x90608e80610481 0x5640208d190535) (w 0x1041b88f110482 0x9060ed81b305c2 0x3440a38ee5184d 0x20c415e81351c9a))) (q (q (w 0x26041fe836b0d2e 0xfa444085651122 0x51c05b44758abe 0x3205bc3fd1db2) (w 0x27a09ac0e5026a 0x1ec038807d083a 0x3d3c77284fb037a 0x2dc077814b027a)) (q (w 0xff41b581351db2 0x1e442d4135879a 0x129e1fe81bd06d6 0x12de1e283c910b5) (w 0x3b940318113004d 0x1e406880b6898b 0x129c1b5885b098a 0x90409a84b707fa)))) (q (q (q (w 0x2da09ac1db0366 0x6f40df80d100c6 0xdac75280b780f2 0x2da253cec107fa) (w 0x124c1b5868b0792 0xdb409a84a70aca 0x157c12081db0366 0x7040a58f4e816f)) (q (w 0x2e209ac0790486 0x129e0e08493828e 0x54c07b89bd112d 0x1ec05181a30536) (w 0xcfc09a8831094e 0x6040be83fd06d6 0x30c14d85508347 0x1c943ab80751c3a))) (q (q (w 0xdac2e6892d0dbe 0x30e0c0817d0366 0x68c0618f3b0485 0xf74070817d0302) (w 0xff405b855f0482 0x1e9a061c1b303b6 0x24b403e84fb083a 0x3bc0a58147027a)) (q (w 0x86403d807900e2 0x6cc1fe80c3037a 0x1722061c55f03b6 0x1a0c1a1834d0542) (w 0x1e043c883850cd2 0x28ec3be879d0d5e 0x1b4c1788d751222 0x304209ec4a309a6))))) (q (q (q (q (w 0x1b4c3ab8e5d187a 0x17744804147879a 0x35d448886650bca 0x276c3838937028e) (w 0xfd409e855702ba 0x1a2c2b9822b0b4e 0x1734418800713c2 0xf240e98a27096e)) (q (w 0x30c1ca83cd078a 0xf74070855f016e 0x2de120836d0366 0x1bf4357807f066d) (w 0x285c73f879b038a 0xf7407082f100ff 0x35c450e840c8187 0x1b4c6088757187a))) (q (q (w 0x35d209ec00706ea 0x20c4178813d00fe 0x35f40e98a27096e 0xe541e683c50792) (w 0x9041ee80e10366 0x3134462407f816e 0x114400385cd0eae 0x1fc1fe836b0482)) (q (w 0x4d209ec1b303b6 0xec1f58c2709ea 0x124c0db41358486 0x4f403c81350302) (w 0x76c03f83fd0366 0x2d142938d4e826b 0x1fc09a811301ca 0x13e203fc1db0366)))) (q (q (q (w 0x3c5c05c80dd029e 0x44c072800d00f2 0x4f65568ed8826b 0x4f414d814f1a31) (w 0x3bc0a58d3e827b 0xff41b58135027a 0x1d41218e76827b 0x4d409e811d00c2)) (q (w 0x76c0d983fd06d6 0x73a03ac07f0482 0x1c2c4ec86ad059a 0x3dc0b689db05e2) (w 0xa547b141359062 0x35d209ec83102da 0x128c27c85290186 0x12dc4188135027a))) (q (q (w 0xf141e48d7d1d82 0x1fc03a8395079a 0x6cc1ee80e1016e 0x2c3203ac3db0482) (w 0x36c6d3407f823a 0xa6c06881b70b36 0x3c440aa80ad0a52 0x369a056c0ed0226)) (q (w 0x14a4293852b0602 0x18403881550382 0x3b403f80ad048a 0xf6c6d583dd06d6) (w 0x2b603a81db0366 0x1d405683c51b55 0x34a40f1868a80eb 0x111447b40ad9cea)))))) (q (q (q (q (q (w 0xb6c1ee81e3016f 0xdb403a821f015a 0x2d7c82d40c38366 0xb6c06187fb1006) (w 0x1d40d9821f015a 0x2d7c41240c386da 0x2b406182db1046 0x1d41b681b3043e)) (q (w 0x18fa09ac3f50187 0x209c5188a170eea 0x175426984f6827b 0x4f42948bff0da6) (w 0x208c30285bd0b82 0x336c1fc857705e2 0xf2c1db82af0576 0xe540d983dd01c2))) (q (q (w 0x1fa41b6881b0186 0x170209ac13500ea 0x209409ecec31d52 0x34a41ed83d71046) (w 0x6640618075026a 0x51e1b6813580ea 0xf5c09e905b11ed 0x1d4056814707b6)) (q (w 0x18d2056c0c306da 0x30c05682bb05b6 0x2322056c36d026a 0x18dc5528487195e) (w 0xc8c19086d30c6a 0xdac17383fd0492 0x30e05681db0366 0x1e147868e95016d)))) (q (q (q (w 0x104430982450c6a 0xf1c190807f0186 0xf740ed82e707fa 0xdac126836d00ea) (w 0x1d412581b3015a 0xbd46a4407586da 0x2304455895480ff 0x6cc1b688f511ee)) (q (w 0x34c203ac0750006 0x1f2056c527023a 0x7b441440b78842 0x28ea061c8fd0f82) (w 0x1d209ac5451716 0x32e47b4407587be 0x1d4049802d0136 0x80c47a402d824a))) (q (q (w 0x10ba0a3c8a10f72 0xfac2918f5917c2 0x66666088c68297 0x5e473c41a3805a) (w 0x52c0d1842b197e 0x76c01681d91982 0xb6092800500ea 0x15340bc85b70359)) (q (w 0x52e03a81db03b2 0x24c73486c50b6d 0xb403a81db0296 0x10ac65f84fd17c2) (w 0x231a016c005024a 0x16e2049c02d0136 0x24c0cc41258d8a 0x7c43f8402d805a))))) (q (q (q (q (w 0x2c2049cf490f56 0x76c14d807b0bee 0x52e4b2803b1d0a 0x1f400384231311) (w 0x2c2003c07b00f2 0x6660ed803b1e9e 0x76c0cc85b912c9 0x308a0ccc02d00ea)) (q (w 0x76c0cc81a38b72 0x68a0ccc02d00ea 0x68e016807503b6 0x16cc2c881b10159) (w 0x54c0778006815b 0x259401d83d502b2 0x6640d1811d015a 0x1e016807503b6))) (q (q (w 0x76c00385b91d09 0x23d2003c02d00ea 0x35c44140ad9e3a 0x148c03a814a81af) (w 0x192a003c02d000e 0x54e7b7814b88ba 0x1d400381599846 0x11747b74007805a)) (q (w 0x5f42aa402d9846 0x351444f4199896a 0x1d474280070332 0x119c03a8eb68333) (w 0x68e03a8007113e 0x39427a829b1275 0x6642c581a30226 0x1d44b28e851846)))) (q (q (q (w 0x5f41c080268333 0x308c0048113096a 0x23f2013c0751d0a 0x119c75b4115822a) (w 0x1d40038027113e 0x161c790807c804f 0x76c038806708c2 0x1d44b28e851846)) (q (w 0x13d40218aba80cf 0xc5c15c41a38b16 0x12d47c281a30376 0x76c033889f01ca) (w 0x25947428c23000e 0x227a033c67d00ea 0x9c033818102fa 0x1c03a8e850332))) (q (q (w 0x160c0ed8d84804f 0x9c03a814b004e 0x3dbc1148e1280cf 0x9c03380750297) (w 0x4840c38238804f 0x4860928a9680cf 0x4960ed8eff1e92 0x3fa40f881210f55)) (q (w 0x1d409287f11dfe 0x4860ed8d9303b6 0x4134671820b1075 0x20d41018201001e) (w 0x19c0038075108a 0x3da2007c0270242 0x119c03a811917de 0x60607188c0824b)))))))) (q (q (q (q (q (q (q (w 0x3c0928467209a 0x3e013812100ea 0x76404786e31089 0x3c0d68e670232) (w 0x76c033800700ea 0x28f2007c0270242 0x3c0c581790dc6 0x1d401380670242)) (q (w 0x1d473c400f800e 0x283c62f8912804f 0x2a4c309807d004e 0x6b408c8e6703aa) (w 0x3c0cb80dd00ea 0x9c1058e78804f 0x1d40d681191cce 0x1ac24c8e78804f))) (q (q (w 0x399c013808f03b2 0x1d40ed81ad0232 0x230450788f4804f 0x1ae27f895480cf) (w 0x1d408c838f1fa5 0x2e5c258883a8243 0x6ea092c0070a3a 0x3ac06f86250862)) (q (w 0xe3c41a81750962 0x1d40ed8121024a 0x104401383e5000e 0x38c82640df80ce) (w 0x2fbc092c11901d7 0x19c013807501be 0x19c03a812481bf 0x283c103872280cf)))) (q (q (q (w 0x25c033812597de 0x19e013800701be 0x37e04b80070249 0x37c090806f1519) (w 0x2d4141804a824b 0x5dc079404b8162 0x39c7bb804a8163 0x48404780710162)) (q (w 0x2c600381db0232 0xa22075c07501d5 0x1c0ed883b02ea 0x3ce03d8bef024a) (w 0x8ec11b86070ead 0x3c5c5e388c88243 0x122c090817501ca 0x1c07580f308da))) (q (q (w 0x19c09280b117de 0x3ae013807b001e 0x6e405286371195 0x1f45498cf901a6) (w 0x34e0ed820702ea 0x3c25e8a9300f9 0x2c409280d301e7 0x3ac013800f00ce)) (q (w 0x5d454c8aba81a7 0x34c2ce80e701e6 0x3c0ed80b101d6 0x2302007c067004e) (w 0x3e013800f01be 0x41340c089991519 0x19c007811903ae 0x3e013807503b6))))) (q (q (q (q (w 0x255421288930b7d 0x1c194814719ce 0x192013c0751cd2 0x1d4734802707ca) (w 0x3e00780751ed2 0x148c6878d090125 0x3c03a81db0b72 0x9e00781db1386)) (q (w 0x269444a81f30fe9 0x3fa47a58075163a 0x1224025406591b2 0x1c0ed851f063a) (w 0x19404b819d0b72 0x9c00788d903b6 0x9e1438724801f 0x2732025c0d511f1))) (q (q (w 0x3bfc4b2406584d2 0x19e03a81db0c96 0x1d40078f4b0159 0x148c03a80ac8127) (w 0x19c016800f0126 0x229a016c00f00ea 0x37472a40679b3a 0x39430984f900fa)) (q (w 0x268c75b40938226 0x1d42c8807d090a 0x2c60168613001e 0x3ada069c5271275) (w 0x24c0dc852318fa 0x34c03e80b100f6 0x44c007807503b6 0x2c6072802d0c26)))) (q (q (q (w 0x2c44b285230091 0x3c003807503b6 0x3c03a8a010226 0xb44aa8eb68093) (w 0x2c603a800f1e96 0x124069c8d71d6d 0x3c0588523000e 0x33d475b404980ea)) (q (w 0x1d405885230092 0x3c0ac802d001e 0xeec0db400f80ea 0xbf41c9402d81da) (w 0x5fc14b83e10093 0x1e41df8ae3113e 0x3c00381db049a 0x1d44b28e851846))) (q (q (w 0x1b1c1728d188163 0x1040ed829b01ab 0x259461180b10016 0x37603a8e85001e) (w 0x2c611804101a9 0x76c74289650162 0x357206ac00f00ea 0x76c0ad828101a6)) (q (w 0x259461180410012 0x3adc20e849681a7 0x35406980ef00fa 0x2c4b2800701ba) (w 0x308c742817f005a 0x2c40ed800f00ea 0x1041838f108017 0x227c0bd802d001a)))))) (q (q (q (q (q (w 0x3c00381db0016 0x1d44b28e851846 0xbdc2e5400b8162 0x24ec020807d001a) (w 0x2aec0bd811301ca 0x1c403d889f0536 0x3a144b280b10016 0x1c03a81db1846)) (q (w 0x4c40a94007801e 0x3fa2005c075000e 0xf8c003800b11b2 0x380c4644007801e) (w 0x16944518f6b1226 0x11542af8c948017 0x126c24c811b0832 0x1c4003815701f2))) (q (q (w 0x23c47588c901ee 0x2c3ab817717de 0x3dac0fd88011e32 0x3e2d28f731146) (w 0x1d5c00784671191 0x82c464400b8016 0x2004005810f02ea 0x3c647b98f6b03f6)) (q (w 0x4ba005c5a51146 0x2e2007c0291efa 0xf1448282e10082 0xa60ed800b0792) (w 0x155c4758e810ce1 0x1c00780b280e3 0xf1448282e107ba 0x1c2007c00b0792)))) (q (q (q (w 0x4ec48e800f01b2 0x6bc0d4807b02a2 0xdc40208029036a 0xf24445891f120a) (w 0xe541dc83cd078a 0x21c4003815703b6 0x2322007c00b07ba 0xb9c48d40298936)) (q (w 0x24141b5807187fa 0x3c10f81db00f2 0x76c03840758016 0x2d5203cc00b001e) (w 0x18c3ab408f829e 0x3c5c04780b50922 0x241416d807503b6 0x3c10f807906d6))) (q (q (w 0x241416d84930016 0x87c0ed807906d6 0x18e03a800b001e 0x157c1ee852d10e1) (w 0x42c0388f1702ba 0x5d40be882311d6 0x2b8c0688f171116 0x3c03a806301ca)) (q (w 0x21c4003815703b6 0x40aa007c00b07ba 0x2c00787e103d2 0x1eec0f6902a801f) (w 0x416a007c00b001e 0x3e005800f07be 0x2322031c3751c89 0x244c2df83dd0056))))) (q (q (q (q (w 0x157c52b8e8080e3 0x256c0b68f650d9a 0x23ac25483db1116 0x1c446d810b001e) (w 0xf7c41183dd10e2 0x42c00782aa80eb 0xf7c411807111b6 0xf74438888b05e2)) (q (w 0x19741b1862680f3 0x1a5407782bd091e 0x396c0dd81bd0d2e 0x57c4008215079a) (w 0xf7c411807902ba 0xe8c03240799116 0x276c1cf83371be2 0x249c38289910e9e))) (q (q (w 0x3a647eb86cd0d9e 0x157c2c6880102be 0x3c481884d00f2 0x236c085813107d2) (w 0x1d41ef882300e2 0xf74438888b05e2 0x37c41d0806480f3 0x1d3c4ed8687066e)) (q (w 0x249c38289c91322 0x2c9c58386cd0d9e 0x1022032c2f10216 0x273438083a506c2) (w 0xc2c187408f86b6 0x1404283808f811e 0xcdc6f885ab04d2 0x27244c8874f1486)))) (q (q (q (w 0xbc436686cf124e 0x193428086e08163 0xb3419b40b3894a 0x1d64068c6fd016b) (w 0x42c00785070b56 0xf74438807111b6 0x1e6a069c3df1046 0x371c45640d181a2)) (q (w 0x23c13288c91236 0x34c2df8075123a 0x4c40588c5701a2 0x1e448f80b307d2) (w 0x236c085888b05e2 0x21c41ef882300e2 0x2134481800f07ba 0xcdc00c8482811f))) (q (q (w 0x1d641d286fd047e 0x37c41a68343142e 0x2c462b80d1011e 0x4c4032816502d2) (w 0xbc403c891f07d2 0x1c446d810b1116 0xf7443883df1046 0x664268903001e)) (q (w 0x232448d827b1159 0x1bec3aa8df1123a 0x1d40078019167e 0x21c444582f10b7e) (w 0x236c1ef882307ba 0x234348401980e2 0x236c481884d06f2 0x1961ef882300e2))))))) (q (q (q (q (q (q (w 0x16bc21a801b0195 0x42c41e8d170037 0x1cf45838d2700a2 0xbc459f86fb0eaa) (w 0x21346938b0700ca 0x222c178800f1206 0xf7c41183dd10e2 0x642b9807111b6)) (q (w 0x2c9a028c079123e 0xf74438800f00ca 0x1c446d83df1046 0x1b3c4c880b480cb) (w 0x42c44582f100ca 0xf7c41183dd10e2 0x642b9807111b6 0xa2032c079123e))) (q (q (w 0x1b3c4da84ed0832 0x1bec05a40298106 0x345c00d84ec80eb 0x5a403a873d0eaa) (w 0x3c0328029164e 0x208c03888db0216 0xbc4481884d07be 0x15cc1ee88711116)) (q (w 0x6e03c891f0032 0xde427684350b5d 0x21c2014c5730d42 0x1a92032c3dd04b2) (w 0x1a444ed83a50742 0xcdc134802900ca 0x1c144c889b50e9e 0x315c36686cf124e)))) (q (q (q (w 0x247c00c80510036 0x213444582f100f2 0x236c085800f1206 0x208c1ee887100e2) (w 0x244a00cc3db07be 0x179a00dc91b2062 0x9dc28280518eca 0x19ac220847b0992)) (q (w 0x4e42d785ab0e1a 0xd3c35e874f0f02 0x3c48186b10a2e 0x1f8400d891d069e) (w 0x6e1ee88710032 0x40e2032c6471289 0x3ec815401b8036 0x1f841ee88710036))) (q (q (w 0x2b8452740198032 0x1bac00dc7130f02 0x246c33083291486 0x6a038c019001e) (w 0x6e3308019001e 0x179a03ac2650bcd 0x302c4458c9104d6 0xc343b28075120a)) (q (w 0x10fc23d891f0a0a 0x19242d786450c8e 0x24dc3aa86690cd6 0x1c4c38b87190dd6) (w 0x3c48d855f1206 0x6e375801a80eb 0xb4448d847101e9 0x2d4c678878480f3))))) (q (q (q (q (w 0x3a044fb87d10306 0x246c2af824d00f2 0x293c45187fd072a 0x3c330832900ea) (w 0xbac1c940798032 0x1e745a9807f0562 0xea40c186690f02 0x3a044fb87d10c8e)) (q (w 0x2134482830d123e 0x1ff415183951206 0x6c3308075149e 0x64451800f1236) (w 0x244a00dc0790652 0xca452782d1166e 0x6c00c800f0cc2 0x406200dc0751236))) (q (q (w 0x23ba03ac95b1b86 0x24cc44d40799916 0x22641b38b28811f 0x2c9c0008c568163) (w 0x322c55588f08003 0x1a3a059c73f0f16 0x7ac27540b58aca 0x32e49b8991136a)) (q (w 0x346440825b1121 0x34e25485651ec9 0x53206ad0491129 0x1b041a38acb02d6) (w 0x20bc442871b0daa 0x4dc39f885d10f2 0x53206cc0fd1916 0x5a435f86ad0e26)))) (q (q (q (w 0x290c58486fb0dd6 0x219c440834705e2 0x36442088e51132 0x3aec72240d981fa) (w 0x34444140dd9c1e 0x3ae49f88e281bf 0x1e64da80cb00f1 0x23c2079c9b5186e)) (q (w 0x226438b8f61168e 0x42c09b80f311de 0x2e1c69440f98d96 0x19ac4a58c90821f) (w 0x42c4e241198bca 0x4860cf87248237 0x2d45e1839d1065 0x34a092c5090c8e))) (q (q (w 0x142408b88270216 0x42c09b412f938e 0xc6c0fa87ec8263 0x1e1a09cc39d0bfe) (w 0xd24436413b8c8e 0x51e43387f911de 0x53642e85f3111d 0x84c27a80430171)) (q (w 0x53e7e38c568173 0x35d20a9c6150c51 0xf3c1e883f1156a 0x17320acc153072a) (w 0x276a0adcc1314c6 0x229c43a8925073a 0x5de4dd87d682eb 0x22640e183c103ce)))))) (q (q (q (q (q (w 0x65e1ce831a830f 0x1f3c0ccc9bb0fe1 0x34d41aa8846833b 0x3d9a0d1c8ef0fae) (w 0x16c20c3c1c3030e 0x13cc53481a98516 0x2ac0df41ad9976 0x3d1424d8fab00f6)) (q (w 0x6be212884f1da6 0x109476980ab15ed 0x218a0d8ccf519ca 0x6ce44a88cd168e) (w 0x1bcc5e7860b1345 0x3d8446741b592aa 0x225443e88cd10c6 0x47c2ea8976836f))) (q (q (w 0x47e45884ff1d56 0x390c1ca86291b89 0x6f630a889512c6 0x291c3fa839502a5) (w 0x6f416382cb19a6 0x3fea0dec8c1112a 0x21f40de8509023e 0x230446681c31d9e)) (q (w 0x26a42d8411f9192 0x47c4648cbb09e6 0xb443ca877c823f 0x19141ca8d390c7a) (w 0x296c34b81bd82b6 0x3c1c347855f0e5e 0x185441788791106 0x6fe7fd84a90b7a)))) (q (q (q (w 0x258c3d28ab31c85 0x317c2cf41c582da 0x54c6ac869709ba 0xb1c1658a47072a) (w 0x5b430a81c50106 0x34e41408cfc83ab 0x3dc5c484e102b6 0x4dc2af8f9d1d0e)) (q (w 0x2c43e785090d1e 0x754419889b114e 0x3fec62784a9037e 0x47c30a8c49036a) (w 0xe540d789ec8163 0x5b40e189631c86 0x2de44b1812b084a 0x5b459884251146))) (q (q (w 0x26d470d8494835f 0x258c7f786cf08aa 0x10643b441d98952 0x7640458b790e62) (w 0x2bec08181090ac6 0x24744268509026e 0x6bc7fd84a911ee 0x2c42df888b02da)) (q (w 0x17547d740b1823e 0x31244bb83fb1d92 0x26ec0958dee835f 0x5b459487e1149a) (w 0x6c4445891d1ff6 0x2c46c481af0b7e 0x34da058c1c3023e 0x2ec42958695064e))))) (q (q (q (q (w 0x3fec07b81530b7e 0x2c1c58483951b8a 0x218c7ba82f10636 0x225443e8ecf119a) (w 0x26ec6d9411f8386 0x249c7838d6d0257 0x42c389871700f2 0x21e4447885d168e)) (q (w 0x142407c40799ff6 0x75442f889b114e 0x1e40d684a9036a 0x47c30a81b51ff6) (w 0x99c76940798162 0x179453683f2835b 0x3c1c06589090e2e 0x6c67fd810b111e))) (q (q (w 0x364367812b0f99 0x6c452f84ff0196 0x6b47fd84a90216 0x21e4447885d0a62) (w 0x1e42df80b1023e 0x4ae2df81ac81b3 0x14241788349201d 0x33dc24d41ad938e)) (q (w 0x7560ec80830363 0x12a40b681c3035a 0x7a62848130835b 0x24740d6885f1136) (w 0x13fc098801e83d7 0x4ac7fd81eb14be 0x2c408f807901b2 0xa6c23985c880f3)))) (q (q (q (w 0x25141d48edb06a6 0x198c2b28bc30552 0x25540c784ff1106 0x2d2058c88f105e) (w 0x3fec41788831e0e 0x3b6c6e48fce81b3 0x1fbc06c89bb0f9a 0x2c47fd84a9133e)) (q (w 0x222c44786470386 0x1e406a88791122 0x229c66689248163 0x1f9c5b98e9a81b3) (w 0x319424d829b0106 0x13fc21281c3199a 0x49c579411f92aa 0x204c3d584a31e1a))) (q (q (w 0x47c44d88a90a82 0x63c4aa84ff02da 0x5b428481d4823f 0x207c3b541278952) (w 0x23f43f38a4d1376 0x4ae0b681c3199a 0x22a43e785ff0331 0x2ca4093812b1136)) (q (w 0x5b408f8ffb0952 0x228c666891e823f 0x2c406c811f024f 0x237206cc07901aa) (w 0x1ab44b1895b0106 0x5b443a81750e16 0x4ae44987e6823f 0x4ac0cb88930f9d))))))))) (q (q (q (q (q (q (q (q (w 0x2554212801f062a 0xbc41a48b0682eb 0x5b40d6813910ee 0x1d445441398952) (w 0x1d67fd813910be 0x4e61a482e312cd 0x19940418a710f15 0x4e4454864719ea)) (q (w 0x339461882550bca 0x13fc00f85bf05e2 0x47c03a895502ea 0x35406c80b102da) (w 0x8d4672407580f2 0x2c607e87ce80f3 0x7e206cc1b511d5 0x1f5c03e80ab0222))) (q (q (w 0xd54632849b170e 0x3de47018843067e 0x3c345348b530baa 0x22644bb83fb1d92) (w 0x47e829861511de 0x47c09cc1af1b11 0x3647fd88eb1892 0x68a06cc075117e)) (q (w 0x10940c788e31126 0x24e4332417592aa 0x18bc16885e51806 0x19920ccc6470c6a) (w 0x176c3cb85e5126e 0x191c30785fd0d06 0x300c56f86648347 0x1e6c3cb871b126e)))) (q (q (q (w 0xe740cc860f0d06 0x3fec82981998c8e 0x22041ce88ef02ea 0x1ecc7218dec835b) (w 0x1f5c10b8a4d0dea 0x66427f85110b72 0x23bc0ba8ffb035a 0x23c44758881073a)) (q (w 0x1d444c88bf01b2 0x14440bb814681b3 0x6d407c8ffb20a6 0x23bc44c8881117e) (w 0x3e603a80d910ce 0x30c427f82550231 0x101208cc95519ca 0x414c7358df5087e))) (q (q (w 0x23bc1a4884111c6 0x26ec7f687d682eb 0x1ff41f9839902ea 0x1bac3aa87130f02) (w 0x3fec0a38b3f0df6 0x22fc07c85bf0232 0xbc444c88ef0692 0x1d444080d910ce)) (q (w 0x211c0358e4681f3 0x3e4478839d117a 0x219c1a48881117e 0x1d444c88ef01b2) (w 0x3adc4dd8ff680d7 0x312203ac1c31b52 0x23dc06cc61502b6 0x76c6c48e61007e))))) (q (q (q (q (w 0x70c3a180750292 0x1f3207cc06b03de 0x3fc20a3c0d71376 0x1e0434c87410ad6) (w 0x18cc2f2812d1442 0x3414f861905be 0x140c0aa833f06ba 0x44432384ff0a1a)) (q (w 0x4b60d18494801b 0xcf431a86370b86 0x31ac4e881b901b6 0x5440aa80a90146) (w 0x3f42051c0e50222 0x10643c084950e82 0x28c19f88870cd2 0x227c072800d0362))) (q (q (w 0x12a470181db1e1a 0x308c146800702ae 0x23dc77e81150c8e 0x29a2006c115073a) (w 0x13fc1ce841f025a 0x19c3f38ab11dce 0x5b400689bb0b72 0x7bc0f380f9028e)) (q (w 0x1d0c0c3800703b6 0x1ac03a81490386 0x226c06c800a801b 0x76c6c48e61007e) (w 0x19943438ed68017 0x1e4417786af0cd2 0x30ac09a87490f02 0x226c2b285091fe2)))) (q (q (q (w 0x1c0ab84a90e12 0x28e323889d1066 0x16dc3e7855f16b1 0x2c45480a31376) (w 0x341b38879114e 0x61c003815703b6 0x52419481c30e86 0x23da005c06b00ea)) (q (w 0x398401f868b170e 0x1d0c0ed8e591b12 0x1ac0f780750386 0x3ac1ce813a801b) (w 0x70c06b8efd022a 0x28e0f7800702ae 0x1f34054c55f202d 0x28c52685b700ce))) (q (q (w 0x55c0ed81e7001a 0x70c3a18187000e 0x1ac00580e100ea 0x20c20c8fd4801b) (w 0x3f6422a8499092a 0xd9c43c88a70356 0x1d40c384a9001a 0x55c00580e10216)) (q (w 0x232c005c06b000e 0x13fc4aa8f06801b 0x1ae005888c80cf 0x34f414d89311f89) (w 0x3c140ec40a392aa 0x28c67a40db9ff6 0x2241aa87e301b6 0x70c3de891b093e)))))) (q (q (q (q (q (w 0x11544d140a382da 0x13f44ef84a30a92 0x36c13786cd084a 0x5b4041809112c6) (w 0x277c1a9827881f3 0x1da411f843b0872 0x143c1cc83971fb2 0x291c39884830a8e)) (q (w 0x2342b085630206 0xb1c16582cd0116 0x36c254868f026e 0x3e467a8ffb1e0a) (w 0x214448389230146 0x28e666816d11f2 0x13fc28489551ff5 0x2c051892081b7))) (q (q (w 0x2c476806b001a 0x1db44dd87e28147 0x127c53c808906aa 0x24840b681c30f7a) (w 0x246c786872481f3 0x1ac04280f91c06 0x23b4005800d0146 0x2c43d406b8016)) (q (w 0x1b5a006c06b001a 0x36006800b0386 0xeac0398091004d 0x76c61790050fc6) (w 0x2c00688a4804f 0x36109871e8017 0x27c02d80b91a8d 0x1e3422f829a80b7)))) (q (q (q (w 0x10e076804302aa 0xb3c3af801d0905 0x190431e838304a6 0x157c00ec5570946) (w 0x1b9c3ce89c9142e 0x1c540ae816902ca 0x340434487830e26 0x3b2453988cf073a)) (q (w 0x20e446687af05ae 0x21f400581c31a2a 0x1a5c5148e2c80d7 0x185453482bf170e) (w 0x5a40b2801c80e7 0x249c0e5897f02ba 0xfc4389879d0dce 0x1cd401480cc803b))) (q (q (w 0xe240e386910ec2 0x15bc00e808d0596 0x27243aa86850abe 0x1c644a787370f3a) (w 0x14fc1f887130e2a 0x331c240401d873a 0x272438986830d0a 0x89a014c6cd124e)) (q (w 0x3fec00688c50086 0x84c008810900b6 0xcfc3e98483051a 0x331c6008ba519aa) (w 0xe7441c88c30386 0x1202006c0f705a2 0xe14341868505de 0x1c4c38a894f1392))))) (q (q (q (q (w 0x5a40b28d1d001a 0xa40e581cd02ba 0xb5416982c70586 0x29cc467839d003a) (w 0x20e446688c100e6 0x70c43e806b1186 0x70c1f3400d8016 0x120c372400d801a)) (q (w 0x351c20b878c8023 0x3600688ca803b 0x119c23286151e71 0xcf41758eca8053) (w 0x107c2ec869b09ea 0x34bc24a80bf0e9a 0x119c626802908ca 0x340c002809c8087))) (q (q (w 0x1efc344815d1ad6 0x16e23384650386 0x12546bb83570fc9 0x119402d80431ad6) (w 0xe746298ffb11f6 0x10e4478029124a 0x107c7d884f51009 0x35ac24a80bf0106)) (q (w 0xcfc6008713124e 0x223c01489250086 0x207c353404388ca 0x16e05f855f09ea) (w 0x72a035c4f5017d 0x157c5c982a5058e 0x1ac403819102be 0x16c4488859121e)))) (q (q (q (w 0x314c0148ffb0a12 0x119462884670386 0xb2c7218fb080e7 0x6440af855f1692) (w 0x220c1ce81c30ff6 0x1cc47e806b0c8e 0x11940218c510052 0x10e006800b08ce)) (q (w 0x10c2338e0d0241 0x2012021c00b001a 0x3fec085826d00d6 0x21d447d8c5305e2) (w 0x11946288043111e 0x2df2039c00d0016 0x42c0658b2b0d9e 0x19c42e8c531ff6))) (q (q (w 0xafc05f409188ca 0xd240ae8b06813f 0x207c43b878d05e2 0x20b443b40a3873a) (w 0x28e05185090d4e 0x28c05cc55f017d 0x244629809f1ff6 0x2c2328c510086)) (q (w 0x22f2039c073001a 0x3fec47e80918216 0x21a44e58c53013e 0x119462880731106) (w 0x36021800b001a 0x2252021c10b0195 0x142402d4073801a 0x31440148ffb1152))))))) (q (q (q (q (q (q (w 0x229c452846518a6 0x3400580731136 0xb4458788ce801b 0x29a42f5860f0c6e) (w 0x1ce2af89570b02 0x13fc5418199119d 0x233443e80730b62 0x28e465800d0016)) (q (w 0x3363f289bb1009 0x1fb44f48091100d 0x3e662889568123 0x28c081c465017e) (w 0x2254051c00b001a 0x31470688348223 0x444232846701f2 0x36005800d0146))) (q (q (w 0x28e00681c31d6d 0x4462328c5100d5 0xbc096c03b0a75 0x13d44a888b717a2) (w 0x2c051846518a2 0x3a14611800703b6 0x28e0e1800d12ca 0x70c0a585831639)) (q (w 0x36051800b001a 0x48c11a40a39192 0x48e598846719ca 0x255400f83490231) (w 0x199421985e68233 0x24143228763064e 0x367c34a86b31002 0x4ee1ca83990736)))) (q (q (q (w 0x130403e85f9175d 0x14fc40084cb02fa 0x31c7d841478cfa 0x57c1f88713124e) (w 0x15c42828cd5018f 0x119c5988757028e 0x25e416380c68293 0x5740be8e430396)) (q (w 0x10cc03e84b30ba2 0x11ec062813b0292 0x1e2c6f88df50abe 0x1424585853f0eb2) (w 0x119c2df8b310eae 0x42419640c597ba 0x332c16381cb039a 0x25ec5018e5a8277))) (q (q (w 0x2004482817d0b1a 0xfc41ca839b1b3e 0x31438d86d50276 0x2cc43ab8b0b17ba) (w 0x142062c4670b7e 0x37d4332843f0d3a 0x14628487590f16 0x1c6c36a813b1805)) (q (w 0xe7432386a700a2 0xd443f080c5123e 0x3fec284835306aa 0x31a028c5bf0246) (w 0x18dc0a382d10736 0x19ac23d85e5087e 0x1d643c58df11bea 0xe5c09d40c58a12))))) (q (q (q (q (w 0x1c6c36a83ef07e6 0x1d5c48f8bdd018a 0x2cc423380510b52 0x48c7fd85091116) (w 0x240c426891d0b7e 0x2472028c91b11ee 0x40dc51f40c5801a 0x3e844aa84250536)) (q (w 0x4ee006888a818f 0x314028834910e1 0x51e005800d0146 0x21c4284810b00e1) (w 0x4647fd814711ee 0x31400580510276 0x3c6400685bf0146 0x15d2028c00d0386))) (q (q (w 0x276c6f883a31bf2 0x249c21a87050e9e 0x3a644dc8ae70d9a 0x42c284815f1fae) (w 0x3402888a2818b 0x2c745eb895680a3 0x51e4b888008277 0x3f45b98ae90062)) (q (w 0x70c060888b123a 0x118c27f8ffb0b02 0x16fc0918c3f181a 0x2c02880a3001a) (w 0x16046068ba31bce 0x3448d80510016 0x14f458984988063 0x526233841108b2)))) (q (q (q (w 0x222c48e86ef123d 0x2cc40a484630182 0x13fc2db85bf0246 0x345eb89570b62) (w 0x1440e1800b0062 0x246c00688a30146 0x4ec48d4031801a 0x3401881db1dee)) (q (w 0x349a018c00b00a2 0x222c178883d12be 0x118c7fd8a7b0cde 0x3034554801f09fe) (w 0x2c2c080a317ba 0x246c0188051001a 0x1b0400040c1801a 0x26ec3c586cf0f9a))) (q (q (w 0xebc33480430216 0x211c3238ffb103e 0x223c2988891018e 0x13fc2df853f105e) (w 0x2f5c4ab85b1003e 0x28c00580c1001a 0xfba000c03100a2 0x29ec3378333135a)) (q (w 0x10640af89b88087 0x11647fd84950122 0x207c02184630a46 0x7c00082f109fe) (w 0x345eb89570b62 0x144051800b0182 0xf643f340438062 0xccc45e86eb124a)))))) (q (q (q (q (q (w 0x10c4dd8a7b0cde 0x13fc00f800105e2 0x2c5eb89570b62 0xc40608051001a) (w 0xc400688708003 0x246000888c8087 0x24479a88bd1245 0x9fc7fd80430216)) (q (w 0x28c01885bf0002 0x228a000c00d0182 0x2322000c001001a 0x3840e181e7004e) (w 0x76c77b813b0062 0x2c00680510002 0x3122000c00d1146 0x448980010b82))) (q (q (w 0xcb4472869e8017 0x448a403182da 0x4463400b8016 0x14600088888087) (w 0xc6400580011231 0x170445680510002 0x1c92005c0430002 0x10e7858e0d08ce)) (q (w 0x1463ff89bb0fbd 0x157c048c6c90331 0x445040a39436 0x14c5ba400b8016) (w 0xe2c57a8681020e 0x1d1c3c881c90396 0x1dec3ce86d50d5e 0x1a62029c5650efa)))) (q (q (q (w 0x14447a40c1887a 0x48e4f3807c818f 0xfc205cc0b91be1 0x574595413b99aa) (w 0x57420041498392 0x40e180ac8297 0x78402841518016 0x29343a1405183ce)) (q (w 0x1440a841558386 0x1f9a005c00b0002 0x4b444f40519376 0x54608580f2825b) (w 0x6000800b1141 0x398450e8c071b8d 0x1f2005c5e914d6 0x14ac34b415b8ca2))) (q (q (w 0x14820afc39512ba 0x149424641658d22 0x117c2784169943e 0x5a42ab85591f4a) (w 0x397412f8e5e82eb 0x15620bbc5e902ea 0x7468e41a396c2 0xab41fd401d82ba)) (q (w 0x2a9a0d5ca511d86 0x16fc00541ad8a4a 0x311a005c5e912ee 0x13dc07b82550946) (w 0x17bc2108be70bc2 0x19dc0d28f28835f 0x105425784e30c3a 0x1f426186511b5a))))) (q (q (q (q (w 0x2c045dc81a5857e 0x8ea0d8cb0109e2 0x2c5426e88e108de 0x506257814109f2) (w 0x50455785ef00f9 0x6e682b85b88283 0xc20e3c21d1b25 0x12bc05b4031874a)) (q (w 0xa6c05bc4f909f6 0x1e611d807883b3 0x2cb20f5c9490291 0x13fc11285b90446) (w 0x7ce1ee887083e3 0x1cb421984a31885 0x1a443f6878d14ea 0x72c7d8810902ba))) (q (q (w 0x1d3c36a8737039a 0x7cc23280b90eb2 0x271c43a882b1ff6 0x7ca084c5a507ba) (w 0x42608480831ad6 0x7ce4a18f030b55 0x16f41c58e150c85 0x640fccc4d0592)) (q (w 0x1c143bb89910236 0x3fec62b86cd0d9e 0x62084c10905e2 0x42608480831ad6) (w 0x21c423280f912a1 0x1b3c4da84eb0946 0x69c6b787ed15d2 0x7c434898f028a)))) (q (q (q (w 0x1b220a2c1c307ba 0x106420f84ed12ae 0x26d408d8255173a 0x42c62b86cf1322) (w 0x42447b8ffb028a 0x2ba40a38efa83f7 0x51e47b81450216 0x26d408d808709d9)) (q (w 0x42c0a386cf1322 0x7ec0848ffb028a 0x42447b81fb03e2 0x16f4361855c810f) (w 0x1194320863f0946 0x26440fc811a828f 0x1b3436787050eee 0x21c4e982f118ae))) (q (q (w 0x21e7fd8109028a 0x119405c850903d5 0x29fc71581908213 0x4244418a8b01f2) (w 0x119c0e1888b08ca 0x3fec1ee885d0216 0xaa043c087111e 0x2afc1ee80870b7e)) (q (w 0xe2a043c087084a 0x96421a847b02ca 0x13b42d78df10592 0x26444da874f0236) (w 0x1b3c49384a50e0a 0x42c62b89430d9a 0x2fda0a2c50905e2 0x13d437d86ad0e7a)))))))) (q (q (q (q (q (w 0xb3417386ff066e 0x14243fa81451a2a 0x2334062810b05e2 0x232c461883910c6) (w 0x3fec04381c307ba 0x2982062c08710fa 0xf7443141658446 0xc540e38d1c8323)) (q (w 0x233446081650fa6 0x3d3446641c78386 0x21f40e3819083d7 0x232a062c087018a) (w 0x3ad434141c7810e 0x37e438289c9074a 0x7c60e68ad10d9a 0x387422f828f19d5))) (q (q (w 0x22cc3fa858b1192 0x7645ee8a73119e 0x233407b80fb0fa6 0x7e61ee886305e2) (w 0x1b343b08777176d 0x7c617881cd03e2 0xa6c0ec809300d1 0x1bfc27a82150cda)) (q (w 0x740e4406985ce 0x1bfc37d84f50d5a 0x345416682e7066e 0x233c45987f503e2) (w 0x233441c88c314e6 0x7e41ee886305e2 0x23240e180c5038e 0x29a4732401d810e)))) (q (q (q (w 0x312475488c51d2e 0x74049c30d0c2a 0xf7443181c71192 0x134255401d810e) (w 0x11cc25a85211076 0x41c0ec8bcd09f2 0x20e446180f70202 0x1fd40348d14809b)) (q (w 0x29cc46780bd03e2 0x233441c88c30386 0x24c1ee886305e2 0x144c02681c71192) (w 0x13fc75588cd0a2a 0x3141ee8863003a 0x76043887d010e 0x3474026ca89027d))) (q (q (w 0x23040b2840f062a 0x741ee8863119a 0x21f404381c3018a 0xf74439401d810e) (w 0x23b40f4892080d3 0x1f8a034cffb00d2 0x1ae449083151126 0x9fc2df842512aa)) (q (w 0x44c08e8078810f 0x23c432388ee80f3 0x21c00f40938c7e 0x741ee806912aa) (w 0x281c5634069911a 0x752043c5a506ca 0x271c4338e530952 0x3fec2d283dd10ba))))) (q (w 0x126c20c8452818b 0xb3419b86fb0e7a 0x239447781450106 0x42c0e181311082) (w 0x11385e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,106112536551457),(3,1761313),(5,1139547611097522321),(6,9150643533478849101855),(7,15704268833),(8,1346594981489491974),(9,20106601917395091675351671446889029657),(10,1117005967486558263),(11,53337808857393428150824410414122745871),(12,15705055329),(13,70726624996421941483470903),(14,74961924198263496393359391),(15,14564114486),(16,130868802688602808906743815),(17,1121523315909451977),(18,9664471073),(19,4868335440463074749256888117108760),(20,9335137998014544208058),(21,1040455773166624950),(22,56523960509000859153277068),(23,14161666199),(24,36223998337385932362728991461736669190),(26,14362787926),(27,113812742332561),(30,136904768463029),(31,9335137991967364071457),(33,9298240006267967594703),(34,1139532212364083233),(35,1058466873409659014),(36,56826413423925238221193362),(37,1080987068757426209),(38,1040455223410696349),(39,1013431425616298014),(40,1135030811692597272),(41,33889963170092356566403994674478160249954077196306),(42,39187861982148411100706001112457516747945458941958),(44,1013423727491358865),(45,2810213796831579536623235007249578828436799520),(46,1139532214645751841),(47,72846451574386283672502429),(48,869281600038428811),(49,9187564043225643098265),(50,37783396411922746716913696),(51,74961924220789191112073274),(52,5030631862747575151759209665921055),(53,1058466322848481437),(54,3394610785512998518806),(55,113813211979915),(56,579392511970666010691538182166),(57,4888632710788434218463334108717088),(58,113262582833183),(59,1085496717980836020),(60,8523364149783419871370),(62,14228750536),(63,61483082651646043185059892269592969250),(64,68609897962403275251048470),(66,16107970707),(67,5111707018198155805763361860476950),(71,614089292142457112030476435520),(72,596755109130037024302895161376),(73,111834936590378909207052338),(79,1139539913039536328),(81,40047557224702996404398379145504423968),(83,1139542659805175976),(84,66797616055649498420404255),(86,1035951072483721249),(87,8671010151721199214625),(88,7084234319280879165463),(89,8762624936448243132231489169858582),(90,37782510941183411803668512),(91,8523382169133892862102),(92,871580820129416288927610495008),(94,309515236545769524621889232925),(95,129207382008015),(96,4021791074620443033644),(97,9298167906337228292129),(98,41210489964526893970759189398603169823),(99,126450279874584),(100,136903090692231),(101,127243907022870158676254742),(102,1117016410699300888),(103,1121523864255864985),(104,5111707018195979049429719476076566),(105,309514329630169990502728065046),(106,76170370343984864208093215),(107,8265006138415519318049),(108,626472622171607636506987266205),(109,8523328109439380889689),(110,5050916748231932676825507436077208),(111,5111721883151140551355171963404310),(112,12214255649),(113,6509830169),(115,139103053217825),(116,66497856869814173953056908),(117,8265123232001669980187),(120,5866771764703640297614),(121,8539508527291192037298493272285206),(122,9335137989766931775669),(124,8523409193480704614602),(129,1058472921126363343),(132,4766908537161725260207902129643542),(135,626470506329994801637519245342),(136,1058472920723611805),(137,337596333647365522163098039949188235788319),(138,9298167925029865488417),(139,9298276029016866521177),(140,571996610391686210433418010683),(141,11437373171306787553311),(143,189339732056234169641573486248859617725932560460734496),(144,131956093304966),(145,968390482010407054),(146,475406758481997947758157717536),(147,76170960576689294270529567),(148,16107430035),(149,623992812198589333735744700440),(150,2497973417874329439082499296837230035756728353),(151,2810231492345568855080012517573012978976383008),(152,27506309415035393471152159),(153,1139532212229767201),(154,37783396389404198421544986),(155,27506309415035391927640086),(156,5132063720829809807826278680101050),(157,1000352269497798014158997045280),(158,76473450479720851091849385),(160,623997043955520868795530535116),(161,123709488111773),(163,916170538418977268584688345138),(164,5801311425435917693062990772035606),(165,46848273857043228877119510),(166,5030592244737567328732507689680954),(167,26296202859673312393682958),(168,8539508527291192037298493272285215),(169,9335137998015349358749),(170,72846082598965263324160031),(171,14362001441),(172,53174251895117464725960071300659028000),(173,1139547611365736648),(175,76473413590740151993581629),(177,11806208973589176360985),(178,123709756547225),(180,9298280541963484373207),(184,14942272559708702466054),(185,4237311745521495003116912528498490324432592930),(186,623997044324491785664011624602),(187,41875732783974291113243305813325832349),(192,123159127007257),(194,225331686727996967114009419798),(195,981890277923102751),(196,8855369487924423942278),(198,131956093870227),(199,1058472921126330575),(200,13826007094),(201,1085496716369961130),(202,139104932995288),(203,37783396267789414484410394),(204,72842392862783772949962784),(206,1013415473569824792),(207,16107921555),(208,8154168030943002083464),(209,76171182131347190535766170),(210,42041886268587288869232917222859997370),(211,69823436008529866393845783),(212,139103322177736),(213,1139543212648317114),(214,1135044011470020809),(215,75264155639668450440003639),(216,5132066194896352052690998905012410),(217,6490997545790706143291931220164640),(218,9335137998015349579983),(219,792357796619792005222221922336),(220,8302007716795373576215),(222,189339458024678531891439141770923914436525014890586144),(223,189339732056234169641573486248859875980351241728770080),(226,5132033964928503271775722572865550),(233,869298643206905995),(236,8523382168583398432918),(238,139104396050638),(244,299610809315886948305078583327),(245,1117005967486820439),(248,170161290386912598449400953334401794752526),(249,479156623139417778155876111317073861459982),(250,123707273224246),(255,1396146124410241031),(262,123709756268697),(274,123709555220625),(279,1342104577746755594),(280,24830951459),(281,71032472540144030755012755),(282,91819019944070),(283,94018043199622),(285,124804368777350),(287,14905419600110310195234),(290,99515601338502),(295,1035951072483704865),(296,9150287701274698194977),(297,2900067),(304,100066833784966),(305,792352958149339777467081490464),(317,1121528813870399670),(322,17833500702891379806879758),(325,139103322218696),(326,8892371075658583056529),(329,136904298823840),(333,119311441690777),(334,102266125508746),(339,224307419086888),(345,9335137998014611194000),(347,10670751777),(351,139103053766856),(352,94912114091322507130232881),(364,11806208971389213605905),(366,36574286084316839711006742),(377,131953879072819),(380,436943330768311068062866956005191537016864),(381,71334888480496226650529822),(383,102266662445202),(386,106115086336030),(388,36572035410388216220696601),(390,139104395567159),(392,1013431426086076558),(393,616563963000100890667562369176),(394,36572183006858804033962009),(397,36572404390320531703070746),(399,5030498141343689653481935330533408),(403,1139543210299138205),(412,1823976542863245327),(413,1013430876934185105),(421,14351814606019314769930),(428,2028399433919380983149711151349784),(431,9187460435143231373402),(433,139104932995265),(441,1121520017105748125),(445,8265109703064537874528),(447,136904298463389),(467,19647221536770239666298902),(474,1396146123604934675),(507,75263159357832243644145800),(508,6862900449929494741025),(509,139104396075184),(511,4612122917623384465439),(513,19647110820264355939172366),(515,1121515068766748853),(519,118207701319704),(521,1117025214175879373),(525,179225227747334),(531,981902930159517831),(534,76171514199764864320848078),(535,69521536658088626178605256),(548,534848433988481306033139097735),(549,136904298930380),(550,4612231001816558919705),(555,3689727161645864124426),(561,123709622419609),(563,14698537099),(570,19915112083744537878584850992942052852826351837242),(571,1080993118689173719),(572,1441187618577653777),(575,1121528813869506649),(577,1823976541990764550),(582,9298280541963484373208),(592,8265123215508995792923),(598,1085496717980950733),(604,9187564034427402395801),(607,132506721984681),(611,139104060121269),(620,76171514154715672430477399),(621,12987070831177367224400),(626,1121531011081502901),(632,136903762043084),(633,1139543212648243404),(634,121510733349021),(642,1824012830304206920),(652,136903761952921),(653,9187564045425740357849),(663,1121528814138876109),(664,9150449853955188408377),(668,1396146674501820438),(669,7859263322892843270280),(675,1751918947952836614),(677,1769933346462318598),(685,132506252083360),(692,9298127374490807648380),(700,14942272545964605792262),(701,225331384312115152915699851293),(702,69521278119894779873943584),(706,11437373171306854801433),(711,75262495293066586417733690),(716,29622040279825436851494950),(724,37783396371375504717447200),(735,1917155),(736,1884387),(738,203424282624101),(740,4021732510230617849890),(741,64987621918987124745617555),(742,124806650757288),(743,129758144356491),(745,9335156015712394027224),(747,139103321989273),(751,963870386419859479),(765,74962256293707713464123530),(767,4612231004015582208029),(768,1085496716437094571),(777,118211795427475),(783,8670987640872774353051),(789,1135039063399170220),(796,1085495068377850032),(805,864778000075456545),(813,1139547060938743981),(815,138554572218485),(823,1013393482733314071),(824,309521583221999196218746953783),(826,9335174025161289031864),(836,2398346963154150572049),(837,1008905284121591904),(839,29319845736440270485209120),(847,14315123789751604543522),(849,2535548817784198423395765091368994),(850,15089887040847405711394),(851,37783396411922746716946464),(852,132505983983792),(853,3481903),(854,3514655),(855,3547451),(858,3318025),(860,1080983769818849307),(873,1121530462063755417),(874,3547423),(875,131954281529377),(876,14020088509750865256508),(877,100067437764751),(878,3187043),(883,3383599),(884,9187564045425672904857),(885,3383607),(888,57123921881760154756759566),(890,981886983817388059),(894,3547447),(895,132506654941360),(897,19647258443769187041280026),(898,3416379),(900,1008911871862104089),(902,13872496542762679066649),(903,9150548930945954291766),(904,123708950970510),(909,3547457),(910,8523377664983972364434),(911,8892109854235006476430),(913,126453636219014),(914,131951194357894),(916,19647258443762039141908495),(921,1121523315372531878),(923,3383639),(925,29319845736440270485192726),(926,3514711),(928,3383643),(929,864777999537676319),(931,3514715),(933,13873572905823675023437),(938,3514721),(941,579421831927114445543635869728),(942,8892199940522547437706),(951,37781108803955435071840278),(953,11179118752074287013902),(955,3416435),(956,26297162157928485549760538),(959,11806208973589243494429),(961,292766963208470545),(966,986399382491603098),(967,8117409665079062012051),(972,1121523314298642585),(974,3383667),(977,623997044324473765218188181706),(978,27808651527870649867649038),(982,1121523315909517519),(984,76169927532049603195273368),(987,527426234951974958342899630214),(993,1008889883777048600),(1002,27506309415035393538449430),(1006,1008923978100834393),(1013,12618009845614806229017),(1017,792357796619945127609552519200),(1019,9298276029017134923869),(1022,11806461178467179749408),(1029,856712541380771803414999334943),(1039,1135012671697158205),(1046,299610809352780439751368302624),(1048,837768498281513018),(1051,1950089428668399638),(1053,113259496685702),(1055,37781108803954885181751310),(1061,86441553801710807428620317),(1065,139103657795805),(1067,1135039612953886861),(1072,623992508823287651779902308384),(1074,1139547611097555148),(1085,74962256185607572202717215),(1087,139103321661585),(1097,8670947113974021800089),(1103,67706930159792552986853409),(1110,1035952173807689914),(1111,19647110851789553330733070),(1112,9335137998015014060238),(1113,37783396411920545747304477),(1115,8670960626971927199878),(1117,1414163272303001611),(1118,37781330205429911982964758),(1122,113261778665640),(1128,9187564045424532250829),(1129,1139539913509404845),(1130,131951999713295),(1136,120960977133715),(1145,11806997150253881720864),(1152,126455918198952),(1171,3383583),(1173,139103321710745),(1179,3449209),(1182,72846488039983529633185824),(1185,26599578134303431016497166),(1186,36574286124867380446691360),(1187,1035947773545144347),(1190,123708548259985),(1191,3383611),(1192,1058466873409683663),(1194,127008090284239),(1195,123709890977992),(1197,86441553801713007995387935),(1200,36574286124867380379582496),(1202,1008911880251637793),(1203,11437526296992653131814),(1204,11806479192865622130736),(1206,139104596893867),(1209,725165861937872960),(1210,8154325639884241059904),(1214,1121523864993988761),(1215,19647258394216945615552526),(1217,123708548317337),(1219,6862900447730471485473),(1221,8043492068447883051041),(1222,309514329630138468605683433504),(1224,3449143),(1226,309520072249192106574746091552),(1227,37783396384886302861164573),(1229,9187491964187235811361),(1233,127008023109834),(1237,29319845722916825407553568),(1238,2629943),(1239,1445686270402805782),(1240,26297162157928486757777430),(1241,1292563883072208918),(1242,3449175),(1244,26599578080272879938953242),(1245,15100780697),(1247,16624574865262352122691598),(1248,139104396075177),(1251,9150593984536427307062),(1252,3416445),(1253,9150593972441799458873),(1256,66800678634040638034854036),(1261,1414163272303042586),(1262,74959267578856266007511130),(1263,3416411),(1264,98967590600871),(1265,1139539913442271385),(1268,9150404801458388541468),(1269,1121528812595151024),(1272,2398324453952106733582),(1273,126458467639379),(1274,1134992872366907451),(1276,19647110820264355939139598),(1277,1085495068377948360),(1278,623989789920897730672067838097),(1279,16174620839),(1282,123617277192009961460531234),(1283,1135030266030686301),(1284,1121523865665241272),(1285,9187564045425673248975),(1289,3039553),(1292,37783211994006760236449824),(1293,37783211921949166198521888),(1294,9187564043223227007144),(1295,9298280541963484373192),(1301,1135039612953886941),(1302,2398324455051618361358),(1303,37783211994004011390222378),(1304,1135043456143368222),(1305,3088755),(1306,123708481200285),(1308,1117021363333701687),(1309,1666400589724663858),(1312,76170591763467142023053466),(1313,1396148323836420118),(1314,1116976274834137143),(1316,129207784136843),(1317,1058466322848465038),(1318,1085491219147202705),(1320,1139543212648317098),(1321,203426093613106),(1322,13651730155005782278194),(1324,2213875032013177929754),(1325,1139544862318485724),(1326,7084369466306188484638),(1327,9335106470618532085967),(1329,139104060407989),(1330,136904298946720),(1331,1589803657770450986),(1332,132506990731465),(1333,136905372786861),(1335,9298172442926029996188),(1337,138555109785717),(1338,1058466323049865370),(1339,1040455769877454919),(1341,1116998272919207993),(1342,127007486189710),(1343,1058466323519627468),(1344,130306826485965),(1345,9335169526511544525017),(1346,1058469622188712090),(1349,1058469622188785869),(1351,9335106470618532126927),(1352,123708749914265),(1354,2398324453952576544793),(1355,123709823377553),(1357,517287690242628605853346771535619414253600),(1359,1040455772025569414),(1360,136904298733725),(1363,1135044011470029001),(1364,123709823836364),(1365,13872514559909296537625),(1367,1135044010866049236),(1371,990912329109127370),(1372,9298276025712023183453),(1375,129207314800838),(1376,1139547609419653289),(1377,819734300642762767),(1382,27808651491856696322809878),(1385,11806479192865420607517),(1388,136905372786864),(1389,8523382164185217736858),(1390,11806461178466844016657),(1394,1117025214578606280),(1397,1040449725315334227),(1398,1121523315238363340),(1400,10551947455322220896270),(1402,12765709902292852490266),(1406,4280086028447740739658),(1409,1139539913509298381),(1412,16926990841650492131721238),(1415,37782916774043986778521632),(1416,1121528813870309583),(1419,13892149319),(1421,1666395639909113906),(1422,15101296673),(1424,7084369463005371957271),(1425,1058472920723611849),(1426,136904298954967),(1429,542278793642921171429886263318),(1431,1121523315976364201),(1433,1121530463808970968),(1434,113812742398087),(1436,1058472370632253645),(1441,15101239456),(1443,792358098593123057195991621664),(1445,136905372827879),(1446,445875056015392774),(1447,123709823361169),(1448,123708816728209),(1449,72846488039968136470396960),(1452,36573400654127492019470361),(1453,27808651527870649867649046),(1454,114860719424487787185266717),(1457,12618009843415447429145),(1458,1544767111539646486),(1459,203426094669906),(1461,849303339624973870246088081440),(1463,26297162157928485549760526),(1467,120960977616923),(1468,13893156879),(1472,118761685434451),(1474,12765709898993713274909),(1475,1139543212648267957),(1479,11843895192582221398072),(1492,1040451375187288265),(1497,118211392708743),(1498,7121289988699447361689),(1501,132506990485703),(1502,132506721984657),(1504,1135020366264541245),(1505,37783211944481459865616416),(1507,8707921659766699933834),(1508,1058466873409265803),(1509,127008761258150),(1510,1040450275608019079),(1515,1135039612953878729),(1517,9335137998014946812064),(1518,1139547061341610189),(1521,1139547611097555175),(1522,1044962122311057576),(1525,132506923630797),(1526,1085496717980852429),(1529,1121523315976560841),(1532,1135044010866090200),(1534,1139539913106604205),(1535,1121523865061171353),(1536,11806479192865622130720),(1537,11806479192865622065184),(1538,1121528813870399704),(1539,1139547610493149365),(1540,1139539913106481325),(1546,1139539913106366621),(1547,1121528812863414441),(1548,1121523315305275561),(1549,9335174030110903435433),(1550,309514329630174497402702397472),(1552,616566985867709920896671506464),(1553,1008911880251703329),(1557,15237942900590597832791),(1558,856729466342246424166632448031),(1562,1013430327044595917),(1571,616564265231091863081573466134),(1572,9335169526511544582330),(1573,76170813002772444426264598),(1574,1058470171944542394),(1576,127007486197961),(1577,1058472920723677391),(1579,10551929453568162258958),(1580,614091105937131996633853861981),(1582,129206509101195),(1583,129206509478030),(1584,1135039612953886923),(1586,129206509478086),(1592,225329570665063748400385769478),(1593,1044962121035997319),(1594,106390084357094681826557981),(1601,1855549574715605080),(1603,1121523315305160857),(1604,94908277736063161129214002),(1605,1540281106246066198),(1609,27808651550416138681237526),(1610,3394610784962370650134),(1611,136905372278929),(1615,1080987070233772121),(1627,57128644878783260614418486),(1629,1139547061341659341),(1633,1116992771535577142),(1637,14315123796898967068706),(1638,4612095881731566207007),(1642,14905419607257672720418),(1644,29319808829438023770046493),(1651,8523413693780991590534),(1652,1058470171944542378),(1653,66499000662499789755531306),(1654,13651113082135461191735),(1657,8486367051905931640854),(1658,127008023109774),(1665,986405979695562898),(1667,1121528813870399654),(1673,129207784546474),(1674,113260302041103),(1675,12617969311018801094687),(1681,1085496717980688557),(1682,1062978719843827884),(1684,810742502202261534),(1685,1139547061005811892),(1686,864790096045736000),(1697,127006881923171),(1699,1058466873409249419),(1702,9298167939323516395550),(1705,1139547610761617589),(1708,1139544862318485692),(1709,1139547611096924190),(1713,990912328639144093),(1714,9298140884736309698590),(1715,1121523865665069209),(1716,4612231004014038630429),(1717,129207314800782),(1721,574471885158684338592804446295),(1722,1116991675178483832),(1732,1139543211977072800),(1734,1103500670391722134),(1735,1139539913106628796),(1737,123709756276893),(1745,37783396384898396348194841),(1752,12618117932005862875158),(1754,75263934283211826116313222),(1756,1135044010865787060),(1757,1121521114201645228),(1759,1121530462130839705),(1760,136905372475561),(1761,3039519),(1764,7896044219949998620695),(1766,1035911480870166551),(1770,11437373169657520111647),(1773,5111707018198229858482824394784800),(1774,8892389092256384262289),(1775,1139547609419391129),(1777,1044962122311057585),(1788,123617129618052973334986786),(1791,203423812059234),(1793,127007485730951),(1795,1058466873409659027),(1798,129207314800775),(1799,1121530463808970936),(1801,864778000343892001),(1806,1085496717511073962),(1807,96723215973965195295293472),(1809,15100256345),(1810,9335137998015349203089),(1811,123709554942105),(1813,1013430876934512797),(1817,12765583798204147130397),(1821,1135039057962213437),(1822,1080983767805583387),(1823,1414162721943117850),(1824,94912114086816708076716054),(1826,1121528813870317752),(1828,215421213946507966182341214239),(1829,240186664156269352916145717279),(1833,8043618185727237677083),(1840,132506654679185),(1844,1008911879848984609),(1845,113643491624268673533354039),(1847,916150590515489564037988368414),(1848,1117005969499889721),(1851,131953476337832),(1853,13651032017342168522807),(1854,1855551774074306620),(1858,1008911880251736097),(1860,1139547611097522381),(1867,1139535513248047272),(1870,1008893188419747873),(1871,10588696840927222906902),(1872,8043600154838469697559),(1874,981883686357368922),(1876,9335137998015349399721),(1879,9298275991627162722397),(1880,1135020366264803421),(1881,5829855727767865974814),(1883,1008919579114848289),(1888,8043649714780571410522),(1891,86446239720610821031845910),(1892,9335169526511544303760),(1895,981897980947972123),(1896,86446239810705903323439126),(1900,4462669911486872350414054800654482),(1902,1040455771018895529),(1904,1080981568514433113),(1905,7896044216647773003834),(1907,9150598488137263218840),(1908,9298140883638609731611),(1909,8043492068451037167649),(1914,1035947771532107803),(1915,139103322202272),(1917,128652524380175),(1918,9150593972440189042721),(1922,1117024664017354841),(1923,9150593984536695742522),(1924,9150449851754554531870),(1926,129206508986507),(1933,1139531116342124698),(1934,1035933478015475745),(1937,1062978719843885228),(1938,309521583406471141105561198624),(1944,123709823656089),(1945,8670956116773820285063),(1947,8670879544034679152778),(1950,176479401689170),(1955,1697889498870243350),(1959,118761685377159),(1964,1013430876934234265),(1965,1013430876934512799),(1967,8671010166567827783815),(1968,96718677800160054364004384),(1970,27808651527885493341773846),(1975,864778000343957537),(1978,1117005970171936825),(1980,8892312527214696603738),(1981,1135026966690013277),(1985,15200680130468276559932),(1990,96723215973969593341706272),(1993,37782326473739374294351901),(1994,1058470170803470504),(1996,510089330454341530720602865678),(1997,1558357077675171922),(2000,1040451924875927757),(2002,9298280541963484332243),(2006,4612231004014038671389),(2010,9187564045425672847533),(2011,9187564045425672822929),(2012,132506251927705),(2017,9150296712868308394014),(2018,1139539912234213546),(2020,299610809168213914324107051039),(2026,26297162157915291007500302),(2029,1139547609688113333),(2030,1139543207480066078),(2035,1139534415279677597),(2036,123709487775768),(2040,1558296054712688666),(2041,1139534415279685789),(2042,4464634533428104454169),(2044,12987070831177367224352),(2045,14362820694),(2046,132506654875817),(2047,8043645190834743615543),(2051,9150296712869919252510),(2052,123708548587673),(2058,1711498158918041660),(2060,111830250545357214578073655),(2064,1135033560404074557),(2065,9150593953747551846433),(2067,13651612981694099316791),(2068,1080963976328306711),(2070,15100805209),(2071,1121528814071767222),(2072,1121528814071767233),(2073,27506272462998250329464861),(2077,1032518460753602047669952765978),(2078,963870379506655255),(2079,29622040279825436784189454),(2082,132506990420113),(2083,8301935639966459764766),(2088,5111781304273764267995602778259488),(2089,9150593986729276547159),(2090,856729468851143229779579912251),(2097,1058466873409716429),(2098,1139539913039593677),(2100,9150598470542459920441),(2101,123709756268701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31247548c590b99 0x12a40978f65061a 0x6408990530a12 0x42c2d281c307ba) (w 0x3fec00e8069018a 0x20c420f80f48227 0x157c0418ffd0936 0x1cec1e6830d1286)) (q (w 0x19c0a680d10952 0x31408581131102 0x740e183dd1ff6 0x4112062c0690b4a) (w 0x339c04e84950bfa 0x33d438e84270012 0x1c3207ac42507ba 0x44e323834f1e8e))) (q (q (w 0x47647787d711e2 0x2ae42b2834f0255 0x4740b68acd1612 0x1844d1807908aa) (w 0x70c07a80f7010e 0x640da84ff084a 0xf744aa801f05e2 0x4760628069003a)) (q (w 0x21c18f806100f1 0x224407b86470aca 0x70c00c81b501ea 0x255400f84ff00d2) (w 0x220444783dd018a 0x1fa034c01d023a 0xd0c3ac83a50dfa 0x41442d586a700a6)))) (q (q (q (w 0x230c7bd8a73119e 0xbc445f88cd1072 0x3b42cd89d080a7 0x3aa446280d9098e) (w 0x404029830d0c2a 0x1f4c10a88c901ee 0x740e18ecf062a 0x21f446683dd10c6)) (q (w 0x3b42043c0691196 0x70c767887d1d3e 0x3a5c3bd8a54818b 0x3aa445880550b7a) (w 0x21c02987f50c2a 0x233441c88c31192 0x232c0e18ecf117e 0xbc406281070202))) (q (q (w 0xf74431801d10fa 0x1040e9405380d2 0x14ec268883b1db2 0x1f430980ef0f6e) (w 0x10627c821500be 0x1c2c02fc2cb0715 0x1fd42b380550f4a 0x2f3427c84a30082)) (q (w 0x41c02984ff1752 0x1f4c06280f70202 0xbc40f483151ff6 0x218c46688bf1d9e) (w 0x2324461887d1072 0x740e183dd1196 0x2a4798404180d2 0xc540c787e31ff6))))) (q (q (q (q (w 0x1ae4476888d1242 0xf7447c891b10e6 0x1f2a029c041003a 0x3fec2af822316b2) (w 0x394c4aa85b10b72 0x7c43a886910ce 0x2934430405587ba 0xc243f085d71f72)) (q (w 0x247447582f102da 0x70c1ee88f71116 0x20c10e871080d3 0x191c3b781f10ff2) (w 0x239447788f111c6 0x23f2043c2f11082 0x16c44ed8ced0cfe 0x1b342af87050eee))) (q (q (w 0x4c44ad8f6509fe 0x42c043816d0952 0x18fc6e18ec6810f 0x1a4c1fd864505ce) (w 0x3aa462485bd1d2e 0x1a408580870c2a 0x104029805505e2 0x1841bd4087803a)) (q (w 0xc547d687d90ff6 0x238c07588fb11fa 0x3fec0da80f5031e 0x15403481c3010e) (w 0x21e00e804100a6 0x1f344dd8a4d1bb5 0x22042548891089a 0x29a41458b868153)))) (q (q (q (w 0x2a418686151062 0x220c0c78ffd1ff6 0x1540348087111e 0x10400e81c300a6) (w 0x290c37e80b280a7 0x26ec3eb8511069e 0xbc4478876f0ff2 0x19ba02acd890216)) (q (w 0x2302034c1b90a46 0x642020c0530082 0x42c062408780a6 0x21c1788053003a) (w 0x3fec03480c48153 0x10404382f10152 0x14c43e8053003a 0x634706823a803b))) (q (q (w 0x106233891b189a 0x40ec49140539196 0x12a406986cd1eca 0x2bb2034c10b12b6) (w 0x3fec043c42518ca 0x1ae4476888d00d2 0x14c48d88f910e6 0x3d92034c01d07ba)) (q (w 0x42c25481311c46 0x23b4446818f1ff6 0x14c1ee891b10e6 0x38ac644405380d2) (w 0x1b342af8705119e 0x4c44ad8f6509fe 0xbc40e184a90216 0x14e02988ca80d3)))))) (q (q (q (q (q (w 0x287c53f8fa512a1 0x11946298c5111a2 0x219c06988768153 0xc41c240b390d2) (w 0x95c478864f0716 0x18fc11682c904b2 0x2cc178811b1cf6 0x1b3c38287771322)) (q (w 0x33c2ef8ec70d9a 0x70c1ee8ffb11a2 0x342018cbbd06c6 0x33c4418ee30bbe) (w 0x2c447fd88d10062 0x282c0548be50b7a 0xd8c0e183dd2062 0x740298dc10bd2))) (q (q (w 0x14dc4fd90628063 0x4765ff80b38a32 0x16aa097c5fd1695 0x1d3c4ed863f0cfe) (w 0x1b3449387050eee 0x4bc595814902ba 0x233c2de88c10fba 0x218c08582f106c6)) (q (w 0x874532413187ba 0x1dbc3fa811d0262 0x17a45f28ffb0216 0xd8c46788c91b82) (w 0x218c178801d00a6 0x476018887d07ba 0x1f456c875d1c39 0x154c3fa84af1a8e)))) (q (q (q (w 0x230c460812f017a 0x218c17888cf1072 0x6b40b4887d07ba 0x1343d840bd86c6) (w 0x232408e80bd02ca 0xd8c0e183dd17ca 0x740298dc10bd2 0x14a45ff404d8062)) (q (w 0x42c07d8ffb0fa6 0x21f443182f1018a 0x17a4018804d07ba 0x16e200ec01d00a6) (w 0x1c0ed8a8b14fe 0xc04a8f328063 0xc40c688f90e4a 0x13648d801d08ce))) (q (q (w 0x14e2f18b35153d 0x42c7ea82cd1361 0xb3437e811a817b 0x16f473d903f0efa) (w 0x12a405e841900a6 0x223417986b911da 0x74070800702ae 0x3e4a026c04d07ba)) (q (w 0x248c25480538ada 0x13d2062c8ed1006 0x26ec3f7411d9646 0x1ea40f281df0f9a) (w 0x4fe55086f48263 0x23da026c04d1195 0x175455f400f801e 0xb244df4145977a))))) (q (q (q (q (w 0x191c675815d0112 0x30c27a878d0f6a 0x51474e80252046 0x3134628809f0152) (w 0x55c08581c308ca 0xf7407082f1000e 0x30e026801d001e 0x20ec26783c90891)) (q (w 0x76c11985570376 0x3be0778d47000e 0x1ab4382805f039d 0xff202fc6fb0dee) (w 0xcfc16482cd0de2 0x52602f8a430236 0x418c03e80ef02ba 0xb9c3fa86ff09ea))) (q (q (w 0x23043e9800303c6 0x42c0ed80c30302 0x384178800702ae 0x74026800f07ba) (w 0x3b045da898a8007 0x70c0b680eb1d4a 0x76c0a440c383b6 0xbc400381570216)) (q (w 0x1bd2077c3dd01c2 0x18d430c80ef0186 0x1340078e6105ce 0x350a061c003003a) (w 0x46c81f841904aa 0x12a402f8089017a 0x9447180eb0f6a 0xbc400381570216)))) (q (q (q (w 0xc00e83dd01c2 0x18c78340038186 0x191c641406389fe 0x220444788911856) (w 0x2b641fd84750bca 0x21f47308bbd0222 0x1ea41738063001e 0x220c1fc898703da)) (q (w 0x55c0ed81c30006 0xe026801d000e 0xc45eb89570b6d 0xb72031c1db1dee) (w 0x2334539801503d6 0x18c77b8a6502ca 0x384003815703b6 0x5b4036401587ba))) (q (q (w 0x20fc4dd87f880c7 0x20c03188f11dd6 0x13fc173855f0622 0x16e46c4855b0b6e) (w 0x55c08581db0386 0xf7407082f1000e 0xb24166828480c7 0xbc4085805f0236)) (q (w 0x540318ecf00db 0xf74070810b0386 0x13400e800702ae 0xb9c2ad40158006) (w 0x5405ec1db0262 0xe00e804d0006 0x245200ac01911ed 0x31344a340198006))))))) (q (q (q (q (q (q (w 0x1b4a00ec5c1118e 0x13c403e83751b1a 0x6b44638bed0fbe 0x42c7fd80fb01ee) (w 0x5400185c10356 0x2e0409a404d8032 0x246448b85650536 0x31345f688e90fbe)) (q (w 0x3ec7fd804d118e 0x6ac17880f70216 0x5400e80190b82 0x1c1471f404d8006) (w 0x72402f86cd066e 0x54178801d009a 0xc1ee886f0006 0x76001801c809b))) (q (q (w 0x136001804d11e9 0x74036405f801e 0x384003815700be 0x222200ec04d07ba) (w 0x7600e804d8006 0x17e00e81430de9 0x15fc53f82250139 0x119c7068d6b017e)) (q (w 0x27600188c680db 0x1b60e1801d00da 0xc1ee866f10dd 0x3fea061c01d1522) (w 0x17c477821d00aa 0x5b437a8e53027e 0x390202ac01d07ba 0x2d7443b405f85e2)))) (q (q (q (w 0x50c55488530fda 0x157c7f840eb87ba 0x3ac00f8ffb0b62 0x27244c8805f10ce) (w 0x1b34367870513be 0xf7400e80c30392 0x1b402680550006 0xc2e08bed0032)) (q (w 0x15643e804d8032 0x40247988523085d 0x17e001801d009a 0x22fc466816d0629) (w 0x3fa43d8821d06fe 0xf7400e81c300be 0x1b400185c11162 0x17e02a8019009a))) (q (q (w 0x3fec00e8069117d 0xc2e088b100be 0x15400c804d00da 0x13600183dd10de) (w 0x7401880630179 0x6600c809d009a 0xe00c80031225 0x660868b4d1cf5)) (q (w 0x2afa00ec0031049 0xc604f86151776 0x1361ef8015003a 0x51a02ac0031041) (w 0x1d643a786af0f3a 0x3fec4138a310172 0xbc402a8c530152 0x54001801d101e))))) (q (q (q (q (w 0xf7c02680031036 0x17e30a8f22809b 0x3fec17d85090d1d 0x170475481b51d2e) (w 0x206440d880900be 0xc1b188270c2a 0x1f1202fc01d061a 0x3dc030811300f2)) (q (w 0x20647d687e901ea 0x18e28480b480c3 0x203c40480611ff6 0x3aca030c0031032) (w 0x3fec468868f019e 0x1844138b110bd2 0x20a440c88091042 0x17c6a68003104a))) (q (q (w 0x54001881b009a 0xc182401587be 0x561ee8015009b 0x340a026c3dd0099) (w 0x26004818b08d6 0x17e1788e7b0125 0x18625a88e109f1 0x5400183df1029)) (q (w 0x761ef801c802b 0x1a63f387eb11e1 0x1541088bdb15c9 0xf7c02a406d8c2a) (w 0x2994537804e80ab 0xa4a03cc37f0b6e 0x1c0ab409391a2 0x27e0a28c4c813b)))) (q (q (q (w 0x4f401f8a631a51 0x5432d88250c2a 0x28cc33240bd8006 0x2ef404f85e51cde) (w 0x28c40128825102a 0x209c28480bd1052 0xbc440d8015013a 0x27e0018055101e)) (q (w 0x2f62f7815b0ced 0x9441285e91779 0x206c02a8015013e 0xf7c00a800f0006) (w 0x255401a4015809a 0x52026c4ff0a16 0x174c6ac409f8206 0x32ec1e384f30187))) (q (q (w 0xc340368ea91a52 0x1b600e80150006 0x3fd402789830f89 0x63c40c80350b6e) (w 0x5400183dd013e 0x2052067c003102a 0x1fa47d68819013e 0x28c402a80cf043a)) (q (w 0x203c00a806d1052 0x208a036c003104e 0x1b61ef806d0006 0x146c2468f5b1029) (w 0x40c42f483631416 0xc00e806d00aa 0xf740018305002a 0xc00088208007)))))) (q (q (q (q (q (w 0x760b8823e802b 0x180c147860f145d 0x27202ac4650c1a 0x20646a68a1b0ce2) (w 0x2452036c829073a 0x35aa04fc5c11892 0x14245a940cf8136 0x3be3aa80b881d7)) (q (w 0x281a07ac0031141 0x1dfc416871901de 0x3be1a4880713ea 0x191c02a86d911d1) (w 0x1c544e485c105e2 0x24644448f61073a 0x23d446380f5013e 0x23a42b2867080ab))) (q (q (w 0x9446380971ad6 0x27c48c8889073a 0x5402a80f5013a 0x16d202ac91711ea) (w 0x1160ed8ff3008a 0x214c48a8a970565 0x27e00a80550006 0x13fc2af901516a5)) (q (w 0x44e10485b90b6e 0x2d0c2098a7f0b41 0x3bd208dc5b90b6e 0x231c2e08197115a) (w 0x44c00188a11112 0xe747b087151392 0x222445089190692 0x154001809f122a)))) (q (q (q (w 0x7f43dc4113802a 0x1c440cd8097018e 0x169407a88c70236 0x27c08981db002a) (w 0x15648b8055122a 0x3dba04fc00307cd 0x14d4225864b16a2 0x86c1bf4045808a)) (q (w 0x76c1b98b1c81eb 0x46e104837e8227 0x115a098cb0310c9 0x17f424c413582d6) (w 0x226c0698898827b 0x1c4c3c88a9a81a7 0x4fe385894f0eaa 0x1f3477180ff01bd))) (q (q (w 0x37e4418329006a 0x1cfc1a380ff106d 0x1cea034c0690fce 0x193406041438a16) (w 0x26544d58b0f08fa 0xe141618291131a 0xbc41ce8565027e 0x228447a891911d2)) (q (w 0x170409888ad1112 0x30602a89150006 0xfda09fc0030159 0x3c448087230076) (w 0x93c3e18b390e3e 0x38c64b80971142 0x4fc62e81db004a 0x1c001891500aa))))) (q (q (q (q (w 0x2282012c8f50182 0x222448c803b8afa 0x15448a81310006 0x24a060c5c1189a) (w 0x389a049c1db000e 0xb1452c40e38a6a 0x3bd43ef8703068e 0x207c44480e31142)) (q (w 0x4c462680c10236 0x9404980030b82 0x3562012c055122a 0x3fc45e4055872a) (w 0x944634093868e 0x30607c88b6804b 0x381a071cb651b61 0x28c403640f1823a))) (q (q (w 0x278c7f3406d904e 0x21fc0998f58823b 0x3ac01a413393c6 0x16a44148615036a) (w 0xca44138a5d01b6 0x940068811101e 0xfc087413f8006 0xbe42d4410f861a)) (q (w 0x23c407f80e2828b 0x1f544ba405180a2 0x2c846968511170e 0xc3433e83290f9e) (w 0x201c0fb87c081c7 0x52600188a4828f 0x109424d80990bf5 0x3441281291196)))) (q (q (q (w 0x29da04cc003004a 0x13a48138e6b04aa 0x1cdc3ce893712ce 0x53638987170dd6) (w 0x1b7412982c50b31 0x1ff41f983971996 0xd2417884a9029a 0x1c9406788ca829b)) (q (w 0x3c140a688ed0012 0x4a447c8099006a 0x20941948851120e 0x22340018025001a) (w 0x23b204cc9210292 0x1f8c8148b6b1b62 0x3f9c08e84ff20d6 0x24ac81440cf8b2e))) (q (q (w 0xca40678803074e 0x5143f940cf8692 0x11dc01a80cf1246 0x3441283290692) (w 0x22341788003004a 0x26649081490132 0x23e2067c11d0265 0x34412811d815e)) (q (w 0x4ce04c8003004a 0x76c06780e70b6d 0x39e2328d02819f 0x1bf435782c112d1) (w 0x31320a2c39d0e36 0x18fc47681578b7a 0x197c0a2877d1636 0xbc446580cf1246)))))))) (q (q (q (q (q (q (q (w 0x20941a48133111a 0x2740018025001a 0x26649081490132 0xc344e08b871a59) (w 0x1bf43ce807e819f 0xe841d287590e9e 0x22643238bc31ff2 0x20cc0da8c531152)) (q (w 0x33a03fc2f1113a 0xc444c868f0abe 0x9406d80031066 0x11940bc8ada819f) (w 0x22cc44c87f10267 0xd406788a9024a 0x226c44a80db00fe 0x229c43c80990652))) (q (q (w 0xc012800d1022 0x270453d80e280ff 0x169445383291256 0x38e7fa819c819f) (w 0x191c08188991ad2 0x63c01a80cf1152 0x2044178807f112a 0x341948879114e)) (q (w 0x1fe04c8003004a 0x6d401881bf1101 0x33e43e80030356 0x157c2b280bf1101) (w 0x33c4488647128a 0x14c4441887d00ce 0xe12033c003111e 0x18fc164864500aa)))) (q (q (q (w 0x1bac4a7879d12ce 0x1561788b470e26 0x1c6c3a3815920a9 0x12a473d877d0ef6) (w 0x6d4018803511de 0x6ac2de8055119a 0x9404c806700fe 0x4fc40a40bf8652)) (q (w 0xc012800d1036 0xe141648966819f 0x1c4c1ce86eb129e 0xca400181b7119e) (w 0x190c2b48aea824b 0x2b74389879d18ba 0x4fc01b87c0827f 0x46427f85bd0b52))) (q (q (w 0xbc41948955084a 0x4cc47840378692 0x243c08b80ef029a 0xca401a88fd10b2) (w 0x139c3be8a3a81df 0x3bc2d488bd028a 0xd240928037006a 0x33c17880250652)) (q (w 0x3fe41618a66806f 0x314c27f88ef183a 0x3be1ce88cd12aa 0x3cca099c1790f19) (w 0x3cdc31c413f8136 0x2afc52085d51c3a 0x4cc09f88b713ba 0x119c2328c4d18a2))))) (q (q (q (q (w 0x22ec00c41338a7e 0x1c4c082877d129e 0xbc460088bd028a 0x18445874019873a) (w 0x1b7428286a51996 0x16b2082c75f0ec2 0x1e44601814d82e6 0x1dec3ce871b0eaa)) (q (w 0x414129805f0efa 0x141c00c83450682 0x23bc3fb868f0a02 0x249407780350266) (w 0x215448588fb119a 0xbc405f80cf006e 0x264012832900ce 0x83c764403780fe))) (q (q (w 0x118c713405f9b12 0x113449e87cd0c2e 0x12a402f88910c8e 0x63c08180351102) (w 0x34194880f10fa 0x26401b8003004a 0x152033c07f0692 0xc6a02ac1ab0b7a)) (q (w 0xc028881f1dd2 0x157c50d40bf8692 0x191c1ce80a2819f 0x63c0818035017e) (w 0x19c1788055024a 0x26401283290692 0x33202ac03700fe 0x2494254809300a6)))) (q (q (q (w 0x40c02f803511de 0x209c46682f1031e 0x1fc01b8055111e 0xc012800d0652) (w 0x2bc44140378132 0x7fa029c00301ae 0x2bc44d4055821a 0x398408740679022)) (q (w 0x54c250407f92ca 0xb241f6838b072a 0x238c1788599058a 0x1abc4e588c10062) (w 0x238c813877d0e36 0x1fc05788c10062 0x2740d585bd00ce 0x3404c803700a6))) (q (q (w 0x1fe19480250006 0x3a1403681111d6d 0x18fc0ab88e280db 0x191c0a2877d2032) (w 0x1b405788c111fa 0x19c178809d0692 0x3401b805300fe 0x23ea029c003004a)) (q (w 0x340298827015e 0x14e01b8003004a 0x19a4033cc2b0f01 0x13fc2af864700db) (w 0x16e42db88811122 0x203c43e810300be 0x34194888f0a62 0x2740ed8003004a)))))) (q (q (q (q (q (w 0x1fe04c8053006e 0x28e65d84f30b71 0x514081877d1cdd 0x29744088829102a) (w 0x38a05fc2f10652 0x40c32388991f5a 0x1e2a066c8951152 0x1f4c4678aab028a)) (q (w 0x35e1a4820d0206 0x1c440288097028d 0xd2404e81db119e 0x1e2c816866880a3) (w 0x35c0288647028a 0x27405f80cd0692 0x25a2028c1db0146 0x94438989bb14f6))) (q (q (w 0x13fc2af80971856 0x16dc38888ef05a2 0x2334081855b0b72 0x1444538827124a) (w 0x274029807f0146 0xca404c803703b6 0x360018025001a 0x1d3c3c8814d07e1)) (q (w 0xa4400e40378e26 0x253c02a8385070e 0x14646ef401d8dd6 0x14e5818aec80a3) (w 0xc27881af0349 0x27a03fc025001a 0x314415f40998652 0x2b0403e40a3916e)))) (q (q (q (w 0x2f433c40bf89e2 0x186c34940bd8a32 0x33632983cf00a2 0x2f1a06bcf9b0c11) (w 0x162422f86971792 0x16f403f40e38c36 0x9400680030362 0x4a409f872480ff)) (q (w 0x38c03f80091196 0x14c46540098132 0x176c13e867480a7 0x61203fc5f10bba) (w 0x1443f18ee12052 0x1fc4468e7711da 0x940068d250c36 0x38e19480350292))) (q (q (w 0x12142f7815b12d9 0x234c7ca8be50c0a 0x38c12682470c3a 0x34012832900a6) (w 0x2ea405f40538012 0x75c38e40bf89e2 0x94465812919ea 0x3f142e7829c81c7)) (q (w 0x173464385190c36 0x38cc3f18803019a 0x1dec39e874716c6 0x223447684a91cf6) (w 0x38c01a85bd1196 0x24029800d004a 0x31c2066c3290132 0x16b47f8854302de))))) (q (q (q (q (w 0x38cc4018c150abe 0x1bf43a3875500aa 0x12a473d877d0ef6 0x214444682f311da) (w 0x16f40718035019a 0x264194800900a6 0x940068be311f2 0xca405783e68013)) (q (w 0x23e400480250006 0x26012800d17c6 0x14e4f08bcb0351 0x19cc02ac5ef0515) (w 0x1fc02986531fb6 0x186c69240538896 0x1545f2405380a6 0x156029824711a6))) (q (q (w 0x3f6c531861b0895 0x33622585b080ff 0x363c04c817907a5 0x1fc00180cd150a) (w 0x38e00680090b02 0x38c5fe845f0199 0x38e00680090b02 0xa2c22580510625)) (q (w 0x3be2e6807f0b26 0x22343e980ff0101 0x8c2f08419117e 0x321c01a828b04fa) (w 0x2fc0668a091836 0xca400480550896 0x9400685f101c6 0xf4c08d80988103)))) (q (q (q (w 0x2042c982491b1e 0x94006805501de 0x15600480030652 0x20600680cd0011) (w 0x20414580231195 0xc34012800d0012 0x116c465408180aa 0xc34040859317fa)) (q (w 0x3492004c00900aa 0x8d202ac0090c56 0x13c40ba80611492 0x176c216803302d2) (w 0x1542f48d070152 0xce0128009001a 0x12b422f861f0345 0x1822019c0090066))) (q (q (w 0x232c2338465053a 0x186278814080ab 0x206004862b00a9 0x2667d2848d0aa5) (w 0x940068b4b0101 0x6840028d02817f 0xba436d85a304c2 0x135c399844f13fe)) (q (w 0x26455b89fb0d52 0x17a403080bf0bfa 0x3419480030102 0x1601980250012) (w 0x1545408fa11195 0x142978005004a 0x36fa002c025001a 0x1a447e40338a32))))))) (q (q (q (q (q (q (w 0x23b4666882480ab 0x2234030c8a51246 0x20600480698006 0xd041a2801d006d) (w 0x1a3c28080190a0e 0x662b2839d05e2 0xd467a809b0311 0x4a449188ed0032)) (q (w 0x22344288907114a 0xca400188f90102 0x12a00ec009004a 0xc00e811d0006) (w 0x14465801d804a 0x3914643858e8103 0x1400480df0a32 0x340408b1111a2))) (q (q (w 0x15946104099804a 0x321c1b78a1c8137 0x22a205fc5191c8a 0x15940a1405580aa) (w 0x226c44c87cf1642 0x1f6c3e38018819b 0x33404987d70fb2 0xd417880bf00aa)) (q (w 0xc58888d10132 0x20400280090652 0x13e200cc025001a 0x2446740559f4a) (w 0x104455740938032 0x2662f480bf0a52 0x21f44608f7b1841 0xc00c8093112a)))) (q (q (q (w 0x14004800d004a 0x4f45a540058102 0x39a431b80971bc6 0x17a446880bf1846) (w 0x2bc75b4019800e 0x20400280191182 0x3401283290006 0x29ac020801c800b)) (q (w 0x232c0028025001a 0x14012800d14d6 0x16d40e883e6800b 0x119422580f90ab2) (w 0x663d68003186a 0x64004800300c1 0xca4012800d000a 0x46c062401d911a))) (q (q (w 0x2444682f1003a 0x1400c87ad006a 0x761948025001a 0x1ef2020c0030dad) (w 0x46c4fe880303ee 0x740ed8041114a 0x1400c80090006 0x282c1948025001a)) (q (w 0x232c002800d004a 0x245fc85b08033 0x3401285e90a36 0x2002002c0050032) (w 0x28c2004c7e102c6 0x12ea006c0030002 0x3c6c0dd84d501ca 0x1448d40198b1a))))) (q (q (q (q (w 0x1eec0fb8800803b 0xc00288a2804b 0x1861938d2c8083 0xc00080051045) (w 0x8140bc80188103 0x1a3c3f0839511d6 0x46401a80ff105a 0xca42df80710036)) (q (w 0x6648e8a39109a 0x1c643aa801b0b55 0x36c00c88010efe 0x23dc4458a39123a) (w 0x1400189131192 0x1400780810082 0x2aa42c280348033 0x1c4c5c786eb0c42))) (q (q (w 0x297c3f0800909fe 0x36244958209151e 0xd2448988c91116 0x1400c80810082) (w 0x1448e801d0652 0x6600289128013 0x6e0028329205d 0x2600c801d0012)) (q (w 0x222a038ca05054d 0x36c2d44081800a 0x23dc48f891d1472 0xc02080811192) (w 0x3c00c8009000a 0x255c0484041800a 0x7400c8bd70eb6 0x247c44580031146)))) (q (q (q (w 0x28e451a8009000a 0xc0008823123a 0x2400c804117ae 0x92040c01d000a) (w 0x156c51a8ee700b2 0x1c46488a31046 0x1045eb808103b6 0x2400280030002)) (q (w 0x7400d801d0032 0x101c03e40058032 0x21ba004c1ad09e2 0xf9400a4019800a) (w 0x359479240158032 0x6e0da8c531052 0xbec3f481bd14b5 0x12a43478cd90abe))) (q (q (w 0x185401485bd023e 0x36c00d8ffb0356 0x202440688251036 0x209c4078811000a) (w 0x760018001002a 0x1a9c40c855f008d 0x74414839d016a 0x206c06d801b1ff6)) (q (w 0x203c4048811104a 0xc0008015104e 0xc09c80148037 0x401c7dc87e8804b) (w 0x9441481990bfe 0x40c7fd88190952 0x203c4088825031e 0xc0008015104e)))))) (q (q (q (q (q (w 0x17ac02d8d648053 0x20a4639839d0d4e 0x206c00e801b01b6 0x209c00a88250052) (w 0x144068811101e 0x441180030002 0xfc06c401b8006 0x3e0a00ec0031d0a)) (q (w 0x3594006839d1856 0x36c40c801d1052 0x259440d828d0222 0x144068c231d0a) (w 0x274408880f104e 0x441280150036 0x30ac73e400d8006 0x13fc40c855f073a))) (q (q (w 0x16e408185b71052 0x54412800d004a 0x4408880f104e 0x6c04e81db0006) (w 0x3600180011046 0xf9400dc00510e5 0x157c792401d801a 0x119401888b710ee)) (q (w 0x2174001885f027e 0x21d400a80db001a 0x284c70f4025800a 0x191473083950c7a) (w 0x296c06c81530b7a 0x21dc2af87ed0356 0x2d434784a90ace 0x25547fd802510ce)))) (q (q (q (w 0x20ac001885f003e 0x1443a801501b6 0x7600e800510d2 0x74012c3e50019) (w 0x740028870803b 0x16a200ec00d07ca 0x389c83488770e1e 0x7c43985b900be)) (q (w 0x2174001885f001a 0x1400a801d031e 0x56012800510e2 0x1400a83e510e9) (w 0x94070400d801a 0x28a006c005001a 0xda405e401588ca 0x1f8c07e8136803b))) (q (q (w 0x1ca40e24025993e 0x3f1430d828f02be 0x12a40128799003a 0x223441288ed0d72) (w 0x540438ffb0292 0x3404f80c90006 0x119c090401d922a 0x96006809f0192)) (q (w 0x23e449183ff11d9 0x22340a48025003a 0x36d419e401d904a 0x36ec73b825d1832) (w 0xbfc2348bfd00a6 0xa2c03f80850e4a 0x2454011809f0192 0x302011c01d001a))))) (q (q (q (q (w 0x3404f80c908ca 0x940118068804b 0x23e200ec01d122a 0x209400e814903de) (w 0x96089899a8047 0x34001801d0046 0x4c448c401d9236 0xec00685c1003a)) (q (w 0x17040018c4d1112 0x234443240239226 0x2cbc53589e08053 0x301c01485bf1a0e) (w 0x3a201dcb110bd2 0x29ac42b8a1d007a 0x30842bb880102fa 0x222c47b88a3123e))) (q (q (w 0x2cbc5f98235143e 0x2a423385bf1a0e 0x8c01d85e90192 0xc006809f003a) (w 0x372477180d0807f 0x34a020cffb1106 0x3fea023c8a90162 0x14e0068b1109b2)) (q (w 0x25fc06e808314f9 0x29ac1688f7906be 0x3f43c187b30c6e 0x14c666839d0fae) (w 0x1ba44688041008e 0xec5888ffb0bd2 0x3404f801d0046 0x23aa020c03f0006)))) (q (q (q (w 0xfc020888b024e 0x3400180230076 0x208401fc01d013e 0x353405488228083) (w 0x204401d88291842 0xc01f880f0082 0xfe00e809f001a 0x12642db80ab05d1)) (q (w 0x318451585bf1dba 0x29ac5058ad90076 0x27c00180230bd2 0x8e00e803f001a) (w 0xc9403d803d0381 0x383c4fd80bf143a 0x17a453587991c8a 0x25941b48c97015a))) (q (q (w 0x27c0018c231d0a 0x8c0ed800d003a 0x340018023004a 0x6c011c3e5003b) (w 0x3400f81948037 0x2a4433403b800a 0xec00c88770136 0x2174001885f001a)) (q (w 0x40bc437403b800a 0x6c00288690076 0x62011c023001a 0x40ba00cc01d07ca) (w 0x8c505801d07ca 0xadc00d800d0032 0x232c006c005003a 0x6e4a690468033))))))))) (q (q (q (q (q (q (q (q (w 0xc000800d1029 0x7600688c68003 0x8e001800d1129 0x7400c85e903b9) (w 0x1e8a01dc00d0002 0x157c0bb842d025e 0x23044678c211d62 0xec46480d510c6)) (q (w 0x14001887d0046 0x6400e8001001a 0x3400288628077 0x2d2c3118a1c807f) (w 0x301c744844b182e 0x5a459240418bd2 0x7401d803f0082 0x52a023c0190002))) (q (q (w 0xe7407e8557067e 0x1f4c0398e451f4a 0x16fc06a851b10fa 0x11c7fd842d119e) (w 0xfc6b380410046 0x42f4800d0006 0x205401d8019003a 0x11403c4023801a)) (q (w 0x3b403d81c08077 0x36e450f8519007a 0x3a141b487991c8a 0x3840ed80031846) (w 0x2c2f480050046 0xf60008019003a 0xf42db851b0919 0x34005842d0b7e)))) (q (q (q (w 0x17a4011800703b6 0x2e00c801d0002 0xc4b287430075 0x4011800b03b6) (w 0x22646d887ce8003 0x141f288628007 0x22a2000c001001a 0x16453889b18ea)) (q (w 0x2005c37d0001 0xbdc000400d87b6 0x761de80008033 0x2011c3bb0001) (w 0x60c000403b8532 0xfe0bf8000807b 0x2020c17b0001 0xf0c00040458726))) (q (q (w 0x2e005822e808f 0x2029c3e10001 0xe44000405b87c6 0x1a61c6800080bf) (w 0x2039cc090001 0x1e3c0004079996e 0x1fe6a9800080f7 0x2040cd630001)) (q (w 0x348c00040859bba 0x24e05380008123 0x2016c02d0001 0x10412240018092) (w 0x212c44c403f807e 0x15dc353404990be 0x21dc3f689c710d2 0xd240a7409790ea))))) (q (q (q (q (w 0x217c28481508137 0xcc204fc035114e 0x34aa051c2ed0682 0x1704528861500d2) (w 0x231a034c913122a 0xddc25c40a78262 0x244a056c0350157 0x24542e08069014e)) (q (w 0x3ec4d981cc80d3 0x1c62218070814f 0x29d43af857911d1 0x28ec31f84a304a6) (w 0x100c389832f0f3a 0x96416283f313f2 0xd243238849118e 0x12d47a78236815f))) (q (q (w 0x33a46b5846714fe 0x1c433440b194ea 0x1c4c3c087fd0cce 0xeb450d40718692) (w 0x31c1a585650d3e 0x2bc4051816b01f6 0x2c447481cb039a 0x2fb4057809b006a)) (q (w 0x249c1a485c1118e 0x246432380710dd6 0x1c8a04dc84911fe 0x3c345d981230b96) (w 0xbac01a80f70fbe 0x375419a8a950f72 0xb1c051c08912ce 0x1bac04d8083059a)))) (q (q (q (w 0x191c1a4826500e2 0x245c48c88a11202 0x231c5f6884911fe 0x24542e0809100d2) (w 0x244c4378821001a 0x22464b87b88163 0x42c0568dcc816b 0x94c529867a815b)) (q (w 0x28143ef87610a32 0x12fc4508cf3145a 0x23fc4248333067e 0x1b343bb85f504ca) (w 0x2d40e686cf1322 0x27e425f88a08183 0xb1405680c10656 0x30605a8c970bea))) (q (q (w 0xe54167828f0089 0x344508cf305ae 0x2644355833705d6 0x2b40e686cf0da2) (w 0x2d464b87b90182 0x24403489191202 0x170448a80b100ee 0x1a643789131042)) (q (w 0x3c740f081e7018d 0x1a400680779142 0x2a9c27240699042 0x2c61b785190cee) (w 0x208416689f10fbe 0x17044638bed1142 0x2600480348183 0x3252062c773059d)))))) (q (q (q (q (q (w 0x23d420c84550aca 0x23a4526849b0932 0x20c0448d6b0f72 0xdbc004810b018a) (w 0x2fb448c8a950fbe 0x1a446380c10b82 0x3448a88a11042 0x1f7c1a380a68013)) (q (w 0x2fb44f586550066 0x170446382c5058e 0x2454034800905a2 0x2600688a11042) (w 0x1f7c16182c91529 0x241478d130162 0x208448a80690b82 0x1fa004c00d1142))) (q (q (w 0x245403480090c2a 0x1b9c05782ce8013 0xce1a483f30e26 0x208404182cd0145) (w 0xfcc38986eb118e 0x44005407f8692 0x8f4080810700ae 0x26c0e684030066)) (q (w 0x1c4c5f6892700fe 0x24542e083f3118e 0x245c1a488211092 0x246400688a10012) (w 0xb54163809a8017 0x228441089150016 0x2e0048917001a 0x18546ac86451279)))) (q (q (q (w 0xd24005801d0023 0x1a44508009122e 0xed2004c00d122a 0x24437400b8202) (w 0x1dc41040099226 0x3fc2004c009001a 0x23a47fc85070d46 0x312c1d7803d018e)) (q (w 0x28423c82d90d12 0x246447f884902ba 0x1c4c36689df1142 0x27c2019c9270e9e) (w 0x15e07d83470a72 0x199c038827107e5 0x245c323834900d3 0x1c4c02b87df0162))) (q (q (w 0x1b3c49389371322 0x246447f88490396 0x231c5f6800d1142 0x1fe2e0800902ba) (w 0x4ea04dc9f30ef1 0x1ffc8108339002e 0x2ecc391803f0176 0x23a420c809b006a)) (q (w 0x2243dc8d6b0936 0x2924181807f0106 0x246447f88490b82 0x574463800d1142) (w 0x191c03840178012 0xd401987b8807f 0x245c05680ab192e 0x264402b87df007e))))) (q (q (q (q (w 0x21240e586cf124e 0x574450891911fe 0x265c063403384ca 0x7241638af501f6) (w 0x249c3a088e908aa 0x245c01f8d6b0932 0x9940198083016a 0x228446380171202)) (q (w 0x3442488ff1232 0x240ae85c10122 0x5e48a886f1042 0x24542e0805f14a1) (w 0x2648980170012 0xd45268e4b11ed 0x9ec21287e11472 0x2de477d88a3152a))) (q (q (w 0xb3416388c91236 0x5e00685bf0012 0x22bc085802b0069 0x3446488a31472) (w 0x2400b891b04f6 0x5e43888230b7e 0x3b245a98059200d 0x205c075881b07f6)) (q (w 0x18540068811036a 0x356c7ee8f09102a 0xce0048017001a 0x209200acf5f0029) (w 0x1c4c0d940338066 0x2da02cc1cd124e 0x54a02fcbdd1506 0x2bc43fa8047808e)))) (q (q (q (w 0x6cc45f8713124e 0x42c01a805f001a 0x24006805901ee 0x231202cc0170066) (w 0x3dd4008801d1c4a 0x16444a8d15119a 0x5c1868009001a 0x2400b86151696)) (q (w 0x153c30440119196 0xec039861d0002 0x14464380931cee 0x2292000c19f0a32) (w 0x21c0148051801a 0x6832800080b3 0x1cc30e855f01ad 0x377c6438e770076))) (q (q (w 0x23b42548c8b09fe 0x26d402b87e30002 0x1b3436789df1322 0x601a810b18ae) (w 0x21fc19f8e4b11f1 0xb1c54a87e3017a 0x20c46a8c5f059a 0xd401480590002)) (q (w 0xcc0048017010e 0x224c04740018022 0x5c0c78001001a 0x440048955084a) (w 0x2400b81b510f6 0xa600080110066 0x226c02cc87f1d91 0x229c28885090f9e))))))) (q (q (q (q (q (q (w 0x29a403087f080bf 0x1b3c3d580491cc2 0x17c4a180f30112 0x185401888990952) (w 0x5c0068051061a 0x42c00080110012 0x1260198029006a 0xcc000887b0021)) (q (w 0x2c5c2bd40518092 0x564254880516de 0x249c3898b4711de 0x26b47c6405f98ae) (w 0x291416682c7066a 0x7432b8d5880c3 0x39845348d7500fa 0x7630a87bf18be))) (q (q (w 0x741a489af168d 0x17c0418089059a 0x124028830d0062 0x401480350216) (w 0x2400b80330022 0x21ca008c8630003 0x76000801f032a 0x250c1ca80c3138d)) (q (w 0xd4006885f12fe 0x1e434b402992aa 0x21a44e3868f0abe 0x164019c0351056) (w 0x12a41688029034e 0x1854018886707f6 0x203400b800d10e6 0x444aa8035003a)))) (q (q (q (w 0xa6000801f0012 0x185453481a90065 0x20c00a886710e6 0x7400889550052) (w 0x2400b8001003e 0x4629480548003 0x18647da82b504c5 0x25f404c833f0076)) (q (w 0x264438980570fa6 0x562f486cf124e 0x3dc07d80110fa5 0x1fd2008c015039a) (w 0x3914040833f15a6 0x2cc467848d1f4a 0x11fc31e40158bd2 0x5445f84a91916))) (q (q (w 0x26d438980570fa6 0x1b3c49387771322 0x42c62b85bd0d9a 0x22540088035085a) (w 0x3444a4011801a 0x249c16a803e802b 0x230c1f481cd1f32 0x1c4c03440179072)) (q (w 0x763678927126e 0x1e342ac8bc1019d 0x233c0ec840b08be 0x128c79e83f28053) (w 0x13fc1d484f919aa 0x23042b290511436 0x1fd43af89bb04a6 0xa445f8af10af2))))) (q (q (q (q (w 0x29cc46788391186 0x40f40e5815d119a 0x3ec08387d3003a 0x29cc466801701ee) (w 0x230c41c88cf1ce2 0x40048011002a 0x2fa008c8151196 0xb1c54a87d31f6e)) (q (w 0x232c2f48beb059a 0x3454004800d112a 0x94c6ff40178022 0x3dc27f875f09f2) (w 0x2c19a86690672 0x1c5c375879d126e 0x22547ba83f30e26 0x2e4668839001a))) (q (q (w 0x3444a8f751c91 0xb34163800b006a 0x44000801714e6 0x23ca005c8c9102a) (w 0x10a471d849d012a 0x67c073823b007a 0x4623284670086 0x2d6c2a181350b59)) (q (w 0x23e200bc5650a02 0x200c21b80171376 0x12a46458b8516de 0x15c3f1801111da) (w 0x26444da87130e9e 0x1b34367892713be 0x21c01a810b18ae 0x248c48388a510f6)))) (q (q (q (w 0x33d400540119236 0x8ea00ec0830012 0x10c0cf8a4b0852 0x1cdc01b402988ce) (w 0x1a7c20d83ad09de 0xd141a085070a02 0x1cac2b28e4b0d1e 0x3d42a3854b11f2)) (q (w 0x2340458e3d02ce 0x12a40858851120e 0xcec47c403191da 0xc45ad855f0aca) (w 0x42c01488ed0952 0x1f8c67a8519006a 0x235454a887b18be 0x248c16682c7114a))) (q (q (w 0x400580110106 0x46006891b0012 0x23f449283470025 0x243c09588a911e2) (w 0x192009c4ff10b2 0x3a8420787e50aca 0x23c52288af01f6 0x13fc0098c650536)) (q (w 0x63c21289551622 0x4005801118a6 0x2d9c59940138012 0x12a464584ff180a) (w 0x3ffc28c86788053 0xa444c88af067e 0x42c2f488d10152 0x1b3c4da86cd0eee)))))) (q (q (q (q (q (w 0x32c492402998ae 0x1fc2018c8a9022e 0x140401b4005800a 0x7cc75783af0a0e) (w 0x272c4f488551216 0xc400288af0692 0x11940818c5100d6 0x249c3a786cf0216)) (q (w 0x1601a802918ae 0x5c44d89cb115d 0x414c2548b6f086e 0x249c3a789df0062) (w 0x3cc36687770b8a 0xd462b86cf0216 0x24941a488ae802f 0x25cc40540319152))) (q (q (w 0xe44c88a70006 0x291447789bb1859 0xc400188af0692 0x13fc00b85a50b72) (w 0x26d4014800501e6 0x315c36686cf13be 0x4400980350216 0xe00480010016)) (q (w 0x334002ca6b017d 0x1600287d68027 0x159464b8d730d1d 0x5e3ec879f0f8e) (w 0x146404885bd188d 0x142548017017e 0x2a426c8013152a 0x42c50585e911a2)))) (q (q (q (w 0x35ac0054005806a 0x3f2449240138106 0x229a00bc8a911fa 0x20cc44c889b00c6) (w 0x238c7e488ee8053 0x115420c8c928063 0xce04184990936 0xcc3fb83491c91)) (q (w 0x5c01480310952 0x86c3f840178216 0x22643d584a90af6 0x1ecc81987a08053) (w 0xa403082211376 0x5c24c871108aa 0xd408580050026 0x22416682c7003a))) (q (q (w 0x2c00880030106 0x1992001c0090002 0x34001400584ea 0x228c51c88ae8007) (w 0x228c51c8e4a8027 0x4c16682c711ee 0x9ec01580350216 0x2ddc4dc401d8b7e)) (q (w 0x10642d884ff099e 0x30d424d895700fa 0x4c041801d17ae 0x9ec01580350216) (w 0xb1c00b401d8b7e 0x3bea00bc035059a 0x115401480610442 0x7400b84990e22))))) (q (q (q (q (w 0x9ec00980830112 0xd408580010022 0x2c00185bf0056 0x2094001c00d0012) (w 0x17243b3874a8023 0xc2c1d982751bf2 0x1a9c4a286810cca 0x1d4c2bb89c9126e)) (q (w 0x142405c87e90ea2 0x206c518882700d6 0x40c0548c51102e 0x2024005846518a6) (w 0x240008829103a 0x2512009c0110006 0x13fc51888271e12 0x2c44006881b1a9a))) (q (q (w 0x4004818f12aa 0x4c00880030016 0x2bf422a8192802f 0x2fc2de86450076) (w 0x301459987c5003b 0x209c27f804d11a2 0x206c6a680630d1e 0x441488090016)) (q (w 0x205c25480110012 0xc0098819002e 0x183c1d78a188053 0x209c4088f09127a) (w 0x40240278f308057 0x1f144dd87e90056 0x282c51888271fea 0x206400b88170052)))) (q (q (q (w 0x20a400580110026 0x208c00180090002 0x2e43180038006 0xd62008c00310e5) (w 0xec449b8961000a 0x1d4c2bb83af0766 0x2e43f6809701fa 0x330c4e3806b0212)) (q (w 0x11940548c5110ea 0xd443b886b1056 0x16434801f12aa 0x3014599801d0f95) (w 0x1a3c43a804d11a2 0x219c2b280630952 0x21dc4158869000a 0x1600f8955006a))) (q (q (w 0x1f2c3d28a4d1585 0x157c6d181610952 0x16c443a87ed10ce 0x1450581f50206) (w 0x7c4aa803510ee 0x2034005801110e2 0x14c00480010006 0x541f480748003)) (q (w 0xf456d40038002 0x12cc017812c800b 0x76c27a807d0102 0x308c742896508ce) (w 0x14c2df8a9e8013 0x1164004841f1c06 0x2594001800508ca 0x39a002c0011d0a)))))))) (q (q (q (q (w 0xf4000800701e2 0x3402580008013 0x22940f380268017 0x2c000800301c2) (w 0x912005c00d00a6 0x2874037848b00f6 0x325c5a58a6b017e 0x110426d40119c06)) (q (w 0x9cc4e580390a12 0x120c12c80211baa 0x18f4129875f0d6a 0x1bf43bb874f0462) (w 0x13bc39f87390e6e 0x4e323810b0952 0x6402280a50c01 0x39843458023005a))) (q (q (w 0x125424d8041010a 0x27c3a28542802b 0x115400a81ef0aca 0x12a400381db092a) (w 0x4a00ac09d030e 0x1d7c19c81cf02d6 0x1ddc118863d04a6 0x13bc39f87390daa)) (q (w 0x45432380150832 0x3c3444f80bb008e 0x284070810b001e 0x4477e8e030e12) (w 0xc3a18e851846 0x140c384a903b6 0x14c000809d0016 0x7a002c00100ee)))) (q (w 0x1d144da8d1700a6 0x125425484550a86 0x157c2c18447030e 0x16dc7b78ee709fe) (w 0x140aa85b9004a 0x404e800703b6 0xe00680030016 0x5904a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294368),(1,1294367),(2,1966238),(4,8671010166567827914909),(6,193),(7,15705309217),(8,616566985868079253455686017169),(13,1013396787845799966),(35,1139543212648358045),(41,183),(45,159),(46,1139532214645751841),(51,13909777327283510116439),(54,512543750550249782640791707704),(78,704545),(447,136904298463389),(805,864778000075456545),(1202,1008911880251637793),(1245,15100780697),(1304,1135043456143368222),(1365,13872514559909296537625),(1447,123709823361169),(1553,1008911880251703329),(1702,9298167939323516395550),(1737,123709756276893),(1801,864778000343892001),(1858,1008911880251736097),(1924,9150449851754554531870),(1975,864778000343957537),(2017,9150296712868308394014),(2051,9150296712869919252510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0xc40a8009001d 0x1b2003c0011d0a 0x3c0238a311a9a 0x142478480071032) (w 0x308c40a8011104e 0x76c00289651d0a 0xc40d8001013a 0x16001882100a6)) (q (w 0x1e7b7801b1c25 0x209c3e28fc31555 0x174414881500ce 0x192c8038b4f0abe) (w 0x364c1bf89bb1032 0x76c4088005000e 0x340018001013a 0xb6))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h57 h59 h61 h95 h97 h104
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u53 := (R u63 (R u55 (R u23 Z2821 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u39 := (R u63 (R u55 (R u23 Z2826 23) 55) 63)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3956 u53 53),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z796,(R u34 (R u1 Z1666 1) 34),Z2736⟩,⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z524,(R Z4142 u51 51),Z524,Z524⟩,(R Z1287 u121 121),Z2224,Z3585⟩,⟨Z653,Z1455,Z2358,Z3858⟩⟩,⟨⟨⟨Z113,(R Z3975 u51 51),Z113,Z113⟩,Z821,Z1780,Z2793⟩,⟨⟨Z353,(R Z4073 u51 51),Z353,Z353⟩,(R u18 Z1083 18),Z2029,Z3325⟩,⟨⟨Z551,(R Z4163 u56 56),Z551,Z551⟩,(R u82 Z1331 82),Z2255,Z3633⟩,⟨Z701,Z1507,Z2380,Z3896⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,(R u82 Z901 82),(R u34 Z1812 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),(R Z4105 u39 39),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u23 Z1130 23),Z2117,Z3439⟩,⟨Z598,Z1395,Z2283,Z3733⟩,⟨Z723,Z1535,(R (R Z2538 u97 97) u121 121),Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z964 u87 87),Z1887,Z3071⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1225,(R u98 Z2163 98),Z3496⟩,⟨Z622,Z1426,Z2330,Z3774⟩,⟨Z780,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),(R Z3935 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,Z807,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u23 Z308 23),(R Z4059 u51 51),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z3220⟩,⟨⟨Z530,(R Z4146 u56 56),Z530,Z530⟩,(R u18 Z1297 18),Z2229,Z3594⟩,⟨Z658,(R (R Z1471 u31 31) u61 61),Z2363,Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3980,(R u65 Z125 65),(R u65 Z125 65)⟩,Z828,Z1791,Z2804⟩,⟨⟨Z385,Z4078,Z385,Z385⟩,(R u18 Z1094 18),(R u57 Z2076 57),Z3333⟩,⟨Z559,Z1341,Z2259,Z3641⟩,⟨Z705,Z1513,(R (R Z2456 u47 47) u64 64),Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4005 u51 51),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),(R u98 Z1828 98),(R u57 Z2968 57)⟩,⟨⟨(R u1 Z423 1),(R (R Z4109 u39 39) u53 53),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u55 (R u23 Z1142 23) 55),(R u34 Z2134 34),Z3456⟩,⟨Z606,Z1401,(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨(R (R Z747 u31 31) u47 47),Z1540,(R u34 (R u18 Z2560 18) 34),Z3921⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4041,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z972 18),Z1894,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4127 u51 51),Z491,Z491⟩,(R Z1229 u87 87),(R (R Z2191 u47 47) u59 59),Z3539⟩,⟨Z632,Z1430,Z2335,Z3810⟩,⟨Z784,Z1606,Z2678,Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3966,Z88,Z88⟩,Z813,(R u98 Z1739 98),Z2773⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,(R u23 Z1025 23),(R Z1955 u104 104),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,(R u18 Z1305 18),Z2233,Z3613⟩,⟨Z665,(R u95 Z1487 95),Z2368,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4085,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1109 82),Z2094,Z3341⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),Z2266,Z3670⟩,⟨Z715,Z1519,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3907⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4009 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z914 82),(R u98 Z1841 98),Z3003⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R u98 Z2148 98),Z3464⟩,⟨Z612,Z1407,Z2320,Z3759⟩,⟨(R u95 Z753 95),Z1546,(R u98 (R u82 Z2586 82) 98),Z3926⟩⟩,⟨⟨⟨Z275,(R Z4045 u53 53),Z275,Z275⟩,(R u18 Z983 18),(R Z1903 u97 97),Z3113⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R u57 Z1248 57),Z2200,Z3559⟩,⟨Z638,Z1437,Z2342,Z3823⟩,⟨Z788,(R (R Z1630 u31 31) u64 64),Z2682,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3971,(R u1 Z100 1),(R u1 Z100 1)⟩,Z817,Z1746,Z2783⟩,⟨⟨Z341,Z4069,Z341,Z341⟩,Z1058,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3317⟩,⟨⟨Z545,(R Z4157 u51 51),Z545,Z545⟩,(R u82 Z1323 82),Z2250,Z3618⟩,⟨Z670,Z1502,Z2374,Z3878⟩⟩,⟨⟨⟨(R Z167 u2 2),(R Z3993 u39 39),(R Z167 u2 2),(R Z167 u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4099,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1119 82),(R Z2112 u97 97),Z3415⟩,⟨Z590,(R u95 Z1372 95),Z2270,Z3718⟩,⟨Z719,Z1529,(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z3912 u51 51)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z934 23),Z1880,(R Z3012 u121 121)⟩,⟨⟨(R u65 Z447 65),(R Z4118 u51 51),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R u98 Z2157 98),Z3489⟩,⟨Z616,Z1415,(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨(R Z772 u111 111),Z1552,Z2636,Z3931⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,Z995,(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z513,(R Z4137 u56 56),Z513,Z513⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z648,Z1441,Z2354,Z3837⟩,⟨Z792,(R u95 Z1637 95),Z2697,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3957 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,Z797,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,(R u82 Z1008 82),(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z525,(R Z4143 u53 53),Z525,Z525⟩,Z1288,Z2226,Z3589⟩,⟨Z654,Z1464,Z2359,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u53 53),(R u65 Z115 65),(R u65 Z115 65)⟩,Z822,Z1781,Z2794⟩,⟨⟨Z380,(R Z4074 u53 53),Z380,Z380⟩,(R u18 Z1087 18),Z2064,Z3327⟩,⟨⟨Z554,(R Z4164 u56 56),Z554,Z554⟩,(R u82 Z1332 82),Z2256,Z3635⟩,⟨Z702,Z1508,Z2381,Z3897⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,(R u82 Z902 82),(R u34 Z1813 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4106 u39 39),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 (R u23 Z1133 23) 55),(R u34 Z2119 34),Z3445⟩,⟨Z599,Z1398,(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨Z724,Z1536,(R (R Z2539 u97 97) u121 121),Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4038 u39 39),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z966 u87 87),Z1888,Z3087⟩,⟨⟨(R Z484 u2 2),Z4124,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1226,Z2166,Z3509⟩,⟨Z628,Z1427,Z2331,Z3794⟩,⟨Z781,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),(R Z3936 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,Z808,(R u98 Z1735 98),(R Z2751 u125 125)⟩,⟨⟨(R u23 Z314 23),(R Z4060 u53 53),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3221⟩,⟨⟨Z531,Z4149,Z531,Z531⟩,(R u18 Z1299 18),Z2230,Z3595⟩,⟨Z659,(R (R Z1473 u31 31) u61 61),Z2364,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,Z830,Z1792,Z2805⟩,⟨⟨Z387,(R Z4079 u39 39),Z387,Z387⟩,(R u18 Z1095 18),(R u57 Z2083 57),Z3335⟩,⟨Z560,Z1343,Z2261,Z3644⟩,⟨Z706,Z1514,(R (R Z2458 u47 47) u64 64),Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4006 u51 51),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u98 Z1829 98),(R u57 Z2969 57)⟩,⟨⟨(R u1 Z424 1),(R (R Z4110 u39 39) u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u55 (R u23 Z1145 23) 55),(R u34 Z2135 34),Z3460⟩,⟨Z607,Z1402,Z2307,Z3745⟩,⟨(R (R Z748 u31 31) u47 47),Z1541,(R u34 (R u18 Z2561 18) 34),Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z974 18),Z1898,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z492,(R Z4128 u53 53),Z492,Z492⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3540⟩,⟨Z633,Z1432,Z2337,Z3813⟩,⟨Z785,Z1617,Z2679,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3967,(R u1 Z89 1),(R u1 Z89 1)⟩,Z814,(R u98 Z1740 98),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,(R u23 Z1037 23),Z1997,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z542,(R (R Z4153 u51 51) u53 53),Z542,Z542⟩,(R u18 Z1306 18),Z2235,Z3614⟩,⟨Z667,(R Z1498 u125 125),Z2369,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z840 1) 18),Z1799,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R Z402 u104 104),(R Z4091 u51 51),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1113 82),Z2097,Z3349⟩,⟨Z584,(R (R Z1364 u31 31) u59 59),Z2267,Z3697⟩,⟨Z716,Z1520,(R (R Z2483 u104 104) u111 111),Z3908⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4010 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R Z916 u66 66) 82),(R Z1850 u104 104),Z3004⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u23 Z1184 23),(R u98 Z2151 98),Z3465⟩,⟨Z613,Z1412,(R (R Z2323 u111 111) u125 125),Z3760⟩,⟨Z761,Z1547,(R u98 (R u82 Z2587 82) 98),(R Z3928 u39 39)⟩⟩,⟨⟨⟨Z277,(R Z4046 u56 56),Z277,Z277⟩,(R u18 Z984 18),Z1905,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4134,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u57 Z1251 57),Z2205,Z3561⟩,⟨Z643,Z1438,Z2343,Z3830⟩,⟨Z789,(R (R Z1631 u31 31) u64 64),Z2690,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3972,(R u1 Z101 1),(R u1 Z101 1)⟩,Z818,(R (R Z1769 u39 39) u51 51),Z2787⟩,⟨⟨Z344,Z4070,Z344,Z344⟩,Z1059,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3318⟩,⟨⟨Z546,(R (R Z4158 u53 53) u56 56),Z546,Z546⟩,(R u82 Z1325 82),Z2252,Z3619⟩,⟨Z671,Z1503,Z2375,Z3879⟩⟩,⟨⟨⟨Z172,(R Z3994 u39 39),Z172,Z172⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1803 34),(R u57 Z2922 57)⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,(R u82 Z1120 82),(R (R Z2114 u97 97) u121 121),Z3417⟩,⟨Z593,(R u95 Z1384 95),Z2271,Z3719⟩,⟨Z720,Z1532,(R (R Z2487 u104 104) u128 128),(R Z3913 u53 53)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4016,(R u65 Z221 65),(R u65 Z221 65)⟩,Z951,Z1881,(R Z3013 u121 121)⟩,⟨⟨(R u65 Z449 65),(R Z4119 u53 53),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R u98 Z2158 98),Z3491⟩,⟨Z617,Z1420,(R Z2327 u125 125),Z3765⟩,⟨Z777,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3932⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R u82 Z997 82),(R u34 Z1916 34),(R Z3123 u128 128)⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,(R Z1283 u121 121),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z650,Z1442,Z2355,Z3840⟩,⟨Z793,(R u95 Z1640 95),Z2699,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z302,Z4057,Z302,Z302⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z528,(R Z4144 u53 53),Z528,Z528⟩,(R u18 Z1290 18),Z2227,Z3591⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),Z2361,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3977 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,Z1789,Z2795⟩,⟨⟨Z382,(R Z4075 u56 56),Z382,Z382⟩,(R u18 Z1088 18),(R u57 Z2067 57),Z3328⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R u82 Z1334 82),Z2257,Z3637⟩,⟨Z703,Z1509,Z2435,Z3899⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,(R u82 Z903 82),(R u34 Z1815 34),Z2965⟩,⟨⟨(R u1 Z420 1),(R Z4107 u39 39),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u55 (R u23 Z1136 23) 55),(R u34 Z2122 34),Z3451⟩,⟨Z600,Z1399,(R (R Z2299 u47 47) u61 61),Z3737⟩,⟨Z725,Z1538,(R u34 (R u18 Z2551 18) 34),Z3919⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,Z1892,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1227,Z2170,Z3524⟩,⟨Z630,Z1428,Z2332,Z3799⟩,⟨Z782,(R u127 (R u95 Z1598 95) 127),Z2647,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3964,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u23 Z317 23),(R Z4061 u56 56),(R u23 Z317 23),(R u23 Z317 23)⟩,Z1021,(R u98 Z1949 98),Z3222⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,(R u18 Z1302 18),Z2231,Z3596⟩,⟨Z663,(R u95 Z1475 95),Z2365,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2898⟩,⟨⟨Z391,Z4081,Z391,Z391⟩,(R u82 Z1103 82),Z2086,Z3337⟩,⟨Z562,Z1349,Z2262,Z3651⟩,⟨Z711,Z1515,(R (R Z2459 u47 47) u64 64),Z3904⟩⟩,⟨⟨⟨Z194,(R Z4007 u53 53),Z194,Z194⟩,(R u82 Z910 82),(R u98 Z1839 98),(R u57 Z2971 57)⟩,⟨⟨(R u1 Z426 1),(R Z4112 u39 39),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u55 (R u23 Z1148 23) 55),(R u34 Z2137 34),Z3462⟩,⟨Z608,Z1403,Z2309,Z3756⟩,⟨(R (R Z749 u31 31) u47 47),Z1542,(R u98 (R u82 Z2577 82) 98),Z3924⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4043,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),(R Z1900 u97 97),Z3111⟩,⟨⟨Z497,(R Z4129 u56 56),Z497,Z497⟩,(R u57 Z1239 57),(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨Z634,Z1433,Z2339,Z3816⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),Z2680,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3969 u39 39),(R u1 Z91 1),(R u1 Z91 1)⟩,Z815,(R u98 Z1742 98),Z2781⟩,⟨⟨Z333,(R Z4067 u39 39),Z333,Z333⟩,(R Z1048 u53 53),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z543,(R (R Z4154 u51 51) u56 56),Z543,Z543⟩,(R u82 Z1316 82),Z2240,Z3615⟩,⟨Z668,Z1500,Z2370,Z3875⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z403 u104 104),(R Z4093 u53 53),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1114 82),Z2103,Z3357⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),Z2268,Z3706⟩,⟨Z717,Z1525,(R (R Z2484 u111 111) u128 128),Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,Z917,Z1852,Z3007⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u23 Z1187 23),(R u98 Z2152 98),Z3467⟩,⟨Z614,Z1413,(R Z2324 u111 111),Z3762⟩,⟨(R u95 Z764 95),Z1548,Z2623,Z3929⟩⟩,⟨⟨⟨Z281,Z4048,Z281,Z281⟩,(R u18 Z985 18),(R u34 Z1906 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4135 u51 51),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1256,Z2211,Z3572⟩,⟨Z645,Z1439,Z2344,Z3833⟩,⟨Z790,(R u95 Z1633 95),Z2691,(R Z3949 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,Z819,Z1777,Z2788⟩,⟨⟨(R Z347 u87 87),Z4071,(R Z347 u87 87),(R Z347 u87 87)⟩,(R Z1070 u87 87),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨Z547,(R Z4160 u53 53),Z547,Z547⟩,(R u82 Z1328 82),Z2253,Z3620⟩,⟨Z694,Z1504,Z2376,Z3881⟩⟩,⟨⟨⟨Z175,Z3995,Z175,Z175⟩,(R u18 Z890 18),(R u34 Z1810 34),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),(R Z4103 u39 39),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1121 82),(R (R Z2115 u97 97) u121 121),Z3432⟩,⟨Z594,(R Z1391 u123 123),Z2273,Z3722⟩,⟨Z721,Z1533,Z2488,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,Z952,Z1882,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z450 65),(R Z4120 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,(R u98 Z2160 98),Z3493⟩,⟨Z618,Z1423,(R (R Z2328 u111 111) u125 125),Z3771⟩,⟨Z778,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3933⟩⟩,⟨⟨⟨Z293,(R Z4053 u39 39),Z293,Z293⟩,(R u82 Z998 82),(R u34 Z1917 34),Z3177⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R Z1285 u121 121),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z651,Z1447,Z2356,Z3841⟩,⟨Z794,(R Z1658 u128 128),Z2732,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,Z805,(R u34 Z1719 34),(R Z2749 u119 119)⟩,⟨⟨Z305,Z4058,Z305,Z305⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z529,(R Z4145 u56 56),Z529,Z529⟩,(R u18 Z1293 18),Z2228,Z3593⟩,⟨Z657,(R (R Z1470 u31 31) u61 61),Z2362,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,Z1790,Z2802⟩,⟨⟨Z384,Z4077,Z384,Z384⟩,(R u18 Z1089 18),(R u57 Z2070 57),Z3331⟩,⟨Z558,Z1337,Z2258,Z3639⟩,⟨Z704,Z1510,Z2448,Z3901⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4004,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z906 82),(R u98 Z1827 98),(R u57 Z2966 57)⟩,⟨⟨(R u1 Z421 1),(R (R Z4108 u39 39) u51 51),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u55 (R u23 Z1139 23) 55),(R u34 Z2132 34),Z3452⟩,⟨Z605,Z1400,(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨Z735,Z1539,(R u34 (R u18 Z2557 18) 34),Z3920⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z971 18),Z1893,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,Z1228,Z2174,Z3536⟩,⟨Z631,Z1429,Z2333,Z3800⟩,⟨Z783,(R u95 (R Z1600 u87 87) 95),(R (R Z2670 u51 51) u56 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3965,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z812,(R u98 Z1737 98),Z2753⟩,⟨⟨Z328,Z4063,Z328,Z328⟩,Z1023,(R u98 Z1950 98),Z3223⟩,⟨⟨Z539,Z4151,Z539,Z539⟩,(R u18 Z1303 18),Z2232,Z3602⟩,⟨Z664,(R u95 Z1476 95),Z2367,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,(R u82 Z1107 82),Z2091,Z3339⟩,⟨Z564,Z1355,Z2265,Z3661⟩,⟨Z714,Z1516,(R (R Z2460 u47 47) u64 64),(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4008 u53 53),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z912 82),(R u98 Z1840 98),(R u57 Z2972 57)⟩,⟨⟨(R u65 Z434 65),(R Z4113 u39 39),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u23 Z1150 23) u31 31),(R u98 Z2145 98),Z3463⟩,⟨Z611,Z1404,Z2311,Z3758⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,(R u98 (R u82 Z2583 82) 98),Z3925⟩⟩,⟨⟨⟨Z244,(R Z4044 u51 51),Z244,Z244⟩,(R u18 Z982 18),(R Z1901 u97 97),Z3112⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R u57 Z1242 57),(R (R Z2196 u47 47) u59 59),Z3553⟩,⟨Z637,Z1436,Z2341,Z3817⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),Z2681,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3970,(R u1 Z99 1),(R u1 Z99 1)⟩,Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782⟩,⟨⟨Z335,Z4068,Z335,Z335⟩,Z1057,(R (R Z2006 u104 104) u111 111),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z544,(R Z4156 u51 51),Z544,Z544⟩,(R u82 Z1319 82),Z2242,Z3616⟩,⟨Z669,Z1501,Z2371,Z3876⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z404 u104 104),(R Z4095 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1115 82),(R (R Z2111 u97 97) u121 121),Z3412⟩,⟨Z589,(R (R Z1367 u31 31) u59 59),Z2269,Z3716⟩,⟨Z718,Z1528,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z922 23),(R (R Z1875 u39 39) u53 53),Z3010⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u23 Z1190 23),(R u98 Z2154 98),Z3488⟩,⟨Z615,Z1414,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨(R u95 Z767 95),Z1551,Z2630,Z3930⟩⟩,⟨⟨⟨Z282,Z4049,Z282,Z282⟩,(R u18 Z986 18),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z512,(R Z4136 u53 53),Z512,Z512⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z646,Z1440,Z2345,Z3835⟩,⟨Z791,(R u95 Z1634 95),Z2692,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,Z820,Z1778,Z2789⟩,⟨⟨(R Z352 u87 87),Z4072,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1076,Z2026,Z3321⟩,⟨⟨Z548,(R Z4161 u53 53),Z548,Z548⟩,(R u82 Z1329 82),Z2254,Z3632⟩,⟨Z695,Z1506,Z2377,Z3895⟩⟩,⟨⟨⟨Z176,Z3996,Z176,Z176⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R Z4104 u39 39),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1126,(R (R Z2116 u97 97) u121 121),Z3437⟩,⟨Z595,Z1394,Z2276,Z3724⟩,⟨Z722,Z1534,(R (R Z2511 u51 51) u53 53),Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4035,(R u65 Z226 65),(R u65 Z226 65)⟩,Z963,Z1886,(R Z3016 u121 121)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1224,(R u98 Z2161 98),Z3495⟩,⟨Z621,Z1424,Z2329,Z3773⟩,⟨Z779,(R u127 (R u95 Z1589 95) 127),(R Z2643 u119 119),(R Z3934 u51 51)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1000 82),(R u34 Z1918 34),Z3196⟩,⟨⟨Z522,(R Z4141 u51 51),Z522,Z522⟩,(R Z1286 u121 121),Z2223,Z3582⟩,⟨Z652,Z1452,Z2357,Z3854⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),Z2733,(R Z3955 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
