import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1778862 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688721) (lf 6510321745) (lf 3514795)) (node (lf 97316511015049) (lf 136352328261784) (lf 16175194319) (lf 100065759117336)) (node (lf 85232590831888008332066826) (lf 15503777927) (lf 8389615723) (lf 105565599039546)) (node (lf 1368103) (lf 133055538421906) (lf 3482023) (lf 138555109113976))) (node (node (lf 11208417415) (lf 63225878470707) (lf 108203214782563847118798886) (lf 3408241)) (node (lf 12013723795) (lf 1126003273486450842) (lf 111225898279995991999184944) (lf 105563585773596)) (node (lf 120409073868939) (lf 128657491845258) (lf 16846250203) (lf 128655746220096)) (node (lf 7046766631) (lf 15101272217) (lf 3162411) (lf 7046766631))) (node (node (lf 11476787339) (lf 31339772796967) (lf 13282196226605859799080) (lf 3375485)) (node (lf 87421443301511) (lf 139101174472891) (lf 16779206866) (lf 119857371365406)) (node (lf 1302559) (lf 131405666967751) (lf 1056887) (lf 128657491050586)) (node (lf 129204361715851) (lf 1126020867820241098) (lf 3473719) (lf 129204361715851))) (node (node (lf 43432789794823) (lf 66524279136309) (lf 68726792478765) (lf 95667175669776)) (node (lf 972861642219094152) (lf 4228243487) (lf 2039929) (lf 126455514972206)) (node (lf 6509813785) (lf 62128917192721) (lf 8658067577) (lf 2031736)) (node (lf 91277957943850287122137102) (lf 139103053766813) (lf 3342661) (lf 91277957943850287122137102)))) (node (node (node (lf 1204363) (lf 62126769446929) (lf 123709823844560) (lf 3342691)) (node (lf 792713258540826760) (lf 94905178124558541550665754) (lf 16040943791) (lf 119856968712216)) (node (lf 120407194837147) (lf 7047028807) (lf 8255332443) (lf 1523770)) (node (lf 30239724199943) (lf 14564253847) (lf 3293467) (lf 30239724199943))) (node (node (lf 9664798854) (lf 102816619585683) (lf 15973802182) (lf 3539313)) (node (lf 14161436819) (lf 35738222026805) (lf 16175186128) (lf 1277980)) (node (lf 1286173) (lf 1695823) (lf 2072701) (lf 119860592590926)) (node (lf 32438747504683) (lf 51133398278219) (lf 3359023) (lf 32438747504683))) (node (node (lf 13624500363) (lf 65424633258023) (lf 58830516477995) (lf 3473789)) (node (lf 10268893319) (lf 138551351550138) (lf 137455262646450) (lf 128653464518686)) (node (lf 87421577519247) (lf 1071971074416656582) (lf 1007735) (lf 138553095848026)) (node (lf 128655344099466) (lf 1126020317460381850) (lf 3391803) (lf 128655344099466))) (node (node (lf 96216999387275) (lf 66524279136297) (lf 7584211051) (lf 113259361976336)) (node (lf 1269787) (lf 96718788228421268288241712) (lf 66528306077753) (lf 136351119769646)) (node (lf 1946361873) (lf 132506252353681) (lf 8658034801) (lf 133056342933606)) (node (lf 792729753094504590) (lf 1135030266232520860) (lf 3440975) (lf 792729753094504590)))) (node (node (node (lf 4764917767) (lf 132504104607889) (lf 123709823844560) (lf 3457383)) (node (lf 5570224147) (lf 103916399648923) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 120407060603019) (lf 58829979639883) (lf 8255135803) (lf 133053390143546)) (node (lf 100617059360903) (lf 14497136790) (lf 3522847) (lf 100617059360903))) (node (node (lf 2885902347) (lf 102266796662930) (lf 130857387475110) (lf 3252619)) (node (lf 1237015) (lf 33539064504349) (lf 16174940336) (lf 133051376877596)) (node (lf 121508719730843) (lf 52232104534087) (lf 114852675792889672658288700) (lf 128656685744206)) (node (lf 58827831894059) (lf 104576584825608357357895706) (lf 3506479) (lf 58827831894059))) (node (node (lf 1171471) (lf 93696104730988573316399126) (lf 109412288176132714901618730) (lf 3408255)) (node (lf 12282159251) (lf 4362592311) (lf 68727597867093) (lf 138549069316126)) (node (lf 10671538318) (lf 1071970524325265550) (lf 974943) (lf 131956428636256)) (node (lf 1433647) (lf 68725718605909) (lf 3522875) (lf 1433647))) (node (node (lf 96217938911371) (lf 66524816023577) (lf 7449960551) (lf 128652524994576)) (node (lf 50031738724379) (lf 12953518256) (lf 113643749955258445950943288) (lf 113261912113206)) (node (lf 6509797393) (lf 1728595) (lf 8657969217) (lf 133056611369066)) (node (lf 1071952929991475342) (lf 6510338127) (lf 3359067) (lf 1071952929991475342)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 1892455) (lf 3391851)) (node (lf 10403094675) (lf 102816351084699) (lf 70926084153393) (lf 86871887822876)) (node (lf 102815008776331) (lf 129206509461643) (lf 16980598971) (lf 119859653066816)) (node (lf 126455515504774) (lf 66526963769417) (lf 3309861) (lf 126455515504774))) (node (node (lf 10403029131) (lf 3825639475) (lf 66527500754985) (lf 3449251)) (node (lf 30238650327047) (lf 68723570860061) (lf 111830139851395719213367378) (lf 100066161770526)) (node (lf 990878240020267148) (lf 100949364644900102929432590) (lf 16980590780) (lf 138552290541646)) (node (lf 10994736874783114616842) (lf 121510733373595) (lf 3309875) (lf 10994736874783114616842))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 137454725709994) (lf 3539327)) (node (lf 12282159239) (lf 4228341807) (lf 8121147447) (lf 113261375242286)) (node (lf 4362330141) (lf 53331750412305) (lf 778303) (lf 1884262)) (node (lf 34637770743847) (lf 68725987057741) (lf 3547567) (lf 34637770743847))) (node (node (lf 113810124955783) (lf 136902151184537) (lf 7449927727) (lf 138548129792016)) (node (lf 50029859659787) (lf 56630151012359) (lf 2039992) (lf 126456051843126)) (node (lf 6510092313) (lf 16309248211) (lf 3293443) (lf 136355548954736)) (node (lf 35737416622121) (lf 6375989279) (lf 3539291) (lf 35737416622121))))) (node (node (node (node (lf 141838208024582) (lf 62126769446957) (lf 6510288977) (lf 3162467)) (node (lf 114908697059465) (lf 1531963) (lf 16175194287) (lf 102264782405656)) (node (lf 87421711769747) (lf 126457663250566) (lf 8389615707) (lf 113262180548666)) (node (lf 30239724216359) (lf 7852433491) (lf 3514795) (lf 30239724216359))) (node (node (lf 13355901063) (lf 63225610002451) (lf 108203214782563847118569510) (lf 3441009)) (node (lf 14161207443) (lf 1126003273486385306) (lf 111225898279995991998988336) (lf 113260167282716)) (node (lf 6862900449933387776138) (lf 5436448843) (lf 16846250171) (lf 131954281152576)) (node (lf 3825606697) (lf 16711884953) (lf 3244331) (lf 3825606697))) (node (node (lf 13624270987) (lf 65424767508531) (lf 1925227) (lf 3391869)) (node (lf 100615985504407) (lf 139100906021021) (lf 16779206834) (lf 123155906297886)) (node (lf 2080563215) (lf 114912858267791) (lf 1056879) (lf 131956025983066)) (node (lf 129205167022219) (lf 990912328639266970) (lf 3506487) (lf 129205167022219))) (node (node (lf 43433863536647) (lf 35737953558569) (lf 68727060930637) (lf 100065222246416)) (node (lf 972878684850667668) (lf 1581121) (lf 66528440393785) (lf 128654538260526)) (node (lf 4362330129) (lf 132506252353743) (lf 8658067569) (lf 2064508)) (node (lf 91277957943849737030778894) (lf 139103322218653) (lf 3211591) (lf 91277957943849737030778894)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 15101296856) (lf 3359079)) (node (lf 936845489248256140) (lf 94905178124558541550600218) (lf 16040911055) (lf 123155503644696)) (node (lf 102814874558611) (lf 7047159881) (lf 8255332411) (lf 126456320278586)) (node (lf 56628540203047) (lf 14161600663) (lf 3408159) (lf 56628540203047))) (node (node (lf 10201669766) (lf 133603213631667) (lf 15973802150) (lf 3359091)) (node (lf 86321931657363) (lf 35738222026797) (lf 16175186096) (lf 126454307012636)) (node (lf 86322065875085) (lf 44535523139655) (lf 68726792364093) (lf 123159127523406)) (node (lf 58827026571307) (lf 51133398278171) (lf 3408175) (lf 58827026571307))) (node (node (lf 86321394720907) (lf 93696104730989123407855654) (lf 109412288176133265261609034) (lf 3539325)) (node (lf 12282175639) (lf 138551150198940) (lf 68727597867123) (lf 131951999451166)) (node (lf 87421510402190) (lf 936862535504150670) (lf 1007711) (lf 1835104)) (node (lf 3288703019) (lf 1810525) (lf 3440955) (lf 3288703019))) (node (node (lf 87420906365063) (lf 66524279136281) (lf 7584211047) (lf 119856431841296)) (node (lf 32437673631771) (lf 106115557171377) (lf 70926621024313) (lf 138550143057966)) (node (lf 4362313753) (lf 123159329751184) (lf 8658034785) (lf 136354877866086)) (node (lf 1071953480082866342) (lf 138553297944732) (lf 3457359) (lf 1071953480082866342)))) (node (node (node (lf 4765048839) (lf 105564995960976) (lf 63229100089443) (lf 3309929)) (node (lf 3422773267) (lf 138001394393267) (lf 1974385) (lf 133051108442136)) (node (lf 120409073885339) (lf 50033081278475) (lf 16980599027) (lf 136351925076026)) (node (lf 127005875364007) (lf 14094483606) (lf 3178789) (lf 127005875364007))) (node (node (lf 5033385995) (lf 133053390700723) (lf 66528037642343) (lf 3375481)) (node (lf 30238650343447) (lf 68723570860085) (lf 1990771) (lf 136349911810076)) (node (lf 121508719730837) (lf 43435743043599) (lf 114852675792889672121417788) (lf 131955220676686)) (node (lf 58827026554891) (lf 104576584825607806998102042) (lf 3522863) (lf 58827026554891))) (node (node (lf 25839664226315) (lf 101717107957927) (lf 137454927306954) (lf 3441023)) (node (lf 100615985488007) (lf 4362592303) (lf 68727597867061) (lf 100067235512366)) (node (lf 87421510402190) (lf 1712209) (lf 974911) (lf 133055940280416)) (node (lf 26941189349415) (lf 68725718605901) (lf 3350935) (lf 26941189349415))) (node (node (lf 113810124955787) (lf 106115288719513) (lf 7449960527) (lf 131951059927056)) (node (lf 32437673615379) (lf 178126521466952) (lf 113643749955258445950812216) (lf 119858981978166)) (node (lf 6510092317) (lf 63228026200147) (lf 8657838145) (lf 136355146301546)) (node (lf 1450033) (lf 6510338079) (lf 3391835) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 63225610018867) (lf 57731273482311) (lf 3457387)) (node (lf 12013707411) (lf 138001260109979) (lf 62129454063665) (lf 95667980976156)) (node (lf 120407194820747) (lf 129207314768011) (lf 16846315755) (lf 123158187999296)) (node (lf 126456052375686) (lf 66526963769369) (lf 3326245) (lf 126456052375686))) (node (node (lf 11476770955) (lf 4094074931) (lf 66528037642313) (lf 3473785)) (node (lf 87421443301523) (lf 68723839311917) (lf 111830139851395719213367346) (lf 102265185058846)) (node (lf 990895282651873428) (lf 100949364644899552838074382) (lf 139104999932092) (lf 123159932829786)) (node (lf 10994736881380184383498) (lf 138003542139035) (lf 3359031) (lf 10994736881380184383498))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 1126030764498567338) (lf 83572547584016)) (node (lf 5972893719) (lf 4228341791) (lf 7986896999) (lf 119858445107246)) (node (lf 6509813789) (lf 62127843434513) (lf 115457138689183988937637950) (lf 1917034)) (node (lf 25841409253391) (lf 68725987057693) (lf 3178821) (lf 25841409253391))) (node (node (lf 113811198697607) (lf 105565532897432) (lf 7449731119) (lf 85772107743256)) (node (lf 50031738740763) (lf 1468216364308684806) (lf 16711876792) (lf 128655075131446)) (node (lf 6510092305) (lf 14698569875) (lf 3350935) (lf 138554572243056)) (node (lf 62125695688745) (lf 1843297) (lf 3318163) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 62125695672337) (lf 106390194929471084095537232) (lf 3260771)) (node (lf 114910844559503) (lf 33539064422427) (lf 16040943847) (lf 105563317338136)) (node (lf 87421711769739) (lf 5436416071) (lf 8389615675) (lf 119859250413626)) (node (lf 56628003282983) (lf 14564352199) (lf 3547567) (lf 56628003282983))) (node (node (lf 13356032135) (lf 63225878437907) (lf 108203214782563297027211302) (lf 3457393)) (node (lf 12013756563) (lf 1126002723126591642) (lf 111225898279995991730552880) (lf 119857237147676)) (node (lf 8043618171440365453450) (lf 7315497035) (lf 16846119099) (lf 136352327729216)) (node (lf 7046832169) (lf 136904298930329) (lf 3309867) (lf 7046832169))) (node (node (lf 11476885643) (lf 65424767508519) (lf 59930565173291) (lf 3416479)) (node (lf 10671562903) (lf 139101174472861) (lf 137455262646450) (lf 1294366)) (node (lf 17044242358287) (lf 131405532717199) (lf 1056863) (lf 133055537627226)) (node (lf 102266259726474) (lf 1126020867820241050) (lf 3522871) (lf 102266259726474))) (node (node (lf 43433863667727) (lf 35737953558553) (lf 68727060930605) (lf 102264245534736)) (node (lf 972878684850667656) (lf 4362575929) (lf 66528440295481) (lf 131953073193006)) (node (lf 6509813777) (lf 123709085573265) (lf 8658067553) (lf 128658296356966)) (node (lf 97318524510375) (lf 138553499295962) (lf 3359055) (lf 97318524510375)))) (node (node (node (lf 1105927) (lf 132504104607919) (lf 15101296848) (lf 3408231)) (node (lf 936845489248239752) (lf 94905178124557991190806554) (lf 16040911023) (lf 1245208)) (node (lf 120407060603027) (lf 1663051) (lf 8255266907) (lf 128655343566906)) (node (lf 56628003266567) (lf 14497235142) (lf 3473695) (lf 56628003266567))) (node (node (lf 1138699) (lf 133602945163411) (lf 15503769766) (lf 3391859)) (node (lf 10201768082) (lf 35738222026781) (lf 132507124760752) (lf 128653330300956)) (node (lf 103914386186389) (lf 44535523139599) (lf 114852675792889672658419804) (lf 1687630)) (node (lf 58827831877675) (lf 104576584825608357357961290) (lf 3440943) (lf 58827831877675))) (node (node (lf 9664831626) (lf 93696104730989123407855638) (lf 109412288176133265261609002) (lf 3359103)) (node (lf 100615985488019) (lf 138551351550108) (lf 66528306159701) (lf 133051511095326)) (node (lf 10671571094) (lf 1071971074416656526) (lf 1007679) (lf 126458870415456)) (node (lf 4094009387) (lf 68725987057755) (lf 3473723) (lf 4094009387))) (node (node (lf 96217938927759) (lf 66524816023605) (lf 7584211023) (lf 123154966773776)) (node (lf 50029859676187) (lf 12953551032) (lf 66527500640313) (lf 102266795671606)) (node (lf 6509797401) (lf 131955422773392) (lf 8658034753) (lf 138553901154406)) (node (lf 1071953480082866318) (lf 138553499295900) (lf 3490127) (lf 1071953480082866318)))) (node (node (node (lf 9597689991) (lf 131953275027600) (lf 194621209362531) (lf 3342697)) (node (lf 5570453523) (lf 103916399583387) (lf 70926084186217) (lf 136349643374616)) (node (lf 102815008776339) (lf 58829979607051) (lf 16980599019) (lf 138550948364346)) (node (lf 127005875298439) (lf 1777753) (lf 3195173) (lf 127005875298439))) (node (node (lf 5033517067) (lf 133053122240658) (lf 62129454243913) (lf 3408249)) (node (lf 30238247673863) (lf 33539064438813) (lf 64329148424243) (lf 138548935098396)) (node (lf 121508719730829) (lf 100949364644900102929465414) (lf 139105067049149) (lf 133054732320846)) (node (lf 58827831861259) (lf 121510733439179) (lf 3162419) (lf 58827831861259))) (node (node (lf 25840603766799) (lf 101717107957911) (lf 137454927306922) (lf 3473791)) (node (lf 10671546503) (lf 4362592287) (lf 8121147507) (lf 102266258800686)) (node (lf 2080612377) (lf 53331750412361) (lf 909407) (lf 136354475212896)) (node (lf 26941189349391) (lf 68725718605853) (lf 3375425) (lf 26941189349391))) (node (node (lf 113811198697611) (lf 136902151184567) (lf 7449960495) (lf 133050571571216)) (node (lf 50029859659795) (lf 1630279) (lf 113643749955258445145505848) (lf 123157516910646)) (node (lf 4362280977) (lf 63228026183699) (lf 3162371) (lf 138554169589866)) (node (lf 35737416622125) (lf 6376087631) (lf 3473755) (lf 35737416622125)))) (node (node (node (lf 11208351879) (lf 63225878454323) (lf 65427854876711) (lf 3285391)) (node (lf 14161191059) (lf 846779546229620890) (lf 70926083956785) (lf 100066027552796)) (node (lf 120409073901723) (lf 119860593516682) (lf 16846315739) (lf 1572928)) (node (lf 3288670247) (lf 66526426767385) (lf 3211559) (lf 3288670247))) (node (node (lf 13624254603) (lf 4094107701) (lf 66528037642281) (lf 3187075)) (node (lf 100615582834835) (lf 68723839311901) (lf 111830139851395719213236274) (lf 105563719991326)) (node (lf 990895282651873420) (lf 114912858300615) (lf 16980345020) (lf 1785946)) (node (lf 102816082649227) (lf 138003407855819) (lf 3408183) (lf 102816082649227))) (node (node (lf 43433863536651) (lf 100617260679318) (lf 68727060930667) (lf 85771570872336)) (node (lf 101715094462601) (lf 4228309039) (lf 7986896951) (lf 123156980039726)) (node (lf 2080579601) (lf 62128917192781) (lf 2056431) (lf 1966192)) (node (lf 91277957943850287122169894) (lf 139103322218715) (lf 3195205) (lf 91277957943850287122169894))) (node (node (lf 113811198828687) (lf 136352328261814) (lf 16175194347) (lf 86871619387416)) (node (lf 50031738707987) (lf 15503843527) (lf 2056315) (lf 131953610063926)) (node (lf 434217) (lf 16309182611) (lf 3416479) (lf 136355683172466)) (node (lf 35737416622097) (lf 53332555800657) (lf 3375457) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 123709890961617) (lf 3309923)) (node (lf 114910844559501) (lf 94905178124558541550665770) (lf 16040943823) (lf 113259898847256)) (node (lf 102815008792731) (lf 5973286983) (lf 8255332459) (lf 123157785346106)) (node (lf 56628540153895) (lf 14564352151) (lf 3383707) (lf 56628540153895))) (node (node (lf 84122371432583) (lf 11289920813158069854226) (lf 131407143297191) (lf 3482023)) (node (lf 14161240211) (lf 1548349) (lf 132507191877809) (lf 123155772080156)) (node (lf 8043618172539877081226) (lf 7315529805) (lf 9298289549712696230074) (lf 138551351017536)) (node (lf 1400875) (lf 136354476007576) (lf 3326251) (lf 1400875))) (node (node (lf 13624369291) (lf 30239992635415) (lf 59930564976683) (lf 3441021)) (node (lf 100615582834823) (lf 105565801365660) (lf 16309174450) (lf 126454441230366)) (node (lf 86441664369572064459407374) (lf 131405532684431) (lf 1056831) (lf 136354072559706)) (node (lf 128654538793098) (lf 1126020867820175514) (lf 3359035) (lf 128654538793098))) (node (node (lf 87420906365067) (lf 66524816023607) (lf 1957999) (lf 105562780467216)) (node (lf 972878684850651272) (lf 4362543153) (lf 66528306077785) (lf 133052584837166)) (node (lf 6510092319) (lf 132505178595473) (lf 8658067521) (lf 131956831289446)) (node (lf 97318524477583) (lf 123160135155868) (lf 3408207) (lf 97318524477583)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 15101264080) (lf 3424615)) (node (lf 3422740499) (lf 103916399648939) (lf 16040714415) (lf 128653061865496)) (node (lf 102814874558603) (lf 50033081294923) (lf 8255266875) (lf 131953878499386)) (node (lf 10847144912192706764806) (lf 14497235094) (lf 3490079) (lf 10847144912192706764806))) (node (node (lf 1812062219) (lf 133603213598867) (lf 130857387475110) (lf 3424627)) (node (lf 10470203538) (lf 68723839311931) (lf 132507124760752) (lf 131951865233436)) (node (lf 121506572230805) (lf 44535523106831) (lf 114852675792889672658419772) (lf 126457662455886)) (node (lf 32438747488267) (lf 104576584825608357357961242) (lf 3457327) (lf 32438747488267))) (node (node (lf 10470137994) (lf 93696104730989123407757334) (lf 109412288176133265261412394) (lf 3383707)) (node (lf 10671546515) (lf 4362592315) (lf 68727329415221) (lf 136350046027806)) (node (lf 10671571086) (lf 1071971074416623758) (lf 974959) (lf 128657893703776)) (node (lf 4094042157) (lf 53332555816989) (lf 3506491) (lf 4094042157))) (node (node (lf 113810124972175) (lf 66524816023593) (lf 7584210991) (lf 1179664)) (node (lf 32437539397651) (lf 12953551024) (lf 113643749955258445950943320) (lf 105565330604086)) (node (lf 4362313745) (lf 131956429430928) (lf 8657969249) (lf 131957099724906)) (node (lf 1071953480082833550) (lf 6510338139) (lf 3162451) (lf 1071953480082833550)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 194621209395299) (lf 3359083)) (node (lf 10134659219) (lf 138001394393243) (lf 62129722499121) (lf 138548666662936)) (node (lf 120407194820755) (lf 120410416439435) (lf 16980599003) (lf 113262583201856)) (node (lf 100067236438150) (lf 66526963769429) (lf 3227941) (lf 100067236438150))) (node (node (lf 9597722763) (lf 133053390676114) (lf 66527500755017) (lf 3424633)) (node (lf 30238650327059) (lf 68723570860077) (lf 63228563054643) (lf 95668115193886)) (node (lf 846763051944411276) (lf 100949364644900102929465358) (lf 16980590812) (lf 136353267253326)) (node (lf 10994520702001000833034) (lf 121510733439131) (lf 3277107) (lf 10994520702001000833034))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 130857655943338) (lf 3506559)) (node (lf 12282224791) (lf 4228341815) (lf 8121147495) (lf 105564793733166)) (node (lf 2080612369) (lf 62128917192783) (lf 909375) (lf 138553498501216)) (node (lf 26941189316623) (lf 68725987057749) (lf 3522881) (lf 26941189316623))) (node (node (lf 96217938911367) (lf 136901614297241) (lf 7449927759) (lf 136349106503696)) (node (lf 32437673615371) (lf 56630151028807) (lf 2040024) (lf 1490998)) (node (lf 6509764625) (lf 1522279351851835410) (lf 3187075) (lf 133057014022256)) (node (lf 62125695688749) (lf 6376087583) (lf 3490139) (lf 62125695688749)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 108203214782563847118798918) (lf 3375473)) (node (lf 10403111059) (lf 1126003273486450858) (lf 111225898279995991999184976) (lf 102265050841116)) (node (lf 120409073868947) (lf 128656686538890) (lf 16846315707) (lf 126456722931776)) (node (lf 3825541159) (lf 16711950553) (lf 3309863) (lf 3825541159))) (node (node (lf 10403045515) (lf 1499191) (lf 13282196222757367775272) (lf 3219847)) (node (lf 10268893331) (lf 106115557187741) (lf 111830139851395168316571698) (lf 113260301500446)) (node (lf 990895282651824268) (lf 114912858300559) (lf 1056891) (lf 126458467762266)) (node (lf 129205167055019) (lf 138003407855771) (lf 3424567) (lf 129205167055019))) (node (node (lf 25840603750407) (lf 1515577) (lf 62129722712109) (lf 86871082516496)) (node (lf 828746454143238280) (lf 4228309023) (lf 7986798647) (lf 1425454)) (node (lf 4362330137) (lf 62128917192777) (lf 2048238) (lf 1982578)) (node (lf 91277957943850287122169870) (lf 123709890977949) (lf 3293509) (lf 91277957943850287122169870))) (node (node (lf 7600842263877932630150) (lf 136351858475160) (lf 16175194343) (lf 95667712540696)) (node (lf 50031738707979) (lf 13893165191) (lf 8389615731) (lf 136351656640566)) (node (lf 160532187676712) (lf 133605361344659) (lf 3449251) (lf 138554706460786)) (node (lf 62126769446959) (lf 6510321753) (lf 3490145) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0e33682010db9 0x1e1610082090dad 0x1e1433081ff0ccd 0x11b41f883348cc3) (w 0x11b4397478586ae 0x135c20f478788d6 0x1d9c23786e08f13 0x11ac23c86e48f17)) (q (w 0x193c305478b8f16 0x1e3e31c85ac8f1b 0x10cc3aa47918c1e 0x16142eb47938e9a) (w 0x1e5631c86368baf 0x18de31b86390c45 0x1b4a3cbc64f0b51 0x13ba3ccc2d305a2))) (q (q (w 0x156a3cdc43309ae 0x17f23cec5870c9a 0x193c326479f8c9e 0x1e8e3c686328f43) (w 0x11ac219879b083e 0x193c2e347a589ae 0x1e9e06281508b8f 0x10943d4c5810c21)) (q (w 0x1e863d086328f57 0x1e6c23587ad8ab6 0x5e434747af89ae 0x1ece327861e8f63) (w 0x16142c847b58c9a 0x1ede0c581dc8b23 0x156a3dcc7970c3d 0x3040a846578cae)))) (q (q (q (w 0x1ef616c86d68f77 0x1efe286850f0e09 0x1f0616782d10dd9 0x1f0e23484710ecd) (w 0x1be626b84d90df1 0x1be437f84df0ed5 0xfbc1f986c08df3 0x1cec1fb86c28f8b)) (q (w 0x6c40ef47c58f8a 0xb4c16786d48f8f 0x1f2e117800a8f93 0x89c2c9863d0b69) (w 0x35c0a945b582fe 0x1f3e133824a8f9b 0x14ba3e8c2af05d1 0x1f4e2b084d30566))) (q (q (w 0x1282305c7b30c15 0x117421984f50c6e 0x1ece26b84710ac2 0x10aa3eac3630951) (w 0xd8c20747d78326 0x1f6e062814c8fb3 0x3823eec07d029d 0x2a3efc3a1018a)) (q (w 0x1f8e36987e180e2 0x17aa2ffc6010bfd 0xe9427d45eb8c4e 0x1f963b0827909f7) (w 0x16c42f6c6010bd9 0x1f9e2bf85be8b63 0x2a3f4c2d70d75 0x17c23f5c10d0222))))) (q (q (q (q (w 0x1fbe2fe87ed8c9e 0x1fc638285030e29 0x17223f9c5830b9d 0x1fcc2fb47f58c8a) (w 0x42c087800a8fe7 0x1fde3f686408217 0x40c3fcc1050015 0x1ff616582ec8ff7)) (q (w 0x166c179857b0bc1 0x200617e83488fff 0x1ca2329c6530ab5 0x16ba401c00b00e6) (w 0x201e0f088058b02 0x1caa404c2c70a71 0x2a405c00b00e6 0x203e08b880d8236))) (q (q (w 0x1bc2408c2170511 0x1952409c73709b2 0x16be2ad85af0c4e 0x30c06f481583c2) (w 0x16142d9481784e6 0x190a40cc1e10b67 0x160c2c7481b8c8a 0x163e03e81528b07)) (q (w 0x1d8a40ec073029d 0x13fc298481f8582 0x208e28c85389043 0x15ec2cd48258ec6) (w 0x1c40a7457b82fe 0x45405d814c8b37 0x20a63cb85fc904f 0x2a415c37b071d)))) (q (q (q (w 0x54a416c119022a 0xb7436b482f80e2 0x1bbc26c87248daf 0x1bd426c87549063) (w 0x20d6233855e9067 0xa2441bc7f50b79 0x145c2af483984a2 0x20f608b814c9077)) (q (w 0x17f42f2c64f0bc9 0x19142f9483f8672 0x159c2b087248be7 0x210e17e834e9083) (w 0x1c92422c3630e59 0x1d52423c5690ae2 0x1d52424c5650ac2 0x1c92425c5690ade))) (q (q (w 0x1d52426c71b0ad6 0x213642685730ada 0x213e37a856b0dfd 0x7843c7c78f0b7d) (w 0x4ce09980ae90a3 0x1efc38685110e81 0x25e04b81328f7f 0x4ce35b82db0da9)) (q (w 0x4cc17082d90d75 0x26409680ae8267 0xbb40618817029a 0xc5c1e0412d84e6) (w 0x1b5621984228d6f 0x205e36783f90e6d 0x2ba429c60b0949 0x1d2a097c099025e)))))) (q (q (q (q (q (w 0x1dba42ac6c507e6 0x1de242bc47108d6 0x212e42587510ad6 0x2f605e822904b1) (w 0x1b92312c5810c49 0x1b8a42cc76f08ea 0x216642c846f08d2 0x1a9c3ab83d50e75)) (q (w 0x185e327861690b7 0x18dc27a485d8c66 0x6c4145485f893e 0x18e431748618572) (w 0xec02080888c5f 0x18ae327862a90c7 0x2a327c11d0299 0x33c0a6486580f2))) (q (q (w 0x21a631984f490cf 0x354435c0cf0015 0x1174219885e90db 0x203242fc5550a8a) (w 0x20360a7809f01aa 0x33c41e486f82a2 0x21c63c7824a907b 0x21ce39583f50e75)) (q (w 0x164c43ac63d0ae9 0x6cc43bc17f0006 0x55c33641ab8356 0x20b4035866a8367) (w 0x132c3674879823a 0x21f6322862c90f7 0x53243fc62b0c65 0x6c40f148818162)))) (q (q (q (w 0x2216066814c9107 0x19143064887822e 0x21ec368462d8c5a 0x15dc2ba800290f7) (w 0x15de084814e8aeb 0x1882306c7f50c19 0x132c25e48899036 0x223632285aa9117)) (q (w 0x99c34a45c98b92 0x6c4374426584ca 0x5cc354488f8e26 0x224e0b986a29123) (w 0x22563a983f10e69 0x225e37a83f10de1 0x226639c83f10ead 0x21cc1f783f10e51))) (q (q (w 0x226e0b6869890e7 0x15642a582210519 0x227e0c581e2913b 0x5422c2c5850ba1) (w 0x28c0a645d181aa 0x228e15787169143 0xf22452c5c70c81 0xa9c14348a79142)) (q (w 0x20de41b824a9153 0xfce37a83f30d71 0x1e403e882d0389 0x22ae0a68151008a) (w 0x227e2ac8555113d 0x197a453c117114d 0x19b2456c69902e2 0x186a457c6c302ba))))) (q (q (q (q (w 0x22ce2e688b18c4e 0xa2a45ac1b1089d 0x186245bc44f1166 0x22ee2de88b98c8a) (w 0x22ce14588b30899 0x77a45ec585050d 0x223430c47b98f72 0x22fe0398864911b)) (q (w 0xfbc4014897912e 0x21cc19480791016 0x23060c5824a9007 0x45438283ef0e0d) (w 0xfbc39f48c3822e 0xfc439748c58e9a 0x232644f88c78e9a 0x17ba438c18b10e1))) (q (q (w 0x19ca2f7c5db0c7a 0x198633086e503fa 0x532465c45d0a65 0xcc421248cd901e) (w 0x15fc30c860f08a2 0x78c2d585ad0afa 0x15442a584130362 0xf222bec5590aaa)) (q (w 0x128a30cc51d06f2 0x18e430748cf88ba 0x18e606b814c8c1f 0xe4a400c48b1001) (w 0x54a468c021004a 0x111425048d3822e 0xe4a222c1dd0842 0x1e8c21048d585fe)))) (q (q (q (w 0x974052814c8f47 0x15542a588b291af 0x7c0a848b38ab2 0x236e08d814e91b3) (w 0x187c2d686110889 0x17042c3857f0b02 0x10cc12785bb0b7e 0x15542a8854504d6)) (q (w 0x53a222c18b0ab2 0x8042224581808e 0x173440281de888b 0xd94037834a8b77) (w 0x123c03e83508c23 0x12041b1834891bb 0x23860cc825c91bf 0x3340a688e3814a))) (q (q (w 0x239e0f982f091cb 0xe04474c2310985 0xd041c648eb8aba 0x11143b048ed881e) (w 0x1b7c37b87590eba 0x1844337868d0eb6 0x23ac476839f0712 0x1cc0a78047105a)) (q (w 0x122c2478481090e 0x33c06280d70162 0x1cb41fa873c888b 0x161c32085328c23) (w 0xc43a85da91d7 0x87c43b45db85e6 0x117c0c488758432 0x128c127824d0342))))))) (q (q (q (q (q (q (w 0x15fc30f85bf094a 0x77c2d485ad0b0e 0x15542a885450362 0x214c21041a18ab2) (w 0x15442a284330316 0x1114308445f8aaa 0x29c005444590d6 0xfc30883470726)) (q (w 0x11162228151029a 0xb2c2bfc27f05d9 0x10411a82a50b0f 0x13dc0a7855d0016) (w 0xe1c20583df07ba 0x203c0a680d7018a 0x16a6222837906f6 0x21b22dfc067029d))) (q (q (w 0xf240a6814f0086 0x11142d4855d101e 0x16a611b825c888b 0xe7c2ae85370b0e) (w 0x4241bc83b70742 0x22ca2c3c14d023a 0x8ac12e48538362 0xe442c386109167)) (q (w 0x1e400e801f0726 0x111400380d502a2 0x161e2e4889c888b 0x53c477c09f02a1) (w 0x1ffe3ff817e91e3 0x23ce39883f10e9d 0x13ca47ac07302a1 0x132c279c55b0f42)))) (q (q (q (w 0x17cc32847a189aa 0x23e62ad83ad11ef 0x23ee1f78565079a 0x17c61d688eb0be1) (w 0x1404234845d0895 0xc4407683b091d7 0x189c2fa48fd8a1a 0x11441d6861b8c36)) (q (w 0x55c33d46278622 0x144c29b48ff8cb6 0x22c00a802a9203 0xbf41c9402b811a) (w 0x240e0378150811b 0x130a482c2070941 0xd7c24f49078456 0x41c0a74435886a))) (q (q (w 0x241621e89049213 0xbb2485c357093d 0x19442ad490d858a 0x244615f82ec921f) (w 0x190e32186450ca1 0x194629686458ab6 0x14ba2f0c5e105e5 0x146c2af49138c82)) (q (w 0x54248bc487122b 0xd4c204491981ae 0x2476243855e9237 0x1936326879f0809) (w 0x182e24f860b083d 0xa343cfc5850cb1 0x18dc24f491f8ab6 0x17642e246378f36))))) (q (q (q (q (w 0x156c12686590b8b 0xe34011838e8bb3 0xd3400f83488047 0x156c321852e9243) (w 0x248e12f82f08c87 0x1032490c3631241 0x12142af492586a6 0x24a62e28250924f)) (q (w 0x8e01183030719 0xe541c6492b872a 0x9640108198925b 0x1ed42ad402184ae) (w 0x24be21987888f6b 0x14b2498c4851229 0x19fa499c49f1112 0x3ec146467f82da))) (q (q (w 0x24de07d83b0926b 0xc0a2efc5df05e5 0x11f448a48d991b2 0x1936326855a9273) (w 0x40c49dc06b0015 0x24f6082886d02a2 0x17da2f7c5ef05e5 0x1e7c2ad45f78c02)) (q (w 0x114c024831c8c03 0x1804144431d88aa 0x156c47b83ae8c03 0x23de01f81508f3f) (w 0xbd419c493f829a 0x26e04d80ae9283 0x1f12330c2e30cc1 0x15a43cd47c59006)))) (q (q (q (w 0x1f4e28287d28f37 0xfca401c2730ded 0xb3c3e843f3912e 0x1e962b487a48fa3) (w 0x20923e7c2d10f9d 0x1414430481f903e 0x218628188fa904b 0x217a41cc2d71071)) (q (w 0x140c2f8485f8aa2 0x182e235860a8be3 0x5fa001c5790005 0x16540bf45798b26) (w 0x16562cb817e8b27 0xbca0bfc59902fd 0x19642ad42f38bba 0x156e32a855a8b2f))) (q (q (w 0x16822ccc63d0c05 0x18fc2c945a18c7a 0xbce31f82f28b27 0x18122cac6310b29) (w 0x17ec2c445dd8c3a 0xe2fd80028b13 0x169a2efc5fb0bbd 0x120449045a78ba6)) (q (w 0x17ee2b387d08ba7 0x208a301c4d90f9d 0xb6441246058582 0x18c600e81508c3b) (w 0x103a31ec2f50691 0x17cc2f3463f873e 0x19561e5840c8bcf 0x10de21b84390ffd)))))) (q (q (q (q (q (w 0x238232cc045038d 0xa923e7c0070146 0x2405387d1838e 0x225e3da84a2904b) (w 0x53a47dc285089d 0x11fc2af492181d2 0x251602183209287 0xec21a4c34f0692)) (q (w 0xf5407885330fee 0x65400549478572 0x252e2f9890e9293 0x13024a6c3d511f9) (w 0x1040e3494f86e2 0x254e444852e92a3 0x13124aac0e90279 0x255e10b84c586e2))) (q (q (w 0x9624acc2170985 0x225a4adc22d019a 0xc041c9489788ba 0x257e15382ee92bb) (w 0x1904298496183e6 0x259612f82ec92c7 0x259e22e83110be1 0x14c2491c1f31245)) (q (w 0x177c3094969896a 0x25ae03581508c27 0x104c3cd885d11d5 0x27c005485d8996) (w 0x25be069815092db 0x1ffe23284630ffd 0x13a417881f30949 0x854178497184be)))) (q (q (q (w 0x18cc4b884f492e7 0x25c631984ef0c3e 0xbb24bac0e91101 0x1ed424f4977854e) (w 0x1f3e05487ce92f3 0x9cc176497b8702 0xbba4bfc2bf12fb 0x264056498183e6)) (q (w 0xe4a09fc13f027a 0x7c1c9498385ea 0xbd41b8838c930b 0x17943f68785075a) (w 0xdde2f78376930f 0x17be239831111f1 0x193623683570c99 0xe3a47cc47d0abd))) (q (q (w 0x23641c84989818a 0x12940d184f091b3 0x117429641a3887a 0x263616282ee9317) (w 0xe441c680a30701 0x264610882ee931f 0xc724c9c4850639 0x144c2af49958a36)) (q (w 0x128c0e7852e932f 0x266e290855e9333 0x18524aec0d912b9 0x132c4c546158af6) (w 0x267600d800a9317 0xa924cfc3010721 0x29412c49a1846a 0x269617a84289347))))) (q (q (q (q (w 0x269e103826f0bf5 0xa82412c0a91049 0x81c17449a98cb2 0x134c26887ff04de) (w 0x39a4d5c5330a62 0x25e17680e5012e 0x12aa073c50b0f39 0x84417849ad83e6)) (q (w 0x16542d181b8935f 0x168e06a899e8b2b 0x5324cfc0d50721 0x940cb49b18212) (w 0x26d628b85369367 0x26ce21589b30851 0x26de06981950b51 0x25061c880511281))) (q (q (w 0x8d24dcc10d0789 0x26ee14f82a3014a 0x6de2bc85a1036d 0x1686329862f0971) (w 0x249a4dec22904b9 0x148c2af49bf8a2a 0x270e28a855e9383 0x8a4e2c4851365)) (q (w 0xb0c1f349c786e2 0x272628989010a72 0x18f24e5c3cb0815 0x1bc0a7463d861a) (w 0x273e17e8428939b 0x121c4cd49d18916 0x274e245855e9337 0xbea410c4cb1041)))) (q (q (q (w 0x108417980130bc6 0x80c103857a8027 0x81e00e81968407 0x92a179c3790981) (w 0xdf41c742fb84be 0x20044a2834e8bc7 0x16041a8480185fa 0x14741bf89b8928b)) (q (w 0x29c04f808c86ff 0x26e610a82ee813f 0x95a4eac7f30515 0x161414549d7842e) (w 0x896112857493b3 0x1ffa4edc0c302a1 0xe42268c4d309a2 0x40c00549dd85fe))) (q (q (w 0xe841c849df807e 0x278e13886fe93c3 0x53241fc83f0809 0x31434049e58036) (w 0x1ffa4f3c6ff0736 0x233a4f4c43b087a 0x70c15248cf88d2 0x232e28088ca93d7)) (q (w 0xa49bc511126d 0x5fa07ac0f501f2 0x39a4f6c1f503f2 0x79c0cb40e789b6) (w 0x1d41a849ef803a 0x27ce0cd81f093e3 0xd3a0f8c1c903e1 0xd9420649f580fa)))))))) (q (q (q (q (q (q (q (w 0x8be11782a093ef 0xe424fcc4e70a59 0x27f60a889fb803e 0xa2a4ffc1690cc5) (w 0xae44294a01854e 0x187445288ca90a7 0x123c2af48a58572 0x2816240855e9407)) (q (w 0x2672503c5250abd 0x18b425d499d8142 0x10840e9844c8c5b 0x18943d488b10942) (w 0x152c2a885550a8a 0x233c0d887b883a7 0x2c41e88728f73 0x2154038807700fa))) (q (q (w 0x234e06788d29413 0x234c08d85d10015 0x53c42a8a0910e6 0x2a469c8551412) (w 0x230c08c8a0b81aa 0x1c1c42a8151029e 0x283e050800a941b 0x7c2508c0d510a9)) (q (w 0x284e4f980450336 0x215250ac32111b9 0x28665048a1782a2 0x27ca230c4610a5d) (w 0x11c02288dd05fa 0x35c067800b029e 0x28244698a191422 0xc0c1c948dd90aa)))) (q (q (q (w 0x237424788d29413 0x6f60de89a091a7 0x2376439880f10a9 0xd3417e804913e5) (w 0x25121a6c48f069e 0x27c3e2494580e6 0x25144368151029a 0x21cc17e848b10aa)) (q (w 0x27ce0bc868885fb 0x29c3fc4a11818a 0x1bc06289890296 0x5cc33586890d4a) (w 0x1f123fcc17b02f2 0xe244814a19814e 0x5ec3fc866b1437 0x28641c947f985fe))) (q (q (w 0x1fe45088151029a 0x1fe639d887310aa 0x5343e2807911c5 0x234c42a80d702a2) (w 0x1a92471c2fd10e6 0x19ac0a6810302e2 0x1cc3e2806f10da 0x284639d887310aa)) (q (w 0x1d0450cc48708ad 0x11c022889f0362 0x17044028705029e 0x544058825f049e) (w 0x28760c585590aa2 0x7cc0ea8a0105dd 0x1d020eac54b0ab2 0x7540ee81b108ae))))) (q (q (q (q (w 0x280638285550ab2 0x7543a081b103b9 0x28042aa8559090e 0x16f440287f5143a) (w 0x156412f824f0b82 0x2c436d818b0aa2 0x11c02280e902a2 0xa2a500c705029e)) (q (w 0x28760d881dd0b92 0x8843a289170e82 0xbb40f982a71072 0x20b43828a0105e2) (w 0x2c406a886d01d2 0x1c745088151029e 0x238c379818b0ff2 0x156436d82fd118a))) (q (q (w 0x21542a585510aaa 0x1d3a3fcc87311a6 0x8843a98917143a 0xbb40f982a71072) (w 0x15442aa855905e2 0x234c36e88730a96 0x3a43fc83ef141a 0x286241cc855029e)) (q (w 0x227a500c047008a 0x1d3c0d881dd03aa 0x16f440287f51402 0x20e412f824f0b82) (w 0x2c0a78a0d01d2 0x156406a80cf1016 0x21cc19485510aaa 0xfbc36e818b10aa)))) (q (q (q (w 0x1d420eac8d30ff2 0x7840f98783095e 0x1b742aa8559100a 0x6c43a744af91a6) (w 0xa9c48b828b1017 0x97c11082ed0ea6 0x17042e6824f04a2 0xe4c1a38343095e)) (q (w 0x1bc07488c3014e 0x5440a680510f8a 0x152c2a8855903aa 0x1b740c5885510e6) (w 0x75646987f907de 0x6c43a989170e9d 0x1564144828b0442 0x20e646986dd0a96))) (q (q (w 0x144c12582210ea5 0xae4176875704be 0x17042e68839054e 0xd1c1a1855f095e) (w 0x40c05386a70726 0x1f1403780e91186 0x2c40a8814d00a2 0x15442ac818b03aa)) (q (w 0x1fe41f786dd10e6 0x238c37a885511a6 0x1fe41f782fd118a 0x4140b586a683ab) (w 0x354062800b0d16 0x21543e28151029e 0x75438e87f907de 0x19b40b786a685fb)))))) (q (q (q (q (q (w 0x5340378103068f 0x215417e80cf02a2 0x1c743fc83ef10e6 0x5d433641d583aa) (w 0x12be03c896e85fb 0xa223e2c80b0e0d 0x14944d047f9906e 0x20de2e482869017)) (q (w 0x15542ac858703bd 0xbbc23e82148b0f 0xa9c15c88991076 0x113a41cc1d511a6) (w 0x203c4334873911a 0x1e4039800b03aa 0x227c3c78250901f 0x22362a885590316))) (q (q (w 0x97c3fa88a905d9 0xd840ef81a10b56 0x231c23f87330402 0x15542ac81b1111a) (w 0xfc446986d90a96 0x214412841a18e96 0x1ccc46382010316 0x684479847d090a)) (q (w 0x19a440587030442 0x225401680670082 0xfcc45f86d90016 0xf24051861901ae) (w 0x234c2a885550ab2 0x754028874b07e2 0x21540a6801b0162 0xb4021886a805b)))) (q (q (q (w 0xb642a814d0036 0x8040c588070b99 0x20e439988c70512 0x15542ac847d090a) (w 0x19a446986d90a96 0x2322021c74b07e2 0x1734399880508fe 0x6c42c3889d0402)) (q (w 0xfcc110804311e6 0xe4c1bc85a9112a 0x1ac00e801f0cd2 0x1b6446e87030d46) (w 0x1443a583f111a6 0x45c084811d01d2 0x2154016814903aa 0x21540168117117e))) (q (q (w 0x22fc42a402d83aa 0x75442a8345114e 0x3140bc86868087 0xb438e80a3829a) (w 0x21543a583f10086 0x68408488928343 0x2154016871d0086 0x157c3a583f103aa)) (q (w 0x19c0bb8668805b 0x10e062800b0d0e 0x2154406802d142d 0x2152016c02d03aa) (w 0xefc4c241a1901e 0x75442a814911ba 0x10a016c1a1005a 0x684016814d0036))))) (q (q (q (q (w 0x75441e874b07e2 0x21540ea886f10aa 0x10e0cc85a8805b 0x21da0a4c3810725) (w 0x12e20c6c18d030a 0x80433241a18826 0xd1624389c083ab 0x12f21dfc4f90ec1)) (q (w 0x80422f43f390fa 0x12f62d981dc88bf 0x92a2c3c4871385 0x27443ac46198442) (w 0x202e1b38212900f 0x20361c9801f0605 0x203e021801d0b51 0x10c241cc83703c5))) (q (q (w 0xa8a428c01d003e 0x6044eb48558a4a 0x16cc2c281dd050e 0x95c0698a0e90d7) (w 0xacc143486f84b6 0x68243bc2d70432 0x14ba0d0c54b0aa2 0x104c25d488d88ba)) (q (w 0xed414784589127 0x9ea147c9010a72 0xa3c16089c90742 0x13841df82310a72) (w 0x13dc26184c10152 0x164032865e851f 0x1afc02a8668912b 0xe7c0164895912a)))) (q (q (q (w 0x22761ad84a49133 0x1b5e3cc86d70ddd 0x1b7a44fc8c10dbd 0x22a644f88a785ba) (w 0x1b040a6887902a1 0x21e6344817702c2 0x1b4445fc1070299 0xf3c34b86b502c2)) (q (w 0xd5c2028879079a 0x140c32948798ade 0x1d0c16e85651183 0x21e643c86e50ef6) (w 0x1cec16e85631181 0x23063a886dd0eae 0x140c2b782dd0ca5 0x1ca439987390db2))) (q (q (w 0x1f9c2ff88c110f2 0xe5426f88a90b86 0x119c24486f70eb2 0xe8c1c3855f122e) (w 0x8c444c82f3073e 0x85c14784f904be 0x24c426184c10152 0x15bc48545c391f2)) (q (w 0x170e2e184f68db3 0xabc43cc8bd0b2d 0xe8420548998a0a 0x53c06087e09153) (w 0x1dc0a847e1829a 0x1fa435c48bd8182 0x7a4246819a8d73 0x179c19b41ed83da))))))) (q (q (q (q (q (q (w 0x1bda3f4c3b10bcf 0xb6c37648a7914e 0xb5c37b48c185be 0x1f82462c2731187) (w 0x22f441647e1904e 0xb7c36287e1117b 0x231438482730dee 0xa7428f82348fc3)) (q (w 0x1f8445348c58546 0x5c434f47e184e6 0x230435c48c78cca 0xede1db83808d73) (w 0xb5636282d50e39 0x1dc00548c18fc2 0x1f863f0871c9193 0x2322469c0c30299))) (q (q (w 0x238e05388dd80e2 0x23ce1c988d10605 0x242e00e807d0331 0x199a4b7c1190015) (w 0x1c02350c6a102e2 0x53446047bd8f7a 0x10c617a84309393 0x53a4ebc55d0a71)) (q (w 0x30c06080bb0fc6 0xb4416988c11392 0x22f437649c98fc2 0xb4416788c10f32) (w 0x1cca168c9c90fc2 0x1ad21acc35906c2 0x1c1a1e7c3cd079e 0x25744064799905a)))) (q (q (q (w 0x257608a8708917b 0x1c2408c88c913b5 0xb4c16786df12ba 0x230416889c90fc2) (w 0x2c318825c85a3 0xde409242998532 0x236046890a8fc3 0x1a7a33fc67f0d35)) (q (w 0x1b7a34dc68302da 0x64c34fc70905b2 0x97448c808d101a 0x35c00580a7014a) (w 0x64e3e487bc811b 0x53406b88f70119 0xc04216408d81ae 0x1dc34f47bd832a))) (q (q (w 0x23606b808d02a2 0x1f0438082d70ddd 0x1bbe46187088d3f 0x5344ef81690d39) (w 0x27fc34e47c98cc6 0x2c02281ed0416 0x53c06780d50ff6 0xb44340869f02a2)) (q (w 0xb5c04682d90da6 0x1b406787c88d3f 0x1a0434f80770fc6 0x23416c86d305a2) (w 0x182420a42d785ae 0xc4419a469f8af6 0xb5e16b87088da7 0x5440a780d51059))))) (q (q (q (q (w 0x219a3f1c2d70f93 0x23743f14867822a 0x23423f1c2d710ce 0xc7c1e448c18702) (w 0x23260c8825c8793 0x1f2643388dd0f91 0x2346244852308a9 0x237638e82d30dbd)) (q (w 0x2a14bc2970299 0xa5c14e81191182 0x1b5c12980d710ce 0xb5c28f85250fc6) (w 0x454318800a852f 0x94c14b82a50232 0x1f8c36b80d705ae 0xa5e033893a84a7))) (q (q (w 0x2c03c83811179 0x53414ec119023a 0x35c12989bd1166 0x54416b87e30dae) (w 0x94e3f186d701ae 0xb5a318c11d10a9 0x1214217485590ce 0x1f8c31c86d6885f)) (q (w 0x22cc08c82989167 0x1b5c06b825310aa 0x229a129c7e305ae 0xa6612987e304ea) (w 0x241a117c51f045d 0xf6c3a447e38a3e 0x1dc21e7c3cf0d4a 0x10415148558996)))) (q (q (q (w 0xe02020c119029e 0xb442bf83930fc6 0x7c433829904a6 0x3540a6811d02a2) (w 0x147c0a4425385ae 0xe4c26183808293 0x4740a482530522 0x3540a8814d003e)) (q (w 0x102a0a4c2d710ce 0xa6413f425387d6 0x4640a680d705a2 0xb5c43381490016) (w 0x53c4ce82a08293 0x22602780888533 0x196a020c0410531 0x1dc2e8429982e2))) (q (q (w 0x1b1216bc8a705a3 0x22ce37b85d185be 0xb7c37b42d785ae 0x2c08c814e85bf) (w 0x1c4433800a9183 0x229e16b88b3114e 0x22ca47bc115029d 0x23dc45382d71182)) (q (w 0x234216bc8b3114e 0xe5420748a7837e 0x23460b4866e9183 0x228600488a10791) (w 0x102a1e7c3cf10b5 0x23de1e5885b872a 0xc6e18d8111078d 0x1282485c46f0949)))))) (q (q (q (q (q (w 0x11fc255493b8866 0x48e0238122933b 0x26f633e81790d79 0x19f24e4c1790cf9) (w 0x226c33e49df82ee 0x27fe18883b09137 0xe044c780070605 0x158c22e89789403)) (q (w 0x63c0be822692f3 0x24c001859f0b72 0x77c143828b001e 0x17543cb85c703ba) (w 0x6c423a850f05d2 0x77c017828a82fb 0x5f42ea87970b8e 0x6c423a850f05d2))) (q (q (w 0x5f60d8844c805f 0x1e022cfc5050ab5 0x16e642487570ad6 0x156a424c5130985) (w 0x1eae28384130f56 0x1b1446182830119 0x9d427c408d85b6 0x230e06688d685b7)) (q (w 0x8da46bc0a9046d 0x28612d82570142 0xd32506c4891385 0xda444a407580ea) (w 0x146c2e1434d86c6 0x28414982568b87 0x20b641687cc8527 0x157a508c5130a71)))) (q (q (q (w 0x9e44884a17891a 0x287601e804e9433 0xb23e3c4750f8d 0x29c1db4445888a) (w 0x287e01e804c876f 0x24da510c5190abd 0x158c467493787ee 0x1b6623686d8919f)) (q (w 0x21da511c47d1385 0x144c14748778a0a 0x20862b08820851f 0x25aa465c5631195) (w 0x11f425540c18182 0x232606c88c8944b 0x10d247ec3f511f9 0xfd44a6443588d6))) (q (q (w 0x2276236889c929b 0x251a0bec50f02f9 0x141c4c549478a0a 0x26de00389b69317) (w 0x229203ac00500e9 0x6c45e48a58ac6 0x228608b88a0917b 0x1e823d7c5690f5d)) (q (w 0xfd431347a18ac2 0x24ce2b189328c4f 0x17ba326c56f0c99 0x15a40d145ef8a1a) (w 0xb3e16788988347 0x25e244cc4830abd 0x11c43d5497988d2 0x284e2478a128f57))))) (q (q (q (q (w 0x25c23dcc4750f71 0xb6443549718ad2 0x10d62b7843485b3 0x262a0bec47502f9) (w 0x122c400486b8ad2 0x6f600481bc9003 0x189a3d0c4ff0f41 0xfc4326462788e6)) (q (w 0x17be1fa85ee8c9b 0xb3a4c5c4851329 0x14044bc42cf8ace 0x1eae26d87aa92f3) (w 0xc823dcc5630f71 0x2612023c0470772 0x3543fd43b98036 0x10824c2c151029e))) (q (q (w 0x1c0cc49958826 0xa4e1498a27846e 0x2212514c01b04b5 0xf2c4924a2b8206) (w 0x1db42198780924b 0x3344d18884945b 0x268e082814e819b 0x5b414c4a2f80e2)) (q (w 0x28c628e855e8533 0x115422980490389 0x71630a843e8093 0x2a21fc1490265) (w 0x644005461581a6 0xd6c395486f90de 0x1b40a84a338cda 0x1da4219877c946b)))) (q (q (q (w 0x28e613a8760946f 0x1d6451dc48d0fad 0x28fe1888450947b 0x2822520c14904b1) (w 0x8342554a438702 0x1b7a523c483148b 0x962524c6c505c2 0x291c5244a4b8196)) (q (w 0xb8617086c49493 0x115230dc61b08a1 0xea44354a4d890e 0x132c3b143a98972) (w 0x9d425cc7610ebe 0xea44754a4f8fc6 0x18d430b862b1036 0x10cc20984f10c66))) (q (q (w 0x1d8c39e87590eb6 0x15342a3875d0ebe 0x6fc22a43a98aa6 0x292451c83a90a46) (w 0xea43b041bf84be 0x97c52481bf0912 0x293c36f87e304ea 0x6fe36f87d7140e)) (q (w 0x107c475832b093d 0x18ec3c686170c4a 0x104c21984f10c66 0x1d7c3b1875908ba) (w 0x1d6c396875d0ec2 0x6fc2468489091e 0x97c13a87e3149e 0x29242ab85530a8e))))))))) (q (q (q (q (q (q (q (q (w 0x7340db41bf8dbe 0x73621984f0836f 0xcae4658889119d 0x28a21d4c2bf05dd) (w 0x18b4210401d803a 0x116e244845a883f 0x197a00ec01d0015 0x148c493454d8402)) (q (w 0x13fc32288208aa7 0x13141d745578ac2 0x140c32b85f7098b 0x155e26a85568c5b) (w 0x1916281879d12c5 0xb23ebc2210499 0x11d43b24821881e 0x3ac352488988f2))) (q (q (w 0x6c443987c692c7 0x21ce04684750a1e 0x1f1a514c519053d 0x13841df4a398b66) (w 0x6c423a88b6949f 0x1cea45bc08d0a1e 0xa2a528c72b0622 0xb743764a538a1e)) (q (w 0x3ec4b14a55811a 0x13dc203853694af 0xbac25584b10aba 0x101c2544a59949e) (w 0x14f452ec55d14b7 0x296652c84f70a72 0x62c0be88bb0495 0x88416e84dd0826)))) (q (q (q (w 0x297e23f89b29177 0x184a514c2c11451 0x69422083250706 0x114425f84bb0612) (w 0x22ec0ee8421084a 0x11e428384130362 0x170445887a9100a 0x88412585bd10fa)) (q (w 0xc2616e84df0316 0x1d7a192c6050e11 0x14dc18483e705e6 0x12ac512855d0eb6) (w 0x138424982c505d6 0x1d6413a86f704be 0x293c302870914b2 0x1454184875a8707))) (q (q (w 0xe0c50885390ebe 0x124c3ac86050e12 0x9d437b825f09c2 0x9d40e88a5f149e) (w 0x120c2554383949e 0x110652386de884b 0x69c0f543838706 0x141c38641eb8302)) (q (w 0x23430c45bd8a16 0x3c407d86988b83 0xfd41fb86be8c27 0x1b4e23986d28c33) (w 0x22ee2ae82eb0955 0x1aa42d585f311f9 0x21141a681df0e7a 0x23f623a83cb07c6))))) (q (q (q (q (w 0x28960ae81610cd9 0x7cc28b86c511fa 0x1d6c0d8868d0422 0x1464384808d0a2a) (w 0x293e028891891fb 0x29661cd856b0809 0x293c202882903bd 0xfec1cd856b005a)) (q (w 0x1d6c23a83530796 0x3c402c87e89053 0x1cf4354866f0622 0xd8c1f188450c22) (w 0x23f43b088290e96 0x1a3423a81b1011a 0x9cc36f875b0e12 0x145c28c84fd0706))) (q (q (w 0x8440f983cb0a2a 0x12a41a984ab041a 0x1fa62ae88bb0a7a 0xcdc12587e70bd1) (w 0xc4411080590316 0x1cf43af866f0eb2 0x145c1b188450c22 0x17a623a83530a26)) (q (w 0x20140ee818b0eb1 0xb43a5856b0ab6 0x1bbc23a81b10bd2 0x1d6c38486df0ec2) (w 0x146428a84fd0dee 0x1e3c2e045e98df2 0x1d340d8818b03ba 0x1d4c37a87070e9e)))) (q (q (q (w 0x17a23c7c88914aa 0x84410687e91366 0x97c25584a903e6 0x1e3a2f4c55d0706) (w 0x1d543a984d5135a 0x1fa62ae84aa8f1f 0x183c2ad84eb0841 0x1e3c0ee85ad100a)) (q (w 0xb43a684130316 0x1d543a984d50dea 0x1d3c0d88475011a 0x1b7c0e889b30e0e) (w 0x1bd63ea872c89d7 0x10823c7c55d07ea 0x183c25d85c109d2 0x16ac2d6887d0fce))) (q (q (w 0x884209818b03ba 0x1bcc3a3873f0362 0x1be43a087450e0a 0x294a2d6c88914aa) (w 0x6c4309834d0b76 0x77c2d883368b77 0x211602c866e9053 0xd8c39683111052)) (q (w 0x1c2425481b106a6 0x1b7c44482110aba 0x14643f481f3041a 0x16b43c7875b0a2a) (w 0x297c27586df14aa 0x14642ae84fd0706 0x7cc28985150a2e 0xbb2275c7e9041a)))))) (q (q (q (q (q (w 0x144c149c0210526 0x14642f487e9041a 0x1d6c2dd84a88f1f 0x1c2417682a7058a) (w 0x83436f855d0a2a 0x14642f487e903e6 0x102c1c482588b77 0xbb40668535046e)) (q (w 0x157421485e90a32 0x1e3c2dd82378a26 0x22244e787308b77 0x15742dd847b08ea) (w 0x1fa410686df0a2a 0x1e3e04687088b77 0x144c28c82370525 0x8de3f4820d0bd2))) (q (q (w 0xa9c162896314a5 0x1f1c2d587f505da 0x6c411b86c100aa 0x16ec3a087050cd6) (w 0x145c28c86df0f1e 0x8440f985e90a2a 0x13ac3a587e9041a 0x60406b825a846f)) (q (w 0x2342e6880503ba 0x294a149c1b108ea 0x23414984eb92ee 0x25dc16c42938362) (w 0x1ac42b584d50b2e 0xb414980f10d66 0x6c423a808d07f6 0x12f625e85968527)))) (q (q (q (w 0x1a74355856b0316 0x1be41fd802d0d66 0x15ac110877c8b77 0x1fd42ad828d109e) (w 0xfec01685ab100a 0x62c3b5469d811a 0x1fd427546ab8dfe 0x774355856b121e)) (q (w 0x1be42dd80f10d3a 0x11d40d8829314be 0xa4e04683fb005a 0xa4c33881710d59) (w 0x144c28a84fd0706 0x8dc36f821103e6 0x17a448687e9041a 0x146411b8211118e))) (q (q (w 0xa4e2f4890d0fd2 0xac448f80ef0319 0x1cfc16c8217056a 0x60421585ad0042) (w 0x16cc3e381dd00a6 0x1354046856b0b2e 0x1d1c35284750362 0x1d043a287050cd6)) (q (w 0x13f41c1890d0526 0x144c28a85170aba 0x1b7c10881f30bd2 0x146411b83fb005a) (w 0x165a029c7e9041a 0x15ac02a80ef9472 0x1d1c360847509aa 0x1d043a287050cd6))))) (q (q (q (q (w 0x1b12149c3fb005a 0x16cc0f987c700aa 0x1b22158ca490b2e 0xb415882b582ca) (w 0x95c33142b187f6 0xa340c082170442 0x197c0d880fb03ba 0x1fd42d982b10ce2)) (q (w 0x8440f9890f0b2e 0x95e52483fb005a 0x95c23a82b50ce1 0x95e2b5821109aa) (w 0xac633a81650d99 0x95c33b81650d9d 0x1aea12bc2110562 0xa4c12b866502ca))) (q (q (w 0x8dc36f80531492 0x1fa40f98211041a 0x146428b85130bd2 0x14e1c184fd0a2a) (w 0x167a11bc47f0855 0x180212bc08d0ac6 0x25643014293811a 0x57c34542b18fce)) (q (w 0x133c0bf42b58d86 0x20e041802889d7 0x5440a6809901c2 0x11d439840998176) (w 0x15b43bc40bb88f6 0x11740be40e18ae2 0x167e10582ee82fb 0x225a2d6c4450abd)))) (q (q (q (w 0xec22ddc56306b6 0x13c22f4c51113aa 0x542300c4ff0f5a 0xf5c2ef466380fa) (w 0x106020814c8bbf 0x1004465469d820e 0xf641eb85e08d4b 0xf661ec85de8d57)) (q (w 0x96a2efc83703b9 0x12cc05046ad818e 0x181e30384148d63 0x1a7e26584d30d3d) (w 0x15ea3a2c9f90809 0x27323d6c26904c2 0xc3449b47e9820e 0x1284274852e906f))) (q (q (w 0x213e036814e89d3 0x225a45dc8b10899 0x16fa44bc50108d2 0xafc34e48c7820a) (w 0x3de07b85748d3b 0x165a47ec4890abd 0xd94207490d93b2 0x26b61e5841092c7)) (q (w 0x131244ec2091139 0xf640bf44c58be6 0x273e3128256939b 0x73205cc0b90ae9) (w 0x92414341cd8ad2 0x1e5c2e3808d03ba 0x90c12285de8493 0x23412485d50bf6))))))) (q (q (q (q (q (q (w 0x942121c2af0a0a 0x3da122c1e3028a 0x6240c1857901e6 0xa1c43b8245056e) (w 0x16142e285b3123e 0x3ce04685050b2e 0x101205bc0b70171 0x6c443c40b98732)) (q (w 0x134207bc08d08ea 0x2343fc418383f6 0x17c02d80028313 0x17e054823080b7) (w 0x1032122c25f12ed 0x3ec262424986d2 0x3ec4088505079a 0x24da262c505011a))) (q (q (w 0x6c414345df8622 0x139627284a08f2f 0x2343e3805102a1 0xc4445a47f98b66) (w 0x294a408c47b0a22 0x17260d887c70b92 0x1f0e3e188570ec9 0x215e28085030e81)) (q (w 0x75c43bc1ef0dbd 0x75e0f980510302 0x21e61e685030a61 0x22d628084ff0ee1) (w 0x25de23984690e65 0xd6433483570ce5 0x27562b1875086b3 0x1a02322c3cd0c89)))) (q (q (q (w 0x10c2132c26513c6 0x1ed448544318302 0x11e40c588148d03 0x13043af47b589be) (w 0x13542848596902b 0x11ec237873293b3 0x27e610b829293c7 0x38a51cc5050e91)) (q (w 0x1c0934a4f815e 0x144451c4127800a 0x223e44787729473 0xa4a530c4d50e69) (w 0x1972531c4dd0442 0x2e2532c17302f6 0x85c17d40b986aa 0x1d24286877485f7))) (q (q (w 0x1174399435590ae 0x99c3b048578e62 0x135c3634a678dee 0x17c2614a698d9e) (w 0x3f407f800294d7 0x3fe0d8893481fb 0x24da499c45d1265 0x186e23a81b10c36)) (q (w 0x1d6a49ac18b1329 0x1dc2536c7090a1e 0x16f62de87110a1e 0x1d82283c5070ee9) (w 0x200e4018a6f89b2 0x29c60ad81650cb9 0x1c322a6c54d0d95 0x140438a4a738a0a))))) (q (q (q (q (w 0x15943bd4a758a1e 0x6c43b74a778ade 0x9cc1784a798e1e 0x22b653888ac94f7) (w 0x1c3a41cc1b11071 0x80433441d583aa 0x142c53146698e66 0x1fc651c87f094c7)) (q (w 0x28e638485050ec5 0x29c628585050efd 0x29c438a84ff0e21 0x1b0c0d986a694e3) (w 0x190446541b3915a 0x59c0b08684915b 0x27260b389c894fb 0x29fe37e84d90ef1))) (q (q (w 0x226c0b0815b0cf5 0x27fe28689fe9137 0xa6433d81770cb9 0x2a06108875c8533) (w 0x196a4efc16513bd 0x277e4ef865f02c2 0x11ec541c7a10ebd 0x1d8c3968761120e)) (q (w 0x5b43544a8584be 0x14ca544c68d150f 0x4da42bc73910ae 0x29d45394137815a) (w 0x2a2e23e804894e7 0x141e45a85070efd 0x22d653a8a730ee9 0xe4a479c8f304b5)))) (q (q (q (w 0x135c3894a73884e 0x2a0c3b0470b8e16 0x135c3b44a758ec6 0x136c3be4a8389aa) (w 0x19d426a86768efb 0x2a3610884aa8cef 0x1e843bb4a8f88fa 0x1e8439c47778ef6)) (q (w 0x6c43ba4a918e6a 0x25242d44a938e2a 0x13f447c8506952b 0x2a0c3be876a952f) (w 0x2a0e54887368efb 0xd5c3bbc7770ef1 0x298439b4a919506 0x21a63ce886894c3))) (q (q (w 0x130254cc3a7071d 0x10cc4344a9b870e 0x2a7e0b086c4953b 0x233a550c1650cdd) (w 0xb64314864b0d4a 0x28e438487630362 0x7cc153875b0eba 0x2a8410882ed05e2)) (q (w 0x19c2352c93105e2 0x11d442c8165135e 0x1a960e889310d4a 0x2a82551ca9f0d19) (w 0x135425e4aa5935e 0x60423a8aa78362 0x1d6c3af876103e6 0x2aa617880a10e12)))))) (q (q (q (q (q (w 0x190a553c181154d 0x155a555c45d09aa 0x1d8c3b0846f079a 0xa9c3ae873d0ebe) (w 0x13e42af82ed0a42 0x38a556c4851262 0x26e0658a4b0136 0x38e55282e11559)) (q (w 0x22d427c86a51551 0x662071c2e101c6 0x10cc34046a5804a 0xd5c3ac868189ae) (w 0x2a0451c872d0ec2 0x1e2c48b82f103e6 0x38c17081d11272 0x282552caa109f2))) (q (q (w 0x2a94513c021144e 0x3da552c0e303a2 0x1d84384875909ae 0x85c17682a70eb6) (w 0x22d40e884f90042 0x2152071caa501c6 0x132c446485588ba 0x1d9c3b687690eca)) (q (w 0x38e07186c48ed3 0x2a7c07182730d19 0xb144be868c81c7 0x1aa2071c0e3153e) (w 0x1b14071876d82b6 0x223622e865081c7 0x1d7c4bec4ff0ec5 0x224e4498758953f)))) (q (q (q (w 0x2a8c0ad897f0d51 0x244435440e381c6 0x38e07186c482b7 0x25fe34681770cdd) (w 0x492551c4d70eb1 0x41440e4aa5800a 0x544082801c903b 0x28ac06b8aa9829a)) (q (w 0x256c30a8aa8955b 0x1a6e046869a8c2b 0x160246dc06711b5 0x34c4b5458180ce) (w 0x1ff455680e292b7 0x246614b89189553 0x2abe0718a2b0015 0xe4231cc1050c71))) (q (q (w 0x9d413983fb074e 0x2abc0698151003e 0x34e0718aa90c72 0xa621d3c51d05e5) (w 0x34e554827301a6 0xfc03f809f0015 0x239600388e48c73 0x256c46d88870015)) (q (w 0x2ac61be8a98955f 0x9cc1fd80d71232 0x38c0698aa904ea 0x2ad647289189567) (w 0x35c54a81050299 0x18e40a84ab79456 0x26dc55cc0d7029a 0x203e40781509577))))) (q (q (q (q (w 0xb2a55ec0d711ca 0x38c4c88ab3156e 0x2acc0e88abd01a6 0x28ac48c4abf81c6) (w 0x2a0c548883e9583 0xe3c4f182f5072a 0x2af4053809f0726 0x54441e8051079e)) (q (w 0x1a6c06b8919029a 0x2acc0698abf1582 0x2aa412f827304ea 0x27e07183fb03a2) (w 0x54a039c07302a5 0x654428825d0536 0xa6e23e89c081a7 0x2902041c0150105))) (q (q (w 0x9e440143cf81ae 0x200e16187088d37 0xa2a144c08d0511 0x234146428b811a) (w 0xa1e0468286851b 0x17023e3c08d0f8d 0x23452945c189ba 0x1b4e1fa86d2907f)) (q (w 0x29b244ec5711139 0x14343134a418582 0x39e04680e68c4f 0x24ea3ebc4dd0fad) (w 0x2342e4493b8ad2 0x2e62b580b88b93 0x1e5a529c5151515 0xb840df47978a1e)))) (q (q (q (w 0x1ee604687b8837f 0x2622f4c08d0bd1 0x143c07b4099800e 0x90e2a7824281ef) (w 0x3fa3dac2dd0f69 0x144430d40ff8a1a 0x247e046891e8c37 0x1912414c47b1051)) (q (w 0x23448646458aca 0x20e623a8838921b 0x16ea44fc4df113d 0x141c3b445bb88e6) (w 0x34e2ae80d28ed3 0x13123a2c56b0e89 0xb4c01744c587de 0x15c62b889aa805f))) (q (q (w 0x24ba4d5c48f13e9 0x2343eb492f88d6 0x24ee235893a8faf 0x21e205cc3f10171) (w 0xfd44ff43f18aca 0x1e5e046879687eb 0x225a07fc08d01fd 0xfbc32248798ac6)) (q (w 0x143e287883887df 0x25ba2ddc5010b75 0x35c433814d01a6 0x1d7c25c889281a7) (w 0x542322c2170eb6 0xa76433814d053a 0xee241cc2bf1371 0xa7404f48938702)))))))) (q (q (q (q (q (q (q (w 0x27c3f180e301ae 0xa761b7834e813f 0x23ca1b7c1f31319 0x2a6244bc25911ae) (w 0x2a5406680a704e6 0x54401f8605157a 0x7246bc0d7029a 0x5340a8803f019a)) (q (w 0xb1429c401d81ae 0xee41bc8125019b 0x5340a8803f0016 0x2ac44b7c51301ae) (w 0x9cc06b88d70c0a 0x14c4a148d7803a 0x7413a88d6931b 0x7441fd80e3013e))) (q (q (w 0xf04116812281c7 0x1082091c4c9078a 0x766209844d03b2 0x9d63c589bf10b1) (w 0x1e3430b81d90f39 0x13fc22e893b0c3e 0x231c00541d988de 0x155c47b87a08783)) (q (w 0x754177808d054e 0xf542ab41d583e6 0xbc24dcc2b911af 0x9cc09681510102) (w 0x54400a80290186 0x28b200ac0c3025a 0x19c2040c8690f42 0x2162061c68f02ba)))) (q (q (q (w 0x1a22096c78b0aa6 0x19ae360866b02ba 0x19f2338c15d0cb9 0x55435a467d91fe) (w 0x554357478b8da2 0x1e2c34b48ff8d96 0x27d606380de8f17 0x19c24ffc1550d19)) (q (w 0x122338c67d02aa 0xd343e3875b0a42 0x7441ef840d094e 0x14da33ec70903e6) (w 0x2a0e28b8a2d87ba 0x1ee2545c45d1275 0x3c44524a9186b6 0x1d9c23b8732914b))) (q (q (w 0x20451b47878f0e 0x254c49d408190d2 0x1d64453875b08ba 0x1d7454f82a703e6) (w 0x1224290845492a7 0x2060408776946f 0xd8417a829d1465 0xa7621984a50846)) (q (w 0x1f0a3bbc46b1539 0x245254ac467122a 0x82c4af4a998912 0x232c492849e953b) (w 0xbbc40d8625054e 0x13d40f986350c76 0x18d6219845d0f66 0x1d5c3a7879303b1))))) (q (q (q (q (w 0x1d4c3a8874d0eaa 0x23043d741d98efa 0x24ec485885506a6 0x23fc348474d8866) (w 0x21543a6878a90ab 0x7cc3b482e10a0e 0x190430f82ed054e 0x141c09682e10f3a)) (q (w 0x1acc0aa86ce8e9b 0x1df400e874d0d2a 0x1b3e0f980e303b2 0x1d3647289190429) (w 0xe441db82550541 0x1574248834111da 0x157c292825284ab 0xe54207840b04aa))) (q (q (w 0x1df43a681bf0102 0x38c0ec812d0a0e 0x1d84175825f03e6 0x8f40db40818d9e) (w 0x14bc278819f006a 0x1e54210844b089a 0x188c3c686171036 0x132c250861f0c42)) (q (w 0x1b8c219845d0826 0x1ba437586e10dce 0xd6283877d0dca 0x20e447282971211) (w 0x1d74446875a833f 0x102c1e584b90ec6 0xe5453a41b78a0e 0x67c0df81b704ab)))) (q (q (q (w 0x76415f82ed04be 0x7cc01a80e30102 0xd63be812d0506 0xb82009c013125d) (w 0x19043ce80818292 0x1d6c25c845d0a5e 0xbc4153875d0ec6 0x141c3be812d05de)) (q (w 0x1b1201ac6df006a 0xafc0cfc6a913fe 0xe020ecc01d05da 0x5441dbc80d023a) (w 0x108606b88670082 0x1d5c26587930c01 0x1df43a987510eaa 0x13c421987588923))) (q (q (w 0x1d8454084a18972 0x1df43ce8633042a 0xd14175842105c2 0x76412f80350a46) (w 0xeda210ca9f025a 0x35c0a8814d10ce 0xe544e58556876f 0x1d84542875f0ec6)) (q (w 0xb8424882ef054e 0x76412f8421076e 0xd14291812d01c6 0xd63f186df006a) (w 0x21bc0c880711059 0xf3c0a4822904b6 0x1f41db41d981ae 0xede01a80d702a2)))))) (q (q (q (q (q (w 0x1d8c3b084b912a5 0x6fc01a82ed05e2 0x2a2c3ae41bf876e 0xede0f987590eb6) (w 0xbc43e1879d0c3e 0x1d8c3b085070efa 0x12843ae43cf837e 0x1e7431984218efa)) (q (w 0x1f0c28381bf0923 0x1d841e7825f0efa 0xd601a88a70fc6 0x1d642198413083d) (w 0x1d6c3af875d0972 0x85c3e185070ec2 0x1df4065825b0302 0xd41398a4b0456))) (q (q (w 0x5c05780de837f 0x9cc065825b0332 0x2f448881bf114e 0xeda01ac03504e6) (w 0x1c243b1875d139e 0xe540db40df8f86 0x6fe01a80de836f 0x4ca115c78f0921)) (q (w 0x37c17843b7803a 0x6fa06fcaa3006a 0xd438441bf9546 0x232c1fe874a879f) (w 0xd4c177840f054e 0x1ddc4bc8641072a 0x1f0c1e7808d0f3a 0x37c12f8035116a)))) (q (q (q (w 0x1d8c3ad8433037e 0x1d843ae8aa30eb2 0x6fe01a87fc81bf 0x127a1e7c1550d2d) (w 0x10cc278890b0306 0xd4538822a8307 0x6fc115c25f0efa 0x1d64235875c87fb)) (q (w 0x60a1fec3fd083f 0x187c319840f06a6 0x1ddc3ce8395073a 0x14143ac868d09ae) (w 0x97c384874b073b 0x6fc21f8a9504e6 0xff454c86df01c6 0x1d8c3ae803501be))) (q (q (w 0xf2c205829c837f 0x155c33786250f52 0x1ebc235839504ae 0x12e43ac8489011a) (w 0x6040f387090ebe 0x2840f98a270416 0x1df417682f1054e 0x8ac01a80df14e2)) (q (w 0x79c235875883cf 0x11620f3c7630eba 0xf7c362873d106e 0xd4c3a5840d0796) (w 0xb642f9890b034e 0x95c2cb890f0c4a 0x7407184d70866 0xbc40f982ed054e))))) (q (q (q (q (w 0x1b7c38487590a0a 0x944f0422b876e 0x32c12d81990e96 0x1a440ae86728333) (w 0x8ac3658a81053b 0x38c00e82f10332 0xe74384422b8dbe 0x10fc139825f0dbe)) (q (w 0x8ac3a5875d1532 0x38c28d8a95037e 0x37c0f38a990dbe 0x57433c4035806a) (w 0xd43b140df8d2e 0x16ec35f40358ec2 0x6fe364854d0cbe 0xa220f3c2011521))) (q (q (w 0x2292115c2b901d6 0x1b2434c86c107aa 0x38c3a542d98d76 0x1d6c25c8aaa873b) (w 0xa9c00e82e10ebe 0x154c28382ed025a 0x2a044b943b7806a 0xedc3b143fd85e2)) (q (w 0x1b021dbc6df07fa 0x1b44366869911ae 0xbb41db82ca87fb 0x18e41c088bc876f) (w 0x5340a88919023a 0x6fa248c0d710ce 0x1b2c36886cd09aa 0xf2c4468762837f)))) (q (q (q (w 0x1d2c1ca84d50816 0x1d7c3ae84b90eb6 0x141c071808114ea 0xd42a9812d0dbe) (w 0x157a250c3b704be 0x29c2938393084e 0x2ae448c88c3022e 0x45e4db80d7029a)) (q (w 0x135443d82b90c85 0x1b24366869908ba 0x29c436586d10d76 0x3ac03285c8884f) (w 0x1d6c39687090572 0xbba283c1f30d52 0x1b7c165c5070596 0x257c486450793a2))) (q (q (w 0x109c28387628a9b 0x10fc01a8859022e 0xe3a213c4a1076e 0xa5c4f180a704aa) (w 0x5340a88ab900de 0x10fc12f89b701ae 0xd425086df076e 0x1a6415c83fc84ab)) (q (w 0x278a14bc6d10d76 0x26e439e43fd93a2 0x141e354875f0e12 0xa5c28383cf0d69) (w 0x157c290825507fa 0x1b7c21f8427090a 0xd41db82730942 0xa5e16c86ca84ab))))))) (q (q (q (q (q (q (w 0xfc00387e10771 0xdf411684c685b3 0xfc16c800b076f 0xb6606b814d02a2) (w 0x1e2c36f82cb052d 0x9cc16c89d1074e 0x95449887e30ffa 0x95601a8a3b006a)) (q (w 0x19b414bc4d50b75 0x1d4c3a7872b0ea2 0x1d2c26a81b68597 0x38c0dbc75f14ea) (w 0x124412f86df05c2 0x4b415f89d105da 0x95401a85530fc6 0x1d443c182ca825b))) (q (q (w 0x199414b87028597 0x156a14bc7110e1a 0x21cc402831114c2 0x19ac061845d0f8e) (w 0x30e44a82e1052e 0x7560ea82010ce9 0x8043dc40c38186 0x1e8438886750ee2)) (q (w 0x102c206839506a6 0x38c16580c307be 0x1b7c44a885905c2 0x135410080ee8187) (w 0x1dd438a877f0cf2 0x22540df829d0186 0xb84538885913a2 0x97c36f8255156e)))) (q (q (q (w 0xd4096897304e6 0x3be512868a8187 0x135433b815d0d25 0x7820aec8050ab6) (w 0x3bc215818103aa 0x25cc12f86c504e6 0x1b7c0718ab705c2 0x29c4362815d053a)) (q (w 0x278c242827305c2 0x25cc06189d1112a 0x9540968ab70dbe 0x37c36840c3806a) (w 0x2adc4b982730186 0x30e096803504aa 0x1d7c3848aa70eb5 0x37e17880a103e6))) (q (q (w 0x216406f825f036d 0x2adc1708a7101c6 0x95409686df006a 0x2764032881881df) (w 0x60423789d10e5a 0x1cf40f98a810ebe 0x51a0aec2f10142 0x165c032859101b6)) (q (w 0x11bc27980fb0e5a 0x1cf434689d109aa 0x1d7c384875d0972 0x14840ae825f04e6) (w 0x1b1407784850abe 0x29c455b82e10186 0x4b436f8255006a 0x4143de800a8187))))) (q (q (q (q (w 0x3be06b8a2b029a 0xc4445b896110e5 0x1cf422e806501f6 0x1d743b1875b0e5a) (w 0x1b144e883a70e12 0x1b7c061893101de 0x28ec12a8035025a 0x26a01ac761006a)) (q (w 0xb6204dc2730742 0xe544fd40c381de 0x20408c8a750016 0x219c0a6815104be) (w 0x82040c0d7003a 0x271a077c77d0c8a 0xe5420985a10fb2 0x1d6c3af84b90eb2))) (q (q (w 0x3bc096c25f14ea 0x204524890f10fa 0x110407188890e96 0x1df401a8a970536) (w 0x2a5c09680de8103 0x8a06fc0350efa 0x29d41ca87d912f6 0x292406f88f90a42)) (q (w 0x97c36f8abd073a 0x11e401a8081144e 0x2063b086df0eb2 0x1441a688431129) (w 0x34c4a140df88fe 0x45c5478aba81a7 0x26c4ff40d381a6 0x1aa436280e30e96)))) (q (q (q (w 0x84453d868a81df 0x1b0c35381b302aa 0x1b1404d8670822f 0x8441b484ac825b) (w 0x34c08b812d08fe 0x45e07180350102 0x16cc0f08181046d 0x11d44ec80df03e6)) (q (w 0x1d6c39e899105de 0x14943a582bf0ebe 0x38c52489430536 0x19f4255412d806a) (w 0x96415389f882bb 0x36c34641b385da 0x6cc12f82730f42 0x195c2c181470162))) (q (q (w 0x37a06dc0fb09aa 0x1cf206fc47f151a 0x165c06d85b302ba 0x38c3a586c51492) (w 0x1cb206dc4d50e12 0x36c23d815d900e 0x1d7c3b1874b01be 0x2a5c0718117025a)) (q (w 0x204069847f0832 0x20636f8761006a 0x1fe407481f30a99 0x165c0d880d7029a) (w 0xe2412e40d3811a 0x22540c0834f081e 0x1f1c25e8051069a 0x2644177855d03e6)))))) (q (q (q (q (q (w 0x243410b82a70986 0x6c401a80fb01fe 0x2342cb85850b66 0xe9c39e40db81a6) (w 0x135c06986c501b6 0x1d843a5875b0eb2 0x22d407188890e12 0x20449c87e30dbe)) (q (w 0x40c740db806a 0x6742c985b50b3a 0x20fc0f181cf0476 0x20140d887c701fe) (w 0x62c5858d0fea 0x40c01f88510015 0x35c0a6815105b2 0x11d4000411788fe))) (q (q (w 0x14ac30d400181f6 0x7cc2ee8873082a 0x8ec11382ef0b6e 0x3fc41f808f054e) (w 0xcea047c0fb0362 0x20142f581e30862 0x1cb4188808f0b9a 0x3ec000814713a2)) (q (w 0x1cf423a81b101be 0x1b143b1875b0e96 0x38c08b8a490e12 0x11fc3f18a310dbe) (w 0x12cc49c80db0832 0x601a823f0102 0x2040c4730e5d 0x1814000c035148e)))) (q (q (q (w 0xebc25a84f0806b 0x1cf452b843301fe 0x1d643b0875f0d8a 0x1df4384875d0eb6) (w 0xf2c1ee83e30b7a 0x16143ca874b0a7a 0x195c2cb86530bee 0x289c099825f05d6)) (q (w 0x38c0008275157a 0xd42de877d0dbe 0x36e0aa86a8811f 0xbc41628273033d) (w 0x404782ef157a 0x145429c408f806a 0x67a047c001011e 0x2af4077409b8136))) (q (q (w 0x1b7c000808f058a 0xf74091408f806a 0x25ba06fc51306f2 0x36c34640ef91ca) (w 0xb140cc819e81b7 0x4071801d05da 0x284404740e38dbe 0xb140cf41178002)) (q (w 0x38c13980ef022e 0x23e01a8001011e 0x1e6c20984cd0025 0x1d643af875b0866) (w 0x4c24789968027 0xd5c1af835d0e5a 0x1e743ca860f12e2 0x23426b84330ca6))))) (q (q (q (q (w 0x29b43ac87610eba 0x1f0c01a87090e96 0x4e000808f141a 0x96c17a81810da9) (w 0x38e06582730722 0x38a077c51305e5 0x135c34686530c1e 0x1d643b0839b011a)) (q (w 0x1d743a58a6d0e12 0x1f0c01a8013072a 0x4e000808f141a 0x1d6c3af81811329) (w 0xf741c040a18142 0xe441c6840b01a2 0x24bc43482f5072a 0x1d7c050841304be))) (q (q (w 0x194c30784330eb6 0x29b426b8709011a 0x85c52b82928143 0xe9c36282a7058a) (w 0x97c00e82ed0986 0x144c26b808d0eee 0x1aa407883f481c7 0x3bc1e583e30e7a)) (q (w 0x1cb407183950816 0x17dc0508997091e 0x1d8404684d70cae 0x1d643ad8a6d0e12) (w 0x23c50687c3006a 0x4e3ae80130002 0x2382047c39d0dbd 0x1f6446f85d30712)))) (q (q (w 0x3fc18882170e5a 0x11441868a830e7a 0x1d64444875f0826 0x286511875b0362) (w 0xb1414580df14ad 0x1f1c0f982ef054e 0x265c240872d00ca 0x161445c86c50142)) (q (w 0x165c48780d30b66 0x1d840d8808d09ae 0x29b43ac875b0e12 0x1b7c5118889011e) (w 0x291c00980350002 0x138026 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298276011972355948638),(1,222652312666118),(9,9150620994589386866782),(10,106115154305177),(14,12349530271),(16,1035929081647349934),(17,126458334429390),(21,936845489718042764),(22,1835103),(23,174243515532930815350438074963846827999279),(32,1126003273486295194),(33,599232499111764944048062873734),(35,128657693171867),(36,1126030764498436270),(41,139105067212993),(45,1823983689688825871),(47,116010960470195),(57,932332544376094859),(58,936862534161784971),(64,1035941171442835558),(65,14026924169),(68,6493956555211755569288),(70,516155),(71,8265010640366953562206),(75,8154433764214355206280),(76,972892429148692627),(77,1013416031312658588),(79,76169447903163196956721199),(81,7600774715377992712257),(91,1751930493697449994),(92,12987052816778924777545),(93,128656685785135),(94,842274297670213779),(96,87421443252359),(97,1094501715527786655),(102,139104999710877),(105,262728396578588150251581951584190576681007),(109,10470227999),(112,136355549028417),(115,124826313759667769133744187),(121,174245343444551341055235539146589446946847),(122,1824007878944710662),(123,316948317316762585062955171887),(126,1824007880823758854),(133,102814874558598),(147,981886983952621703),(151,14832328853),(155,6936682921528885657740),(159,990895282651857036),(164,12416442431),(173,106115422945308),(174,835662),(190,109412398870107956040917039),(191,222104838832168),(193,34349391988638091717863018792093362017544522104879),(196,2474746143630839403718395256160282),(198,31131758528153741401669642),(201,105565599940671),(208,111829918476951087208980562),(209,7627097171416302116710106792591401),(213,32340684347767820887670790),(222,75566792792319196463841419),(226,36271648864101102147436584),(230,113643491687329515422146616),(233,8620303888645783627377463232553007),(235,130845172359183),(236,842273747377578047),(243,309519165923708230582120095758),(245,1071953480081825831),(246,6715407572583371096198),(248,71939720181062681064751242),(257,1842034374364004401),(259,100067236438159),(274,14352084835742194417670),(277,94905289075238411090255901),(279,1094478076094660755),(289,309520977762821076142776508458),(290,12952510521),(292,132506252443793),(297,1135030815786991772),(299,128150749096656005726191675),(306,1116992773347090489),(314,139104328466543),(323,11585104750433446281258),(324,11585104750433446281242),(325,11585104750433446215706),(326,11585104749883086422042),(327,1139547611231772854),(329,2596450522304369832751454587600922),(332,85772108693601),(333,16175161531),(344,127248666980917809680670758),(346,1008893188150919233),(359,309520677191730770604596805674),(360,11745353863),(362,12886196287),(363,12550848575),(365,16711688375),(367,12214329375),(377,16779206875),(381,93698577121650242220384294),(382,1008885487811174425),(388,2434173912501107104681488659439663),(397,9224430503728185057419),(398,1126030764498698446),(402,16980123706),(405,37783101309053563100954672),(418,15772278971),(419,1008892088102420545),(420,8781704141259279032518),(426,138554170359931),(428,1080977169931051089),(439,139101174210609),(443,4206235996809310306322),(447,1094495670428213395),(449,139104932995265),(467,1990875),(468,106115422879901),(475,16308953235),(479,1507448),(480,716158662213771398),(484,75566497788544600430035082),(492,1824026575072108616),(503,309520677413163774677482979388),(504,14020088509750865256508),(505,126035018231867612016033842),(506,12765628834750780792858),(527,16108011631),(528,7626810007715158032291762893955128),(530,16174678191),(535,129208120033446),(538,13577312604388663763017),(539,36573880323514957748928556),(544,16174817326),(546,131404592832607),(557,1126029113016311978),(559,2454451367624186462040841685164049),(560,940873120095352198417707663405),(599,113811735699591),(604,138555110080629),(606,21270122678717397669908917133366345766),(610,69292378575947752997978706248991203359),(616,37783396502006285545832488),(626,7464243683368268650762276337819696),(628,4237642504635109554163058745624980222785298480),(629,14905532225839887122472),(633,21270122686147456569133365357963624504),(637,136904298659993),(647,264937908971150434294726705166),(683,309521584070634995852744572988),(685,128150859795137595272052798),(696,517282369375261155499465413233124085055548),(698,213856219643910),(699,120407194837134),(700,213308745809960),(701,224853617901608),(702,2332742054721694262400277683683342),(703,1116998823077920920),(704,111611101716619),(706,3547451),(707,16980467919),(708,3318043),(711,932341340804694166),(712,3547423),(714,32038452888361113923944458),(715,130568711434366853621465150),(716,3187043),(717,96217939001483),(719,106115489980561),(720,21270122678719211833617790445988495422),(721,127008089825415),(723,3350827),(724,8929061901822569136274),(726,137451906785375),(727,91580853751795062737190974),(728,2744623),(729,3547439),(732,138555109933185),(733,2535593388461832583465130476830737),(734,133056611958907),(735,87421510361227),(736,11437499272096421175334),(737,136905507037366),(738,3547447),(739,3383611),(740,32340979549718945017839630),(744,10603716663),(745,1085491219147604103),(747,3547457),(748,21270122678717397669908921531949793302),(749,3099395317538511470598),(751,104576031414278396255363103),(752,224306009833544),(753,133605159518355),(754,3383631),(755,104878373558647647747260430),(756,232760536037143348928926007322),(757,3481935),(758,3514703),(759,316948317316753594907674402878),(760,2596457946921700691196017059119164),(761,3416411),(763,3514715),(765,11806479192865622130736),(767,3514721),(769,11437526296992653131814),(770,16980123835),(771,222109000056931),(773,2596440617272824533274312479211590),(774,2941243),(775,3449191),(776,14631419999),(777,711654509138894875),(778,8965946382770263793802),(779,3383659),(780,113260301639771),(782,94905289007684416478355482),(786,3481969),(787,32342381650910976496230442),(789,3383667),(790,2787923933854894409042773961854226656502726682),(791,3449203),(792,986391685037899935),(794,2509096554092141601292829444334057899774640184),(795,21270102391356941145964689790048338000),(798,1071971074415616071),(799,16711950544),(806,302093037066712479041694851134),(807,120409073901718),(808,21270183535852147602715405446500024382),(809,126941933975522966097346622),(810,15101198429),(811,129359785614752224446758974),(812,128654538793115),(816,1080959577744744497),(817,113811198828694),(820,8855364976073895190575),(831,783712107270774830),(832,174244845044907583000300691366315278336047),(845,106115288473719),(846,1126006022265364637),(847,37783396502000237560561704),(848,864776900026572864),(850,126457193283751),(853,1837537373954220104),(854,828762947891437703),(856,837770698042949747),(859,9224362949183415115915),(860,102266796490815),(873,12322906976431257542726),(874,886401642488316187993707167782),(875,105565331505215),(876,13577312604388730871887),(887,12483739711),(890,132507124899918),(892,136354878374007),(901,1117019163908300858),(930,517287686287244295162772619581169108484176),(950,10469777439),(955,21270122686147456458421375718314721336),(962,12322934001327489499206),(963,131956832059503),(964,108203325463028289376108614),(966,3383655),(967,1523775),(968,2941231),(970,3449209),(971,11585037196439035723823),(972,8264857502583775559738),(973,13872496542763753201752),(974,124826313791197365041610814),(975,21270122678717397670044048764036431898),(976,309521584070634995852476137528),(977,113945612425733335698653222),(978,36574286196931022469922886),(979,10671562894),(981,316947410622438425180156444710),(982,1842038771873669164),(983,302093943871829718097587798078),(984,1053925882802741313),(985,309521583996834513706558095408),(986,316949526095008244352936173582),(987,747749032988717620942231429162),(988,309519165923712734181814820878),(989,87421443227783),(990,15503646855),(991,128657491705979),(992,102266795728959),(994,8634085135073625366571),(995,11142315338119512449038),(996,12550791327),(997,1094477525801844870),(998,100615985512590),(999,1035943925054292115),(1000,75566497644411818020651146),(1001,14020088512500382261301),(1002,132507124900047),(1003,11437499272096421175318),(1004,132506252411087),(1005,10671571097),(1006,113811198828698),(1007,1013397337601638536),(1009,16308986039),(1010,123708011389048),(1011,3449143),(1012,932347937874485393),(1013,120407060603014),(1014,3383643),(1015,2892123),(1016,138553096355963),(1017,2842939),(1019,3121499),(1021,87421711769734),(1023,37783101318056363772248104),(1024,1053969321029140687),(1025,139100905775162),(1026,3481903),(1027,1695846),(1028,1139548157564633244),(1029,8892272009662464139438),(1031,599232499111764944048666886290),(1032,109411771653779054783848495),(1033,1117005969500332110),(1034,16778936434),(1035,1117005967889727583),(1037,3416445),(1038,113810125070475),(1039,12953542780),(1040,14497218655),(1041,16980082875),(1042,9224425995178608017555),(1043,102815008759955),(1044,1906744597028558015456429025345550),(1045,120411019985043),(1047,788217356300238987),(1048,1116998272918937664),(1049,1117015865104982112),(1050,2048111),(1053,16980492507),(1054,14698143891),(1056,136352327803005),(1058,79170139185167),(1059,136352327802993),(1060,16980533426),(1061,136355549806721),(1062,136354475802753),(1063,96217939001489),(1065,2535568627847326109536965464662042),(1067,63143441561285572801942744025963020348),(1069,15101296729),(1070,309521584070648513799190675530),(1071,2535600816102068336287974356025400),(1072,309520677191744295698673778750),(1073,792727552393306248),(1074,932332543839166602),(1075,12550660243),(1077,114852565094406983399596124),(1078,10671546506),(1079,6789226074074862731402),(1080,750227330918927611300604690479),(1082,17833685210871661313736710),(1083,1071953479478657070),(1084,309520677302469797786337919024),(1087,3088755),(1088,10671570967),(1089,747749033136291575730863915022),(1090,100615985512595),(1091,120408805466259),(1093,916113412504594915006008148018),(1094,174245343525700793161555290896516671832126),(1095,9150639005139001606187),(1096,10469777473),(1097,1089990966390153351),(1099,73148498516802761632702614),(1100,16779190447),(1101,86871888822369),(1102,13577312602188029632529),(1103,93698170950976262201860146),(1104,9224425999577929474195),(1105,7600923318221502128187),(1107,15772115119),(1108,15101296793),(1109,113810930393238),(1110,15200680128819680215100),(1111,1008893187614048281),(1112,3481963),(1113,12215107647),(1115,32644945066126123295170586),(1116,3416427),(1117,128452869835063674763231274),(1119,102815008792726),(1121,100616455315603),(1122,6936818044912077586578),(1123,87421711687819),(1124,100617260753031),(1125,14020088508102268911676),(1126,120407194779782),(1127,13577366650333239574576),(1128,9663914009),(1129,100615985512601),(1130,115462613680263),(1132,1035946675376742550),(1133,120407194738827),(1134,12886327359),(1136,8486326530506415587462),(1137,950355739314184335),(1139,12953518129),(1140,1126033509989138578),(1141,13356005721448725102666),(1143,87421577486478),(1144,10671513742),(1145,8486448143090188738710),(1146,113810125013131),(1147,15100256345),(1148,16779190507),(1149,7342534367140935344304050072412187),(1150,16779141295),(1152,16980533468),(1153,113810125013137),(1154,911162559004888583535338201129),(1155,137455262458039),(1156,102815008792718),(1158,2596450522304369832751454587535386),(1159,125733008155908336922640446),(1160,106115422945437),(1161,124524082349806706056069180),(1162,16309403883),(1163,16309379279),(1164,100615985447057),(1165,123709823844433),(1166,16779141327),(1167,2596450522304369832750904227741722),(1168,10671472667),(1169,12952477745),(1171,16779141351),(1172,130870573684138420438614038),(1173,126457931743321),(1174,14094483545),(1175,13208413754460270772294),(1176,16309379303),(1177,2535603292889062664220176085123152),(1178,7261394826717245441077138673819695),(1179,12765561280205473407007),(1181,13577348635934797389872),(1182,87421711769745),(1183,10671538315),(1184,827009233771560510947076997199),(1185,16779190503),(1186,1071970524056510603),(1187,316950432973840415854866948125),(1188,1040432130444902538),(1189,104879037767555983658958910),(1190,104576695564619044209549341),(1191,16779206739),(1192,128654538793103),(1194,990895282651758619),(1195,137455261605939),(1196,16779206707),(1197,100615985438855),(1198,87421577486394),(1200,12952510513),(1201,123709555335313),(1202,12953550905),(1203,21270183513565901537836806884918157372),(1204,7707632599821125204926016757661747),(1205,87421241925767),(1206,85222285721734),(1207,76473524077542113088364690),(1208,8356830638134012355363544593268816),(1209,1080970025790455952),(1210,10670530583),(1211,131955220668523),(1212,309520677302469803284835729470),(1214,16912441459),(1215,10201727073),(1216,12953550897),(1217,14094090311),(1218,10671595662),(1219,68625776584962196018599251691090600010),(1220,118761349963929),(1221,1094503917571227854),(1222,139104396042433),(1223,133055538462918),(1224,132504104698001),(1225,1126029114962821326),(1226,886400735683257500131486654502),(1227,16980533486),(1228,517290344804090521748235789593562248249389),(1229,15772377295),(1230,16175128752),(1231,118760544657543),(1232,75566792792319196128297106),(1233,87421711663243),(1234,15973802055),(1235,96718677800186443045756969),(1236,75566497648920365718945963),(1237,936862535235526815),(1238,123709555343453),(1239,132504104665233),(1240,120407194837142),(1241,130857387344046),(1242,16980345051),(1245,9224462011331243327658),(1246,864778000075071518),(1247,16980467943),(1248,15973834939),(1249,16980492523),(1250,129208119902382),(1252,86871619936321),(1254,37782510950181812616658984),(1256,1892559),(1257,16779108559),(1258,1080987064529297504),(1259,16980500668),(1260,1069618884033426265920741531710),(1261,100615985504398),(1262,118761148563591),(1263,86871620321377),(1264,123708346933398),(1266,87421510344839),(1267,74960116147105199498666038),(1268,37783396483989687744757812),(1269,9224430485583491711115),(1270,1819489987075645487),(1271,100067437764751),(1272,8781582535272575656075),(1273,981868288160776257),(1274,6789226061979496546439),(1275,123709823770769),(1276,3630868268580297488532157522993178),(1278,118757927338119),(1280,8929260079450982867150),(1281,16778911919),(1282,16779190479),(1283,15973703867),(1284,1035943376841785478),(1285,87421309042826),(1286,16980467887),(1287,98416425255046),(1288,16980533436),(1289,4746653362241336327733939994214534),(1290,70730204160225930347012234),(1291,16779108527),(1292,1121502422637977753),(1293,977394931948839057),(1294,13624377485),(1295,13624279181),(1296,16980492475),(1299,8929260061856649109678),(1300,1139516821147631786),(1301,100615985537171),(1302,139104999973083),(1303,96217939026059),(1304,16309403867),(1305,8265069165717538734161),(1306,96217938968721),(1307,129207314538666),(1308,16912957563),(1309,15503646895),(1310,12282355814),(1311,896305464738879200475201789994),(1312,1139539361538744443),(1313,73148498570856949995421830),(1314,132507124637871),(1316,132504104452159),(1318,137454725750954),(1319,7969822187946138321042),(1320,8265123242997524987979),(1321,1139543212647989422),(1322,102266795712559),(1324,106389936675054052161749017),(1325,1085498367181299929),(1326,1130536012722446553),(1327,132506654785710),(1329,316947410733078338533331492890),(1330,85771571437633),(1331,136351656190009),(1332,1117019162029252638),(1333,1126033511666892982),(1335,16643973175),(1337,1076487318628786326),(1339,138554572284001),(1340,8855491099955487432747),(1342,105563317608479),(1343,1117024661198004336),(1344,106114751537264),(1345,16980386011),(1347,10469777433),(1348,10470228065),(1353,9298212957725321977899),(1357,137455262703767),(1358,106114617319485),(1360,9664471071),(1361,15436030071),(1362,8043618171440365453447),(1366,101167351980189),(1367,120408805466257),(1370,1035928531287400593),(1372,8523220016453804753030),(1373,73148535320217266565669008),(1376,100615985537169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1778862,get4 s1778862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1778862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d843af84d501a5 0x53448c895d0eb6 0x16f436f80d71576 0xd60098001137e) (w 0x2861f182c50a79 0x23c13a80350136 0x230a01ac0010c0a 0x35c4b7837d14e6)) (q (w 0xf8c162853a81bf 0x144c06f809b01c7 0x23c3028035132e 0x4c51d80010026) (w 0x60008013131a 0x20aa009c1490039 0x29f44de403581a2 0x26e0bb8666811f))) (q (q (w 0x37e38081790d05 0x3be11480d111c1 0x1ffa07fc93f0015 0xd5c3694117847a) (w 0x46408786988247 0x4b60a886c4821f 0x1b12099c48f06a1 0x1d920aac71d02ce)) (q (w 0x11dc39840818102 0x196a040c08108e2 0x1afa0bbc17b02f2 0x1a820c7c6c907ea) (w 0x6c0f8419994ca 0x28c429285210b52 0x6762af8007000a 0x203a0cfc191091e)))) (q (q (q (w 0x54409341b3800e 0x6de1cf84f6824f 0xfe439441bf805a 0xb20e7c6190d82) (w 0x74c31d41d59506 0x10cc3cd841308ba 0x1d7c3ae87630972 0x1b7c3b087590eb6)) (q (w 0xe9c0df81d3872a 0x36417f8391044f 0x1ec24781f08453 0x1ee00282290322) (w 0x7c636283f90e59 0x8a636383f90e5d 0x1ee0ea807b03e1 0x14940eaca2d0059))) (q (q (w 0xbfc1c8822700f6 0x1cca03dc19f01b2 0x7c20cfc6cb07f2 0x4743e6407b80f6) (w 0x1c0c880770b52 0x3640d9422781b2 0x54a11bc2270367 0x1ec11b811d13ca)) (q (w 0x157a03dc3a701b2 0x23542e98481077a 0x1ec0f8802d01b2 0x644241819c82a7) (w 0x54c1d381b2833b 0x54c327807b033a 0xbca03dc7bd01b2 0x266c0f841538a42))))) (q (q (q (q (w 0xba20d9c07b033b 0x96c318825f054e 0x77c0c081a70b52 0x18a42eb85b303c2) (w 0x1cb42198059113a 0x1b7c3ac875d0cde 0x15542ac85450ec2 0x198425781bf000e)) (q (w 0x89c29085ad0e3a 0x256c06c807b02a6 0x1ec29088f90366 0x654180842e8367) (w 0x1cf203dc07b0366 0x1ec0cac6c507ee 0x1ec09387cc8367 0xe0446a412781b2))) (q (q (w 0x1c4494227800e 0x89c3f18126846f 0x1ec0d9861100f2 0xfe439c407981b2) (w 0x35c0ca407b8da2 0xe9c0ca4127874e 0xedc47a800a8367 0x6ce09380790366)) (q (w 0x49c504837d01fd 0xe9c0d981cf00f2 0x10e501804281ff 0x24b2093c1d50329) (w 0x68427782f506e2 0x1e343158795125e 0x15442a286410c8e 0x2a0d9c4330826)))) (q (q (q (w 0x280c0e9422780f2 0xdec01a8a09073e 0x1e4016822701a2 0xd60ca812701fe) (w 0x3441bd899b1411 0x49e01a80790016 0xd4093891d039d 0x117442986de806b)) (q (w 0x1c2435481330826 0x1d743af875b0ec6 0xf1c074838b0eb2 0x48401f81110086) (w 0x3fc03c86b7078e 0xd418b81d50012 0xfe0d9886a806b 0x1d6c3b184b90ec2))) (q (q (w 0x4863ae80438ebe 0xf2c07f81278eb2 0xb401a81d5036e 0x4ce1fc8734806b) (w 0x73e36483f90e61 0x682099c1330d99 0xd40f841d386e2 0x68443f879a806b)) (q (w 0xe541cf88170996 0x132c01f41a1805a 0xd60ce8034807f 0xb20cec1d30719) (w 0xd40ca41d38816 0x75628b8762806b 0x104c42e863d0f49 0x7543af875b0972)))))) (q (q (q (q (q (w 0xe5428b85210aba 0x12e422e863683ab 0x15542a2875b0ec6 0x7541a982278866) (w 0x1d841ca85170a42 0xd407f87590eba 0x14841e5812083ab 0x3fc016840b0a2e)) (q (w 0x4863ac803503aa 0x1c0c3f582b90d45 0xdc4198830d0786 0xe540d087a510ba) (w 0x6720d0c4cb0826 0x182c30f82f50c56 0x6842048353093e 0x11740d983cb0a5e))) (q (q (w 0x10cc20984cb007e 0x73c099807b102e 0x15140908229033e 0xb42a585510aaa) (w 0x148429280ff00f2 0x6540df80350a2e 0xfe06b88cc806b 0xd203dc03500f2)) (q (w 0x198c4704121910a 0x1e40058121014a 0x35c47a803501ae 0x29c44240a5806a) (w 0x29406b8a091486 0x1e407f803500f6 0x12043ea802c806b 0xb201ac03500f7)))) (q (q (q (w 0x120425440a5881a 0x7c2090c36301ff 0x184403c803f006a 0x7c401ac9d1006a) (w 0xd43088079007e 0x285c48c8ab8806b 0x1d64113875c807f 0x1d74113876080f3)) (q (w 0xe541cf89d10eb2 0x294016836306a6 0x102c290851703e2 0x274403c4133805a) (w 0xe541cf87611336 0xd4c1b1840b005a 0x14dc01681f1014a 0x6541d381950266))) (q (q (w 0x4ce1cf876080f3 0x1e41ee83cb024d 0x27444cd802d073e 0xb420781f101fe) (w 0x266c02140ff874e 0xf2c3ae84f7100e 0xb41b1840707ba 0x1d6c21989328087)) (q (w 0x1d8c3b084b90eb2 0x6762a585550eba 0x3fc03c804303e1 0x102021c195074e) (w 0x5bc32d4079823a 0x5d433d40ff82d6 0x25aa07fc0ff0cba 0x67e021819581aa))))) (q (q (q (q (w 0xe2421484a9024d 0x16b451883bb029a 0xf741e58043088a 0x5ac3544127805a) (w 0xb40d9c3df0343 0x16b42908126839f 0x1a3402181cf0e3a 0x1844093c02d0742)) (q (w 0x2a052c821014a 0x31451a41cf907a 0x5ac0ba865c83ab 0x824481866e83e3) (w 0x1d741a487b30712 0x1574403875b0952 0xb420783950086 0x23d4432834a844f))) (q (q (w 0x2a6c260837d070a 0x2a6c03942298086 0x89c11480470642 0xb420783a104ca) (w 0x1d8c0528043006a 0x9ac31a8762808f 0x201c3ad84a90eba 0xe541d0868d0dee)) (q (w 0x11c38e84451042 0xb42a885550a8a 0x1d840528043006a 0xa4454d814c808f) (w 0x130c4048539081e 0x11c1f185130b5a 0xb42068043005a 0x163c08a8a12808f)))) (q (q (q (w 0x1d417f83890016 0x10c01a807d1356 0x62c3d184f480eb 0x1d434686df04d6) (w 0x10cc20783950742 0x1ec3ac875d0826 0x1bdc3ad875f1002 0x15542a280470ec2)) (q (w 0x29401a802d0aa2 0x1d606785e2808f 0x286c1a7407b8086 0x1be021848700de) (w 0x26ac08ac38902a1 0x5d438e897300fa 0x1a3413f806f0cde 0xb441083a10952))) (q (q (w 0x11c2438043006a 0x49c2064047814a 0x11e023802d1042 0x267a037c2090655) (w 0x13e2052c04305fe 0x18fc016412784f6 0x20c3ef4047808e 0x11c01680430f4e)) (q (w 0x8a6454802c844f 0x1ec1f5881d0015 0xb420380a50086 0x67211dc611008e) (w 0xd8c1a9823b13a2 0x1844023802d0796 0x1f7c07f871c833b 0x1ec28980af0b5a))))))) (q (q (q (q (q (q (w 0xd9401483e30086 0x11c0168407014a 0x7cc100887680f7 0x24bc3c6861f094a) (w 0x104c17a83410686 0x66c03d875f131e 0x1d7433789d10866 0x6743b088070eb6)) (q (w 0x15542a28407014a 0xd941b18353006a 0x1ee3088047005a 0x1d74135885b10bd) (w 0x1bdc403875b0ec6 0xd8c1a980350ec2 0x1ec023802d0c22 0x2bc114868c815f))) (q (q (w 0x5d434640af80f6 0x11c1b2866f033b 0x1ec01682290c22 0x171c07882888477) (w 0x25c411086a9054e 0x1c24050853d0866 0x1bdc403875d0ebe 0x74c1ca81330e7a)) (q (w 0x8ec38e84451442 0x155403d80af1202 0x10c01a854b0aa2 0xb4308836306a6) (w 0x5bc354407b808e 0x11c1a9845e8143 0xb40db807a815f 0x74e06a89fc80f7)))) (q (q (q (w 0x8ee01683df0141 0x19bc11d82290339 0x11c016875d06d2 0x62c2be423b80f6) (w 0x297c29287590e12 0x16401a86f70b5a 0x1114255820d0dbe 0xb41b4866f0086)) (q (w 0x1d6c3ae875f008e 0x1c742228a310e5a 0x8ee03d80430476 0x10c46d819f039d) (w 0x11c11d849306da 0x354509419f80f6 0x1f40a78151023a 0x1d6420980af0dbe))) (q (q (w 0x19bc1d3875f13a2 0x1d8437b875b0eba 0xb40cf836306ca 0x1ec0238043006a) (w 0x6cc308407b837e 0x1c72057c02d0d1a 0x1484057819f8b5a 0x2be03d80430c22)) (q (w 0x54e308815300f5 0xf14056c09d0159 0xb240d081090276 0x1ec290804305c6) (w 0x10c0cf80af0c22 0x1a34308807b0a42 0x67e09984f6815f 0x2a0d9c1190b7d))))) (q (q (q (q (w 0xd411a82a50386 0x6c067807b0a46 0x10c08e814d029e 0x2be05781530c22) (w 0x146c2438a030091 0x25b20a9c0af00f6 0xd0c0a781511346 0x101c0528253131e)) (q (w 0x54c023802d0086 0x239c38e40a5815e 0x18ec3128175094a 0x10cc4e8827f0842) (w 0x201c346866f04d6 0x102c099875d0dee 0xd4c2aa8545014a 0xb4057836506c6))) (q (q (w 0x6dc01a8153008e 0x2bc03d899b005a 0xd41a2807a806b 0x2961148035815e) (w 0x3140a6812f044d 0xd601a80a50086 0x1ec28a8a2d0c21 0x492052c02d006a)) (q (w 0x22ac0a780cf052a 0x114c22a833f0632 0x11c02183e30a72 0x121c01a8515005a) (w 0x145429b807b014a 0x1454516803500f6 0xb6016807b006a 0xe440a8801f0015)))) (q (q (q (w 0xd612981031416 0x94a021c4d90df5 0xd62898035020a 0x11e2b485610ef5) (w 0x53203dc51304a5 0x252a052c03510da 0x11b43b740af89b2 0x6c4414410392ee)) (q (w 0x1d6c38481f30622 0xd4c255873d0e5a 0x1b7c52a836d005a 0x5342cd805101ae) (w 0x16fc03d89a3081e 0x146c2ae8035014a 0x6c1c840358a3e 0x158c3bc407b803e))) (q (q (w 0xb400080a58ac2 0xfd42b080ae825f 0x1d6c3b080fb08e6 0x1cb436286f709ee) (w 0x146c27e83cb0e7a 0xb428f80350d72 0x1a32057c5130ec6 0x54e37b80b38166)) (q (w 0x6fe01680fb075d 0x2be28f80af0e11 0x70e39b84d70e5d 0xc4402b85e707e9) (w 0x1d6c33780fb08e6 0xda439e872d0d8a 0xf2c207802d06a6 0x1fb415788ac844f)))))) (q (q (q (q (q (w 0x3ec09783f50e3a 0x1cb427b875b0eba 0x2bc1e586c50e7a 0x1d8c28d8035044e) (w 0xd628f87090a26 0x2be3a787b10e41 0x1f341c8807b0605 0x1574254422981ae)) (q (w 0x144c01a83e48477 0x277c457868a806b 0x1b14550874a847b 0x59e0b3871884a7) (w 0x1cec12ac9f30e31 0xabc519806e84b3 0x1c6c3a8874f0cda 0x24dc3fb88ca80df))) (q (q (w 0x1d3c52886c3055e 0x99638d87510e76 0x1ee20b3c1670d81 0xd6436f80510cd2) (w 0x414463859b1346 0x1cac39887330016 0x1b7c02881e684eb 0x231c2cd89a30cda)) (q (w 0x1d443a7800b020a 0x1d40e9827483cf 0x9d64b088ca83a7 0x117430f86410946) (w 0x28cc54e86de84f7 0x190413d88111196 0xa562fa87ed1162 0x1b0c2b1845d126e)))) (q (q (q (w 0x1d4439d874f14a2 0x9943ab42978206 0xf9452e803484cb 0x136437b429d8a26) (w 0x190400e879d0597 0x1d7409988cb0502 0x23427e83cb055e 0xb41cf80e10742)) (q (w 0x40c38e875b0ec6 0x3a442786de85b3 0x1fb430b83f51022 0xabc22e88cb0c82) (w 0x1d3c38d875100de 0xa7416c87570e76 0x1cb428d85130796 0x184c2f4406f806a))) (q (q (w 0xf9216cc02d0622 0x57c34642e194b6 0xe8438e86c505e7 0xf2c03782e104ca) (w 0xd428d85130aba 0x1e7415388ac80df 0x1bdc13f84d905da 0x1d8c2b1846d025e)) (q (w 0x1d74099872d0eb6 0x13f41e5839f0742 0x232a132c02d011a 0x190422783f5050a) (w 0x195c3ce88b10bee 0x11742b1808d04ae 0xa543954285805a 0x79a14ac45d0ac6))))) (q (q (q (q (w 0x3a40a680cf01aa 0x1d44081829507ea 0x1d5c39d872b0e9e 0xf2c14e826507d2) (w 0x1bc01a851b0a26 0x144c52e83e4819f 0x4bc165828483cf 0x1d6c3b1846d0622)) (q (w 0x1d74099873d0e5a 0x4be27e83cb073e 0x4bc3ab82970e55 0xf2c03780cf03ce) (w 0xd601a851b0a26 0x144c01a83fb07c9 0x10e0218772806b 0x1b2a037c02d0002))) (q (q (w 0xfd2067c7430bbe 0x185c3f6831111f6 0x79e13a88ce825f 0x1c22132c0d5141d) (w 0x18b201ac51f006a 0x9d6016808d13f2 0x1d6214ac4830dbd 0x17bc02c850f083a)) (q (w 0x19bc10b847f0c4e 0x6c41b88841055e 0xda426182130956 0x1d8c26084f70e3a) (w 0xf2c207873d0eb6 0x226436f872d011a 0x34c1184297806a 0x1d8426b84c30ac2)))) (q (q (q (w 0x1d643ad876309ee 0x1fc405d82971286 0xd444c86df00ea 0xd447c802d0506) (w 0xa5e0d882d881a7 0x89c14ec47d0639 0x2a069c03501a6 0x5340a8810500f6)) (q (w 0x1ee03d807e844f 0xf92165c0350abd 0x253c43040d381a6 0xbf434542d9811a) (w 0x41403d417782ee 0x1ee062814d02a2 0x78a165c47d0595 0xb40c584df0b5e))) (q (q (w 0x6fc3f9828a83c7 0xabc42b42e181f6 0xabc39042fd8e2e 0x243c2f9827507ea) (w 0xa1217fc02d011a 0x1d743ad82858622 0x243c40d82fd062f 0x1fc406980a5011a)) (q (w 0xc8601683cb0506 0x1cdc26c80c30de1 0x259a195c2830d7e 0xcfe4a78331805a) (w 0x20c453f82af0086 0x30a1a0c0a50796 0xc8419583410506 0xcfa061c03501a6)))))))) (q (q (q (q (q (q (q (w 0x1b2c35e86c9055e 0xf2c190832b0186 0x30e06980a5006a 0x9d613a82ff1145) (w 0x1fb41448957037d 0xabc32586410b0a 0x2941e5871705fa 0x256414442ff81f6)) (q (w 0x6fc2fc85850643 0xf2c15784c106e2 0x3ec14187f1006a 0xcfe51d86de8657) (w 0xfd42fa88b11022 0xcac391872108ba 0x3ec13a82ff0682 0x1fc401a83cb0186))) (q (q (w 0x30e06980a50506 0xeb417e83110eb5 0xf2c48785f31036 0x9d601680a5011a) (w 0xe441148aa50605 0x89e06b822701ae 0x8a639284d70e3d 0x17e42c28321055e)) (q (w 0x89c53480fb037e 0xdc41be82750df2 0xd41e580c30982 0x1cf406982830fe2) (w 0x25dc08187308187 0x179417a86d28207 0x232c1b88641071a 0x29fc02183570662)))) (q (q (q (w 0x30a113c0a51066 0x1cb2061c0d30206 0xa0c3f883cb062e 0x233a13ac0d30206) (w 0x17d415386251302 0xdc41a983ad0be2 0x204c18884c1081e 0x9d40378a7f08ba)) (q (w 0x1fc401a83cb0002 0x30c06980a50506 0x253c0df406f805a 0x243c2f981d30d7e) (w 0xb404680a50206 0xa1416c875083a7 0x3144a042758622 0xd5c52c868f0f4e))) (q (q (w 0x9d43a7876f0ee6 0x29432b85ff0bda 0x33a13ac02d011a 0x1940dc40cf850a) (w 0x2442d3891f028e 0xadc1bb85e1012a 0x13141cb8313061e 0x2e407d8937037e)) (q (w 0x1dbc3b986c90c9a 0x74c13a80cf0e9e 0x16442c285f30bfe 0x12cc2cb890f0cae) (w 0x29414187f1011a 0xcfa04ac02d0206 0x1cac0e18813013e 0x71204fc02d014a))))) (q (q (q (q (w 0x233c18581a50e8a 0x187c3208405093e 0x106422e812f0bfa 0x10c15982b706ae) (w 0x89c41986f914fe 0x27c01680a50002 0xf2c03783e9012a 0x40c14187f1006a)) (q (w 0x25e2037c0c301a6 0xd5c326888d09ce 0x1bc39e4095805a 0x27e4c5878680df) (w 0x24ba05cc0d30eb9 0x15ec17b8609082e 0xf2c4d387590ae2 0x262c38e8465011a))) (q (q (w 0xf2c299853109a6 0x165c2eb84430966 0x194c307890f1036 0x1c72061c02d011a) (w 0x1bc39680c3055e 0xa0c3f880d3014a 0x1d6205cc7610172 0x27c05c84d71316)) (q (w 0x27e3b080d300de 0xd44988a6b0045 0x27c000806f0506 0x1be01680d3014a) (w 0x1cac35f81610d0d 0x1be27b806e813f 0xfd205cc0d711b1 0x1a3a061c8cb0fee)))) (q (q (q (w 0x1bc3b140cf82c2 0x34e016898680df 0x1d72023c0470f01 0x1d6c198842908fe) (w 0x262c1b88385055e 0x1cf439684c10e3a 0xe7c42080350796 0xa743ae412f80de)) (q (w 0x9c42f787770eb6 0x1d64346837109ae 0x1cb426087610e3a 0xf2c420812f0e7a) (w 0xa0c3f8808d006a 0x1bc1d0839f072a 0x4118412f805a 0x130c1be85610373))) (q (q (w 0x4bc01684c10ec2 0x1bc1418035073e 0x4be01a894280df 0x17ba037c06f07c9) (w 0xad438d41c5929e 0xc44475408f811e 0x1be037876283a7 0x1c8a113c3710bdd)) (q (w 0x2022070c84701c2 0xa0c037803507c6 0xebc07480a284eb 0x1c5c0e1890f0be6) (w 0x2341e5872b0e52 0x2ec42682830f7e 0x24640bb40a3805a 0x2bc2f786f90452)))))) (q (q (q (q (q (w 0x2be42683cb04b2 0x1d6a03dc91900f5 0x21d20e1c3cb0bde 0x18c02e81f903ea) (w 0x62c0f184bd0496 0x1cfc37981b104ce 0x70c3a387190e82 0x1ec37c85970b8a)) (q (w 0x13041b880a3015e 0x1b7c05d83e7025e 0x1efc04680351132 0x1d413a884d0506) (w 0x1d401f405d805a 0x9d41f3403f8b46 0x279c26c869480c7 0x1e1417a8391018a))) (q (q (w 0x17d42fe85eb080a 0xc440bc83ad01a6 0x20c4021883306ae 0xf2c0e1803f14fe) (w 0x1cb42608371109a 0xd439e802d011a 0x17413a82830f7e 0x70c05c86f8807f)) (q (w 0x9d4426808d0e5a 0xd401f84c106e2 0x5543a5403f8e7a 0xfe01f82750087) (w 0x17639584730e9d 0x1d8203dc0b911d1 0x14440df40a39546 0x2e61f1874a815f)))) (q (q (q (w 0xf9a05dc06f00c6 0x1d403d40d387f6 0x1ee01a81551316 0x2ea0dfc1ff05d1) (w 0x13dc01f828300f6 0x6c415385e8807f 0x1d6c29c80f10622 0xb439e872d0d52)) (q (w 0xd403788990dbe 0xdf40dc407b8796 0x13043b085690986 0xa0c0dcc02d0eba) (w 0x70e01a803f00f6 0x8a639b85690e65 0x9663b985690edd 0x99e3a385690e85))) (q (q (w 0x70c03780cd007d 0x15ac3b041c3806a 0x15ac3a742758e96 0xa0c36f81b1111e) (w 0xb6601a831c856b 0xbde3b585690ecd 0xb2c14180350371 0xfe27b803f0386)) (q (w 0x1cb426082270eb5 0x213404683cb0387 0x250c051422787c6 0x18c0378035044e) (w 0x18e01a829d0e7a 0x10b40aa893f1291 0xe1c1be83850462 0x70c26080a30986))))) (q (q (q (q (w 0xa0c04680350796 0x2ec03180e1007e 0x1cb4326875c81c3 0x262c0514155872a) (w 0x144405d80e102aa 0x18c01f808d0796 0x2e403d40638e7a 0xa0c01a81b900de)) (q (w 0xa740dc407b80c6 0x18c141807b006a 0x18c01a80cd01a6 0xe7c1f3406380de) (w 0x1c7203dc03f00c6 0x1a3429c82c502f2 0x1bc01a807b0e96 0xfc03183a3073e))) (q (q (w 0x1e042b68726807f 0x64c2f740639082 0x2c0d9865a80df 0x7c203dc16b02de) (w 0x19ec005810f0b7e 0x3fa03dc14100f6 0x1ec06a815100d6 0x294023406b90ce)) (q (w 0x1d242b38718808f 0x29601a889880f7 0x1ba05cc7cb0fa1 0x1be381870d0e16) (w 0x1f8c37c86d70385 0x13041b880a500de 0xfc0978063006a 0xfc384406f8796)))) (q (q (q (w 0x3360db83e48177 0x62c158406f80de 0x1f8c16986f30ca6 0x1d1c26b88990db6) (w 0x1ec39f87190e0a 0x41c3ed407b805a 0x1c1412a816701a7 0x1bc03d81b70e76)) (q (w 0xfc01a812f0102 0x2952037c35507d6 0x17bc5248149155a 0x4bc38584c106e2) (w 0x1c5436f87130ac2 0xd41e587030e1a 0xfac03780a5007e 0x2961d0840e80f7))) (q (q (w 0xbb425380d584fe 0x1f8c1f2855f05de 0x1bc01a807b057e 0x1be39e80cd07d6) (w 0x74c29689050d3d 0x1fb431288b10c82 0xcc41d682bb0bea 0x1d84016845d0622)) (q (w 0x1d8c3ad871d0eba 0x106408183cb0e5a 0xd4260837100c6 0x63a031c06f06aa) (w 0x2e203dc3f5019e 0x33403140b98216 0x13640e240638e7a 0x1c4c36f86ed14aa))))))) (q (q (q (q (q (q (w 0x33602387030e1a 0xb5c2bf869b0385 0x285c06682bf05da 0xb402383cb0002) (w 0x18c01a803f00de 0x4da066c73d07d6 0x2e4151822f0076 0xee50c82bf0216)) (q (w 0x1d8a04fca19013d 0x2a041ab875b119e 0x1ec2fa8625047a 0x71c151407b83e6) (w 0x1d2c177807b01d2 0xf2c01d8005013e 0x285c34e8a19057e 0x1b0201dc1b70e12))) (q (q (w 0x286434481610d3a 0x6dc01d87050e76 0xfc01a8063019a 0xb5c0e1403b87d6) (w 0x11c1e587e30df2 0xfc037803b0e12 0xf940db873d006a 0xfe06f87068077)) (q (w 0x18e01d848905b1 0x2442037c2cb0075 0xac4125871d04be 0xb7410b86530fce) (w 0x1d8426185030316 0x1d8c3ac86f70dbe 0xd44e287870df2 0xfac03180bb0076)))) (q (q (q (w 0x241c016806f008e 0xee0db80bb006a 0x18e53b89d50ead 0xee39e803b07c9) (w 0xa4436287db0d19 0x14e4261815902d6 0x1c7401d80350d52 0xd429c406f8176)) (q (w 0xec03780bb0586 0x1ee016879e80df 0x2ec03782c10a71 0x13da01ac0350076) (w 0x2804011403b8746 0xb40a3406f806a 0x2e601683b0813f 0xeb205dc02d075d))) (q (q (w 0xb420240cd805a 0x37e01683b2819f 0xce2070c02d066d 0xb419a40ff805a) (w 0x42e016833a8207 0x1762087c02d0f41 0xb43ce412f805a 0x55601684f2828f)) (q (w 0x194a0b3c02d0b2d 0xb4487416b805a 0x64e0168656831f 0x247a0dcc02d0ab5) (w 0xb44a341c3805a 0x39e01680e6838b 0x25e20e3c02d059d 0xb43d541d3805a))))) (q (q (q (q (w 0x8be01685a0844f 0x20a212ac02d0f5d 0xb43284291805a 0xa8e0168556853b) (w 0x17a2149c02d0525 0xb42dd42b1805a 0x95e01682568577 0x21e207bc02d01ed)) (q (w 0xb407942cb805a 0xb3e01684bc81e7 0x1ed216cc02d13b1 0xb448642fd805a) (w 0xc2e0168a6285ff 0x2232187c02d0eed 0xb40004313805a 0xb601686808003))) (q (q (w 0xac218bc5f70325 0x158c3b1432181e2 0x6c4148432b8eba 0x3644ee42918622) (w 0xcc603280fe81b3 0xcd600387cf1411 0x27e04f859102cd 0xcde08c852313d5)) (q (w 0x1d2a19cc1b10385 0x1c7219dc71d0ae6 0x13021a0c7610ada 0xe7c1a043438a26) (w 0x8840c4433b8676 0xd2e0c586de8693 0xd021a6c3cb07e9 0x38219dc33b09ee)))) (q (q (q (w 0x5ec337434186a6 0x6641a3871a869f 0xd1e31281b88333 0x167a1a8c3f3031d) (w 0x149403c4355857e 0xd6645881b880f3 0x11742b181471225 0x196414f435d8a02)) (q (w 0x11e43db42a18542 0xdde18880de86bf 0xe1604682d70dd9 0xde61bd83790469) (w 0xdee046850b028d 0xa7627f84cb0539 0x59a1acc35908a1 0x8840e143899252))) (q (q (w 0x7fc0ee438d89ba 0xc640e0845a83bb 0x17ac1a0840c8633 0x47c41283c88683) (w 0x142c38440098012 0xe6e284873c823f 0x194085439d8ebe 0xebe1f683c6875b)) (q (w 0x1b721d8c3570595 0x229c3ad43b38cfe 0xee610582f0876f 0x223c15a856b0e0d) (w 0xeee1ad80fe856b 0x27a1dec27709f5 0xb5a04fc1410ba2 0x23bc3ee43c3847e)))))) (q (q (q (q (q (w 0xf0c3c743c980fa 0xf3e4a8814e8787 0xe121f4c2db0001 0x15a43b043858786) (w 0xfa416d83c38eba 0xfce1e183e887db 0x1d841fbc5610ec5 0xfa61f482db07f3)) (q (w 0x9d21fec5b90001 0x101e00084058706 0x4841f683e90706 0x1cb21f4c72d07da) (w 0x102620283ed8242 0x3fa20bc48b0e59 0x143439e441d86a6 0x14043ad44218eb6))) (q (q (w 0x121421544278ec6 0x8ae282822a885f 0x27c2077c00701dd 0x148418d4431891e) (w 0xcc623d83308637 0xeb21afc2dd06bd 0x11b41dd43ad88f6 0x10fe046850e8777)) (q (w 0x222a222c46b0da9 0x143451f444f89aa 0xb8628882e088b7 0xfe20eec2d303b9) (w 0x135c18742d38582 0x78e23c81e2861f 0xa4222fc5150639 0x11c449a4291811a)))) (q (q (q (w 0xa7626a829c890f 0xc4a004c5250011 0x15a401643138ac6 0x94e1088252805b) (w 0x9ea142c4730509 0x15ac04a427b8ac6 0x60e2b08182812b 0x113a222c4d70889)) (q (w 0x11cc22d444f89fe 0x77623781dc88b7 0xc3a169c2d30675 0xb740f1430f8ad2) (w 0x121e26f848683c7 0xd7214ec5610539 0x11a4189435d88d2 0xb6237802c8627))) (q (q (w 0xcd2142c5030509 0x11a413d40d181a2 0x256236809484f7 0x11820c1c46f0305) (w 0x101c1fe4335856e 0xfda1fec0011096 0x1d841fe800107ba 0x101e1fc800087ef)) (q (w 0x24021fbc3f7136a 0xf0a230c75f006a 0x12461f480650882 0x53c47880390249) (w 0xfe416986c5058a 0xda410889910116 0xe61fb83fd0786 0xe41f488450881))))) (q (q (q (q (w 0x22e1e180510922 0x15e33780570d89 0x1d6a045c08b0001 0xf8c3848a53052e) (w 0x103416983f90796 0xff41b483e90002 0xfdc39e8991054e 0x13a14bc44103a2)) (q (w 0xac01c813500ce 0xa5c0a082490002 0x9cc4c883fd06d2 0xd32015c21105e2) (w 0xd4c2d5840d0be6 0xd0201cc2910f8e 0xa2c19085cd0796 0xe40f982ef054e))) (q (q (w 0x3c43ad83110362 0x18143848a530a22 0xff4203873d0d52 0x11ec0e8808b07ee) (w 0xfe209ac3e90882 0xfa4000803906de 0x4d439e84410116 0x101a01cc3f707fa)) (q (w 0x22e22081d114a6 0x1fc1628037026d 0x534000801b07f2 0x1b1400a8a2b029e) (w 0x1d6c01c80e901f6 0xfa419487090116 0x1cf422081d10056 0x101a000c3f7026a)))) (q (q (q (w 0x61f980010c0a 0x5635985690d5d 0x6e38785690e25 0x23f2000c2db0001) (w 0x226c361402b8a42 0xb5400088b2806f 0x1fe164813a8073 0x22e26c826b02a9)) (q (w 0x1ae209ac0fb06ed 0x280a09bc2d50002 0x45c1f842738a3e 0xce208bc3970732) (w 0xcf4229429188ea 0x1cf42888708852f 0xb560ff86de85a7 0xa1c01881cb0b29))) (q (q (w 0x139417442898512 0x19242eb81470c4a 0x107a16dc64b0c82 0x117c04043398242) (w 0x20623383dd0672 0x38218bc31707e9 0x56438e43398622 0xf8c354433d8d52)) (q (w 0xd360d882fe8683 0xb5a1b7c4730eb5 0xc9c22543778002 0x17ec01f43238646) (w 0x175412085fa807f 0x90c0a380f7059e 0x1a12120c2af0362 0x90e33d868b02e6))))))))) (q (q (q (q (q (q (q (q (w 0x6ea193c1b106bd 0x3e407a80fb0b4a 0x78c17e809f0396 0xbe42ed40f588f2) (w 0xdd41b9845b0062 0xfd40858323060a 0xc4419c85ef0826 0x17dc0dc88b10bd6)) (q (w 0x9dc35640318326 0x1c740b1866e81f3 0x4244f285768327 0x4257808e8377) (w 0xc1623c87588397 0xc8e0d381f3059e 0x3e60c880f90395 0x72a0c8c39f01b1))) (q (q (w 0x3660c880d90746 0xb4a07cc19101f1 0xe420c8c39d0fc6 0xcf436241cb8d4a) (w 0xf5c1cb864c8673 0x13443d68154867b 0x26643d6415588ca 0x193419e86ab13d2)) (q (w 0x190430f826106ae 0x51c31984ef0876 0xd7c02d86068723 0x10521cec1b10f8e) (w 0x5fc2cc805b03c6 0xe740fb81fb0af2 0x1d7a02dc1b102fa 0x1fec0a641f79262)))) (q (q (q (w 0x1c403b81fb90da 0x1de480875e80e3 0x10ac21489ef0229 0x11fc255823f08fe) (w 0x297a08aca6f09ee 0x83c11e439d847e 0x13dc1cf83a3073a 0x40a08ac115133a)) (q (w 0x332081c5fd0bca 0x76401c40cd8fde 0x4c3e041d985ae 0x237438e803903b2) (w 0x7ba01cc3770027 0x4105806d0336 0xddc3c74007800e 0x17418b419b8026))) (q (q (w 0x10202ec74f0e56 0x146444c40418226 0x7be10082ba83b3 0xb6a11ec2b90545) (w 0xaee271852f05ce 0xb5e26a84cb06b9 0x129216dc9150ebd 0xd42173c4f105ce)) (q (w 0x884151830b0756 0xc5e28284d90996 0xac41bbc2a70a71 0x33a1cec1b10622) (w 0x6540fd41038206 0xb8c12181fb918e 0x5de0bb868b1392 0x3ce23a81b101e5))))) (q (q (q (q (w 0x88410c821f00b5 0x6e407985b31162 0x73a02dc47502ce 0x1f12079c8db032a) (w 0xad41c18a790ade 0x159454941cf8dbe 0x74419d81cf0e0e 0x1c220e7c75b0362)) (q (w 0xcec302875b0362 0x87c1cf83f8843f 0x87c27b83f88487 0x86c0d5421f8486) (w 0x15943b142438446 0xcec1c182b58e96 0xb8c30285b885c7 0x28444dd43ab8676))) (q (q (w 0xeac03185190582 0xcec000821f039e 0x147c3af41cf834e 0x1bf42b486fe843f) (w 0xa21d5c33b0002 0x1e4424343e98032 0x284411943f186be 0x1d64438835e87e7)) (q (w 0x150412f86f714be 0x73c0e880010a8e 0xbb419d81f3042e 0xfca1fbc32b0676) (w 0x208c1fb833b0002 0xbbc19d43f387ee 0xfe21f9c3f307ef 0x55c33743fd836e)))) (q (q (q (w 0x8c4054834282af 0x4054c2c10466 0x8ce1f9833b07fa 0xad411984050675) (w 0x2a403143438466 0x8cc1a1833b0002 0x248c2e0406387e6 0x172c40287e706be)) (q (w 0x14fc11082870b9a 0xad2054c18b0676 0x437b4233836e 0x116c39e42b58676) (w 0x13243af43438e5a 0x8ce11983f887e7 0xff619d80530a6d 0x8844ca860d050d))) (q (q (w 0x101e2a185410a7e 0x8ca20ac9970ebd 0x26ca204c33b0812 0x110619d800103a2) (w 0x101619d84050465 0x1c221cec0f10739 0x14c29c444b9046 0x1cf2229c2330676)) (q (w 0xf2c1ee8535073a 0x1d6c38486a907fa 0x8cc22982c1058a 0x8ce20284090676) (w 0x15741cec9a91451 0x1016119832a87fb 0xbac27c440993ae 0x114e12f84f885d7)))))) (q (q (q (q (q (w 0x116e3ae856f0e95 0x77c17a849d01fd 0x60440285eb085a 0x884143843f0b9a) (w 0x1d6c39688490ebe 0x274c384875d0dee 0x42a385430a7e 0x15741198063039e)) (q (w 0x102420282c1054e 0x62c21f41df8676 0x1bdc3ad87590442 0x77c424875f0e12) (w 0xb0415380630002 0x77e19d8409080a 0x8cc023855d0a6d 0xdc405483f2880b))) (q (q (w 0x17dc24580bb05ee 0xa2c18885cf0452 0xf7413380f10642 0x14fc00d84050796) (w 0x9641d58063039e 0x11c42580e3002a 0x56119833b0aba 0x6e19d82c107f9)) (q (w 0x11c00d83770029 0x1574119806303a2 0x14e415380a8802b 0x1d7c396848b0eb2) (w 0x1bdc362884900ca 0xcec00086050e12 0x77c2ae8063039e 0x1f5a00dc2330656)))) (q (q (q (w 0xa342e587e708a6 0x1bdc424875f0442 0x2c419586050e12 0x6c0a7815101d2) (w 0x73c19d80010a7e 0x77c028823300c6 0x14641ce4015802a 0x125422983088037)) (q (w 0xfc42d588b9089a 0x150c29f835f0826 0x26cc3ac404789c2 0x1d7c00d8709008e) (w 0xcec00081f31422 0x5403181cf03a2 0xad43ad833b05de 0x11c24c84068037))) (q (q (w 0x1d7438487590316 0xa9c11981cf0eb6 0xad419d801b0582 0x74419d80011366) (w 0x21243af4015802a 0x8cc1e18063002a 0x110200ac2330656 0x1bc205401b8aba)) (q (w 0x148400d839f0fb2 0x5428a832b002a 0xcec000828e8037 0x3c42298188808f) (w 0x1c240c582a70442 0x1cf43ac83410c0a 0x1d7c37b85370a72 0x14fc19589bf008e))))) (q (q (q (q (w 0x5419d80010a82 0x28b419540478036 0x6c47c801b008e 0x11e1e1801b802a) (w 0x74419d860514a5 0x6c1fc8047002a 0x5422d82e3002b 0xf0a00ac01504ea)) (q (w 0x5436f83f7041a 0xe0c22d401b8676 0x6dc19d801b008f 0xbac1e1401b8036) (w 0x6c00a86df041a 0x10941e1401b8676 0x6c0db80150dbe 0x11a031c2750037))) (q (q (w 0x6e19d80630036 0x5436f820d0655 0xcaa023c01b0676 0x11c255401b8036) (w 0x5436f801b0906 0x6e0658280802b 0x25a2023c3110215 0x51c149807b0c82)) (q (w 0x13a2031c0150a0a 0xba4136826f0ffe 0x2a62f08203002a 0x6fa05dc1770d09) (w 0xd1c25240e3802a 0x2612085c01508da 0x10343a5418980a2 0x1894467835306ae)))) (q (q (q (w 0xfac1ea80b90bea 0x140407481070d52 0x2a040a783110ec6 0x1e402c873d0cde) (w 0x1440f9872d0eb6 0xf5449080c2837f 0x6fc15382bf0d52 0x1d6c3968a8100a2)) (q (w 0x1aa2061c73d0ec6 0x30c38481c50312 0x1174396873d0622 0x543b18a810eb6) (w 0x189419688ce8187 0x187415c85cd116e 0x53c074811d0e12 0x117406185770d52))) (q (q (w 0x2a0402881f30eb6 0xe22061c7630e5a 0xe3426e822103b6 0x3a4058801505ba) (w 0x626028814f02a2 0x1d7a0dfc55d1365 0x130c3af41c58a3a 0x76e263875e839f)) (q (w 0xba20efc51b0ebd 0x12cc11a4203802a 0x8ce25983808453 0x13d211ac5130ebd) (w 0x542784259802a 0x9b61be875e84cf 0x14ba13ac0150945 0x54067428b802a))))))) (q (q (q (q (q (q (w 0xa362598526819f 0x1292116c22d0ebd 0x54097428f802a 0xad6259898e825f) (w 0x59a0a3c015028d 0x540b54167802a 0x63e00a818e82d7 0x17ba0dcc0150371)) (q (w 0x540e142b9802a 0x39e00a80e68387 0x1d7a160c9170ebd 0x170c3af42e386fe) (w 0x6f625981bc85d3 0x8ba113c015044d 0x54017422f802a 0xbae518875e805f))) (q (q (w 0x12e217bc3a70ebd 0x1f8c3af43098966 0xa4e00a82928643 0xb3a07bc01501ed) (w 0x5416c42cf802a 0xbf600a82fc85b3 0xc2a17fc01505fd 0x12cc513430b802a)) (q (w 0xcb625988968657 0x8da19dc6150ebd 0x12cc52142378966 0xd601a875e868f) (w 0x1ea0f1c01503c5 0x1d43af407b802a 0xd6600a835880eb 0x27a1afc01506f5)))) (q (q (q (w 0x12cc4d0409f802a 0xd4600a835086f7 0x1d7a19ac0150669 0x54148427384e6) (w 0x22e00a808a8523 0x1721a6c0150699 0x5407a405d802a 0xc600a803081eb)) (q (w 0x552191c0150645 0x541c84155802a 0x90600a824086fb 0xb9a15dc0150575) (w 0x5418b42e7802a 0x40e00a8102862f 0x26a00ac01500b5 0x87c0e7405b82f2))) (q (q (w 0x416082882e8137 0x3140d0c1a10d19 0xdfc517886c86ff 0xe84471838e86ff) (w 0x1c40cc81f10d1a 0xdfc0a6815100da 0x6e420988ba80db 0x66623a86de80e3)) (q (w 0x1cf2038c4db00e1 0x10cc4ca41f18a2e 0xdc44c1437f89aa 0x52409b43818162) (w 0x240c0038346826f 0x145c16882350aba 0x4bc44f80b10cde 0x1f9c12f82350442))))) (q (q (q (q (w 0x146409b84fd02d6 0x4de0bc8176800f 0xa420a4c71d0e96 0xf6c11e41778442) (w 0xa404187ba847b 0xe9413c840f012e 0x25e02c82fc8107 0xbf2148c3410a79)) (q (w 0x7e410142d180aa 0xa7c0d582a704c6 0x69c10b821b0446 0x1d2c3b686c48357) (w 0x13740bb875a83f3 0x3ec11a85150dbe 0x19bc39e85390b3e 0x5941f082c505a6))) (q (q (w 0x1b140fc86050e12 0x86e00086f70e96 0x23a111c5870069 0x50406d83e30436) (w 0x1c6c0fd805a81b7 0x16e1f1808f0176 0x7ec047c97f0e95 0x7ee1f1821b07c6)) (q (w 0x2ec02d81790e95 0x1c7202dc3e303f6 0x167a05dc05b0342 0x2044d9855f0a6a) (w 0x15fa040c00108ce 0x20414982a7036e 0x181438480f10442 0x1bdc26e805b0d52)))) (q (q (q (w 0x2ec1ee839b0002 0xd02040c3dd0e7a 0x206346808111a2 0x28220fdc05b150d) (w 0x1e64046805d137e 0x240c0a680e9014e 0xe6c0ca886d0016 0x116202ec0f30e76)) (q (w 0xecc0bb874f0a2a 0x23600086f709ba 0x1e64046820b03d9 0x16040a780e9008a) (w 0x3cc1cd805d00ce 0x13741e581fb032a 0x20401b80010dee 0x1a3405d80db00b6))) (q (q (w 0x1a2c0b486a6806f 0x20401b82990cda 0x5c4354403780b6 0x16e3a580458cde) (w 0x62452987c70eb5 0x59c2d98709042a 0xf741cd808314de 0x7440f9803700b6)) (q (w 0x17600086f705ba 0x17423d83ed0429 0x49202ec05b03a2 0x14543ee83190792) (w 0x11a4236875b0e5a 0x2061d0898880cf 0x3c4033807b06e2 0x1aa438486ef0eba)))))) (q (q (q (q (q (w 0x17436f820d0e7a 0x437b8a6f0796 0x16c1ee839b0106 0x20d4149405d806e) (w 0x1aa4384822101e2 0xbbc15385350e7a 0x437b8a6f00ba 0x16c1ee839b0106)) (q (w 0x176294881f006e 0x6f419b83cf06f5 0x28433740678232 0x17602e80838e3a) (w 0x1741a081570d89 0x6fc011405b80b6 0xa9c1b8859f0a72 0x1d74236830b00f6))) (q (q (w 0x258c207872d06d2 0x181438480ed0742 0xf741cd83cb0e7a 0x437b84dd05be) (w 0xdc1a081590e3a 0x1760fc805b0d8a 0x8842e081eb050d 0x2861b7872c811b)) (q (w 0x80a053c2d70ec5 0x63a06dc1670bae 0x3b623488cb1036 0x1b12079ca450eb9) (w 0xabc38481930f92 0x1c208cc71d0426 0x97c00e407188ba 0x1d82092c0e3003b)))) (q (q (q (w 0x27043ad4157833e 0x55c15184670332 0x22fc35483d5057a 0x1cf438e876301ae) (w 0x56600987c90642 0x8cc1d0828111e5 0x11fc24080d100de 0xb642eb81250eba)) (q (w 0xc8439e871d09c2 0x14dc00987c90dbe 0x14e4153855f08ce 0x55c06b81590a32) (w 0x28ac1e0866e81a3 0x56634681a102ea 0xabc15682910ec5 0xf8c1634169854e))) (q (q (w 0x38a0b8c5390a6e 0xcac3ae85d504be 0x11f424281470dbe 0x4c38e84670912) (w 0x4942eb816681c7 0x414437412588de 0x36c354825f1456 0x19bc235820902de)) (q (w 0x1b7c51d8a350eb2 0x1c740b48013024a 0x97c06d410581ae 0x1cb41968477024b) (w 0x12a4255836303e6 0x4c51d84830eb2 0x5be38e870902d2 0x7f425883690cdd))))) (q (q (q (q (w 0x7406d417783e6 0x11ec23c815c803b 0x4c38e8177003a 0x7cc238801c832b) (w 0x1d6416d84ab0eb6 0x1b7c51d848302de 0x4c082875d032a 0x35c38e870902d2)) (q (w 0x12ac1248212803b 0x274451d847f006a 0x6dc3b080a309aa 0x41606882d3003a) (w 0x1d6c22e82bb005d 0x135423081f70ec6 0x5a411f81b70ec2 0x742a7871d0e12))) (q (q (w 0x4143ae80d105a6 0x28ec36f89d10832 0x28c51d82d50026 0x74082875d036e) (w 0xbe38e80d105a6 0x3460ff81770eb9 0x17243ad81df1325 0x1c24032816901f6)) (q (w 0x13544e883210e5a 0x6dc068873d0ec2 0x1b1438e8a3b0dbe 0x6dc0514105805e) (w 0x1b7a082c10502df 0x11c423c875b114e 0x2c17a843082ef 0x1f4c21b88c90f12)))) (q (q (q (w 0xf4418686df0e5a 0x6b4224844707a6 0x1ec06f81b1026a 0xdc4136875b0ec6) (w 0x73c0ed81df046a 0x183c2f9881b042e 0x5ac0c7829305fe 0x77c44c413581f6)) (q (w 0x11e43ad875d0dbe 0x4d609a847108d6 0x11ac23b86f50eb9 0x97c101419588ce) (w 0x12c424181f30042 0x58c33783690952 0x1d6a010c0130e3a 0x15740718171014e))) (q (q (w 0x1c7438481690026 0x2a4183892e814f 0xf4c12a8373096e 0x1d8c18480df0172) (w 0x115422b8515061a 0x1d843ac80130e3a 0x1ac400d825c8153 0x2a43ad837f0302)) (q (w 0x183c010875d014e 0x63c40d85f302d6 0x51c2ea81b90c4a 0x4d4149821d042e) (w 0xbfc0d380130ec2 0x1c740b48759032a 0x1cf4169870901f6 0x6dc082802f0d8a)))))))) (q (q (q (q (q (q (w 0x1a94140825a8037 0x861c783930742 0x8cc01080cb05e5 0x1b1438e88a701de) (w 0x6c19081b7005e 0x964138868c8043 0xbd415a83950742 0x843ad8413125e)) (q (w 0x6dc3b0871d0866 0xe6c0b5860f0f2a 0x1d640ca801b0642 0x12aa00dc013020a) (w 0x1c740f980d1052a 0x1a341b480a48043 0x1b1438e815f0326 0xbc00d875d014b))) (q (q (w 0x12ac1b482128037 0xeb2053c47f0952 0x121417a875b0622 0x7840c0842b085a) (w 0x274439640a980ca 0x6e440285eb0152 0x29c3ae846f0322 0x6c51d86df01a2)) (q (w 0x1c7401786c5020a 0x105a00dc73d0026 0xbe36f89b300ca 0x5141d089ad07e9) (w 0x1f9c2f9824f02a6 0x1b4c0b5818f06a6 0x1cf43ad842108e6 0x1bdc0db876109b2)))) (q (q (q (w 0x5a407d83488153 0xc7438482d303be 0x6e205cc73d114e 0x108405484730bd6) (w 0x299c26c80b90eb6 0x274439681b70ec2 0x10ac0c086f70e3a 0x4c00d802f091a)) (q (w 0x6c017848d134a 0x2c44f08152805f 0x1c740db8a67049e 0x299a054c6f70026) (w 0x41612f80df89f2 0x49e09383a509ed 0x14da09ac195100d 0x140c21087630446))) (q (q (w 0x51639e84fd0736 0x26cc39680b906dd 0x119c0ca8759100e 0x1f9c0a2816b0323) (w 0x136438e81050026 0x6c37b81270ec2 0x4140c886f68327 0xbc023872c8323)) (q (w 0xbe39e8759100e 0x1d6c24280b91365 0x11143ac8807005e 0x183c2f580a50eba) (w 0xbd40c8816b0372 0x4c0c980a9028a 0x1d8426c871d020a 0x50400d86f7024e))))) (q (q (q (q (w 0xa41b28034808f 0x394207840b0032 0x2c40a989e10742 0xa600d812704fa) (w 0x3ec2fd81d7013d 0x73c2ae821f0e12 0x1cf4014824d042e 0x1754023871d020a)) (q (w 0x1d8426c8145028e 0x4c00d86f7024e 0xbc242875a8053 0xad43ac82f50856) (w 0x43c1848395039a 0x1c7408287630052 0x5ac3ca80470302 0x136400981b90bd6))) (q (q (w 0x1d7437b81270ec2 0x6c0a08145014a 0xbe1f1805c8053 0x3ec18540358a6e) (w 0xd428c870902d2 0x6c38e81410dee 0x9cc1a540358e7a 0x8d42308171100e)) (q (w 0x6c37b8029006a 0x10ac3ac4029808e 0xa201ac467032a 0x51401a816b0fce) (w 0x136400980470302 0x6c37b81270ec2 0x11e0a281668053 0x5a418589750fad)))) (q (q (q (w 0xa4362871d020a 0x1bdc26c80470b8a 0x4c00d81270ec2 0x8dc00540478e12) (w 0x41c484866f0b7e 0x204346806b02ea 0x1c7402388670466 0x8c2023c0290d8a)) (q (w 0x1760ed8815043e 0x22fc4638265039d 0x24f4427406b843e 0x5a406d80d10dbe) (w 0x414009806b0e12 0x49c3b084d90e3a 0x11c0a2801b0dee 0x392035c0290d8a))) (q (q (w 0xe8406289e107d2 0x1c74035866f033a 0x1b1400d812704fa 0x1d4527406b8052) (w 0x1ac0d083a1018a 0x49c13e871d008e 0x11e01486c50036 0x1d644d9806d0e39)) (q (w 0x11c233801b032a 0x73a00dc0290d8a 0x57c3624029842e 0x1072023c68d02b2) (w 0xf7c12784110286 0x1b1419c818105ea 0x1b4396842b0852 0x1bdc3ac8807091a)))))) (q (q (q (q (q (w 0x1c74082810f072a 0x6dc3b082f70026 0x1ae00d8a830ec6 0x12ac10183690231) (w 0x1d7401084830952 0x1c74082806b039a 0x5ac3f387950ec6 0x51c2ea81b90bd6)) (q (w 0x2a0c17b83090026 0x860db87610036 0xb9a00ec7c90039 0x1a3421983a11236) (w 0x2940af83df0eba 0x1d6400e86c50672 0xc243b080211476 0x1e5431282f7036e))) (q (q (w 0x4c38e816b0372 0x29ba00ec01b1506 0x5bc51d86f7024e 0x122c18f401d803a) (w 0x93a010c9b3090a 0x1d640c582fd0286 0x4f4362803d0042 0x44c03c83df078e)) (q (w 0xaf438486a90a4a 0x36c3f382a702d2 0x49c3b084d902d6 0x2a0c3b186f7020a) (w 0x7436f80d10036 0x972010c71d0026 0x85c1d080cb0396 0x1ae1b88321089e)))) (q (q (q (w 0x9c06383a101c9 0x17ec04e825f0016 0x1a34035870900fe 0x344541876302be) (w 0x8438e801d0dbe 0x51c2ea816b0c5e 0x28741e2801302de 0x1b600d83c7143e)) (q (w 0x1d6443895b0015 0x843b0806d0d8a 0x6dc00d83c7143e 0x684056813880db) (w 0x1ac164813c80f3 0xef446987610672 0x2a0c3b1871d00f2 0xf4036406b8036))) (q (q (w 0x6c1e283c700d6 0x5ac3178021003a 0x27d201ec01302de 0x17ec346825f004e) (w 0x1b14384800b02be 0x1340848113021a 0x73a013c04f0256 0x6bc0d48579044a)) (q (w 0x3411c826f042e 0x5a42fd829305fe 0x44c08687090016 0x3a40688a830ec6) (w 0xce403a8082801b 0x6c38e8761001a 0x1754010801d0dbe 0xb22006c013028e))))) (q (q (q (q (w 0xef40d0813f0226 0x2a0c3b18027001a 0x7436f80d10036 0x51c2ea80210e3a) (w 0x44419c400d8026 0x6c01e800d0236 0x97c2fd400d82de 0x14940e287090656)) (q (w 0xce45578082804f 0x6ec005403d8036 0x1754013404d910e 0x1d8c0b7800d028e) (w 0x7436f80d11506 0xf41ef871d0026 0x2f2006c01b0042 0x4ec03f82a7024a))) (q (q (w 0xb8c08680ab09aa 0xef43b087bd0016 0x134362815f0d1a 0x4c36f80d11506) (w 0x8401e83df0e3a 0x9e00e800d0036 0xa9c16482d70641 0x58c337804b027a)) (q (w 0xef446987610d8a 0x44418d80470eb6 0x1d8c009871d000a 0x6c01e83df1506) (w 0x34053875d004e 0x1d72006c01d0042 0x1d6436f80a708de 0x266c3ad401d832a)))) (w 0x1d7423684690e5a 0x79451b80a08043 0x7401084ab0242 0x7600d8467006a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,222652312666118),(3,2821385949329732291577295398819591233993105424),(4,8634062628076712738963),(6,123707944026222),(9,1572927),(10,20771662180298961391550052421941452831),(13,15101280448),(14,15101067375),(16,16107921519),(17,126458334429390),(20,16778149939),(21,15772377263),(22,302093943761104205012525252655),(23,1139534415615213683),(24,166077403503105281250403140346967117774862),(27,139103053217907),(28,1531967),(29,2039961),(31,6490925728341436600939762757861424),(32,9224358428539813617821),(33,15033958558),(34,10470162529),(35,100615515586625),(36,1126030764498436270),(41,139105067212993),(43,86871082917903),(45,1139532212229767283),(46,115460935925874),(47,116010960470195),(49,20771581043231999301519647839170813978),(51,619026543640173692348401803379),(55,1035949424961585358),(56,2535603292586831209316518724091946),(57,932332544376094859),(59,16980344946),(61,302093036956009496051142082586),(64,123709152288921),(68,6493956555211755569288),(69,302093943871816199050220724249),(70,427446165265184669058005675855055015051319),(71,15033630864),(74,20771662187728113006100464118755090494),(75,36876037883339984349814801),(76,972892429148692627),(77,12550815858),(81,16644882551),(87,12765561280206010277919),(89,83566574952471),(91,1751930493697449994),(93,139103053545624),(96,87421443252359),(97,5111746638325407455393769448661007),(102,13023950805777125097546),(103,1585320401323098192),(105,102815008792729),(106,1117016416606167222),(108,136903090692231),(109,302093036955887882916808032304),(111,101167284101177),(112,12322920481182758551566),(113,4848077785126515714576025922723900),(115,1860049875405430843),(118,309521886412783881898003251260),(119,1035930730914758803),(121,130854837149808),(122,166077403320546258819513742623028046577670),(123,4353913519544891490351),(124,1121510118951084167),(126,1824007880823758854),(127,12322920481182758518798),(129,272376128488506585550827372614),(130,12214345785),(133,302093037066743997641412558896),(135,37783396492997435614281784),(138,1121528813869522999),(139,517249969361719402061986086023539039084584),(143,12483256435),(144,16175079631),(145,100949475383920686996774982),(146,458074691127015980995258581040),(150,10067492894),(151,302093036955874368819055443990),(153,15101272184),(154,15101190255),(155,123155503652929),(162,1785979),(163,1860053724233056318),(164,15033958552),(169,100065758928919),(170,37361029566924016034986397470663935655666155708456),(171,1843320),(173,106115422945308),(174,835662),(179,1945622117153095742),(181,1891578921624649790),(183,15436882039),(187,12550266983),(190,109412398870107956040917039),(191,222104838832168),(193,511845826872498372792515956429050213761071),(196,393701808973495738959242059791),(198,31131758528153741401669642),(199,1873564523115167806),(204,11677851755),(205,63),(209,7627097171416302116710106792591401),(213,3568459545204857784624822508740521289811582982),(217,102815008694411),(219,2040033),(220,1909593320134131774),(225,36876591425275983242280986),(226,16846119026),(227,37783285789990254262239274),(230,113643491687329515422146616),(231,16778674290),(233,37783285803524145908678718),(234,96217938993297),(236,139104395681967),(237,14094319730),(238,11142342363015744405542),(239,16846250098),(241,4501469454986473979918),(243,940945658153299779342303985744),(246,6715407572583371096198),(247,309520677302469789538792628241),(248,16980598874),(252,15033680028),(259,100067236438159),(269,1139533865859686558),(271,16845856882),(273,1139539913173844082),(275,4243233078742872473638),(276,100067571810419),(277,11585118260681968443421),(278,100617327632498),(279,302093037177474018173520592958),(281,119860928594035),(282,16980598898),(285,16846299344),(286,309521584070634997499998724125),(288,20771662160490105824728043888191078447),(289,284758549830683712087677796358),(290,12952510521),(297,1085490668452061342),(298,36876702132791713634910270),(299,15643401989337891323963),(307,13872496543863466164280),(314,13577312605488510795824),(317,124526480426531339891343440),(322,309520677302469796687564628027),(323,11585104750433446281258),(324,52174673550991017908011001766325108776),(325,14020088513050675347516),(326,9298289545313575714931),(327,13577312605488242360368),(329,36876591425276533602140186),(331,9224444022772733698247),(333,16175161531),(334,37783396492997436956704830),(336,9224425982534224330926),(337,37783396492997435882717244),(344,27808651491857247890653210),(346,119861264564339),(348,35667259696244533498601534),(352,15772278898),(357,37783285803524144297918512),(359,302093036955874364420471996454),(360,36876037775249744934985745),(363,37783396492999086156791868),(368,27808651527886044909617183),(372,136904969732210),(373,15973703794),(379,1794162),(381,93698577121650242220384294),(382,4501469454986541129742),(386,15435948079),(388,138555109056627),(389,4243246565901516333082),(391,36876702119275416187813944),(393,309521886412797395996427124798),(395,2535600816706641872498391851163703),(398,1126030764498698446),(400,12550856818),(401,569505919348128851033130917926),(402,16980123706),(403,91277847448039477437923375),(405,8486340044604436758643),(408,12322785372643577421855),(410,114852565098911132379734061),(413,6789226065278635425906),(414,2535603294400404419684499697819710),(415,15503646766),(417,13356424607341361250346),(418,15772278971),(422,302093036956077033001578782746),(423,9664471105),(424,302093037177474018172446687282),(426,869297544165040273),(428,302093036956077053893306466346),(430,37783285817038243526852668),(431,1860051525008474171),(443,16980590653),(444,120410684702899),(445,75564763627946491797192819),(446,11419342051821063472189286981320603025041175027767),(447,886401642377635723551718563878),(448,5570617367),(450,1491007),(468,106115422879901),(470,12322780866295170981919),(471,76171551016685219393798298),(472,309520677302469799435538251824),(475,12550791274),(476,106115221545105),(477,12322933991431280402446),(479,1507448),(484,113811198828691),(492,1824026575072108616),(503,309520677413163774677482979388),(506,12765628834750780792858),(522,16980492402),(527,16108011631),(531,16913350779),(535,15772475558),(538,13577312604388663763017),(539,36573880323514957748928556),(546,13208413754460270542886),(549,16980082746),(551,13651153631026661179442),(560,139102852333682),(629,14905532225839887122472),(698,213856219643910),(699,120407194837134),(700,213308745809960),(703,1116998823077920920),(706,3547451),(707,16980467919),(708,3318043),(719,106115489980561),(728,2744623),(729,3547439),(736,11437499272096421175334),(738,3547447),(739,3383611),(752,224306009833544),(754,3383631),(757,3481935),(761,3416411),(765,11806479192865622130736),(769,11437526296992653131814),(770,16980123835),(775,3449191),(791,3449203),(806,302093037066712479041694851134),(810,15101198429),(846,1126006022265364637),(853,1837537373954220104),(873,12322906976431257542726),(876,13577312604388730871887),(887,12483739711),(971,11585037196439035723823),(979,10671562894),(982,1842038771873669164),(995,11142315338119512449038),(996,12550791327),(998,100615985512590),(1000,75566497644411818020651146),(1001,14020088512500382261301),(1003,11437499272096421175318),(1005,10671571097),(1006,113811198828698),(1010,123708011389048),(1011,3449143),(1012,932347937874485393),(1023,37783101318056363772248104),(1025,139100905775162),(1027,1695846),(1029,8892272009662464139438),(1034,16778936434),(1043,102815008759955),(1053,16980492507),(1063,96217939001489),(1073,792727552393306248),(1077,114852565094406983399596124),(1088,10671570967),(1089,747749033136291575730863915022),(1096,10469777473),(1100,16779190447),(1104,9224425999577929474195),(1107,15772115119),(1112,3481963),(1116,3416427),(1122,6936818044912077586578),(1123,87421711687819),(1129,100615985512601),(1139,12953518129),(1144,10671513742),(1147,15100256345),(1148,16779190507),(1150,16779141295),(1153,113810125013137),(1166,16779141327),(1169,12952477745),(1171,16779141351),(1173,126457931743321),(1175,13208413754460270772294),(1181,13577348635934797389872),(1183,10671538315),(1186,1071970524056510603),(1190,104576695564619044209549341),(1192,128654538793103),(1194,990895282651758619),(1198,87421577486394),(1200,12952510513),(1201,123709555335313),(1202,12953550905),(1208,8356830638134012355363544593268816),(1209,1080970025790455952),(1214,16912441459),(1216,12953550897),(1226,886400735683257500131486654502),(1229,15772377295),(1233,87421711663243),(1239,132504104665233),(1240,120407194837142),(1241,130857387344046),(1249,16980492523),(1250,129208119902382),(1254,37782510950181812616658984),(1256,1892559),(1257,16779108559),(1261,100615985504398),(1264,123708346933398),(1268,37783396483989687744757812),(1270,1819489987075645487),(1275,123709823770769),(1281,16778911919),(1282,16779190479),(1283,15973703867),(1286,16980467887),(1290,70730204160225930347012234),(1291,16779108527),(1292,1121502422637977753),(1308,16912957563),(1309,15503646895),(1310,12282355814),(1312,1139539361538744443),(1314,132507124637871),(1318,137454725750954),(1321,1139543212647989422),(1327,132506654785710),(1335,16643973175),(1345,16980386011),(1348,10470228065),(1370,1035928531287400593),(1376,100615985537169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1778862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x34013c97d05ed 0x3600d8a83003a 0x13f429c88031121 0x343a5871d0506) (w 0x47c17b401b804e 0x224200dc1450036 0xf84163401d8586 0xf617b873c806b)) (q (w 0x69c228833303c5 0xa84166811306f6 0x8fc0c58229044e 0x1d6c20986df0a4a) (w 0x4c26d818f1172 0x25442bb404b8036 0xb3408982a50086 0x136292800d0542))) (q (q (w 0x9dc027c1790d19 0xc24036c4f900d7 0x1bdc02682170976 0x136c0b5862f0096) (w 0x1d6439680090826 0x120c23f84810eb6 0x4c38e846708fa 0xbdc00d800d0e96)) (q (w 0x12e17282a28013 0xd3a004c009140d 0x1d2c38e804d841e 0x1d624184ab001a) (w 0x4c38e804b077d 0x134255404b84be 0x33c1b3892a809b 0x12a425583530426)))) (q (q (q (w 0x17f4006874b079a 0x1e600d8013028e 0x19407487cd0d89 0x1cb401883f500a2) (w 0x3bc11980790902 0x1d2c004873d079a 0x1d436f8763001a 0x6c009818f0be6)) (q (w 0xa6c3ad40318832 0xc8c25540318062 0x4c291847d08aa 0x1e9c02140798036) (w 0x12ac10980850292 0xd0a03fc00d0952 0x1fc2ae84810356 0x1d6c20982270022))) (q (q (w 0x62c125824f00f2 0x1c7420c80310dee 0x1f9c03a86df0012 0x17540c788b902d6) (w 0x4600d8013028e 0x2140a489db0085 0x297c25484ab0426 0x34008875908fe)) (q (w 0x148c14b401180ea 0x1d643ad872d0852 0x5dc0cc847b0952 0x4da018c6df08ce) (w 0x1bdc3b083bf04ee 0x4403cc4dd09aa 0x343a5871d0062 0x34c021401180ea))))) (q (q (q (q (w 0x12a03fc68d0d52 0xf3403a80110062 0x343a580090e7a 0x97c1df40098ec6) (w 0x5ac3f3824b0c06 0xc43ac84df0316 0x1c7444c86df14be 0x85c37b801b0026)) (q (w 0x2410f81cf0642 0x73c02f88148013 0x12e241804c8023 0x12a4255880b0e59) (w 0x1d436f846708f6 0x1cf42bb8042809b 0x135411e83ef0d52 0x1d2c00987610612))) (q (q (w 0x1d8c38e82af001a 0x137403586f680bf 0x17c27c825f01b6 0x6c006874b0026) (w 0x17e3b1871d055e 0x6c415889550d51 0x1d6c1e681730622 0x7140ef873d07ca)) (q (w 0xabc006874b00be 0xcea041c7630e3a 0x5cc02186a91346 0x171c2ea85fb04be) (w 0x1d2c0e782170f2e 0x1b7c38e82af001a 0x1d6c12086f700be 0x21439680830092)))) (q (q (q (w 0x7cc1098367010e 0xb2400d84a90956 0x1d8c38e80090e12 0x13400980750dbe) (w 0xcac26d812480bf 0x1d6400d80130e3a 0x175412f803e8107 0x28c2e384f904ee)) (q (w 0x73c10b81c70f2e 0x3412086f70106 0x6c438e82af0036 0xfe00986df0e12) (w 0x85c0e3806d0145 0x343a581cf0022 0x1b638481b10e3a 0x4a444180610201))) (q (q (w 0xebc0c685890006 0xcc188834313da 0x24c10e80e9061a 0xd341ac85b31172) (w 0x104c0b3818f01ee 0xfc0fa806d09b6 0x1d6c3ac872d0362 0x157423e847f0902)) (q (w 0x1d436f804d00be 0x1d8c0048709055e 0x6c00680130e3a 0x1bdc469868c8013) (w 0x88407481790086 0x1d2c38e80f7069a 0xce36f801b001a 0x1bdc3b0806b077d)))))) (q (q (q (q (q (w 0xcc01fc4dd09aa 0x1d2c38e8a530eb6 0x12c1418009001a 0x12e006874b0e3a) (w 0x1d841df8277006d 0xde26e84d50dee 0x3041ca80990015 0x2ec067866f118e)) (q (w 0x51c2fe817b0086 0xf2c11d8353006e 0xab429e85390d52 0x4c38e804b054e) (w 0x2400d800d0e96 0xf8450284608097 0x8d403b8539058e 0x12e00482830096))) (q (q (w 0x12c384801d0895 0x1c74006874b0012 0x294c0cc875a803b 0x1d6c23888068097) (w 0x83c1b5804d9386 0x12ac254800d0096 0x12e004801d08ce 0x2400e81d90061)) (q (w 0x7611a80108013 0xcfa004c0090095 0x243ae841f08de 0x2c06b80728063) (w 0xb8405186c501b2 0x122c3ad81b101ee 0xf8439e84610446 0xf2c15382c70262)))) (q (q (q (w 0x1b7c20a80770a72 0x73c11682170e12 0x8d4008881506e2 0xb1c1f084608097) (w 0x8d424780770a72 0x14da025c4150096 0x213a01ac539006a 0x10c354866f0212)) (q (w 0x1d2c38e817302f6 0x754337405f801a 0x1c740bd80430292 0xca030c00d0e96) (w 0x1d7423784db06ee 0x1b4a035c6df0012 0xbd41ab81dd0b62 0x10ac214872d0302))) (q (q (w 0x1cf40358759100e 0x1d74006874b0e3a 0xd436f81b10012 0x1c2403080490eb6) (w 0x38c06f40358096 0xcc06d875b04be 0x1c7436f81ff006e 0x243ae801b0026)) (q (w 0x14dc233804b0e12 0x18401a8539054e 0x136c51e86f6806b 0x1e438e403789ba) (w 0x1ea035c00d0e96 0xc542ba80fd06ea 0x6141ac857902fe 0xf2c00787590826))))) (q (q (q (q (w 0x60429e87c70856 0xa9c15482ab0b66 0x1ac0198167059e 0x18436f81ff0362) (w 0x14540f8875b08d2 0x1c7402580350aba 0x243ae801b0026 0x1f6c0a4400f8e12)) (q (w 0x18c07480358086 0x343a58013079a 0x1c740078763055e 0x1d743ac846b0e12) (w 0x3401a404b8012 0x17c55a866e806b 0x1d2c38e817b0086 0x1ae025873d001a))) (q (q (w 0x1b7c02881ff05f9 0x17c34680c50296 0x1d2c38e81790086 0x243ae801b001a) (w 0x1ac37b830b01d2 0x1d8c157804b0e7a 0x11ac384871d001e 0x12e004875d0eb2)) (q (w 0x1cf407483cd00c5 0x1484021804711a6 0x1b7c4d9804908de 0x1d74006874b0026) (w 0x3c3b182af0012 0x10ac01287090e3a 0x11e02584850852 0x59c2e281050495)))) (q (q (q (w 0x60400d80130e3a 0x18e37b84850856 0x18c035c46d02b9 0x11c51d86f70442) (w 0x106438480090eba 0x17c39e40478096 0x11c3ad80ed079a 0x4c384871d055e)) (q (w 0x1d2c004875d0036 0xcc0078763001a 0x1d74023875b08d2 0x3c3b182af0012) (w 0xf2019c7090e3a 0x1d2c00980ed079a 0x243ae801b001a 0x1c740078763055e))) (q (q (w 0xd201ec0330e12 0xc410b829301d2 0x1d6c0ef8011039e 0xabc00d8033007a) (w 0x1c2438e800f0ec6 0x13dc1d1804e8063 0x77c02484850146 0x1c74018800d0e96)) (q (w 0x1c74006874b007e 0xbdc18e40338062 0x704051800b01f2 0x73c22a8a3b045a) (w 0x122401b81df0022 0x19ba019c0310066 0x10c37b86a91582 0x7fc120817302f6))))))) (q (q (q (q (q (q (w 0xcc3ad80610dbe 0x3c3b180310a9e 0x1d2c009871d0e12 0x243ae801b001a) (w 0x5e40b9807e8013 0x24006874b0e3a 0x36233804c8013 0x14543ae84690eb5)) (q (w 0x1b7a007c00900a6 0x2934247875b01ee 0x437b80110442 0x16a009c7090012) (w 0xbd4091401b909e 0x1d6440384290e5a 0xbd449787608063 0xbb2019c2b509ee))) (q (q (w 0x33c10d8361000e 0xfec37b853d0796 0x10640a385fd0e12 0xc42098033072a) (w 0x14543ad81b90bd6 0x5ac307855d03e2 0x1814377800f09fa 0x8d4029875d0002)) (q (w 0x1aa2003c0090a2e 0xa9c162830b01e2 0x7c411a800f000e 0x181438480010dee) (w 0x24ac32640078012 0x249c22c875d076a 0x1b7c07b875b11f2 0x157c009872d0036)))) (q (q (q (w 0x3ac14386c5034e 0x59c185858501d2 0x44110811f0dde 0x181438480010dee) (w 0xf9c35483cb054e 0x14dc1fd8539058a 0x20ea007c009000e 0xb141f3800f08ce)) (q (w 0xfec00385390a6e 0x137400e40078012 0x437b8605000e 0xd5c08140078012) (w 0xc443ae839505ea 0x13dc214872d079a 0x201c39e875b022a 0x7140ef87610eb2))) (q (q (w 0x153c26e84d909be 0x1d8c00480010dee 0x1b7a007c55d000e 0x19bc0f9859f064e) (w 0x1bdc067836105de 0x16cc0a385fd0e12 0xf3407682a702ce 0x437781c50e7a)) (q (w 0x77c3ad84fd0012 0x4e0038763001e 0x13dc3b089811275 0x51c30f8013072a) (w 0xf3407682a708ba 0x437781c50e7a 0x77c3ad84fd0012 0x4e0038763001e))))) (q (q (q (q (w 0x167c337836104f5 0xa9c00987591366 0x51c1e6855d01da 0x77c3ad81c50e7a) (w 0x4377800f09fa 0x4e00387630012 0x1b7c4d983270eb1 0x1d7425581f3041a)) (q (w 0x1bdc0b385b30026 0x1c24007855d09fa 0x1d6c00480010dde 0x3cc0cc401383be) (w 0x77c3ad801308d2 0xc12009c55d0012 0x2400086df1366 0x157452280088037))) (q (q (w 0x1d74235806a8063 0xce2ae801b0062 0xd841eb89e9051d 0xa8c16b828b0512) (w 0xbb41dc82a70cde 0xefc265826904c2 0x884003876304be 0xd7c320861f0dee)) (q (w 0x59c2c280130e12 0x1bbc00784fd0066 0xd60e880090002 0x6b425d83d909d5) (w 0x11740388413086a 0xf3439e85210eb6 0x187c11080070ec6 0x18bc009870906be)))) (q (q (q (w 0x3c27e803302d6 0x10ac3ac81870dde 0x437b855d0302 0x24400140378012) (w 0xadc0da84bf02fe 0x3b40388413099e 0x437b82210626 0xe0b5862f0012)) (q (w 0x1b1404789030e59 0x9e41ca81530c9a 0x2c41fd84f709f2 0xd43eb85c1006e) (w 0xcc0b385c50dee 0x1c2400086ef0026 0xde00484fd001e 0xdc3b083090399))) (q (q (w 0x17040c0842b0eb2 0x157400386f7006a 0x4c384835f0c66 0x13f401981670b8a) (w 0x2400086ef001e 0x11141c0844e806b 0x1704128825f077e 0x1b7c4d987590316)) (q (w 0x15740038763006a 0x1c2437b80130442 0x18bc30781670b8a 0x3c27e803302d6) (w 0xd600480010dde 0x14402a80b10259 0x1d640c582fd04a2 0x84436f89b30cde)))))) (q (q (q (q (q (w 0x1d74255803103e6 0xcc0b385c5006a 0x1c2437780130442 0x13f400480010dee) (w 0x2312009c00f0aba 0xafc08388270646 0x114129808f0316 0x84436f89b30eb2)) (q (w 0x437b84ab0062 0x157427e83fb0012 0xce009819b001e 0x2a2439687e90d89) (w 0x1a343268161011e 0x13dc27c8279072a 0xcc3ae83130612 0x1cf43ad819b079a))) (q (q (w 0x4c292821f0a46 0xfec00484fd001e 0x2a22007c0070ec6 0x4e004800f0d3a) (w 0x30441381b30015 0x1d62009c0130067 0x79c016875b124e 0x1c3b180090806)) (q (w 0x572016c761001e 0x1d84016864d061e 0x1b7c50c825f03e6 0xd5434682ed05de) (w 0x1b140fc8161057e 0x187c00483fb0026 0x1d8c1e681470c82 0x34c3624013800e)))) (q (q (q (w 0x19bc047804502ca 0x60a009c3fb0026 0x1b7c3ac85e10f5a 0x23f4493846308ca) (w 0x79c17b875b053a 0x1bdc20183970732 0x1c3b180090002 0x3b2016c761001e)) (q (w 0x1d643ad830f048a 0x193439689d3068a 0x1c3b18761005a 0x18cc30f8009001e) (w 0x4c39e81470c82 0xafc02086c4805b 0x243468a8902c2 0x55413a4035801e))) (q (q (w 0x10ec17786ab03e6 0x1aa44b882bf087a 0xb41ed83ff0802 0x1bdc01a803b0ec2) (w 0x2400387630002 0x4c39e81470c3e 0x20541bc873c8027 0x44be8503039e)) (q (w 0x3c00387630012 0x6c23483b6805b 0xb4009401b88ce 0x33a009c75d0036) (w 0xf341ca8311019a 0x1cf427b875b06ae 0xdc417b82e90e5a 0x137c40a8761100e))))) (q (q (q (q (w 0x1bdc2a484dd09b2 0x1c3b180090002 0xe4009401b801e 0xa009c75d0036) (w 0x1f5c2e080b5030e 0xec12f868d100e 0xc4c396830909f2 0x1d8c37b83cd050a)) (q (w 0x171400780110e12 0x1c51c846902ce 0x4c377875d0036 0x1b7a001c0090002) (w 0x201c209817d1406 0x95c458800f0022 0x1c23487090ec6 0x4009875d0036))) (q (q (w 0xcd44e6402d8012 0xc2404a87d30876 0x6943208a390ec2 0x1cb436c86ef0762) (w 0x11a41af861f005a 0x4c008801b0e12 0x117400780090002 0xb63ae80070ec6)) (q (w 0x2a2401ac9b10d89 0x97c3eb80b102a6 0x1cf401684f90076 0x11a40b385c50006) (w 0x1c243ae801b0dee 0x440038a390dde 0x3c00480010026 0x2c401a873c8007)))) (q (q (q (w 0x4bc1e681611512 0x6c3b1846d0c9a 0x1c51c86ef0eba 0x1bdc00780110442) (w 0x97c00987090002 0xe5401d868d09f2 0x1cb2016c00909ee 0x1d6c007802d123a)) (q (w 0x9a408b402d8006 0xa74319864104ce 0x107c073843304aa 0x6c37b89d1100e) (w 0x28e437787090eba 0x4401683090ec2 0x3c00480010026 0x1d6c4cd873d079a))) (q (q (w 0xd600387630006 0x1d8c37b837d021d 0x1d8451c86ef0036 0x44003802d0612) (w 0x3c00480010026 0x1d7401a872d08da 0x13b43ff86d8806f 0x28e419e86f704c2)) (q (w 0x18cc0d186ef0ec6 0x1c24236835f0c3e 0x4c00880070612 0xd5c00780090002) (w 0x1d7400d80350e5a 0xb43b080370732 0x1d640c0842e806f 0x171401b81cd0b82)))))))) (q (q (q (q (q (q (q (w 0x11b41af81670c66 0x1d8418480350e5a 0x44001875b005a 0x4c38486ef1472) (w 0x437b875d0036 0xe00780070012 0x12a4255821106d5 0x4e004800307f6)) (q (w 0x8c2098371045d 0x1d8c265810f072a 0x1d6423e875b000e 0x1364001801308fe) (w 0x6e00480010dee 0x171400d80290495 0x62c26c800f02ce 0x437b847f0eb2))) (q (q (w 0x4c24186df0012 0x7cc17e401b8006 0x19bc1b580590962 0xfec00480010dee) (w 0x1d6c280847f0eb2 0x1b7c003876308fa 0xc19480130906 0x1d8412f801a8053)) (q (w 0x1404233803b135e 0x1c3b1847d0eb6 0x4c24186df05ba 0x437b80030652) (w 0x1c22016c0290012 0x170417786a9057e 0x92c10b81cf02da 0x8440c5800f04be)))) (q (q (q (w 0x119c0b385c50052 0x1d8c23e875b0a02 0x11fc3ac84df000e 0x4c24186df05ba) (w 0x437b80030652 0xa6016868d0012 0xa41df826b0035 0x1b7c16e802d0d1a)) (q (w 0x120c3ad84670a02 0x1bdc194801308fa 0xc00387630002 0x3c50240078012) (w 0xe003872d0006 0x514541899b084d 0x1c22003c0030e96 0x26cc0b78015140e))) (q (q (w 0x1d7400083850dee 0x4844cd875b000e 0x744001874b0012 0x4e10082d0801f) (w 0xa9c15082fb05d9 0x19bc4fb83cb01da 0x542e287090026 0x1d640b7818b02ce)) (q (w 0x744007855d0916 0x1d7400083850dee 0x266c3ad8021000e 0xc3a580090242) (w 0x97c153808c801f 0xb2c0f982f105de 0x1aa41ef840d06a6 0x59c2e285850456))))) (q (q (q (q (w 0x71438484dd0442 0x1b7c247855f0a4a 0x844cd875b001e 0x1d7400083850dee) (w 0xc3a580090242 0x61c2bc400f800e 0xacc0da80b7100e 0x70c125812f056e)) (q (w 0x59c2e286f70526 0x4843ae8469000e 0x4001874b070a 0x3c39e80fb0012) (w 0x201c21b81328037 0xd4c0e982cb040a 0x27dc205840d0cde 0x2bc1e583d107a6))) (q (q (w 0x85c10c81db06e2 0x17cc007873d0dee 0x1d742348007031e 0x2400083850242) (w 0x6a010c0030e96 0xa340108293048a 0x1cf4294828301f6 0x110c247855f001e)) (q (w 0x4843ae8469000e 0x6e001874b0012 0xefc14e83d502b5 0x24000838504be) (w 0xa7447b810e8043 0x4001874b070a 0x87c01081570012 0x3c39e801b0e12)))) (q (q (q (w 0x11a4247855f0d8a 0x1d2c090875d08ba 0x27440b7401b8006 0x26ca014c0030e96) (w 0xb600480010916 0x93c10b80210135 0x41c286f704a2 0xe8405940218012)) (q (w 0x4c33789630042 0x1c2401687590316 0x59c36f85c5002a 0x1bdc234845d0036) (w 0x4843ae8001070a 0x1c001874b0012 0x1b14007873d0052 0xa9c4b282668027))) (q (q (w 0x1bdc160830b0612 0x1d841a287090a52 0xe1401481470c66 0x10cc00380090002) (w 0x1d740db880702ae 0x4d4001874b0242 0x1d6c1a2870901f6 0x1d2c007873d0026)) (q (w 0x72007c6c50006 0x4e00486050002 0xc2c153802f0a79 0x161c3ad84690026) (w 0x2a0c384873d01f6 0x1b1400787630c0a 0x4843ae80010dee 0x3e001874b0012)))))) (q (q (q (q (q (w 0x5618582450fad 0x1f740a880e90162 0x1c2400986f700fa 0x340b385c50c0a) (w 0xe140148007001e 0x1d6200dc0090002 0xb40d8818903c6 0x1c243ad801b0dbe)) (q (w 0x181400685870026 0x1c00480010dee 0x248c17e400d801e 0x171400781890b82) (w 0x4843ae846f02ce 0x1d2c1c28029000e 0xb43ac818b0006 0x2400086f703a2))) (q (q (w 0x1d6c1bf81568037 0x62c00d8709068a 0xb40b587590c1e 0xe1437b81d108de) (w 0x1d2c090875d0002 0x2401480070006 0x6c3e486de8037 0x171400a401d801e)) (q (w 0xa400386f702ce 0x54405887dd01d2 0xe1400d86df00fa 0x1c2400780090002) (w 0xc3a58135003a 0xe2c4a28a14802b 0xf24175815100ba 0xb04000848f00fa)))) (q (q (q (w 0x3e004800f002a 0x74c473835301a9 0x6dc3b084331276 0x187c006876308ba) (w 0xb043ad8469028e 0xa4090875d002a 0x4001874b070a 0xb43ac80070012)) (q (w 0x6dc13f4007801e 0x2400080030e96 0x42c19782fc801b 0xefc4738433088a) (w 0x137c0b5860f0316 0x1cb436f847b0dee 0x240008385000e 0x111417a89e0801f))) (q (q (w 0x3412787e50162 0x1714307800f04be 0x1cb423d816702d6 0x1bdc0c584df000e) (w 0xc3a583850dbe 0x9a007c0090002 0x3c00ac1451506 0x109a007c0030e96)) (q (w 0x13f40a288f91506 0xbda00dc0030e96 0x1c396847b132a 0x437b818b09be) (w 0x19c3e8401d8012 0x12ec1108709023a 0x18bc20984cb0452 0x1bdc26f801b02d6))))) (q (q (q (q (w 0xe1439686df08f6 0x1c450875b0002 0x24007875d11f2 0xc3a58a830ec6) (w 0x47444082508043 0x840e78011042e 0x6c0b385c50316 0x1bdc26f800f0eba)) (q (w 0x1c39686df08f6 0x860048001070a 0xdc435483d50571 0x4440a87630d3a) (w 0x2400083850026 0x22a009c0070e5a 0xe84302868d0612 0x6c415a8709072a))) (q (q (w 0x104c113834305ea 0x1d6c010873d0026 0x63c45c818b11f2 0x137c007875d0036) (w 0xe1436f847b0dee 0x2400080030e96 0x4e27080070e5a 0xda40f980970cdd)) (q (w 0x437b84a90956 0x1cb400480030e96 0x1f940064021800e 0x1574009800d877e) (w 0x3c3ae801b0042 0x24001874b0dbe 0xc006874a801f 0x1f5c192400d8012)))) (q (q (q (w 0x85c0e783090027 0x59c2e286f7025e 0x6e0048001070a 0x24fc07b895d0015) (w 0x1bdc0588247029a 0x1d8a010c0090002 0x85c1ae81cf0026 0xc04010812f0036)) (q (w 0x1a342bf826b054e 0x34270855d0dee 0x1cb423d81670b8a 0x240008385000e) (w 0x19ba009c181085a 0x1814019876303de 0x1cb40048001070a 0x258407b401b800e))) (q (q (w 0x440c482210f8e 0x59c2d986f70e12 0xe14003872d08f6 0x782008c0090002) (w 0x239c4b982f10186 0x181400d827f0026 0x16cc00684e10022 0xe1436f847b02ce)) (q (w 0x297c3ae80070e5a 0x26cc2ae89c50eb6 0x24000800f0eb2 0x1bdc0db8a6e8023) (w 0xc3a580090002 0x140454187628027 0x1d6c0098011028a 0x40078759138a))))))) (q (q (q (q (q (w 0x3e001874b0012 0x4600180150e95 0xbdc3b086550539 0x3841a98497036e) (w 0x116423e830d0eba 0x6e42f5852108aa 0x78c0d382fd08f6 0x1b1403289c50eb2)) (q (w 0x1b7c003872d001e 0x44001874b070a 0x5600480010dee 0x3d405889e10165) (w 0x19437b82f505f2 0x1c396800f0d8a 0x44001874b0dbe 0x44e287590886))) (q (q (w 0x12c43ae401b8012 0x108c19883530936 0x6e42f5816b0c1e 0xbf40f9818b08f6) (w 0x3c36280650dee 0x1b7c00880070e5a 0x860048001070a 0x1cf454180150ec5)) (q (w 0x27143ac80210036 0xc3a580090002 0xc2412184ba802b 0x7417b84390836) (w 0x5ac317860f0dee 0x24000838508f6 0x1d84003872d05f2 0x6e001874b036e)))) (q (q (q (w 0x1cf44a683a90d51 0x1c2430287630036 0x78c010888303e6 0x19437b818b05fa) (w 0x59c2d9800f0d8a 0x11ec008818f0be6 0x2400083850dbe 0x543ad80070e5a)) (q (w 0xbbc15f80888037 0x7cc10087090cde 0x5c0f08883000a 0x1940c08197040e) (w 0x59c2d9800f0d8a 0x1cb436f847b0022 0x543ad8385000e 0x6c3ac8a5f0eba))) (q (q (w 0xbda00bc0090002 0x10343b183cb10d6 0xd4c188873d1506 0x10b417a8331075a) (w 0x297c006875d002e 0x543ad801b0eb2 0x51c0dc86410bd6 0x3c362847b0022)) (q (w 0xe1436f80070e5a 0x2400080030e96 0xee41d0827e801b 0xeec1a9866f081e) (w 0x1d7417a85eb01fe 0x13f401884290372 0x41c28a17091a 0x34003872d0012))))) (q (q (q (q (w 0xc3a581b70026 0x22415f81c8801f 0x34105859f03d2 0x25c2008c0090026) (w 0xeec20785e5072a 0x44337836d06b6 0x14012801f0032 0x2400982f50606)) (q (w 0x1d8421984930886 0x1d64001874b036e 0x1c3968473001e 0x15fc5208146800b) (w 0xe541d0876312e2 0xdb41ad840f03a6 0x4c00083850cde 0x1d2c0db87610012))) (q (q (w 0x1cb423984430006 0x7b2008c493000e 0x374005806910c6 0x9fc4f080bf0192) (w 0x1400883b90416 0x4c00680010866 0x1d2c0db87610012 0x11cc00787590006)) (q (w 0x2262002c0070e5a 0x2e009800d0062 0x1600580050eb9 0x15fc00783a10045) (w 0xc5c1a882a706e2 0x1cf40ef82210612 0x23f43b187091472 0x1d6c50688a70056)))) (q (q (q (w 0x41c286f7000a 0x1d840048013001a 0x2c3ae846d036e 0x1c39680030e96) (w 0x15fc0408056800b 0xd4415383710b3e 0x77c1108309062e 0x1d8c3848a390e7a)) (q (w 0x2834453802b11fa 0x3400083850dee 0x6dc3b080090026 0x1d2c005875d08da) (w 0x14003872d0006 0x14d450b806e801f 0x4c00680071506 0x3b2008c0030e96))) (q (q (w 0xa9c00887630a02 0x15c205859f0796 0x41c287a70742 0x34003872d0012) (w 0x1d2c005875d0026 0x1d6c00280510006 0xc2c02e400f801e 0x23c438480e9070e)) (q (w 0x103c3e4814f02a2 0xee4153836d00ae 0x1bdc007827f0afe 0x24009800d0002) (w 0x2c3ae846d036e 0x1c39680030e96 0x500a2 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h43 h95 h97 h111 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u107 := (R u114 (R Z4117 u43 43) 114)
  have good : Claims4 f s1778862 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1192,(R u16 Z2450 16),Z3763⟩,⟨Z385,(R (R Z1446 u84 84) u90 90),(R u127 Z2840 127),Z3923⟩,⟨Z640,(R u107 Z1792 107),(R u63 Z3126 63),Z4050⟩,⟨Z917,(R (R Z2115 u97 97) u106 106),Z3335,Z4167⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2616,Z3827⟩,⟨(R u65 Z446 65),(R Z1496 u95 95),Z2881,Z3946⟩,⟨Z664,(R (R Z1903 u97 97) u102 102),(R u127 Z3164 127),Z4074⟩,⟨(R u18 Z974 18),(R u107 Z2256 107),Z3517,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1343,(R Z2673 u50 50),Z3873⟩,⟨Z543,Z1530,(R (R (R Z2959 u113 113) u122 122) u123 123),Z3971⟩,⟨Z724,Z1990,(R u63 Z3233 63),Z4128⟩,⟨Z1065,(R Z2323 u111 111),Z3577,Z1065⟩⟩,⟨⟨Z318,Z1398,Z2762,Z3900⟩,⟨(R Z613 u80 80),(R u63 Z1573 63),Z3071,Z4028⟩,⟨(R u16 Z784 16),Z2031,(R u63 Z3265 63),(R u114 Z4150 114)⟩,⟨Z1154,Z2365,Z3641,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1202,(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨(R Z400 u80 80),Z1470,(R u127 Z2847 127),Z3930⟩,⟨Z648,(R u34 Z1802 34),(R u63 Z3136 63),(R u114 Z4058 114)⟩,⟨Z934,(R u107 Z2205 107),Z3447,Z934⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z1273,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3832⟩,⟨(R u65 Z452 65),Z1501,(R (R (R Z2906 u116 116) u118 118) u128 128),(R u114 Z3954 114)⟩,⟨Z671,Z1958,Z3177,Z4104⟩,⟨Z1025,Z2281,Z3536,Z1025⟩⟩,⟨⟨(R u65 Z239 65),Z1356,Z2719,Z3877⟩,⟨(R u107 Z547 107),(R (R Z1548 u86 86) u90 90),(R (R Z2964 u113 113) u123 123),Z3976⟩,⟨Z761,(R Z2005 u111 111),(R u63 Z3237 63),Z4132⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2328 u111 111),Z3591,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z329,Z1403,(R u63 Z2808 63),Z3906⟩,⟨Z618,Z1628,Z3086,Z4032⟩,⟨(R u16 Z788 16),Z2057,(R u63 Z3269 63),Z4155⟩,⟨(R Z1176 u95 95),(R Z2378 u106 106),Z3683,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1228,(R (R Z2487 u80 80) u128 128),Z3789⟩,⟨(R u1 Z421 1),Z1479,Z2855,Z3936⟩,⟨Z653,Z1866,(R u63 Z3140 63),Z4062⟩,⟨Z960,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3467,Z960⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u81 81) u90 90),(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨Z512,Z1506,(R (R (R Z2911 u116 116) u118 118) u128 128),Z3958⟩,⟨Z707,Z1969,Z3200,Z4109⟩,⟨Z1038,Z2300,Z3542,Z1038⟩⟩,⟨⟨Z300,Z1367,Z2726,Z3882⟩,⟨(R u107 Z554 107),(R u63 Z1560 63),Z2977,Z3980⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R Z2010 u111 111),(R u63 Z3242 63),Z4137⟩,⟨Z1129,Z2335,Z3596,Z1129⟩⟩,⟨⟨Z340,Z1413,(R u63 Z2817 63),Z3913⟩,⟨Z628,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3093,Z4038⟩,⟨(R u16 Z792 16),Z2064,(R u63 Z3273 63),Z4159⟩,⟨(R Z1181 u95 95),(R u63 Z2390 63),Z3733,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,Z2594,Z3803⟩,⟨(R u65 Z437 65),Z1490,Z2877,Z3940⟩,⟨Z658,Z1894,(R u127 Z3154 127),Z4069⟩,⟨(R (R Z966 u81 81) u84 84),Z2240,Z3495,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),Z2656,Z3861⟩,⟨Z529,Z1510,Z2933,Z3964⟩,⟨(R Z719 u80 80),Z1983,(R (R (R Z3225 u118 118) u122 122) u128 128),Z4113⟩,⟨(R Z1046 u17 17),Z2311,Z3560,(R Z1046 u17 17)⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),(R (R Z2751 u113 113) u118 118),Z3886⟩,⟨(R u107 Z558 107),(R u63 Z1568 63),(R u63 Z3025 63),Z4022⟩,⟨(R u16 Z780 16),Z2020,(R u63 Z3246 63),(R u114 Z4142 114)⟩,⟨Z1140,Z2343,Z3620,Z1140⟩⟩,⟨⟨Z344,Z1439,(R u63 Z2824 63),Z3917⟩,⟨Z633,Z1765,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z4044⟩,⟨(R u16 Z796 16),(R u107 Z2102 107),Z3325,Z4163⟩,⟨Z1187,(R u63 Z2402 63),Z3741,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1197,(R u16 Z2453 16),Z3765⟩,⟨Z386,Z1447,(R u127 Z2841 127),Z3924⟩,⟨Z645,(R (R Z1795 u97 97) u100 100),(R u63 Z3127 63),Z4053⟩,⟨Z922,(R u34 Z2125 34),Z3337,Z922⟩⟩,⟨⟨(R u65 Z129 65),Z1251,Z2619,Z3828⟩,⟨(R u65 Z447 65),(R Z1497 u95 95),Z2883,Z3949⟩,⟨Z665,(R u34 Z1906 34),(R u127 Z3165 127),Z4075⟩,⟨(R u18 Z981 18),(R u107 Z2259 107),Z3521,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1345,Z2700,Z3874⟩,⟨Z544,Z1536,(R (R (R Z2960 u113 113) u122 122) u123 123),Z3972⟩,⟨(R u16 Z729 16),Z1991,(R u63 Z3234 63),Z4129⟩,⟨Z1069,(R Z2324 u111 111),Z3578,Z1069⟩⟩,⟨⟨Z319,Z1399,Z2767,Z3901⟩,⟨(R Z614 u80 80),Z1606,Z3075,Z4029⟩,⟨(R u16 Z785 16),Z2045,(R u63 Z3266 63),(R u114 Z4152 114)⟩,⟨Z1155,Z2371,Z3644,Z1155⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3784⟩,⟨(R Z403 u80 80),Z1471,(R u127 Z2849 127),Z3931⟩,⟨Z650,(R u34 Z1813 34),(R u63 Z3137 63),Z4059⟩,⟨Z935,(R u107 Z2211 107),Z3462,Z935⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1274,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3833⟩,⟨Z486,Z1502,(R (R (R Z2907 u116 116) u118 118) u128 128),Z3955⟩,⟨Z702,Z1959,Z3197,Z4105⟩,⟨Z1027,Z2283,Z3538,Z1027⟩⟩,⟨⟨Z275,Z1363,Z2721,Z3879⟩,⟨(R u107 Z548 107),(R (R Z1551 u86 86) u90 90),Z2966,Z3977⟩,⟨(R (R Z772 u80 80) u111 111),(R Z2006 u111 111),(R u63 Z3239 63),(R u114 Z4134 114)⟩,⟨(R u18 Z1077 18),Z2329,Z3593,(R u18 Z1077 18)⟩⟩,⟨⟨Z331,Z1404,(R u63 Z2811 63),Z3908⟩,⟨Z621,Z1643,Z3089,Z4033⟩,⟨(R u16 Z789 16),(R (R Z2059 u100 100) u102 102),(R u63 Z3270 63),Z4156⟩,⟨(R Z1177 u95 95),(R (R Z2380 u102 102) u106 106),Z3684,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1229 u84 84) u86 86),Z2499,Z3799⟩,⟨(R u1 Z423 1),Z1480,Z2859,Z3937⟩,⟨Z654,Z1867,(R u127 Z3151 127),Z4063⟩,⟨Z961,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488,Z961⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1283 u81 81) u90 90),Z2652,Z3858⟩,⟨Z518,Z1507,Z2912,Z3959⟩,⟨Z716,Z1971,Z3201,Z4110⟩,⟨Z1039,Z2302,Z3543,Z1039⟩⟩,⟨⟨Z303,Z1369,(R (R Z2747 u113 113) u118 118),Z3883⟩,⟨Z555,(R u63 Z1562 63),Z2978,Z4017⟩,⟨(R (R Z776 u95 95) u111 111),Z2011,(R u63 Z3243 63),Z4138⟩,⟨Z1130,Z2337,Z3613,Z1130⟩⟩,⟨⟨Z341,Z1426,(R u63 Z2820 63),Z3914⟩,⟨Z630,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3094,Z4040⟩,⟨(R u16 Z793 16),Z2070,(R u63 Z3274 63),Z4160⟩,⟨Z1182,(R u63 Z2392 63),Z3735,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1239,Z2597,Z3806⟩,⟨(R u65 Z440 65),Z1492,Z2878,Z3943⟩,⟨Z659,Z1898,(R u127 Z3161 127),Z4070⟩,⟨(R (R Z967 u81 81) u84 84),Z2242,Z3496,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),Z2664,Z3862⟩,⟨Z539,Z1515,Z2934,Z3965⟩,⟨(R Z720 u80 80),Z1984,(R (R Z3227 u118 118) u128 128),Z4124⟩,⟨(R Z1048 u17 17),Z2312,Z3572,(R Z1048 u17 17)⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R Z2752 u113 113),Z3895⟩,⟨(R u16 Z572 16),(R u63 Z1569 63),(R u63 Z3029 63),Z4024⟩,⟨(R u16 Z781 16),Z2021,(R u63 Z3247 63),(R u114 Z4144 114)⟩,⟨Z1141,Z2345,Z3632,Z1141⟩⟩,⟨⟨Z345,(R (R Z1441 u84 84) u90 90),(R u63 Z2826 63),Z3918⟩,⟨Z634,(R (R Z1768 u33 33) u43 43),(R (R (R Z3123 u116 116) u122 122) u128 128),Z4045⟩,⟨(R u16 Z797 16),(R u107 Z2103 107),Z3328,Z4164⟩,⟨Z1189,Z2435,Z3756,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1198,Z2456,Z3771⟩,⟨Z389,Z1455,(R u127 Z2843 127),Z3925⟩,⟨Z646,(R u34 Z1800 34),(R u63 Z3128 63),Z4055⟩,⟨Z924,(R u107 Z2198 107),Z3339,Z924⟩⟩,⟨⟨(R u65 Z130 65),Z1254,Z2620,Z3829⟩,⟨(R u65 Z449 65),(R Z1499 u95 95),Z2884,Z3951⟩,⟨Z669,(R u34 Z1911 34),(R u127 Z3166 127),Z4077⟩,⟨(R u18 Z983 18),Z2268,Z3524,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1350,Z2707,Z3875⟩,⟨(R u107 Z545 107),Z1542,(R (R Z2961 u122 122) u123 123),(R u114 Z3974 114)⟩,⟨Z735,Z2000,(R u63 Z3235 63),Z4130⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2325 u111 111),Z3579,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z320,Z1400,Z2768,Z3902⟩,⟨(R Z616 u80 80),(R u16 Z1618 16),Z3080,Z4030⟩,⟨(R u16 Z786 16),Z2046,(R u63 Z3267 63),Z4153⟩,⟨Z1156,(R (R Z2376 u102 102) u106 106),Z3680,Z1156⟩⟩⟩,⟨⟨⟨Z88,Z1217,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3786⟩,⟨(R Z405 u80 80),Z1473,(R u127 Z2850 127),(R u114 Z3933 114)⟩,⟨Z651,Z1852,(R u63 Z3138 63),Z4060⟩,⟨Z936,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3464,Z936⟩⟩,⟨⟨Z194,Z1277,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3835⟩,⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z1503,(R (R Z2909 u118 118) u128 128),Z3956⟩,⟨Z703,Z1962,Z3198,(R u114 Z4107 114)⟩,⟨Z1032,Z2297,Z3539,Z1032⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z1364,Z2722,Z3880⟩,⟨Z550,(R (R Z1552 u86 86) u90 90),Z2968,Z3978⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z2008 u111 111),(R u63 Z3240 63),Z4135⟩,⟨(R u18 Z1081 18),Z2332,Z3594,(R u18 Z1081 18)⟩⟩,⟨⟨Z334,Z1407,(R u63 Z2814 63),Z3909⟩,⟨Z622,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3091,Z4034⟩,⟨(R u16 Z790 16),(R (R Z2060 u100 100) u102 102),(R u63 Z3271 63),Z4157⟩,⟨(R Z1179 u95 95),(R (R Z2381 u102 102) u106 106),Z3686,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1231 u84 84) u86 86),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨(R u1 Z426 1),Z1481,Z2870,Z3938⟩,⟨Z656,Z1872,(R u127 Z3152 127),Z4064⟩,⟨Z963,Z2223,Z3489,Z963⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1285 u81 81) u90 90),Z2653,Z3859⟩,⟨Z520,Z1508,Z2922,Z3960⟩,⟨Z717,Z1979,Z3213,Z4111⟩,⟨Z1043,Z2307,Z3553,Z1043⟩⟩,⟨⟨Z308,Z1370,(R (R Z2748 u113 113) u118 118),Z3884⟩,⟨(R u107 Z556 107),(R u63 Z1563 63),(R u63 Z3019 63),Z4018⟩,⟨(R u16 Z778 16),Z2016,(R u63 Z3244 63),Z4139⟩,⟨Z1132,Z2339,Z3614,Z1132⟩⟩,⟨⟨Z342,Z1427,(R u63 Z2821 63),Z3915⟩,⟨Z631,Z1746,Z3096,Z4041⟩,⟨(R u16 Z794 16),Z2083,Z3317,Z4161⟩,⟨Z1184,(R u63 Z2396 63),Z3738,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1242,Z2609,Z3823⟩,⟨(R u65 Z441 65),(R Z1494 u95 95),Z2879,Z3944⟩,⟨Z660,(R (R Z1900 u97 97) u102 102),(R u127 Z3162 127),(R u114 Z4072 114)⟩,⟨(R u18 Z971 18),Z2243,Z3500,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),Z2665,Z3866⟩,⟨Z541,Z1516,Z2935,Z3966⟩,⟨(R Z721 u80 80),Z1985,(R (R (R Z3229 u118 118) u122 122) u128 128),(R u114 Z4126 114)⟩,⟨Z1063,Z2319,Z3574,Z1063⟩⟩,⟨⟨Z316,(R (R Z1393 u95 95) u123 123),Z2755,Z3896⟩,⟨Z599,(R u63 Z1571 63),(R u63 Z3031 63),Z4025⟩,⟨(R u16 Z782 16),Z2025,(R u127 Z3254 127),(R u114 Z4146 114)⟩,⟨Z1151,Z2358,Z3633,Z1151⟩⟩,⟨⟨Z346,(R (R Z1442 u84 84) u90 90),(R u127 Z2834 127),Z3919⟩,⟨Z637,(R u107 Z1789 107),Z3124,Z4046⟩,⟨(R u18 Z891 18),(R u107 Z2106 107),Z3331,Z4165⟩,⟨Z1190,Z2446,Z3758,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,Z2472,Z3773⟩,⟨Z395,Z1469,(R u127 Z2846 127),Z3928⟩,⟨Z647,(R u34 Z1801 34),(R u63 Z3135 63),Z4056⟩,⟨Z926,(R u107 Z2200 107),Z3341,Z926⟩⟩,⟨⟨Z172,(R Z1259 u17 17),Z2639,Z3830⟩,⟨(R u65 Z450 65),Z1500,Z2895,Z3952⟩,⟨Z670,(R u34 Z1917 34),Z3175,Z4078⟩,⟨Z1023,(R (R Z2275 u100 100) u106 106),Z3525,Z1023⟩⟩,⟨⟨(R u65 Z238 65),Z1355,Z2710,Z3876⟩,⟨Z546,(R (R Z1547 u86 86) u90 90),(R (R (R Z2962 u113 113) u122 122) u123 123),Z3975⟩,⟨Z750,Z2003,(R u63 Z3236 63),Z4131⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2326 u111 111),Z3589,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z328,Z1401,Z2806,Z3903⟩,⟨(R Z617 u80 80),(R u16 Z1623 16),Z3085,Z4031⟩,⟨(R u16 Z787 16),Z2047,(R u63 Z3268 63),Z4154⟩,⟨Z1161,(R (R Z2377 u102 102) u106 106),Z3682,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3787⟩,⟨(R u1 Z420 1),Z1478,(R u127 Z2852 127),Z3935⟩,⟨Z652,Z1854,(R u63 Z3139 63),Z4061⟩,⟨(R Z941 u17 17),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3465,(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),Z1280,(R (R Z2645 u116 116) u123 123),Z3837⟩,⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z1504,(R (R Z2910 u116 116) u128 128),Z3957⟩,⟨Z704,Z1965,Z3199,Z4108⟩,⟨Z1037,Z2299,Z3540,Z1037⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z1366,Z2724,Z3881⟩,⟨(R u107 Z551 107),(R u63 Z1557 63),Z2972,Z3979⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z2009 u111 111),(R u63 Z3241 63),Z4136⟩,⟨(R u18 Z1087 18),Z2333,Z3595,(R u18 Z1087 18)⟩⟩,⟨⟨Z335,Z1412,(R u63 Z2815 63),(R u114 Z3911 114)⟩,⟨Z624,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3092,Z4035⟩,⟨(R u16 Z791 16),(R (R Z2063 u100 100) u102 102),(R u63 Z3272 63),Z4158⟩,⟨(R Z1180 u95 95),(R u63 Z2385 63),Z3697,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨(R u65 Z434 65),Z1483,Z2875,Z3939⟩,⟨Z657,Z1893,(R u127 Z3153 127),Z4067⟩,⟨(R (R Z964 u81 81) u84 84),Z2235,Z3491,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1286 u81 81) u90 90),Z2655,Z3860⟩,⟨Z524,Z1509,Z2932,Z3963⟩,⟨(R Z718 u80 80),Z1982,(R (R (R Z3224 u118 118) u122 122) u128 128),Z4112⟩,⟨(R Z1044 u17 17),Z2309,Z3559,(R Z1044 u17 17)⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),(R (R Z2749 u113 113) u118 118),Z3885⟩,⟨(R u107 Z557 107),(R u63 Z1566 63),(R u63 Z3023 63),Z4019⟩,⟨(R u16 Z779 16),Z2019,(R u63 Z3245 63),Z4140⟩,⟨Z1135,Z2341,Z3619,Z1135⟩⟩,⟨⟨Z343,Z1430,(R u63 Z2823 63),Z3916⟩,⟨Z632,Z1752,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u114 Z4043 114)⟩,⟨(R u16 Z795 16),(R (R Z2088 u33 33) u43 43),Z3318,Z4162⟩,⟨Z1186,(R u63 Z2398 63),Z3739,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2615,Z3826⟩,⟨(R u65 Z443 65),(R Z1495 u95 95),Z2880,Z3945⟩,⟨Z663,(R (R Z1901 u97 97) u102 102),(R u127 Z3163 127),Z4073⟩,⟨(R u18 Z972 18),(R u107 Z2255 107),Z3505,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R Z2671 u50 50),Z3868⟩,⟨(R u107 Z542 107),Z1529,Z2938,Z3969⟩,⟨(R Z723 u80 80),Z1988,(R u63 Z3232 63),Z4127⟩,⟨Z1064,Z2321,Z3575,Z1064⟩⟩,⟨⟨Z317,Z1394,Z2757,Z3897⟩,⟨(R Z612 u80 80),(R u63 Z1572 63),(R u63 Z3036 63),(R u114 Z4027 114)⟩,⟨(R u16 Z783 16),Z2028,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u114 Z4148 114)⟩,⟨Z1153,Z2359,Z3639,Z1153⟩⟩,⟨⟨Z349,(R (R Z1444 u84 84) u90 90),(R u127 Z2837 127),Z3922⟩,⟨Z638,(R u107 Z1790 107),(R u63 Z3125 63),Z4048⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2109,Z3333,Z4166⟩,⟨Z1191,(R u16 Z2448 16),Z3762,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
