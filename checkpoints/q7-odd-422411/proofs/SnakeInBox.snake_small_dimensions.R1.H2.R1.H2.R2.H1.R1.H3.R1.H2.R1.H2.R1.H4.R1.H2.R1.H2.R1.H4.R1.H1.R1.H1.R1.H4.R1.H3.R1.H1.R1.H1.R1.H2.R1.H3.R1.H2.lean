import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2538691 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686315) (lf 132506252353681) (lf 3309861)) (node (lf 113811198828687) (lf 1089971177462849682) (lf 120410617757850) (lf 3285391)) (node (lf 32437673631771) (lf 103366643826858) (lf 1117024664621220008) (lf 131951999451166)) (node (lf 15101075613) (lf 5436416009) (lf 1892535) (lf 15101075613))) (node (node (lf 11208302727) (lf 97318524510351) (lf 5704933397) (lf 3326265)) (node (lf 10403094675) (lf 12685058197) (lf 123709890977949) (lf 3391869)) (node (lf 120407060603019) (lf 68723570745373) (lf 1974385) (lf 123157516910646)) (node (lf 1368103) (lf 119860593524939) (lf 68727329235005) (lf 1368103))) (node (node (lf 5033385995) (lf 106114751783081) (lf 188022394503190) (lf 3227973)) (node (lf 30238650343447) (lf 1515577) (lf 193520556802136) (lf 85772107743256)) (node (lf 51129237069845) (lf 139100905971869) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 1035927981531652230) (lf 5436465223) (lf 3219847) (lf 1035927981531652230))) (node (node (lf 43432789811215) (lf 1466419) (lf 136903761928345) (lf 3440987)) (node (lf 100615985488007) (lf 106115288703129) (lf 15638257863) (lf 113260167282716)) (node (lf 10671546511) (lf 1679561) (lf 139104664576181) (lf 138553095848026)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 3424537) (lf 8560118009301034123400)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 7718264915) (lf 3162411)) (node (lf 1187857) (lf 7852171315) (lf 68725987057755) (lf 3309941)) (node (lf 50031738724379) (lf 102816283967642) (lf 139104396091565) (lf 113261375242286)) (node (lf 15101075601) (lf 15638012103) (lf 1693419988130267192) (lf 15101075601))) (node (node (lf 13355835527) (lf 96768768688294) (lf 14564368595) (lf 3506491)) (node (lf 14161207443) (lf 1499191) (lf 121510733389981) (lf 3383707)) (node (lf 102815008776331) (lf 106115557187741) (lf 7584161841) (lf 138550679928886)) (node (lf 56628540137479) (lf 5436448781) (lf 1711436585126035516) (lf 56628540137479))) (node (node (lf 13624270987) (lf 132503030849681) (lf 6510288969) (lf 3162439)) (node (lf 2080563219) (lf 66524816023607) (lf 15101305041) (lf 105563317338136)) (node (lf 10478164998020038606860) (lf 1581121) (lf 16443662547) (lf 119860592590926)) (node (lf 7046766631) (lf 5302181903) (lf 3293443) (lf 7046766631))) (node (node (lf 113809185431691) (lf 32439284424723) (lf 1794139) (lf 3375457)) (node (lf 819742003801809030) (lf 136902151184553) (lf 1044962122311188646) (lf 1277980)) (node (lf 10671595665) (lf 1630279) (lf 136905641074869) (lf 133055940280416)) (node (lf 1342097980676988938) (lf 132505178595533) (lf 3391773) (lf 1342097980676988938)))) (node (node (node (lf 2617319431) (lf 3288719403) (lf 120410819158163) (lf 3359031)) (node (lf 1543675923) (lf 4094074901) (lf 53332555767837) (lf 3408249)) (node (lf 50031738740763) (lf 35738222026781) (lf 131957301805228) (lf 1425454)) (node (lf 1008911880251736208) (lf 14027399305) (lf 16712114393) (lf 1008911880251736208))) (node (node (lf 40133852274697) (lf 1450033) (lf 14832836821) (lf 3375425)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 139103322218653) (lf 100065222246416)) (node (lf 120409073868939) (lf 103916399599773) (lf 132507057660081) (lf 123157785346106)) (node (lf 127005338443943) (lf 14832738507) (lf 139104127525053) (lf 127005338443943))) (node (node (lf 15944059559947) (lf 132504104607913) (lf 8120901657) (lf 3277139)) (node (lf 3691175943) (lf 66524816023593) (lf 1884387) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 175926223011888) (lf 1099011914909499570) (lf 131955220676686)) (node (lf 7046766601) (lf 113813078204559) (lf 3514795) (lf 7046766601))) (node (node (lf 113810124972175) (lf 11289920815357093109778) (lf 1558295504352788506) (lf 3514795)) (node (lf 10330573028832560988180) (lf 1414163272303001642) (lf 13282160193960348811304) (lf 100066161770526)) (node (lf 15100797081) (lf 113812943986823) (lf 1117027414004367540) (lf 131956831289446)) (node (lf 102266259734699) (lf 114912858284177) (lf 3359007) (lf 102266259734699)))) (node (node (node (lf 4764852231) (lf 3154468903) (lf 133055538421906) (lf 3522871)) (node (lf 5570224147) (lf 16443154611) (lf 105181121517887267174711324) (lf 3539321)) (node (lf 102815008792731) (lf 68723570860061) (lf 925743) (lf 102266795671606)) (node (lf 1417385) (lf 1663051) (lf 16711884985) (lf 1417385))) (node (node (lf 1138699) (lf 62126769446929) (lf 9003002018649834406036) (lf 3522881)) (node (lf 117110136283283) (lf 12416639143) (lf 9298167940976408625308) (lf 126453501706256)) (node (lf 8043618172539944263818) (lf 139101174472885) (lf 132506990543024) (lf 138550948364346)) (node (lf 127005338427527) (lf 15906513101) (lf 139104060407996) (lf 127005338427527))) (node (node (lf 1171471) (lf 8855234388183685070992) (lf 136903762026649) (lf 3490135)) (node (lf 87421443301511) (lf 101717107974297) (lf 7047274567) (lf 86871887822876)) (node (lf 157232243359758) (lf 12953559217) (lf 13724936101522781667380) (lf 126458467762266)) (node (lf 12416589993) (lf 114363102445710) (lf 3277077) (lf 12416589993))) (node (node (lf 113811198697611) (lf 102816619585683) (lf 120410684874907) (lf 3342691)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 136905372803273) (lf 119857371365406)) (node (lf 12953297049) (lf 126457260597382) (lf 2040039) (lf 2031736)) (node (lf 3288703019) (lf 132506252353741) (lf 3522847) (lf 3288703019))))) (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 8265082710607389065360) (lf 3326245)) (node (lf 6420178585566483398790) (lf 1089973376620322962) (lf 1810525) (lf 3359091)) (node (lf 50029859676187) (lf 103366643826842) (lf 1941613) (lf 136350046027806)) (node (lf 12953264273) (lf 7047028745) (lf 136355684073654) (lf 12953264273))) (node (node (lf 13355786375) (lf 97318524477583) (lf 7852499029) (lf 3359035)) (node (lf 14161191059) (lf 16443220149) (lf 139103053766869) (lf 3416479)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 7584194665) (lf 126456051843126)) (node (lf 30239724216359) (lf 113263389532298) (lf 1711436585663037532) (lf 30239724216359))) (node (node (lf 13624254603) (lf 97318524493969) (lf 188021991850006) (lf 3260741)) (node (lf 2080579607) (lf 35737953558581) (lf 193520556802128) (lf 86871619387416)) (node (lf 51131384569877) (lf 139100905906333) (lf 1666395641519816754) (lf 1572928)) (node (lf 1384489) (lf 5436465167) (lf 3227907) (lf 1384489))) (node (node (lf 43433863553039) (lf 32439284441139) (lf 1008925627771322520) (lf 3539291)) (node (lf 711652314142883974) (lf 136902151184565) (lf 15638257831) (lf 119857237147676)) (node (lf 87421577519247) (lf 1745097) (lf 134706483601589) (lf 126458870415456)) (node (lf 1400875) (lf 53331750363153) (lf 3490073) (lf 1400875)))) (node (node (node (lf 9799024774) (lf 15906349229) (lf 7718199315) (lf 3211569)) (node (lf 14026940559) (lf 4094107701) (lf 53332555816989) (lf 3342709)) (node (lf 32437673615379) (lf 1548349) (lf 132507057627309) (lf 119858445107246)) (node (lf 864778000343957648) (lf 13490512009) (lf 1693419988130136120) (lf 864778000343957648))) (node (node (lf 11208417415) (lf 96768768688270) (lf 14832804051) (lf 3522875)) (node (lf 12013756563) (lf 31339772698647) (lf 139103053766813) (lf 83572547584016)) (node (lf 120407194820747) (lf 139101174472891) (lf 7583965233) (lf 105565599039546)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 139104664527069) (lf 10847144907794660253702))) (node (node (lf 11476885643) (lf 106114751766673) (lf 8120967257) (lf 3342663)) (node (lf 30238650327047) (lf 66524279136297) (lf 15101272273) (lf 113259898847256)) (node (lf 10478164998020038557708) (lf 35738222010417) (lf 16443662515) (lf 123159127523406)) (node (lf 3825606697) (lf 114912858300615) (lf 3326211) (lf 3825606697))) (node (node (lf 96216999387271) (lf 63225878470707) (lf 1558296054712647754) (lf 3408225)) (node (lf 819742003734659206) (lf 136902151184537) (lf 1908841) (lf 131951865233436)) (node (lf 12953313437) (lf 6912860231) (lf 139104664330421) (lf 136354475212896)) (node (lf 102816082665643) (lf 114912858316945) (lf 3440925) (lf 102816082665643)))) (node (node (node (lf 4764803079) (lf 26941189316623) (lf 133605361344659) (lf 3408183)) (node (lf 1812111379) (lf 12416622771) (lf 68725987057741) (lf 3424633)) (node (lf 85232590957988797898440714) (lf 68723839311931) (lf 138554371571884) (lf 131953073193006)) (node (lf 1008911880251703440) (lf 15638143177) (lf 16712114361) (lf 1008911880251703440))) (node (node (lf 756688309946753158) (lf 35737416622097) (lf 16443449557) (lf 3408193)) (node (lf 1220629) (lf 1396146124410372118) (lf 139103053717661) (lf 113259361976336)) (node (lf 6862900449933387776138) (lf 139100906021037) (lf 132506789224625) (lf 126456320278586)) (node (lf 100616656707719) (lf 15906480331) (lf 139104597410012) (lf 100616656707719))) (node (node (lf 24740957921293) (lf 132503030800529) (lf 66526963769369) (lf 3359063)) (node (lf 84022336846697872777953286) (lf 66524816023577) (lf 16242229475) (lf 1245208)) (node (lf 1302559) (lf 175926222979120) (lf 2007157) (lf 136353267253326)) (node (lf 11879653543) (lf 114363102478534) (lf 3547567) (lf 11879653543))) (node (node (lf 113811198713999) (lf 102816619602099) (lf 121510733439179) (lf 3539297)) (node (lf 10330573028832560988168) (lf 1414163272303001626) (lf 136905372803303) (lf 102265185058846)) (node (lf 12953313425) (lf 127007083520135) (lf 1135041812513849524) (lf 136354877866086)) (node (lf 95669055742090) (lf 132506252353743) (lf 3408159) (lf 95669055742090)))) (node (node (node (lf 2617434119) (lf 3154468879) (lf 1744981) (lf 3178809)) (node (lf 3422773267) (lf 12685090997) (lf 123709890978005) (lf 3187075)) (node (lf 102814874558611) (lf 68723839311925) (lf 843855) (lf 105565330604086)) (node (lf 1482921) (lf 1486230763086635018) (lf 136905641238745) (lf 1482921))) (node (node (lf 1006739467) (lf 91882494582086001678942224) (lf 188022394601542) (lf 3547567)) (node (lf 954848893111279762) (lf 12282388647) (lf 1843297) (lf 1179664)) (node (lf 8043618171440365453450) (lf 106115557073053) (lf 132506722107568) (lf 113262583201856)) (node (lf 819750800968704134) (lf 15906611405) (lf 3162371) (lf 819750800968704134))) (node (node (lf 17043571204107) (lf 8855301943827497320592) (lf 136904298930377) (lf 3539287)) (node (lf 100615985504407) (lf 136901614297269) (lf 7047274535) (lf 100066027552796)) (node (lf 157232243326990) (lf 106115490054320) (lf 13724936103172250435636) (lf 1785946)) (node (lf 11879653513) (lf 113813011087502) (lf 3326229) (lf 11879653513))) (node (node (lf 96217938911367) (lf 133603213598867) (lf 120960977617098) (lf 3211625)) (node (lf 1269787) (lf 103916399583387) (lf 136905372803241) (lf 123155906297886)) (node (lf 15100780697) (lf 5436416071) (lf 2039991) (lf 2064508)) (node (lf 4094009387) (lf 132505178579089) (lf 3178789) (lf 4094009387))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 8855446076609772716176) (lf 3162407)) (node (lf 7600770206283894702214) (lf 1482805) (lf 53332555817045) (lf 3424627)) (node (lf 50029725442067) (lf 103366643761306) (lf 1639371844329504812) (lf 138549069316126)) (node (lf 15100747921) (lf 14027399367) (lf 2039929) (lf 15100747921))) (node (node (lf 10134610055) (lf 96218744414351) (lf 6241820693) (lf 3391803)) (node (lf 10403111059) (lf 16443154581) (lf 121510733455517) (lf 3441021)) (node (lf 102815008776339) (lf 106115557187765) (lf 7584194641) (lf 1490998)) (node (lf 30239724199943) (lf 119860459298954) (lf 1711436585663037500) (lf 30239724199943))) (node (node (lf 10403045515) (lf 132503030849705) (lf 1777753) (lf 3293509)) (node (lf 3691192343) (lf 35737953558569) (lf 193520556769360) (lf 100065759117336)) (node (lf 10478164980977407000588) (lf 9298010295745849426076) (lf 1666395641519685682) (lf 136352327729216)) (node (lf 3288670247) (lf 5302214727) (lf 3260675) (lf 3288670247))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 1117015867454554264) (lf 3244381)) (node (lf 819742003801809042) (lf 136901614280857) (lf 128108608413863) (lf 123155772080156)) (node (lf 87421510402190) (lf 1745101) (lf 139104933028053) (lf 1835104)) (node (lf 32438747504683) (lf 62128917192721) (lf 3522841) (lf 32438747504683)))) (node (node (node (lf 1105927) (lf 1433647) (lf 12470512453668838203410) (lf 3162419)) (node (lf 14027202705) (lf 3825639445) (lf 68725718605853) (lf 3252619)) (node (lf 32437673615371) (lf 35738222026805) (lf 139104127393965) (lf 123156980039726)) (node (lf 1008893188419813520) (lf 14564335817) (lf 1693419987324829752) (lf 1008893188419813520))) (node (node (lf 13355901063) (lf 96768768655502) (lf 16443416787) (lf 3277117)) (node (lf 14161240211) (lf 1396146674501828646) (lf 139103322218709) (lf 85771570872336)) (node (lf 120409073901723) (lf 103916399665309) (lf 132507057856721) (lf 113262180548666)) (node (lf 100617059377319) (lf 7315496973) (lf 139104664527037) (lf 100617059377319))) (node (node (lf 13624369291) (lf 132504104607917) (lf 6510288921) (lf 3342667)) (node (lf 2080563207) (lf 66524279136281) (lf 123709823844560) (lf 119856968712216)) (node (lf 14832345243) (lf 1441187618913452080) (lf 16309313715) (lf 126457662455886)) (node (lf 3288670217) (lf 114912858300559) (lf 3350935) (lf 3288670217))) (node (node (lf 113809185431687) (lf 63225610002451) (lf 1558296054712647706) (lf 3440993)) (node (lf 1253401) (lf 136901614182553) (lf 66528037642343) (lf 136349911810076)) (node (lf 15100797085) (lf 12027736546106405347334) (lf 1135043461982863572) (lf 138553498501216)) (node (lf 96218878664843) (lf 123709085573321) (lf 3490077) (lf 96218878664843)))) (node (node (node (lf 1543626759) (lf 3288719399) (lf 119860996235410) (lf 3424567)) (node (lf 3422724115) (lf 12685058227) (lf 53332555702301) (lf 3449251)) (node (lf 87421711769747) (lf 33539064504349) (lf 925799) (lf 133052584837166)) (node (lf 1008911880117485712) (lf 15638012041) (lf 16712016089) (lf 1008911880117485712))) (node (node (lf 900803498022609030) (lf 35737416605713) (lf 14564368533) (lf 3440961)) (node (lf 10182981059645284720658) (lf 101717107957927) (lf 139103053652125) (lf 119856431841296)) (node (lf 8043492070650799079562) (lf 139100906021021) (lf 132506990739664) (lf 1523770)) (node (lf 100617059360903) (lf 13758980237) (lf 139104597409980) (lf 100617059360903))) (node (node (lf 918828891648401546) (lf 132504104607889) (lf 136904298930389) (lf 3408215)) (node (lf 87421443301523) (lf 94300641436780481642561560) (lf 1982691) (lf 136349643374616)) (node (lf 1288046537603203086) (lf 106115557171377) (lf 68727597867123) (lf 138552290541646)) (node (lf 12416524455) (lf 936862535504150670) (lf 3383707) (lf 12416524455))) (node (node (lf 96217938911371) (lf 102816485367955) (lf 121510733439131) (lf 3162467)) (node (lf 12416393367) (lf 1414163272302936090) (lf 132506789404873) (lf 105563719991326)) (node (lf 15100797073) (lf 127007486173319) (lf 1135043461982617780) (lf 1966192)) (node (lf 102266125508746) (lf 123709085573265) (lf 3440927) (lf 102266125508746)))) (node (node (node (lf 4764917767) (lf 3154436111) (lf 6241820755) (lf 3211577)) (node (lf 5570256915) (lf 12416622741) (lf 123709890977997) (lf 3219847)) (node (lf 120407060603027) (lf 68723839311917) (lf 843823) (lf 113261912113206)) (node (lf 1482925) (lf 120410416455883) (lf 1121530463204868280) (lf 1482925))) (node (node (lf 1812062219) (lf 106114751783085) (lf 1540279456575832086) (lf 3178821)) (node (lf 1237015) (lf 12282290327) (lf 1585320401323098192) (lf 136349106503696)) (node (lf 8043618172539877081226) (lf 139101174472877) (lf 1990771) (lf 119859653066816)) (node (lf 1035923583082487942) (lf 1695823) (lf 3187075) (lf 1035923583082487942))) (node (node (lf 17043571204103) (lf 8855301943827497287824) (lf 123709622395033) (lf 3359067)) (node (lf 100615582834823) (lf 106115288719529) (lf 6913024071) (lf 102265050841116)) (node (lf 10671579287) (lf 630857) (lf 139104933028083) (lf 131956025983066)) (node (lf 15637815465) (lf 1712209) (lf 3211543) (lf 15637815465))) (node (node (lf 113810124955783) (lf 837769598330101906) (lf 120960977617050) (lf 3309929)) (node (lf 17044376608787) (lf 102816351084699) (lf 132506789159081) (lf 126454441230366)) (node (lf 12953297041) (lf 5973352521) (lf 1990887) (lf 136355548954736)) (node (lf 4094042157) (lf 132506252353737) (lf 3195173) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 1728595) (lf 3326247)) (node (lf 7600842263877932630150) (lf 3557187605) (lf 53332555817037) (lf 3539315)) (node (lf 50029725442059) (lf 846779546229620890) (lf 139104396091597) (lf 100067235512366)) (node (lf 15101075609) (lf 14564270279) (lf 1693419988130267224) (lf 15101075609))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 7852433429) (lf 3440955)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 139103053766861) (lf 3539325)) (node (lf 120407194820755) (lf 106115557187757) (lf 7584161873) (lf 136351656640566)) (node (lf 56628540203047) (lf 6241787981) (lf 1711436585662906428) (lf 56628540203047))) (node (node (lf 11476787339) (lf 132504104607919) (lf 6510288981) (lf 3342661)) (node (lf 30238650327059) (lf 35737953558553) (lf 15101305049) (lf 102264782405656)) (node (lf 10478164998020038606868) (lf 9298023808193998979228) (lf 1666395090623021106) (lf 138551351017536)) (node (lf 3825541159) (lf 5302214671) (lf 3285391) (lf 3825541159))) (node (node (lf 43433863667727) (lf 63225878454323) (lf 1117015867454455960) (lf 3318163)) (node (lf 819738705199775878) (lf 106115288604825) (lf 15503777959) (lf 126454307012636)) (node (lf 10671595673) (lf 14228750536) (lf 139104933028021) (lf 131956428636256)) (node (lf 32438747488267) (lf 123709085573325) (lf 3244315) (lf 32438747488267)))) (node (node (node (lf 1006706695) (lf 26941189349415) (lf 133605361361107) (lf 3309875)) (node (lf 1204243) (lf 7852204085) (lf 68725987057749) (lf 3375481)) (node (lf 50029859659787) (lf 35738222026797) (lf 138554573168844) (lf 126455514972206)) (node (lf 1008911880251736216) (lf 15638077641) (lf 16712114409) (lf 1008911880251736216))) (node (node (lf 13356032135) (lf 96218677297294) (lf 14295916693) (lf 3350935)) (node (lf 14161436819) (lf 1396146674501828630) (lf 139103322218701) (lf 86871082516496)) (node (lf 120409073868947) (lf 139100906021045) (lf 132507057856689) (lf 119859250413626)) (node (lf 96218610196615) (lf 14027432139) (lf 139104664395965) (lf 96218610196615))) (node (node (lf 13624500363) (lf 106114751733905) (lf 8120901705) (lf 3162451)) (node (lf 3691241495) (lf 66524816023605) (lf 23757373539) (lf 123155503644696)) (node (lf 14832607389) (lf 175926223011896) (lf 16309182643) (lf 1687630)) (node (lf 7046832169) (lf 114912858267791) (lf 3449251) (lf 7046832169))) (node (node (lf 96217938927759) (lf 11289920813158069854226) (lf 1558296054712582170) (lf 3490145)) (node (lf 48932092846103) (lf 9150418326558640242840) (lf 66527500755017) (lf 138548935098396)) (node (lf 12953313433) (lf 127007486189767) (lf 1135043461982863540) (lf 1884262)) (node (lf 102816082649227) (lf 132505178595529) (lf 3522845) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 3288719375) (lf 133055135768722) (lf 3506487)) (node (lf 1812127763) (lf 12148170901) (lf 68725987057693) (lf 3506553)) (node (lf 87421711769739) (lf 33539064438813) (lf 925775) (lf 136351119769646)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 16712016057) (lf 160532187676712))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 16443482325) (lf 3506497)) (node (lf 10182981059645553156114) (lf 12416639155) (lf 8265136760400524181660) (lf 123154966773776)) (node (lf 8043618172539944263826) (lf 106115557138589) (lf 132506990739632) (lf 136351925076026)) (node (lf 127005875364007) (lf 14832771277) (lf 139104597278908) (lf 127005875364007))) (node (node (lf 918828892453707914) (lf 7084346957107568115856) (lf 123709622493337) (lf 3424599)) (node (lf 100615582834835) (lf 106115288719541) (lf 1892455) (lf 138548666662936)) (node (lf 157232243359766) (lf 12953559225) (lf 66528306159701) (lf 123159932829786)) (node (lf 15637749927) (lf 114363102478478) (lf 3178773) (lf 15637749927))) (node (node (lf 113810124955787) (lf 133603213615283) (lf 121510733373595) (lf 3228003)) (node (lf 14564139161) (lf 1414162721943142426) (lf 132506789404841) (lf 113260301500446)) (node (lf 15101075615) (lf 113263121064070) (lf 2040051) (lf 1982578)) (node (lf 1417261) (lf 132505178595473) (lf 3490079) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 97318524510375) (lf 7852433491) (lf 3309881)) (node (lf 5570453523) (lf 16443187381) (lf 139103322218715) (lf 3375485)) (node (lf 102814874558603) (lf 68723839311901) (lf 647215) (lf 119858981978166)) (node (lf 12081004712) (lf 120410416439435) (lf 2072701) (lf 12081004712))) (node (node (lf 2885902347) (lf 132503030849709) (lf 188022394601494) (lf 3195205)) (node (lf 17044108140563) (lf 828762948696850582) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 1286173) (lf 139101174472861) (lf 64329148424243) (lf 123158187999296)) (node (lf 1035927981128999046) (lf 5436465227) (lf 3195139) (lf 1035927981128999046))) (node (node (lf 25840603766799) (lf 8855301943827363070096) (lf 136904298930329) (lf 3391835)) (node (lf 100615985488019) (lf 106115288719513) (lf 6913024039) (lf 105563585773596)) (node (lf 10671579279) (lf 178126521466952) (lf 139104664576213) (lf 136354072559706)) (node (lf 15637881001) (lf 53331750412305) (lf 3375385) (lf 15637881001))) (node (node (lf 113811198697607) (lf 1089973376620331187) (lf 120960977551514) (lf 3244397)) (node (lf 17044376608779) (lf 846779546229620890) (lf 1117020816129196200) (lf 1294366)) (node (lf 15100780689) (lf 7047094345) (lf 1990839) (lf 138555109113976)) (node (lf 7315267629) (lf 132505178546321) (lf 3260709) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3628a85170e99 0xf5a3c0c38d06cd 0xe141eb478387ba 0x1464387478587b6) (w 0x147438947878ee2 0x17c2389c7870a2a 0x1e2631887878d52 0x18da31cc5d30c71)) (q (w 0x1e2e2fb83530ba2 0x18d43c6c6950d25 0x1e461a985890f1f 0x1a4c3c9c6950cd9) (w 0x1e562c584c50d27 0x19a23cbc4ed0b0d 0x1aa434747998f0e 0x1e7635486688f37))) (q (q (w 0x19a4311c6a90c45 0x1c041f286ae8f3f 0x1e6e3cd86108f43 0x1e023d1c38f0a01) (w 0xd9a3d2c3d9075e 0x17e21f5c3eb07e2 0xda41ec43f18ba6 0x1e9e1f284c48bf3)) (q (w 0xf6a3d4c11102b1 0x112c26247a58f4a 0x1eb613d800a8f57 0x17ec306c69b0c19) (w 0xab2137c19704de 0x139427f47af8592 0x3040ad47b18712 0x80c10285b48f67)))) (q (q (q (w 0x1ede31186308f6b 0x17fe2e385ff032d 0x7a62de860903d1 0x171e2e3864306bd) (w 0x2a304c2e1033d 0xc1413c864383de 0x1a8c33547b98606 0xcd418147bb8d42)) (q (w 0x1efe2ea869e8f7b 0x18dc337c6710cdd 0x67a3e1c4c30f83 0x173c30a47c58672) (w 0x17c63df85f08b9f 0x18ca30ac7990985 0xd443dfc6a10d46 0x46c08f800a8f8f))) (q (q (w 0x1976354865c8f93 0x1a8c31247cb8cd2 0x1a7a3e6c5f30c4b 0x1f0c1a847cf8cba) (w 0x1f4608b800a8f87 0x7a60cb81e90bf5 0xd9a3e9c5cd0c8d 0xd9a3eac49d07da)) (q (w 0x18223ebc4af095a 0xe7423f42e785ce 0x1dc0054609894e 0x4e400481368fb3) (w 0x4e61f38366826f 0x162a3edc6a90c21 0x1f6c31847dd8f1e 0x1f862e886168fbf))))) (q (q (q (q (w 0x195a3f1c5f70562 0x1f9e2fa87e58d2a 0x1aa432947e98882 0x17d23f5c68f0ca7) (w 0x29407547ed8b9e 0x1fc625383668fdf 0x1fce390844b0e4d 0x1a823fac6530cd1)) (q (w 0x17442fb46a18d46 0x1cfc164876a8ba3 0x1a742fe45f78e42 0x67a30ec1970c3a) (w 0x20411547f7847a 0x1fee31e835e8ff3 0x1ff628c851d09e1 0x17360cb85cd0c05))) (q (q (w 0x180e09481250015 0x1fda3ffc0a908f9 0x80418047f78482 0x67a400c32706b6) (w 0x17f40cb4803864a 0x187416a45c18b82 0x187619583028bfb 0x1c32402c7c106a1)) (q (w 0xec41d148078c86 0x202e03a81649013 0x180c0b2480d8252 0x20460408164901f) (w 0x184a409c24706b5 0xacc17988158c4a 0x20661cf800a902f 0x2a40dc2750015)))) (q (q (q (w 0x1a8c32f481d84f2 0x1ec232ac655103f 0x8b41ec87b183ae 0xf4c02480829043) (w 0x1fa40ad408387b2 0x20961cf847a9047 0x13c413c1b7045d 0x1e41ec83d706f2)) (q (w 0xc4c18886ee9053 0x1ba418f877a9057 0x20be3c5815a905b 0x20c637281030ead) (w 0x13fa419c1ef0455 0x20d629c8537071e 0x8b241bc5150ee9 0x1b9a41cc1ad0482))) (q (q (w 0x20ee39986fd0202 0x20f61c683930a75 0x14663ba85190e21 0x1d5a38bc44b0e2d) (w 0x20fe372876d091a 0xbba420c37507b1 0xd4a421c199033a 0xf2c29a48458466)) (q (w 0xc1405582808797 0x1a5434248478602 0xe92424c6270d0b 0x21361ed884b875e) (w 0x144a354c6a90d05 0x213e29d85370772 0xee4428c4ff0a75 0x214e41a851306c2)))))) (q (q (q (q (q (w 0x202623e88090901 0x1f623dfc7bf069d 0x1a3c2c647d980fa 0xa4c14d830290ab) (w 0x2166350869090af 0x8bc0f581d9033d 0x80c0f9485b845a 0x180c42ec3030612)) (q (w 0x16ea42fc07700fa 0xc2fd88618d36 0x155c2c54863832e 0x2196229858a8aaf) (w 0x1c42433c5550e05 0x1a0c2a148698102 0x9e442f45d58baa 0x5bc16686ce8d07))) (q (q (w 0x217e154876b0bee 0x1de4435c2c90e85 0x219e433870490db 0x16ee2de85bb0005) (w 0x2a2dec38506f1 0xf62437c0e101be 0x1ffc0b24871805a 0x15542a247ff824e)) (q (w 0xac43cd858c90e7 0xf6c2de83d68f37 0x8b410081f48b7b 0xb2436a4875845e) (w 0x1edc17a4877858e 0x9441a2835a90f3 0x11f21a2c1990336 0xfbc1b3487b825a)))) (q (q (q (w 0x174e2e9862a90fb 0xd4a315c2cd10c9 0x1a4c2c648658592 0x6840f1822e90ff) (w 0x154c18585b69103 0x221616486f49107 0x134e2bf858109a5 0x11ec3f8c4a30fe1)) (q (w 0x2226016800a910f 0x8aa445c12f08f9 0x8aa446c203040e 0xac0df488f83a6) (w 0x2246115822f03a6 0x21d4449c04b045d 0x16cc1518570912b 0x9ac17948978b72))) (q (q (w 0x226e11587109133 0xd6a44ec42d082d 0xfbc1ec42dd85ba 0x22862988510913f) (w 0x228e06c80d50015 0x14ea452c4f50a69 0x10dc2dc48a78462 0x18f434d864e9153)) (q (w 0x1f5624d87d48c9f 0x2a455c3f30999 0x13ac27448ad80f6 0x22c619585b6915f) (w 0x22ce1c5838903c1 0x59245ac2cd0e89 0x59245bc07d0056 0x12741b348b988f2))))) (q (q (q (q (w 0x22f621883669177 0x97a45fc08107ad 0x77427f48c1833a 0xd9a461c5350a72) (w 0xe1c1b3445b88b6 0x22ee24d88ba918b 0x1442463c4510b15 0x23262d985b70416)) (q (w 0x96e12e819904b5 0xf6a09cc3ed0271 0xfcc1e9425d8102 0xc430863c9197) (w 0x9a4431463d86be 0xa8c2ba426384c6 0xff41b342698b5e 0x15d6193830487fb))) (q (q (w 0x1302430c8b306f1 0x127c2db4805900a 0x1c1c02f86b09167 0x23363cc84c08e0f) (w 0xec423e48cf82ae 0x30c0ab48d18902 0x235635185f291a7 0xe8a46bc20b0b65)) (q (w 0x236623e847b009a 0x236e15787ed02b5 0xd3a46ec31f069d 0xeec28947dd8fba) (w 0x2386096830291bf 0x14ea471c2510a6d 0x1fd426248e589e6 0x55a474c44111cf)))) (q (q (q (w 0x235432f48eb8222 0x117422b83668cbf 0x8c4275853a88af 0xd4c46ac58d08bb) (w 0x115422d48ed85a6 0xfe61fc83fc88ab 0x14ec29a820911bd 0xa64151830087fb)) (q (w 0x237e3cc84c488b7 0x1fa2477c10102ad 0x23c646980c3089a 0xf5a447c88f045d) (w 0x1302479c04d008a 0x19323e5c46d0f96 0xc1cd85cb0c5e 0x19363f086588737))) (q (q (w 0x13023f0c7ed055d 0x56a32bc6570f26 0x1fb621f87938fce 0x55a47ac8df02ad) (w 0xd7a3f4c0cf0fd2 0x1e7430846478c8e 0x196633886588c23 0x23723cec17101cd)) (q (w 0x186246ec6730c72 0xa41e946198c76 0x23e61f988f787ae 0x23ee1e988f706f1) (w 0x1e66261879902b1 0x1a2247ec0cf02ad 0xd7c2ac86450cce 0x1906320835e8ab3))))))) (q (q (q (q (q (q (w 0xd7a344c02707b1 0x1f4c30346458c8a 0x193c1af460786be 0x1f4e09884808c9f) (w 0x16ca47fc0cf055d 0x237426049018946 0x157c25685b291bb 0x241619483029207)) (q (w 0x14d2483c3dd0989 0x10dc134490989e6 0x17262e4800284d3 0xa2e5c5cb0005) (w 0x170c00145bf8b7e 0xe2e280028b87 0x65a2e2c5fb032d 0x18fc1af41978c02))) (q (q (w 0x17a635185e886bf 0x178a2f0c6950bc1 0x19c42f645e38ce2 0x179631d85e48bdb) (w 0x19d22f7c63b0bdd 0x1a6c32445fb8d36 0x181634d86048c03 0xd7a2dfc69d0b7d)) (q (w 0x1a3433b435f8d3a 0x170e34685c28c77 0xa31fc68d0c81 0x199c2e440038d02) (w 0x190633386448b93 0x18822edc62f0bb5 0x18bc2e546218c5e 0xee61dc88a08b97)))) (q (q (q (w 0x1a0a317c0051051 0xa9c0cf46458102 0x8240cc88508c93 0xc441a746678a26) (w 0x19d602581f28ce3 0x10fa307c5c90c1d 0x23ea33bc58b0fd6 0x1e342c64681873a)) (q (w 0x1a3608188fc8d07 0xe9234ac5071185 0x1a6e1ec83d30092 0x14d429d82090a25) (w 0x1a8e18e85cc8d3b 0x4242d487cf08dd 0x16a2414c319091a 0x11c0f945f18be2))) (q (q (w 0x2286318835090a3 0x242e1a9878f0b19 0x14e429a823109d6 0x243e003813a921b) (w 0x19da488c32b0b71 0xba40cf4677818a 0xde41ec42e985c6 0xe94489c049000a)) (q (w 0x1f6248bc8fb122b 0x10b42db491981be 0xc7c3e385a69237 0x16da3e3c555091a) (w 0x31421f491d866a 0x2486013800a923f 0x67a33bc2cd0ced 0x30c3f6492384a2))))) (q (q (q (q (w 0x220c2c5492588a2 0x194c31c868f069e 0x19ec27848838cb6 0x17e2493c5c10cf7) (w 0x18c447645f980b2 0x24a62fa87870f1a 0x16ca464c5651191 0x1234236492b8aca)) (q (w 0x12d41b3492d8206 0xd7c33d44b58966 0x19ee267854286bf 0x24be1c483850a69) (w 0x24c629c838f0a6d 0x1a72499c2550a75 0x103249ac36109ea 0x26621d84410132))) (q (q (w 0x126249bc0a90015 0x130224cc63f0cca 0xc1231fc5a70f76 0xc4440246658656) (w 0xc1414a82809273 0x18540ab493b8612 0x24fe0ea819e927b 0x105a4a0c11f0609)) (q (w 0x10ea4a1c47f015a 0x80433a494586d6 0x25261d1847e928f 0x236420b8009015a) (w 0x12a425283669297 0x130c3dd85a8894b 0x16ca254c4970632 0x13e41b347bb8a0e)))) (q (q (q (w 0x118422c8366929b 0x10c41db878088b3 0x250e4a1847a8f03 0x11f24a7c313069d) (w 0xc4c1a84951823a 0x255619785b692a7 0xa8c2b949578ace 0x15ce1a185b88547)) (q (w 0x14ea4acc567033d 0x10244a2495b87ba 0x1efe3df85a6928b 0x11ea4aec0c102ad) (w 0xd9a4afc3bb0766 0x14242da4961876e 0x2596193835a92c7 0x259e1e9838711f5))) (q (q (w 0x250a4b4c7810b65 0xd741b64943873a 0x25c2e5839b0c96 0x11ac236801d0082) (w 0x182a020c43f0876 0x247a04bc23b0b82 0x23241b3423b889a 0x1fc4495836686bb)) (q (w 0x182e05383028b83 0x15542c385230b45 0x10620480409193 0x232248fc04707ad) (w 0x19ac33686a10f1a 0x14a41a944bd897a 0x15542d345298b1a 0x1a4e34984c09193)))))) (q (q (q (q (q (w 0x12da495c33d0f89 0x21642c3496b86c6 0x12f429285270b46 0x14fc15744bd8aaa) (w 0x25b6067815a8a4b 0x14d245ec3b11179 0xfa443e496f8766 0xfbc27c869c90fb)) (q (w 0x33c475497186ce 0x199e1d9866692e7 0x230a4b7c96f0d39 0x9ec18446678cce) (w 0x194c32e804092eb 0x11f2020c4c10cd2 0x104c4a849778822 0xd94283889692a3))) (q (q (w 0x25ee0e981ba92f3 0x10fa4bec3650a21 0x102421d497f8812 0xd841c3869a9303) (w 0x26162aa87dc9307 0x1fb24c3c7ad0605 0x110a4c4c0c30812 0x236a4c5c46b0caa)) (q (w 0x15842db498d8182 0x248e1268922931f 0x26461b383bb0a69 0x105a4c9c50905d1) (w 0x127c4554995815e 0x266610485b4932f 0x1524cdc4970c7d 0x8040f9499d876a)))) (q (q (q (w 0x26860158936933f 0x201246ec49711b9 0x1c9a4d1c31f092e 0xcb40cf49a585a6) (w 0x4342e549a78662 0x21e44a949a98216 0x122c49c48798626 0xc1414a83089357)) (q (w 0x26be18888a0935b 0x25ee013822312f5 0x8b24d8c4e30451 0x14cc11649b380d6) (w 0x26de11f822a936b 0x26e609380d502c9 0xf6a4dac4e31369 0x10a420a49bb80f2))) (q (q (w 0x223c0df822e937b 0x270614a85b6937f 0x11ee23f80ad08f5 0x11f2411c0c31045) (w 0xf624e1c4310852 0x1d41d149c58102 0x20224e3c1650102 0x15442c149c98152)) (q (w 0x21344e249cb89a2 0x11c432a843a909b 0x11941b184668cab 0x119e13d830288cb) (w 0xf5c1ec83b11189 0x13841c488fa918b 0x273e27381be939b 0x6fa4e8c02d01cd))))) (q (q (q (q (w 0x6c411449d383ae 0x200e193880293ab 0x275e18280ab0601 0x5624ecc2070a71) (w 0xdbc1b349db8206 0x277e3f8847c93bb 0xf4a4f0c31f0db1 0x8fc41a49e387de)) (q (w 0x29c00549e58332 0x11fc2158960814f 0x6640fa49618902 0x279e43a89bf037e) (w 0x67a425c84b07b1 0x7bc49d49e9840a 0x27b6123819493d7 0xf6c1eb838512c1))) (q (q (w 0x27c6135854493df 0x25924f9c26b0559 0x16bc15149f5849a 0x27de1a787428547) (w 0x27e63c685550b11 0x11fa4fdc4170901 0x27f63e984170856 0x27fe002800901cd)) (q (w 0x105a42cc8590b49 0xdc444f4a018856 0x1a741c483d8913f 0x246c4ef4a0387de) (w 0x210248dc3630946 0x14342dc49df80fa 0x28161d283da8a1b 0xe92503c36f0fad)))) (q (q (q (w 0x14f426a4a098762 0x28361c483789417 0x272a507c38706f1 0x13e429a49cb8afa) (w 0x18c03386ae9423 0x1bdc02f86b280c7 0x33c21f406380c6 0x1bdc08086e080cf)) (q (w 0x125c26046af8e5a 0x284e06788da8d67 0x248250ac44b0f95 0x24861158229008a) (w 0x10243e54a1783d6 0x7ac4eb8a169433 0x67a50bc1eb060a 0x275c4904a1b83d6))) (q (q (w 0x21642c44a1d860a 0x354092816490b3 0x8b40f688ac81ab 0x162a456c23f0452) (w 0x2040de46938d26 0x2bc2404a1f804e 0x288e14d83009443 0x28960ec81d50451)) (q (w 0x211a50ac4091429 0x10ac20a4a278666 0x22a645485709453 0x592515c50913c9) (w 0x22341824a2d80f6 0xbb40cf4a2f83d6 0x288e1498a229463 0x1bba2b7c8a90add)))))))) (q (q (q (q (q (q (q (w 0x1c42377c4890916 0xfe429d48a983d6 0x28d60a881949467 0x59251bc12d0609) (w 0x1d82043c0a7010e 0x1bbe37786e3092e 0x67a3b0c5550eed 0x15742da4a398402)) (q (w 0x28f61b5871c9477 0xba232bc65712fd 0xeec2884a3f83d6 0x8b2520c5b70b6a) (w 0x215c49f4a4383aa 0x29162be8776927f 0x1342377c6ef107d 0x2b42a8883f8afa))) (q (q (w 0x11d4514446788ce 0x6e41164a478aa2 0x292e0d789b29493 0x2936012802b0459) (w 0x914527c23f033d 0x1f5c3f884b694a3 0x294e21b84b5076e 0x14da52ac3650805)) (q (w 0x11c0fa4a5783b2 0x6645128a59845a 0xd6a512c1d903aa 0xfe449a4a5b8656) (w 0x294c2dc493586c6 0x13cc29b4a538b6a 0x297e33a885694bb 0x16ca530c3f90999)))) (q (q (q (w 0xffc1b34a638a5a 0x299e091847c94cb 0x1be2534c3410b6d 0x114433b4a6b8912) (w 0x29b6026813c8cef 0x262a537c3b10d35 0x1c5c386498b8812 0x1c9c22886c48e1b)) (q (w 0x112c22886ce8e2f 0x1b54226876a94e3 0x113436946d594e2 0xd6a539c76514e3) (w 0x8a253ac23d067a 0x8b2023c22d008e 0x280a53bc1dd03ae 0xe943c24a0386c2))) (q (q (w 0x13ec4274a7986c2 0x1e0445e83d294f7 0xff4255869a917b 0x56a53ec39306c2) (w 0x1b4c53fc6ff0186 0x20428c4a8180b2 0x19cc1f88a811507 0x1dba540c7650982)) (q (w 0x2a1e2bc8a858a3a 0x14ec1238a898e22 0xe4c22284831502 0x1e0445e84310f4a) (w 0x63a540c4c708ca 0x29fa0c7c19500e2 0x63c25589711506 0x2a04260867307e2))))) (q (q (q (q (w 0x1114369848308ca 0x10c43d280590eca 0x131c45e83610d36 0x146c3b7418f8f02) (w 0x20ca45ec5790f4b 0x6c40cf483380ea 0xc140f780a694ff 0x11f437740a78606)) (q (w 0x10c02b4a818906 0x2a0e2b5836680af 0x118a3e1c3110f85 0x27fc1d2836106ca) (w 0xee610483b89517 0x2672151c4370545 0xbc4e7499d8086 0x24062af8900939f))) (q (q (w 0x260a508c3ef1421 0x10c4462438d871a 0x260e0cc8a7a918b 0x3a2340c3610d01) (w 0x119a072c0e5000e 0x1e0446240e984f6 0x231600489ea88cf 0x1442426c0811099)) (q (w 0x60c07249eb840a 0x210c4b24a7b82e6 0x13423b83a4951b 0x2a3e1248a3288ef) (w 0x2862548c48308f9 0x243a549c48b0212 0x210c1ad490f800a 0xbc27289d2952b)))) (q (q (q (w 0xb5c19c835a89cb 0x1d541ef86be952f 0x1ab41ef86e08d7f 0x11c10281f48dc3) (w 0xb5c1ad47558452 0x279254dc19f1533 0x29641144a9d8b02 0x2a7e53c837894b3)) (q (w 0x1952550c04f0b79 0x2a8e1eb83690732 0x1bfa552c04b1241 0xd542da4aa780f6) (w 0x2aa603e889e86ab 0x592555c07f10e1 0x25fc3ab4aad81be 0xbe415f4aaf8ed2))) (q (q (w 0x2ace3aa85389563 0x2ad646583b30a25 0x1f3e49687cf0b4d 0x2ade1fb83f30319) (w 0xb7255cc11b0015 0x14242dc42dd84a2 0x14242b789629577 0xc861908196957b)) (q (w 0x259255fc273033d 0x17fc3164965847a 0xc1402681348bff 0x132c4b3462d93ae) (w 0x13b627685889583 0x28860978a210605 0x2b0e07f80fd0b95 0x34e2df85dd01a5)))))) (q (q (q (q (q (w 0xbfa2dfc2490455 0xbfa2eec32d04e6 0x16d2562c3290236 0x131c232456f8ade) (w 0x2b1e228897e88cb 0x29042b7897d0ae1 0x22ba4bec29f0ae3 0x47c2ee48af86d2)) (q (w 0x15c4104856e8bbb 0x2b2e00481f29593 0x14ea548c4071521 0x9044ea4acd956e) (w 0x2b460978920959f 0x1672569c36b0ded 0x1e6a151c2a3098e 0x1e6e1668451018a))) (q (q (w 0xc0a56ac26b055d 0x2044104ad7865e 0x235e46b85b69043 0x100a56cc1eb13ad) (w 0x2b6e29b853b0a0e 0x14e256ec25106b5 0x4043714adf94a6 0xa0c05d864895c3)) (q (w 0x28c0c788088177 0xa0e0938009054e 0x49c141818f010d 0x2ec0038009033e) (w 0x13c4fd40878862 0x28dc09681f30012 0xe1c25b818d010e 0x1d3a043c43106ce)))) (q (q (q (w 0xe1c0438a7d117a 0x11542db843106ce 0x16742bb857b08b2 0x16d428383b90a5e) (w 0x93412a8add1026 0x93456e895906b6 0x2ee495808786b6 0x7840e0808113cd)) (q (w 0x1c56d818d006a 0x4dc05840358012 0xfdc0b98a7b11b2 0xd9c21a8429006a) (w 0x167441e84cb08b2 0x9fc2d685070b62 0x15ec2bc85370a76 0xce419f832b0aee))) (q (q (w 0x2ec128808709f6 0x4de34285f4806b 0x2b6a0c7c1010dd1 0x238a0e0c59d08c2) (w 0x6340e0827f8b5a 0xcfc05d825109f6 0x11642ce41c1810e 0x14ec1f485370b5a)) (q (w 0x21c19f818d0382 0x70605d84fb04a2 0x1f40b289d107b5 0x16f2141c00b0276) (w 0xa0e141800500ee 0x1341e68a8b02c9 0x205a141c283074a 0x1b4c13581a7018a))))) (q (q (q (q (w 0x1cd43bb876f0e4a 0x7d407d89210e22 0x10a4141882508fa 0x15e42ce857b08c6) (w 0xfbc29b85ad0b62 0xcac185853b07d2 0x15dc01a833f067a 0x21c27d81c102de)) (q (w 0x2b6a01ac0bb04a2 0xd413f859d107a 0x2ec27d8251010e 0x1d3c1b588f0806b) (w 0x4042bc876f159a 0x1d9439a86e90da6 0x1bfc0c1833f0656 0x94427d803502e6))) (q (q (w 0x2b8201ac0870176 0x132c2ce41c18222 0xd429b853b0b5a 0x21c05d825109f6) (w 0x14da043c993006b 0x165c2c9808706aa 0xcac2da4035806a 0x6840f18228810f)) (q (w 0x9fe24586e88177 0x1401381f50455 0x42408886d88507 0xd5608186dc867f) (w 0x10d636380c30de5 0x118606780c30d89 0x1ea437f44638dfe 0x1c9c0d387728997)))) (q (q (q (w 0x1bce06782b08c93 0x27c2219c4330ad9 0x147c3a7456d8812 0xc7c24687ce902f) (w 0x1be03785be8f9f 0x8b22dfc88f0e21 0x123c3204825835e 0x238e169834e917b)) (q (w 0x2872351c31b0d45 0x123c323492b8416 0x124c45e448f8926 0x256613a8302917b) (w 0x67a00dc01b0355 0x18140d54993865e 0x279e03c822a8357 0xf5a4f8c07f10e9))) (q (q (w 0x29ee03489fb873e 0x213a53ec10d0b75 0x6fa545ca5d040a 0x1641164acd83a6) (w 0xf9e1f3868095b7 0x250e1b2849d1285 0x16ea113c1a1044d 0x8c41a840cb8196)) (q (w 0x541be863c95bb 0xea401d84270122 0x55c26084c30b4e 0x1a7c0a4814702b2) (w 0x188c2f685d10cde 0x40424b82f30c52 0xa4c40940158632 0x24c425a403b852a))))))) (q (q (q (q (q (q (w 0x14ea048c5090b72 0x1fc20a4c3950722 0x9c4e9437d9262 0xea609c84cc8723) (w 0x16722adc41f0ab5 0x7a22f6c2ed09f6 0x15742db41e983f2 0x18c4311889893a7)) (q (w 0x19cc2e9889895c3 0xb2c0d182ac95c7 0x42e0858a7c8597 0x98a063c0c70195) (w 0x7940f381a50346 0x17142fd84ce8197 0x6962b2887c8347 0x133c2a1855b0a8d))) (q (q (w 0x17142e685fb0d16 0x79e2af85b683cb 0x291a131c4450999 0x14ea2a3c551015a) (w 0x142c4a6455b87e6 0x2992285c5390a76 0xa6c2da43fb87f6 0x35c00545fb853e)) (q (w 0x13d41ff853a81af 0x1a2e27e836687ff 0x1b6a41bc8370edd 0x112c3bc494d8592) (w 0x183e3078270948f 0x1512532c1eb109d 0x7bc4a04a7d8812 0x2b96097800a9283)))) (q (q (q (w 0x1ba2573c2c90e49 0x80c1a34ae99346 0x44a575c3030612 0x8b2089c5c30bce) (w 0x8b438845c380fe 0x1640d082130bcf 0x26c30742138462 0x183e03f8a488137)) (q (w 0x1c42524c0cf0e49 0xf8c2474aed9242 0x8a4388448f898a 0x2bc611b835295df) (w 0x33c579c7e111f9 0xc8e2ff832295eb 0x1c422ffc4970dd1 0x28bc3884af78c86))) (q (q (w 0x2bee329806695f3 0x2bf6105820714b9 0x1c4257fc07f045d 0x1a343744b019026) (w 0x2c16118884e9607 0x1df2467c103119d 0x130c26083e50896 0x2c1e4b6872487cb)) (q (w 0x14ea584c2c90ef1 0x94e1fb84fb04a6 0x269643b89a50d89 0x21de43b88b50d91) (w 0x1b0a45ac0c50da5 0xa02230c461018a 0x122c4664acb9596 0x141c2dc48cd8d1a))))) (q (q (q (q (w 0x102585c4b506ce 0x112c3bb86e90916 0x2c3e1b48980961b 0x275a467c48b119d) (w 0x2c46140800903e6 0x1ac255dc3331575 0xd3c11986bd0592 0x13f429d4b1386a2)) (q (w 0x256e275895a962b 0x1c2438a89450e1d 0x29ac38247098e16 0x1c3e02281348e17) (w 0x1d7238ac1590dfd 0x276a535c6eb0206 0x17c35d4b1787e2 0xbd410883509633))) (q (q (w 0x17cc3c386250c62 0x2c6e2bb87768423 0x1ea410b821b10f1 0x84618981110422) (w 0x1bca10dcb190e21 0x40c37448798fbe 0x21e643c8352963b 0x2c7e00280070269)) (q (w 0x2c363bc8b0d0eb5 0x242572c13115c9 0x112c2c640918686 0x9dc1814b218592) (w 0x25364a686ec9647 0x2c9638e82c90ea5 0x2c9e29b820b109d 0x2ca63bd84890eb5)))) (q (q (q (w 0x25163a789450edd 0x198a595c33d1579 0xd43bc4b17962e 0x1de2596c77b0eea) (w 0x13b63b7877509da 0x1856245861513b5 0x2cbe0cd819d04b1 0x296a598c5611481)) (q (w 0x9341ad4b3384a2 0x2cde1068518966b 0x2ce61ad82550319 0x2cee36584530ea5) (w 0xf7c35e84530d55 0xf7e26084c31676 0x2cee36b84530efd 0x1b2e36586af11a5))) (q (q (w 0x131426084890d7d 0xf7c2448b3a967b 0x160454243df967a 0x274c46b87c49677) (w 0x17c4c447c58aba 0x2cae0ce8b2a967b 0x2cfe4bf87e711d5 0x299c181891b1329)) (q (w 0x2cd248dc1230956 0x26645204995867a 0x299e27b884e9333 0x1aea59ac19904a2) (w 0x82412c4b418306 0x2d1601781bc9687 0x2d1e47788eb0dc5 0x1afe35f84970dc1)))))) (q (q (q (q (q (w 0x592370c51f1619 0xec423b4b0d80ee 0x1186154846088ef 0x2af2595c0351655) (w 0xcd448d4abd833a 0x131435f84c09237 0x29561b18a548d7f 0x105c21583651291)) (q (w 0xadc18049499012 0x1d6a5a4c9e9056f 0x1b825a5c6e90916 0x25e454146e18a3a) (w 0x1b4a5a6c7f10b6e 0x2b4c37e4b4f88a2 0x2d4606188ee95a7 0x2b125a9c26105fd))) (q (q (w 0x1e5c3ba4ac584f2 0x1b9c08487588f2f 0x2d5e120871096ab 0x1cc25acc581106d) (w 0x146c3a84b5b8896 0xbfa3a6c74d0ee2 0x8a411582b502be 0xb5c41a819f040a)) (q (w 0x1c4416e8813048e 0xb5c5a488348ea3 0x1d443888b39048e 0x1d465ac82dd1676) (w 0xbfa16fc2df1601 0x1d4415a8ac51242 0x20d40cf82050452 0x1c44409824705ae)))) (q (q (q (w 0x2cec5ac82df05ba 0x1b9418c8730856b 0x1a8433785a50d7e 0x15542c586910d2e) (w 0x287c3bc87770ef6 0xbfe36a816b02e6 0x564365851b1075 0x163437f869907e2)) (q (w 0x14ec27587790daa 0x91c0c680730116 0x26a424746bf80b2 0x30c06686cf0d56) (w 0x56c0ac85a3086a 0x1a5c1f886a10cde 0x15542c586990d22 0x1de437f87770ef6))) (q (q (w 0x16417f86bf02fa 0x140c10282290456 0xb0416b8835033e 0xad43888813048e) (w 0x2d6416f86d505ba 0x2ac215ac5811676 0x6b441c822902c2 0x5861ac83571006)) (q (w 0x56c54085f10ef5 0x140c05e80e30152 0xbe417d8539057e 0x164045806b0dfe) (w 0x200c0d688390452 0x2cec3888161031a 0xd641ab830b16b2 0x35a0b0c2b50652))))) (q (q (q (q (w 0x11c17c82bf149a 0x1c4440181ad0452 0x2cec0b0835906ae 0x82c4294161856a) (w 0xd141ac82d7906a 0x2d6415a835702c2 0xbfe0d68a5885bf 0xb7c19b833b033e)) (q (w 0x584388858106b2 0xda0b0c2b51676 0xd1416b41498292 0x67c0f582b6856b) (w 0x91c16e88131532 0x232c55b8666856f 0xafc5268861010a 0x8a402384fd05f2))) (q (q (w 0x16040d68839109e 0xadc1ab83271006 0x6240bb81870302 0x81454e42b7848e) (w 0x2a640cf82b90452 0x1c4412382dd1026 0xad215ccb591676 0xadc15c83570b02)) (q (w 0x5840c08711048e 0x1c420b0cb3b16b2 0x15fc0b042b59676 0x1b9c5a886fc82c3) (w 0x1d9215bc7330da2 0x112c3b642b98896 0x75e0eb8a5885af 0xf5a16fc7610b11)))) (q (q (q (w 0x40417943378442 0x24d41b343198632 0x2a6a19dc49b093a 0x20dc16e82471456) (w 0xb760b0832b056a 0x1d9a17fc24105fd 0x1cda1a2c77d0896 0xbfc0cf443596b6)) (q (w 0xcfc0e086f885ff 0x28ac54b82fe8383 0xb7441b82b5048e 0x8aa0b0c58102c2) (w 0x6b402342dd809e 0x17d426c8682808f 0xcfe0b0874285ff 0xc0a247c48b0cad))) (q (q (w 0x19a4483449d903a 0x11c41b4865d07b2 0x16f41cc85a38caa 0x18e43c685288be3) (w 0x242a294c6730cda 0x14a4262852b0a4e 0x14a619a849c8a4f 0xbfe46982ff11e1)) (q (w 0x110206fc0df1021 0xf64329852b86d2 0x65426083f70cd2 0x59405e80db0daa) (w 0x195625d816100ee 0x1c3426087f50e11 0x195632a86e10976 0x203403780db0329))))))))) (q (q (q (q (q (q (q (q (w 0x2d2c32a468383de 0x58425d86830afe 0x1a0e54287108cab 0x20cc2ee888f149d) (w 0x195434181ef00ea 0x28522eec6ff106e 0x1ddc374848b0206 0x26ec3a746558afe)) (q (w 0x11ac1b48399078a 0x19a4329865d1302 0x25021e2c4090982 0xf14244877b066a) (w 0x15fc34187770896 0x17763ad85dd0caa 0x214a32ac04f123d 0x13743b74691843e))) (q (q (w 0x194c35489810a82 0x155420484c10cd2 0x112c3bd87770912 0xc2c47180d28d7f) (w 0x40c082801d093a 0x194c3e58981020e 0x19a432b84090c72 0x13043bb86e90ce6)) (q (w 0x17743a1827f0552 0x177435f852902c2 0x763ad857f0896 0x1bfc069c1670da5) (w 0x23ac26283dd11da 0x18e41f886690d1e 0x112c4bf865b0ca6 0x1e41cd85a2820b)))) (q (q (q (w 0x1d3c06680c90222 0x1dbc01c851b0dfe 0x1ba408280bd1016 0xf14204848b090e) (w 0x112c39a87430eee 0x4161688af08073 0x58441b801d0071 0xd9a01cc57f0d06)) (q (w 0x9140cf41078d2a 0x11e122804684ff 0xf4c1b083b31185 0xda44a2839b8d36) (w 0x19a426283dd1302 0x1ea42fa87870fca 0x1bfc08885f100b2 0x1a0c28d874f01be))) (q (q (w 0x2c39a844b106e 0x1dbc00e84090072 0xfa4083401d8eee 0xb4c17f403986ca) (w 0x762bf801c820f 0xbfe12281ad0451 0xc2200ec01d0eb5 0x13c0238a2f157e)) (q (w 0x127600489fd0092 0x7ac15f81ad0d21 0x2a44c283090582 0x11f4005877704f2) (w 0x1ee41858837067e 0x1d8431f433f803a 0x1ee4185833f0906 0x20dc341849d0ef6))))) (q (q (q (q (w 0x155431f433f803a 0x14a63bb877b093b 0xdf219fc44b067d 0x21f458a437d8b62) (w 0x25e420883a306ce 0x2c1be847d08fe 0x11e0cf8245008e 0x120c402823106f9)) (q (w 0xcbc02345a38616 0xcfc3418a2b0f72 0x3e2023c837003a 0x21f434e83950726) (w 0x2a420880a306ce 0x1d3c1ce839f0016 0x11fc3b7851b0da6 0x120c16082d308fa))) (q (q (w 0x1cd41898529130a 0x11c3a1877b0eee 0x112c0b08837003a 0xe4e14c89c0867f) (w 0xd04294c0730321 0xbfc43e819f07b2 0x2c0fa85b70822 0x1d3c2a0839f0aa6)) (q (w 0xda4203851b09ba 0x2f44e3876f09bb 0x194c354843f0876 0x11f4203847f0cd2) (w 0x101c26e843a8bbb 0xe1c1c580f889bb 0x20f40a480f8870f 0xe1c1ec80730446)))) (q (q (q (w 0xb0416982bf0da6 0x136435488548293 0x524441843b09ba 0x28c06f82ff06ce) (w 0x7d405780a90822 0x146c3a7839f0016 0x1d0c23e840708fe 0x177426283dd0ede)) (q (w 0x25e422584bb0eee 0xcfc515804702c2 0x37e00e88370d06 0x204400580a31011) (w 0x51c08086ff1016 0xaf40cf82a70166 0x16ac3aa81ad0576 0x8c416087f11262))) (q (q (w 0x168c1888939069e 0x12ac3a187350dd2 0x130433985ef0c72 0x28ac22580df0906) (w 0x584023833f0d06 0x762bf801d106e 0x1d6a023c2450a75 0x125c36f40b38d7e)) (q (w 0x2ba43a140df8e8e 0x1c4449082310ef6 0x240258121150a 0x1554415899a8293) (w 0x1dec39a87430dd2 0x524005811d0eee 0x584059844b15ca 0x7e413740b3803a)))))) (q (q (q (q (q (w 0x1c4424583c48293 0x1d6c54287770dd2 0x6b600e800b023e 0x1ddc374848b1431) (w 0x3ec0d6811b0eb6 0xafa0d6c44b003a 0x2b940d641f98582 0x8c449041ad803a)) (q (w 0x1cd437487111356 0x12c3a1875b150a 0x6b400e81610276 0x1d3a09dc01d0fa2) (w 0xaee3b7826f8a36 0x29b409e80450b7a 0x112c0d6801d0276 0x1cd454986e88277))) (q (q (w 0x112c08a875b0eee 0x4560d6801d0276 0x88c31c81f906a5 0x10ec29d865b0462) (w 0x4f61cd8369141a 0x131433983f10995 0x17c402c813d07ba 0x1d0c15d87110812)) (q (w 0x1d6c54287770e6a 0x6b408a844b01f6 0x4ec05580a502c2 0x1c5208ac837003a) (w 0x1142de413b80b2 0x4ec115413d809a 0x24e4339823107e2 0xe1c1bc413b8982)))) (q (q (q (w 0x7e429483d883f3 0x41c36941f985b2 0x1b4449482b6820f 0x29425d81f9020e) (w 0x1d0c08e819f0142 0x7d417f80fb02c2 0x2a1438880b31456 0x49c37f8837035a)) (q (w 0x7415d813d0016 0xee42d94107822a 0xf3443e822b0ad6 0x120c23d819f020e) (w 0x47417f86e90276 0x4f400581f5024e 0x1d0c15d87111456 0x3ec0b08a850e6a))) (q (q (w 0x4540d68837003a 0x762bf844b0166 0xfdc53d40b38ef2 0x4561ce8454820f) (w 0xc2209dc1b513e1 0x4c44fe41ad83de 0x49c4bb41f98012 0xe7c479847e8447)) (q (w 0xcee24f833a856f 0x226219fc8491131 0x304369438b81f6 0x132e1cf81f8878b) (w 0x133226ec2cd0da5 0x141d245299176 0x17764ff81648b47 0x14ec1cb81db0065))))) (q (q (q (q (w 0x76e45a87248067 0x211a2f8c1ef137d 0x21dc38d463f8aee 0x1afe26e87248d23) (w 0x1dd21d0c3b10741 0x13743bc46cb8a2e 0x197c088846c89bb 0x1b2c3a746e191d6)) (q (w 0x1c26124822c8d97 0x25aa386c7e302ad 0xb3c2e2471586c2 0x1d864d283528ea3) (w 0x278438247678e86 0x1dc649686e88edb 0x299a3bec2771435 0x25044c347d18332))) (q (q (w 0xc143be83028fc7 0x20160dc89b28efb 0x1f8a41cc2451049 0xbba3f1c9411572) (w 0x18ec33f483b82f2 0x29044cc8a8c8c77 0x130c3b2467f8656 0x17ee2fd819e9093)) (q (w 0xefe1e383bf0f31 0x19a40ac83c30985 0x11bc331865d07e2 0x16411343bf877e) (w 0xd4c0ad82b10462 0x89e31c83f10c32 0x14e447d83b31229 0x4544b343c787e6)))) (q (q (q (w 0x91c388411587e6 0x21563f384428f33 0xe5a430c36b0885 0x1bda00fc029003e) (w 0x1c8a43bc71d1426 0x1b12471c6fd1426 0x6fa478c6c31426 0x165c29b4027804e)) (q (w 0x17cc40f846c9217 0x247e2048103122b 0xe4611483910455 0xd560ab88eb06a9) (w 0x211a490c39908d5 0xb8e52d832b05c6 0xb8c0f582e914b5 0x24b602f815a85c7))) (q (q (w 0x24e61a987c10989 0x25163d48789129d 0x542034c06907b1 0x4040ac40a38146) (w 0x107404e863c92d7 0x1094049863c883b 0x25de28489d8884b 0x2426484820911c9)) (q (w 0x2fc078809302ad 0x2fe0048aa48127 0x1bca4c3c0190839 0x1cf24ccc5f50b9e) (w 0x212c1ed499b92fe 0x26ae09789c89097 0x2b1c2aa87eb118d 0x28bc447819e9367))))))) (q (q (q (q (q (q (w 0x1554463488f83de 0x23604684049383 0x271e135810115e9 0x16da4e4c26b15e9) (w 0xcfc2b649d98536 0x27861228710867f 0x2822238c65f08e1 0x27f647d865f9226)) (q (w 0x19541d2833703e5 0x7642fd43378402 0x14c443e85650b3a 0x2a822fdc2010a66) (w 0x7c40fa800500f2 0x21440028aa09413 0x281c34d485183e6 0x28565118846940f))) (q (q (w 0x28662ce852d14a5 0x286e27d81d90a75 0x14ec28384f9122d 0x1a3248bc53911ca) (w 0x1672346c10308e2 0x167250dc4fb1436 0x7c44f4a1f85ca 0x474051847c803f)) (q (w 0x4761c4869a8147 0x1a6c50785a312cd 0x7cc02781f88b47 0x154426989ca83f3) (w 0x1a464d2869089a7 0x25e24b3c49f1295 0x1f9c0ab49a5895e 0x11fc20380fb087e)))) (q (q (q (w 0x14d24afc3b312be 0x163c1fc8a610b56 0x294438849cb8aca 0x290e521819e945f) (w 0x7c2527c4f90a75 0x14242b941f183f2 0x159c4ec859c83f3 0x11b2296c52d033e)) (q (w 0x11c43d445738812 0x298c2ce44718222 0x298e3f885b694a3 0x16ca533c7cd05e9) (w 0x163c29788fb0cbe 0x1a0a2c7c91709f2 0x1d0a1e8c3d1045e 0xf441eb465f905e))) (q (q (w 0x1bfc231865f00b2 0x1a6c0cd89cf0462 0xcdc2bd82e50582 0x167448b85350a0e) (w 0xe921e8c5670b1e 0x17761eb84770bba 0x1774040807104ad 0xa6c17285b707a2)) (q (w 0x15ec0cd85670b3a 0x14d42838509122e 0x20434140718b1e 0xf464df868284af) (w 0x1424542827f0e21 0x163c29a8071122e 0x16ac50d40718af2 0x286a2c7c19f0ffe))))) (q (q (q (q (w 0x227c0cf83670aca 0xf5c1cf858f0016 0x1c42bc82570d02 0xd9c3f882228b1f) (w 0x7d412b83d08447 0x88c27c859d10ae 0x1a042bd800b024e 0x163c2b3857900e2)) (q (w 0x95e03b89fa8447 0xa8401688b90871 0xd9c3f88a6307b2 0x88c55488f700fa) (w 0x95c340858f0ace 0x1702111c57900e2 0xe4434143d19422 0x7d42ce852f0873))) (q (q (w 0x16dc0cf89570536 0xe7c28485651436 0x15ec47d83670fe2 0x67a2c7c68107a2) (w 0x14242d685c19436 0x15405181908b5b 0x16b4005819f04a6 0x14243408997056e)) (q (w 0x1542d585c080ab 0x11dc05840558a12 0x16432f40a388e6 0x1202051c0a307ae) (w 0x2c20b88f3073e 0x16dc23180e50146 0xa4c14e829b05ca 0x1542b3859d0582)))) (q (q (q (w 0x13e400f853b0462 0x88c37f858f06c6 0x1c434083d10a12 0x7e2bc85770af6) (w 0x27dc31b866f1091 0x14242d8852c80ab 0x14dc2bd843880e3 0x1c40cf8203040e)) (q (w 0x1b92038c579003e 0x28e39f87310ce2 0x67c1f7850914a5 0x12d42b285b68163) (w 0x2c2111c3ef10fa 0x1a0a038c01f00e2 0x247c3ad40b1944a 0x1640ad87770dd2))) (q (q (w 0x2c44238851045a 0x1bfc1f7822314c6 0x7640ea85770332 0x13ec2ce82ed08c6) (w 0x2c62bd887d0aca 0xb04058830b00a9 0x13ec43e85650b3a 0x7c1f983dd00e2)) (q (w 0x282421c40558af2 0xd5439740718a66 0x16742bd80708163 0x6742b3829b065e) (w 0x215c5a380b083b3 0x19cc1f8893d01f6 0x118c3b283dd0986 0x298c50c82e505b6)))))) (q (q (q (q (q (w 0x159c37f81d90446 0x15e41f983ef00aa 0x28c43694055803e 0x18dc33784c5089a) (w 0x1d941608743069e 0xc2c1f983dd11ae 0x6942db8a510536 0x15600f80550906)) (q (w 0x2c627d8a570b39 0xa6c19780710b39 0x16bc058857b033e 0x1fe434140718b62) (w 0x1c60388203040e 0x4f458680f513fd 0x14c452940b1800a 0x1c434183ef0ff2))) (q (q (w 0x7544e7884a81eb 0x17ec50c822d0162 0x15ec04081a50fe2 0x258c42840b187de) (w 0x1c407a80b1034a 0x2c60d285b680e3 0x16cc28485311485 0x694528829b0b26)) (q (w 0x1c405886830102 0x2c60028a0480e3 0x15e400f807100a9 0x3d611f8a1680e3) (w 0x1cea038c0710e9d 0x30c21f41a5964a 0xfdc29c41d988a2 0x94e24484c08447)))) (q (q (q (w 0x14ea149c8250e21 0x8f450e429b89ee 0xdda14ec1eb064e 0x9c11442b78052) (w 0xe744ee40278456 0xb6e1f583d707b2 0x15ba172c0af0501 0x2bfa176ca15040a)) (q (w 0x159c52043778372 0xf3c27443d1833a 0x16d21e7c22d0a76 0x28ca1f5c32f08b6) (w 0xfbe3eb84ad09ea 0xada0e7c1cf124d 0xa6c11684e9070a 0x213a15bc4f70362))) (q (q (w 0x8b221cc5371256 0x14b6040884d0f62 0x14d411884eb0f21 0x297c511458f8a72) (w 0xc0c33a83008b5b 0x10e653284388b5f 0x472170c2e11025 0x1124323411d86c2)) (q (w 0x1a3c47645c1888e 0x135427445dd8c62 0x131c1cb45fb8afa 0x218a1cbc4c90fae) (w 0x73400781fd0522 0x3cc1a9809301e2 0x8dc3a841cd82b6 0xa461a8834f046a))))) (q (q (q (q (w 0x127c3ae8a6b08dd 0x191e2f9881f0906 0x1ba20e6c1cd069d 0x1caa32fc77b091a) (w 0x11f233ac7370592 0x152c2a4830304d2 0x142441a42698aee 0xdcc27445498332)) (q (w 0x1d4612289d486e7 0x1104326c64d15a9 0x104c13484d28f23 0x1f7c4a74851825e) (w 0xf24220486395aa 0x23b642a81569173 0x182a48bc30d032d 0x8bc38840a5814a))) (q (q (w 0x35e06e80d68c17 0x25b2055c0ab0e1d 0x1aaa387c0cf10aa 0x10243ad491f889a) (w 0x15e1da8056924f 0xed624f84af0749 0x143625783330a19 0x1bea2a2c9270a89)) (q (w 0x13dc2fd470b8e16 0x31422049278362 0x27562bc86d49257 0x7ac4eec2e906b5) (w 0x212a4fbc22b1006 0x15ec0b049fb805e 0x2816002813c82c3 0x12e02588270279)))) (q (q (q (w 0x294a09ec2991481 0x1e141eb88278772 0x24441d989ea9433 0xa641818a1908ee) (w 0xa74520822d0fee 0xebc1ec47f78656 0x2d1434443af87b6 0x67451341bd837a)) (q (w 0x1a2e3458a328d13 0x27ae4f586890a21 0x298a50cc78d1641 0x13022b2c3630aca) (w 0x1f40b24a1b8896 0x13ee27d853a9447 0x291a512c5790ef1 0x3840b24a278af2))) (q (q (w 0x592518c12d00f6 0x1a404140a5814a 0x20e2038afa80d3 0x25e2038c03500e1) (w 0xe3c08e44a7894e 0x25e600489aa823b 0x23ea31fc57b0c7d 0x6742d649139226)) (q (w 0x12e022804a8b5b 0x1a2287c9eb0a1d 0x4a44474069800a 0xade12282b6911f) (w 0x257a176c33305d9 0xb450743bb8776 0x762c2801c92bf 0x214200fc035003d)))))))) (q (q (q (q (q (q (q (w 0x14025485184f6 0x223e03a888e8097 0x144a176c19d05d9 0x9a42a8420b8416) (w 0xdac030870e84d3 0x209603f88248e1f 0x19224d5c0d91459 0x1e9c3ba46498afa)) (q (w 0x27ae3fc87108f4f 0x10fa516c1670dd1 0x20fc2a348839106 0x290e19583031162) (w 0x1d94349c44b0d25 0x6b252bc77914a3 0x1a4c37d41ad8262 0x221644286f094bf))) (q (q (w 0xd3c3e0c7c11435 0x2182531c6f50df6 0xdc41ec4861819e 0x29ae1188ada94cb) (w 0x16e2536c5531161 0x4243724a7b8766 0x20d610288348dcb 0x263a540c57f0eed)) (q (w 0x10243b843398672 0x1d6c58e83be8ee3 0x2a361c9819e931f 0x44439a8331142d) (w 0x8fc3ad83bf131e 0xcc6365851f0e22 0x2ca424580910dd1 0x147c388823f0662)))) (q (q (q (w 0x2463b2875b0d96 0xda198c87f04a5 0x1f8a01bc0f90306 0x444396487f866a) (w 0x1d0a37bc6f70e92 0x2123a4c7351056 0x1c0a415c0070012 0x19d438c4885910a)) (q (w 0xfec1c284028ceb 0xe1629b853b0a0e 0x5621fdc2c9129d 0x1584534440391be) (w 0x11fc500848091bf 0xc861458320931f 0x1bf232ac3f30ca9 0x182a500c723019e))) (q (q (w 0x264250bc1a1034e 0x13ea4c8c4310f02 0x28f450044fb848a 0x2b4c21f843b00ce) (w 0xfc0f4443b8876 0x14a20f4c2f305e2 0x61c3614529822a 0x1c0c3788885059a)) (q (w 0x1bc620486768d87 0x10244c080ef0885 0x8c4123876681df 0x1f5c00f83890ab6) (w 0xd4a00fc3f3098e 0x15fc3a1877701de 0x18e41b4801f02c2 0x8c433087e50cc6))))) (q (q (q (q (w 0x1f5c1c4875b0ab6 0x29c39a401f893e 0x11bc0c581091022 0x1c4400f8a8f048e) (w 0x2a143ad86e908ee 0xe24497855b0b62 0x120c1d087d706e2 0xe6424f84ad0962)) (q (w 0x1cd200fc83701da 0x18e41a88311060a 0x1d0c081846f0cc6 0xcdc3ad86e908ee) (w 0x156c2d886ff0462 0x5c43eb8389125e 0x20dc1d083f3030e 0x12c4241801f0da6))) (q (q (w 0x7e1cc849f095e 0x275c3c389af0e69 0x1bfc005874313b6 0x1c4445f8079048e) (w 0xcdc542875b0dd2 0x24bc2ad85b10462 0xf5c02c87d7141a 0x12bc25883f311f2)) (q (w 0xaec41b801f093e 0x40c58b846e803f 0x3be3ac86e70dfa 0x12bc15d83f30d35) (w 0x276a1b8c01f093e 0x1bac3ae87010c8e 0x12c424180ef0a2a 0xe6438989c5093e)))) (q (q (q (w 0xfb41ec805907a6 0xdc43a6801f0fae 0x3be002884a803f 0x1d0c39288650ef1) (w 0xe8651d877686e3 0xc0223bc2c90b1d 0x762055c3050156 0x24540ab41d98fce)) (q (w 0x15fe28488a4898f 0xa6a2c7c4510bb9 0x29dc38845b184a2 0x16e42848b588c8f) (w 0x160400f46618666 0x276c37446618cc2 0xdb430085d68d37 0x10841438031016e))) (q (q (w 0x27c2f080f101e6 0x11440ad89250bea 0x4c2f080f28063 0x26340ad80310bea) (w 0x4e16684510182 0x2392018c29f13b1 0x149421f409f8f32 0x293a143c6530fb6)) (q (w 0x79a210c36710fa 0x2bd437d41e78966 0xbc07744b38e42 0x3be040822f137e) (w 0x2c32300c3810849 0xc9459146eb91e6 0x15b62aa856c8e03 0x1b4a3a6c1610e85)))))) (q (q (q (q (q (w 0x1bfc318878711a6 0x215c16c80fb06a6 0x8b411882c110b6 0x1d94169893885b3) (w 0xfcc36a87790da6 0xafc06e8aab07ba 0x5840cd827304be 0x8b41188aff03d6)) (q (w 0x3760da857b00fe 0x3740cf8245106d 0x1fc1168aff03d6 0x28c416c81b50b02) (w 0x1d3415a807f036a 0xafe1fb883684bf 0x1c2434142d38b02 0x1b62c0806d16b2))) (q (q (w 0x1b40da81b30379 0x97c036c58105a6 0x6f6016884a8367 0x67a12fc66711ed) (w 0x18e41a982c101ba 0x8b411882450ce6 0x2bfc0f58b5900fe 0x37615a874d036a)) (q (w 0x1d94169cb291435 0x97c1f980dd0ef2 0x2d6403f8581113e 0x294a06ec1b3056a) (w 0xcda12fc3b91326 0x160406e825f0072 0x91457f81eb113e 0x1fc0d981b5045a)))) (q (q (q (w 0xe62bd8b59056a 0x195c20484c70df5 0x6ce28e86d081bb 0x4ea01cc06d0071) (w 0x94438406d800a 0x1bf410887588277 0x6ce22681b2836b 0x17c2108c87d0735)) (q (w 0xf4a12fc00500f2 0x293438842b594de 0xcde0cd88c085b3 0x17c635d82390e85) (w 0x9a254c4a90dd1 0x1bf60cc81eb0af2 0x210c0b781790155 0x259419389b70dfa))) (q (q (w 0x1bf60b0884f03d6 0x1d3640182e1033d 0x7ac19380ab136d 0xc9e234817902de) (w 0x140c29c83dd1091 0x1e1c35086690b52 0x11a42cf86ef0be6 0x16418586ff0d36)) (q (w 0x1d340ef8a771026 0x1bf40b78179064e 0x1f22193c59f08d2 0x56402c822d0372) (w 0x6e4005469b81f6 0x1fc1ef87648eb3 0x19a43ac822d0f92 0x1bfc08d869b0f0e))))) (q (q (q (q (w 0x25040ef884310a6 0xc9c177803b120a 0xca440981df02c2 0xca62cf84690dfa) (w 0x1b4c198c4530661 0x1e3416f87788d37 0xb7e2cf83df0cda 0xca619383290319)) (q (w 0x204c160857d05bd 0xaec2cf8b351006 0xca4419852d0eca 0x167c23486fd09d6) (w 0x28fc40942df864e 0x260c2798803004e 0x11a437e816105be 0x27e43b442df8b3e))) (q (q (w 0x201c4ae80e90bea 0x1c84367876b1062 0x1de2193c20d0df6 0x68438643298d36) (w 0x20c419380c10452 0xca437d87210d9e 0x67c429829f100a 0x5f4275816105d2)) (q (w 0xb0416f818302e6 0x11a437e81df06ae 0x13cc1c843278b3e 0x58419381eb1086) (w 0x11a437e82df0306 0x1cc15d43278b3e 0x204c4018b3514ee 0x167c37e82df064e)))) (q (q (q (w 0x80c4d842df88d2 0xca641a8390864f 0x56c0ab805d0215 0xd5e22586b28217) (w 0x3044ae82cd0fc1 0x14b6091890487bf 0x1a6e116870913d9 0x13dc0d88245079d)) (q (w 0xb7e12382de879f 0x25aa37ec2cd0561 0x24aa18cc3190f9a 0x6640eb476788a2) (w 0xf6c027884a83af 0x13ce2798a8a8ed3 0x14ec11684e507b1 0xdbe1b789e28fc3))) (q (q (w 0x1a523f3c52f09d1 0x42436f469586c2 0x14e431c8adc900b 0x42423785030cc6) (w 0x11be189848d1052 0x91c5938a95109d 0x121c3fd480782c2 0x83c17847fb890a)) (q (w 0xada107c26b13e6 0xbb41778571079e 0x25f452042ed89aa 0x1ec3d6861c9053) (w 0x249c15d483582be 0x14ec519887d070a 0xa7c2af82ef03be 0xa7417481611486))))))) (q (q (q (q (q (q (w 0xcac50e82fd06b6 0xb042be84ec870b 0xba41c28a410aa6 0x17d43c6835b053a) (w 0x16407d832b02aa 0x55637f816108c6 0xe16195854b1481 0x249c411836b11c5)) (q (w 0xba44c68717070a 0xd6c160826111e2 0x21dc37f81610656 0x9843d685c30052) (w 0x8940aa861d0efa 0x28740f782c100b2 0x584195835b053a 0x67c2b08a4282ab))) (q (q (w 0xe1649f81d505fa 0xe14116883502a9 0xd6c14e8a1d03de 0x18438e41558656) (w 0x1843a943858d62 0xb9c0aa40618d7a 0x556195835b053a 0x90411e8b31033d)) (q (w 0x5561958155048e 0x8f6123832b1481 0x1fdc276c2470d95 0x8f422d8221043e) (w 0x8f61238241033e 0x22c22afc4e707b5 0x3743ad47f787de 0x6341ff8b4d0eee)))) (q (q (q (w 0x8b206ec6d508c6 0x3740af81250eb2 0x22c4241814d0fee 0xbb442b829f01f6) (w 0x285441482e703de 0x8f41ad816105c6 0xb8c2c1832b02aa 0x3760aa8161047a)) (q (w 0x55406e81eb0d11 0x164c3da40dd82c2 0xd6c0ce82050ade 0xcac0b086890402) (w 0x8042ae8a94829b 0x55619581610f6a 0x1c9437f83df0ef1 0x19fa11ec55d0da6))) (q (q (w 0x3ec0b0823d0aee 0x15d4195830104c2 0x2a520aac14d02aa 0x58448889d31686) (w 0x27d211ec1990656 0x61c0aa80351086 0x1c0a0aac17702c2 0x12cc349872715ea)) (q (w 0xb8e3838158853f 0x1e8434c8af507e2 0x120c3ca858b1576 0xa7e259829f0896) (w 0x814488848314a1 0xcac14f82610602 0x60c0b7815501ba 0xa7e0b082eb0582))))) (q (q (q (q (w 0x1adc37d805f1425 0x244424186930e42 0x199430e820504c2 0x1c440aa829f01f6) (w 0xb040c1816f01ba 0x258c28c429f82c2 0x374195829f0aa6 0x173c32486f2853f)) (q (w 0x33c02f815b0bea 0xa7c39387030d7a 0x1c440a682c105d6 0x60c0b780dd02c2) (w 0x1af41f2876a853f 0xbb450d876485db 0xb8a176c7870cd2 0x1bfc0b082ed11fa))) (q (q (w 0x244451d80fb0906 0x265410082090aea 0x5bc0c1829f14b6 0x5540a680dd0656) (w 0x1d9435f86928403 0x28ec24185530ef2 0x92c104823d0b6a 0x3740b08a5b132a)) (q (w 0xcac0a6820102aa 0x5542bb82ee82ab 0x6740cc814d0402 0x1574520414d82c2) (w 0x55601a814d0656 0x159c4238acb0b5d 0x53406e832b02c2 0xcac0a68a4102aa)))) (q (q (q (w 0x3743894155806a 0xed42a588b08403 0x232c2c180690b5e 0xda41b5871d156e) (w 0x1c1c36287231046 0x5540a6832b0e2e 0x5dc06e81810402 0x9842d7406982c2)) (q (w 0x17c166898d0413 0x14743b986b90da2 0x5540a6832b00d2 0x5dc37f80dd0e22) (w 0x9dc52140698312 0x152c2c1423d8ac2 0xa7e0b087248497 0x1d920edc16103b5))) (q (q (w 0x4c41142e380d2 0x8f42c1401380be 0xb0452d8251033e 0x12fa176c14d02c2) (w 0x152c1ee88b10906 0xd6c0ef85af0a76 0x160c11e819f04a2 0x53406e832b02c2)) (q (w 0xf962418a6c876b 0xac430b866f0769 0x80438881a705da 0x37403481550daa) (w 0x290a176c2e303b6 0xabc31582610aa6 0x19b42c186190f1a 0xb340b083b50ce6)))))) (q (q (q (q (q (w 0x1b5410082ed0ee6 0xb8c0ed806902aa 0x67c1608b3285db 0x160c30c823d0562) (w 0x76c0a683b50ce6 0xbb436881a705c6 0x55436a82010e22 0x1c9406e816100d2)) (q (w 0x4f42b8406982c2 0x69e195813d8b5e 0x196422083690bf5 0x16bc13082af0c2e) (w 0xb040ea81df0403 0x77e195824f06b6 0x77c0cf823d034d 0x6240b986d508c6))) (q (q (w 0x3740aa8069053e 0xd6a0d3c14d02c2 0x67c0d382550b5a 0x5cc36a846303be) (w 0x53406e832b0312 0xa7c034816102aa 0x1bc41f2865682e7 0x77e58c8988834f)) (q (w 0x4e0ef80130d69 0x4c35e8b3d0ebd 0x25fc02f87928027 0x4a0efc6cd0d56) (w 0x246c37f81df0a3e 0x3740c68711027e 0x5cc14f806909ae 0x4e3bb81550daa)))) (q (q (q (w 0x4fe37681a70dc5 0x5ac09f848f0eb5 0x1b0424786cc827f 0xaba09fc16b027e) (w 0x2abc32d86190412 0x374195813f10be 0x55436a829f029a 0x4fe11e80130eee)) (q (w 0x4c09f81f1146d 0x53406e832b047a 0xb040ea82008027 0x67c12884f706b6) (w 0x53406e832b0026 0x55436a8069053e 0x281a009c29f116a 0x1b0c157413f893e))) (q (q (w 0x69e1f8861912da 0x102436684510ebd 0xca0eac4410886 0x13243eb83970042) (w 0x196c0ea83690bf6 0x14bc09f8063034e 0x119424f84c9010e 0x16b452d8a8d0532)) (q (w 0x1c4414f81730336 0x1ddc0b0817708c6 0x4c034857d134a 0x5342d7826102aa) (w 0x16bc588832b01ba 0x37419581610afa 0x1a2009c069029a 0xcac06e813d0afa))))) (q (q (q (q (w 0x4e0aa814d0026 0xce36780c5155d 0x13ac260858d0ed5 0x684274878d0cd2) (w 0x1c341b485f50f0e 0x205a034c7e911fa 0xd458f8b4d113e 0x67c12c81bb047a)) (q (w 0x1c440bc897b03a6 0x5bc0c18a5b02c2 0x374195814d05ce 0xdcc5a641558026) (w 0x264401b4173963e 0x13a40b987ef070e 0xe4c14b83eb0a5e 0x8f42c185af05fa))) (q (q (w 0x58401a8251033e 0x5540b78a5b02f2 0x374195814d05ce 0x92c52041558026) (w 0x4f609e857d0b5e 0x2cbc09e89470c7d 0xb9c0c18a5b02c2 0x4c06e832b029a)) (q (w 0x20fc26a413d82aa 0x10c401b413d827a 0x1425b871501d6 0x21c283899f03e2) (w 0x8f414c8275052e 0x14641288923151a 0x5bc09e86650c3a 0x5e41738a5b030e)))) (q (q (q (w 0x58406e814d0026 0x1641ec80628027 0x18e24f847c806f 0x2652043c3f307ad) (w 0x5840ce81991076 0xe2410840dd806a 0xbca09ec4ff06c6 0x1a320a6c31504ce)) (q (w 0xecc46541558812 0x69e4ba877682e7 0x25b209fc4af027d 0x19a41f886531172) (w 0xbca0ddc0cf0ce6 0x7a20e9c1110626 0x72e0e5826b0586 0x1dda0efc81505ed))) (q (q (w 0x158c3bb41e984ee 0x8262a887768403 0x1dda108c7ad0eed 0x14f4140423d8a9a) (w 0x93e20787768497 0x1062128c53d082d 0x104c3bb42558a7a 0x99e2a7877684b3)) (q (w 0x1dda13bc53d0b05 0x14f444e427b84f6 0xb8e48187768503 0x1dda173c53d112d) (w 0x14f44a542ed9202 0xcae4a88776862b 0x1dda1adc53d1189 0x3a43bb43878a8e)))))))))) (q (q (q (q (q (w 0xe4e29e8abc81d3 0xa8a1cbc53d0add 0x14f42b842a38a7a 0xf9629e8ac8876b) (w 0x2d321ffc53d1285 0x14f4595440f8a7a 0x105e3e287768827 0x132a20cc53d094d)) (q (w 0x1f8c3bb44318a7a 0x123e3be877688cb 0x7c2253c53d1349 0x14f44a441f18a7a) (w 0x12fe29e8966895f 0x1dda265c4d30eed 0x14f428744d390a2 0x10ce29e843289ab))) (q (q (w 0x1dda27bc53d1275 0x14f4344426984d2 0x143e29e898e89ff 0x1dda2a3c87f0eed) (w 0x237c3bb43398672 0x79e0f387768a97 0xb922a6c7010eed 0x14f401942e58a7a)) (q (w 0x1d6c16f877a8067 0x45e08b880a8a7b 0x153e31887db15a9 0x141c54145518e6a) (w 0x1d7a2aec5b90b6e 0x1d7a2b0c7570896 0xae43bc45638f5e 0x234c20481d88573)))) (q (q (q (w 0x159e1248a4e83b3 0x16922b7c5530b15 0x1de22b8c6330d42 0x1a4a23bc74308ee) (w 0x15de3b2857590d6 0x81c2da85530ef2 0x127c2418509049a 0x15f63f885091262)) (q (w 0x160e1038a450a91 0x2c6c284857d0b72 0x1c4428f80708afb 0x24c429a823f0f02) (w 0x164e28487f109f2 0x14dc1de859b00e1 0x2bf4103859b8576 0x164c46b85090b72))) (q (q (w 0xe4c10385488b27 0xd322a4c57d0b26 0x1c443bc82c9041e 0x83e2e986190c72) (w 0x81c28483270a6d 0x15f42c983930a92 0x235c2a98588864f 0x1a643bc837d0592)) (q (w 0x13ac1858327041e 0xe4c10385090a6e 0x104c3a1857d0b26 0xe4c19987350afa) (w 0xe5a107c57d0b26 0x1c2193c19d0666 0xaea1cbc5790f4a 0x1e0448484b51422))))) (q (q (q (q (w 0x7e628481f9072e 0x15da1cbc63906e1 0x120c25885b50aa6 0x1de41a185090b72) (w 0x8fc38841f983f2 0x37606e81f88687 0xbbc0c3871515bd 0x6640ce85b9132a)) (q (w 0xcf412680350a12 0x7e606e820f0552 0x93634c858d0ef1 0x424338831115c1) (w 0x1d6c37487430e6a 0x7b60f689e6867b 0x7ae0cc81eb004d 0xccc54280f50e21))) (q (q (w 0x7ac39a44138e66 0x104c28e8711047e 0x25a403844138552 0x8fc4f2859b0a72) (w 0x142428d851d0e22 0xb1416481e48a93 0x1a1431886710586 0xc4444c86270c46)) (q (w 0x15245aa86e70e82 0x7e406e81f70b3e 0x7de209826b041e 0x1cc2188c8050e79) (w 0x16cc24183ef0986 0x1e3433785890aa6 0x1cac1a786350c6e 0x14dc27587370cea)))) (w 0x827 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(9,16980123835),(10,4612122900030191558685),(13,10847144907794660253719),(14,1035928528602734689),(15,139103657795805),(19,8486322025807343861928),(24,139102986379445),(25,846818694760563553773871104055),(26,139104932995265),(27,7674737334260475486223),(28,113812004331655),(29,1085473625216540847),(32,34760380886611373018775630),(35,1085495067505189033),(37,932345739924955275),(42,76473745654660274002067614),(43,111611974221965),(48,9150512881256066441231),(49,1139534415481421978),(51,1540279456575709215),(52,337598494028328440572915804501674941431830),(54,932347389729431687),(55,1085463728873529489),(56,1139547611097399374),(65,1860102650486775839),(67,1085491219147604110),(70,8855446076609772716209),(72,8265123243001954033695),(73,86448526675474818955157523),(75,33851841631294956146851856),(76,103375628089504463544025158),(77,34456525915544701768908806),(79,9187564043225106227246),(81,96722330575308749361905720),(82,6936818032266620067982),(83,6936818041062713122950),(85,65893393987035604224016527),(88,8043712773423704948871),(89,1117019163707097185),(93,96768767647783),(95,96768768565387),(99,1751930493697449994),(101,2176963526717933445159),(105,10671595544),(106,842260551761551502),(107,100615582834826),(110,1139543208487002167),(111,9298023790046486437952),(114,100066162573463),(116,1098981675721973874),(119,69521278340602505079373983),(122,1085470876840091821),(130,1441218405574451217),(131,1085487920612253835),(133,14352854951277132693521),(137,27202970889757340920266758),(138,75264524637605818181296335),(139,788217356501565579),(142,128107736064201),(155,3039519),(156,123709286916303),(157,114363102060679),(158,74962293196215708481609896),(159,9335092956520846590159),(164,282266651374322594358569009170),(166,11585073224685896048666),(170,4243161005204909056029),(176,1581239),(185,8892398120348642025670),(199,85765866643483),(203,222104838832168),(209,459421591307386920),(210,9150512907648506642489),(211,842266599142613106),(213,14352026281799475060742),(214,986391134678147211),(217,1035911483689213999),(218,569518310358178057068713828399),(221,1589819052275458079),(222,8043712744282888683655),(224,981871590654828571),(229,6368961361402918594352950725189678),(230,53174921293816300060066955315917275146),(231,33853797224871843798065196),(233,94905288935630121780789279),(234,103372308143979643743551510),(235,1049440979571302569),(236,4464630029824718749721),(237,12953255959),(239,1400651923061030938),(242,7504798598752878630140239046606888),(243,1139527816330846322),(244,102816485367922),(245,8486344547104082747565),(246,932341891634405515),(248,986383987449880691),(251,9335137995262677377079),(252,1139543209829310519),(256,134704470073458),(260,1099002567986659442),(261,138554371571901),(263,1139543211574140983),(264,842271545871089778),(265,3288653839),(269,95667175546895),(273,1085497266461343889),(275,1072108970797933207916078424086),(285,1540284404378034201),(286,15235178610),(293,819754100241612915),(294,1945691385445941304),(295,120410819158130),(296,116562393710707),(297,1585335794821455960),(298,119860928594035),(299,986402681496264843),(300,120410684416114),(301,1080969475564880016),(302,932356186829086879),(303,8486434621845811880075),(305,123709823778905),(307,14161436786),(308,68312389427989571186147442),(311,1687655),(315,136354878374003),(317,102816350888050),(319,1085466478122492076),(320,134704335569011),(321,6862981525173181931655),(323,124825907931286049741266966),(328,14316114619604186660881),(329,792726452680319022),(333,1085494517749383337),(334,106115422871725),(335,1581110),(337,75264192573692292235722867),(346,995415378376646854),(347,8892371099300566261929),(348,16644833369),(349,1884366),(351,126457864642705),(357,11437526291494759424041),(361,1585405621930238049),(363,1135030259722166361),(364,96767157788718),(365,8523382166934332252302),(366,914327493124669579),(367,72846045642423973819949147),(368,8892199941622327533721),(369,1139540463198052466),(370,950359589014364275),(371,9335169523761758765171),(372,136902151184556),(374,1139540462795399282),(383,1085468127255675049),(392,8043645193032022056987),(394,8117553797312655491187),(396,4611951758295274070030),(400,14905532195049669197853),(401,37478951172067865624117276),(403,9335169523759543853171),(404,5030634339232965133009376467329192),(405,990912325082046578),(408,37783396443450693088903193),(411,1080969475833340048),(412,1139531664957284466),(413,1085494518890602715),(414,65893541556476894805164087),(415,35063091929821754662772762),(417,132503030833198),(418,1117024664016519257),(426,10552375365460568563734),(427,1585335796432117789),(429,6899902034917157068915),(430,9335174029560409325768),(431,33853797224878442478633000),(439,1085494517682487497),(440,1441288233086795824),(441,8560329705973458714759),(443,1040445325121503367),(446,9335137990317962666160),(450,7600878292668978028559),(451,9003029042994028437618),(453,11585253399457786454071),(454,119861331747017),(456,8597218666330316988586),(457,9335169526508390031475),(459,1950194990979661872),(461,74962293182698311858643142),(464,1139547610761625714),(468,1013430876934668495),(471,113813212414094),(474,76473708756653131980701811),(476,15906513073),(477,8744743091962569285654),(479,3579082731498452017178),(482,83566574952471),(483,72846267147485090988753072),(485,8892393620597305336007),(487,8892371099300633370793),(488,1139547611030061237),(495,4464359791307088150553),(498,76473708756653131980742771),(499,1035951624051876045),(501,1139540460647653546),(503,9335137995815923720368),(504,3547423),(508,132506252378321),(509,11806479223652350386231),(510,1135039612819579088),(511,1013430326574817395),(513,3579064711049407315982),(519,626472622171535567917967384691),(521,2821381867769889992033409946743565805129531450),(523,9335174018563480813682),(524,9335169526510470668403),(526,28110587807869520008265734),(528,9187564032779678744752),(530,28110329535413350150782982),(536,986402130398109811),(537,1135043461982658675),(538,1117015865373171770),(540,9298244508215709925551),(541,103371644007166290231492690),(554,136904298930380),(555,123709622419609),(556,136903761952921),(557,134702725243050),(558,132505110650929),(560,86871619592215),(561,100066162573335),(562,6936818041062914310258),(563,121510599188622),(567,596749967690269139898234003485),(568,3357676757270472679438),(571,74962293209714410990239799),(573,120960977551507),(583,6936818041063652671602),(588,37480131907821365445066780),(590,37783396492990289057349692),(594,121510733349021),(595,9335169526510873321587),(596,5755947160330939531323),(599,8080601730480216293491),(601,67706561224883585501511706),(602,139103053611165),(606,37783396492999085485949016),(607,76472860111863345051172979),(611,3394610782210705539094),(613,1117026862100791410),(617,1117013116661686386),(618,8855504620655008465011),(622,136349642858551),(626,128106460790951),(630,113262651121839),(633,9298280541963484004523),(635,6899902032168378056819),(637,1121528812326477993),(639,9334894774494520754291),(645,9187564032779745624237),(646,1139534414541709485),(647,986399379404505203),(652,1966254),(658,93696068076206599713513494),(659,4464621025927824416824),(660,616566985831266862540575596744),(661,188029843734550),(662,986394433817034909),(670,76171218975291342262329519),(674,1666451716680081458),(675,9334894770645156020338),(677,1139531664151781490),(678,869297544567668850),(679,11843327641718031310870),(680,11843647428077900193814),(683,13872496542212319518776),(684,37481017459623294560436276),(685,1085495068646301872),(686,9335137989766931775669),(687,1040445326933418126),(688,1117015867520663641),(689,767597785800937653287935950886),(690,1139547609620979900),(691,9187564030580252598417),(694,111830250545370408986042423),(695,1693488158186602552),(696,1445724207648178236),(697,1558308699163549722),(698,7084094723637564375095),(703,9335137995814782705837),(705,9335169526508457140338),(711,15201202598604196814873),(721,8486484177936132464844),(727,846779546229653676),(728,1085494517749522601),(733,213856219643910),(734,1035941727305842822),(735,93469830922286),(736,224306882355276),(737,932341891634348167),(738,213308745809960),(739,220457719136328),(740,222652312666118),(741,224851335921670),(742,224853617901608),(743,3449143),(744,3514655),(745,3547451),(746,1860050425496748082),(749,3350805),(750,124528251687765581851271193),(752,3449113),(753,3514649),(754,3547417),(755,96768164479022),(756,3416349),(758,9187577559522083152025),(759,3547421),(760,105562780868657),(763,9150593972441799458873),(764,114363101405199),(765,127558852591782),(766,36270136028414079079350296),(767,85770296369245),(768,230281330858954635311359008774),(769,102815008776326),(770,3186983),(771,162183602864200),(772,1139531116141191322),(773,93469629595694),(774,3186995),(775,1040445325188653191),(776,2892087),(778,3579078221848289452046),(780,3547447),(784,3350841),(785,3383611),(786,3416379),(789,13872496542762679066649),(790,65893947393870761792094364),(791,7674777889749484298379),(796,3547457),(797,2990435),(798,3099395317538511470598),(799,1121499673859096746),(800,222656742391880),(801,842269349062525062),(802,7637794320262058107023),(803,128104447197230),(806,12654984380961251581974),(807,186372858675272),(809,3383639),(810,1085491219147350155),(811,4243188036700694315030),(812,3514711),(814,3383643),(815,138548934844507),(816,1139534413333717165),(819,76171477306276165937881288),(823,3514721),(824,1441187618846343197),(826,9150449853955188408377),(827,544999332089618457),(829,13652184952592550117426),(832,1035948324778795213),(833,1884334),(837,8892344070006086434985),(840,1116998272919207993),(841,544999333096554552),(842,9335169526511208890573),(845,72846045561347634380341390),(846,1135039612819472588),(848,3416445),(849,1842040971433844776),(852,3383667),(855,7600896314770914394139),(857,1585335794821431325),(869,1966286),(874,136354475475033),(880,3394610782212584628246),(882,8264843959346414444571),(885,936862532618076299),(887,1135030266030686301),(888,4464634546622512422937),(889,1396146674501730335),(891,8043708259925788049435),(894,11437526291493953937430),(900,1085463728604979342),(901,9298167939323516395550),(902,2066283055127776673814),(903,3800398617788012552209),(906,1008927827197239452),(932,1135012671697158205),(934,72844901917263208792785049),(936,1085494515534741673),(938,1067455378080784550),(944,11807033199947460124720),(947,1540297597712261145),(948,981898531509198990),(950,9297870667657008095262),(952,12765849529276074516511),(961,113813010628689),(962,113813011112078),(963,3383583),(964,2629919),(965,157784281120816),(966,3449209),(967,3088705),(968,34759864256161974921388054),(969,188568324718606),(970,4464634536726706651192),(971,13873032473868390686808),(972,132504104607790),(973,544992733207773209),(974,8301854575722788700294),(975,2892091),(977,1117024664621293736),(979,1585399016740028433),(980,1288079525166702606),(981,193522167455824),(983,11437526296992653131814),(984,136355079839911),(985,1288059732078305294),(987,2629947),(988,6936818045462168944774),(989,1139544862318362829),(990,1139513522008596634),(991,4612208486566060326968),(992,176479737225308),(993,29319845686888028321480733),(995,37783396492986988710199325),(996,102814874558598),(997,3579082731499056414746),(998,2580767),(999,37783211917454912755327005),(1000,1135039612752101545),(1001,986403780672577675),(1002,1013431426891784399),(1003,139103322218696),(1004,113810124980367),(1005,3383607),(1006,4464634531777360658488),(1007,2629943),(1008,72845455409661261185933454),(1010,3449175),(1011,72846525428928118129041574),(1012,396355253806817306),(1013,3088727),(1014,396361849265897486),(1017,1117015865104736310),(1018,2892119),(1020,932341891634380959),(1021,1747449987975569480),(1022,1621353595046060072),(1023,990912325216264334),(1024,869297544769192109),(1025,106115557187752),(1027,76171477306277264442646680),(1028,986403780940742794),(1029,788217356300238987),(1030,842269348257251467),(1031,842260551560183942),(1032,932341340804694166),(1033,1085473625686343855),(1035,1687599),(1036,986402131471908998),(1037,842272648134213766),(1038,842273747645841542),(1039,3416411),(1040,74961997935707891241967775),(1041,396355252196155406),(1042,932341891634372743),(1043,1139525618113151153),(1045,927828394523099279),(1046,138548934615101),(1047,2398328957551734079502),(1048,8265123215508995563547),(1049,842269899086880907),(1051,1966310),(1052,1085463728806281351),(1054,132505715417264),(1056,1040445877024571527),(1058,1441187618644942865),(1061,981898531508961418),(1062,8043712770123626700938),(1063,1135039612819210412),(1065,76171477306276163790143656),(1066,157785422086166),(1067,102816753819802),(1068,37783396497499936803749944),(1069,6899915548466227757198),(1070,842270998531358858),(1072,12618036862264231256095),(1073,37783174906860530037088278),(1075,9298275992726473170974),(1076,113810124955694),(1078,136352327213111),(1079,100615985488010),(1081,13651153631026661179442),(1082,837765749099577482),(1084,2398328961401165758495),(1085,990912328639144095),(1086,132505379938511),(1088,96216797241383),(1089,626464155262989651392825065494),(1090,9150449851754554531870),(1091,1139531116342493384),(1092,109411541598346),(1093,990912328639144083),(1094,103915594293390),(1095,842272098110136459),(1096,8486322025257252348046),(1097,788221204657979531),(1098,837765749099683982),(1100,11585073225236054728730),(1101,96768432914478),(1103,1085481323139809415),(1104,226503757889584),(1105,87421443301514),(1107,132506722107441),(1108,102815948431406),(1109,1085491220020134095),(1110,8892118868581690892434),(1111,1040455769877454919),(1112,1139544860908855483),(1113,1139544861244612796),(1115,932336942758183047),(1117,123709890977992),(1118,1824026575072108616),(1119,936862535503962271),(1121,9150670557827942711496),(1123,1693419988129873945),(1124,14020088512500852293692),(1126,3579078226247946592285),(1127,3579078226246335963158),(1128,120410617782426),(1129,157232243359769),(1130,113647919311233919278841905),(1131,139104597278893),(1132,990912328639299788),(1133,2066283061724846407694),(1134,4612122915974116999197),(1136,986391685037965471),(1139,188572754444368),(1140,436897547735842838),(1141,1288079525166702614),(1142,369333654431940630),(1143,1288061931101593622),(1145,114363102093451),(1146,3579064711049407315990),(1149,1035942277397692616),(1150,157233854013466),(1151,1396146674501828639),(1155,193528073035864),(1157,1121528814205608112),(1158,72846488431799447537066040),(1159,981886983818403975),(1161,1035942277397676171),(1163,14905261979072161218600),(1164,932345738851180687),(1166,1139544860908806301),(1167,684626314707804176),(1168,1558357077675171922),(1172,86749319824808420141703193),(1174,1288055334031769617),(1175,132506990485703),(1177,1085495067505336465),(1178,1135039612752502985),(1179,116008611299462),(1182,3579082725447916797974),(1186,37782289463144991978414094),(1190,9150404801458388541468),(1191,1441220604597854264),(1193,1441220604597854256),(1194,1139544860908806325),(1195,1139547609687875765),(1196,846779546430816403),(1197,132502963167313),(1199,126458401448087),(1200,986403230916870298),(1201,1139544862318100653),(1205,1288061931101593614),(1206,157233854013454),(1207,1135039612819472587),(1208,9298280541962209190092),(1209,1288079525166899231),(1211,1139543210836074669),(1212,986401580642394259),(1215,1540294300586934294),(1217,1135044011469701289),(1218,37783396492985339442855992),(1219,230281935322067132098109628426),(1221,4243165518151660650518),(1222,2066283061724846432270),(1224,1085495068377948360),(1225,1139514622124327080),(1227,9335137992516986142927),(1228,1292563883072208927),(1229,103371201222221288081719318),(1230,111611974123661),(1232,116009685147786),(1233,4612122915974116933661),(1235,103916399558813),(1236,1842004685268148230),(1237,788217356300263559),(1238,102816485294234),(1240,1049465718582927530),(1241,37783396492986988106031126),(1242,8892380109248801398926),(1244,986375739837407374),(1245,932356186829086859),(1246,119861331779730),(1247,8486322025257252274310),(1248,13872514559911175585817),(1249,120411087610010),(1250,936862535235526815),(1251,4243016880121228550173),(1252,4243016880121228550170),(1253,9335174032310597853400),(1254,1049453076279804103),(1255,109413622153383),(1256,896316391606640786),(1258,127008626638937),(1259,103366643761299),(1262,1121502422705242284),(1263,1040445877024710791),(1264,132503030800430),(1268,130304208887976),(1269,932341891298746414),(1271,986402131404865678),(1272,7637789812264853913735),(1273,11437499272096421175334),(1274,1085473625619234989),(1275,75262753556493017099337870),(1277,8043712753078981705863),(1278,8486497689284770390216),(1279,100065759912075),(1281,1135039611141693582),(1282,126457729998987),(1284,1035941726232346795),(1285,1859699),(1286,128108541304966),(1287,126458401448070),(1288,1121528814205788361),(1289,252231819058208782),(1291,765690008891220007),(1292,15532703502799469027383),(1293,193522167455836),(1294,846779546095444138),(1295,9187577554574280925337),(1296,986399381686542483),(1297,932332544376094855),(1298,1892472),(1299,15502942297),(1300,121510666330258),(1301,9335169526511208620205),(1302,10671562780),(1303,132503232192558),(1306,4543804502870635753196970512089228),(1307,986391685037899935),(1308,98967926169768),(1312,1139544862250991788),(1314,1892466),(1315,16643792985),(1316,12214067223),(1317,792729753027223687),(1322,1008923428546789520),(1323,1117015860675575864),(1324,837766299459616934),(1326,1121528814205984944),(1327,67705675614545858762571806),(1328,1085491220020134100),(1329,554655171868907978783885557790),(1330,936862535436583047),(1331,1292566082363932698),(1333,96218407903247),(1336,10201342041),(1337,15033630809),(1338,1139516820946280621),(1339,128104850071694),(1340,981898531710288010),(1341,1139531665762771132),(1342,1666395641519759410),(1343,1040430481714544807),(1344,1499250),(1346,1884207),(1347,2039855),(1348,2039982),(1350,1139531664017686696),(1352,120406858768467),(1359,69521278340611848713355398),(1361,515045625596326953935000191002),(1363,96216865103902),(1365,936862533691826311),(1366,824246153319178382),(1369,8892267494516890919078),(1370,76171219033841986648457388),(1371,8892272009660182266008),(1375,842273747646120104),(1376,1035951623917658314),(1377,1841989291971141638),(1382,1035927981732978822),(1383,1040437628540108969),(1384,8080516174183870578843),(1386,11437499272096421175318),(1387,1139513522210095258),(1388,846779546028318867),(1392,11843327642267988451354),(1393,13023919262985399754778),(1395,100063678832697),(1397,76169411027718040785748122),(1398,792727003308638254),(1399,96768433111086),(1401,2066283061724846440470),(1402,252231819058208794),(1403,842267148361449518),(1404,842268248410013742),(1408,1085473625686343726),(1409,1288115261442285599),(1410,1135039612819177521),(1411,157242376839182),(1412,136343804387383),(1413,9335137985368885264541),(1415,1540340481685938264),(1417,96723215973965195295293487),(1421,2039922),(1423,981871590655615111),(1424,13872496536165609381943),(1427,1135039612819316912),(1428,138553095626845),(1430,106111194562672),(1434,1135039612752240809),(1435,1966127),(1437,1499183),(1439,4243161012901758885910),(1440,12953264144),(1445,119857237205085),(1447,10201538649),(1449,846779545692618803),(1451,106114751733806),(1452,1966263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538691,get4 s2538691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226426186e50ead 0x18c431b86230cde 0x130c0848ae28a93 0xd3c051873d0dbe) (w 0x4243af40a38a92 0x2264188894d0592 0x17dc26186730ba6 0x120c1f782a90146)) (q (w 0x81c4bb83dd0826 0x15e419383930616 0x7e40fb820f01ba 0xd3a051c2a90a12) (w 0x1cec084c5890f1e 0x1c421f7c1a50ea6 0xfbc28f85499362 0x14dc275820307e6))) (q (q (w 0xe4c185820712ee 0x14240fc81f70af2 0x28c46b85530552 0x1bc04886fe8aef) (w 0xef428f8a550e22 0xb9c1c989770406 0x83c0fb85790a12 0x1d5a037c5770146)) (q (w 0x189c3af873d1432 0x158a048c899067e 0x1aa41788a7d0432 0x2c4c31887db0c46) (w 0x70418887f90e22 0x1bc1f782230122 0x28c46b85530aee 0xf74275841304d6)))) (q (q (q (w 0x81c10189770a6e 0x15e41c983270616 0x83c28482a903ee 0x422037c1f901ba) (w 0x1de43a180918592 0x142429b84eb03f2 0x230a051c06f1636 0x1c541d083b7148a)) (q (w 0x16d421b84b700de 0x28c10385b9041e 0x258a051c0dd0a12 0x1bc05185530b06) (w 0x7c051c06f1636 0x3742bf87d681bb 0x142417183f90146 0x14e206ec06f0146))) (q (q (w 0x3742dc820707f2 0x1bc051850905c6 0xfe42a984768147 0xe842dc85b5086e) (w 0x1bc28480a30616 0x7e443640dd83f2 0x1424051830b0742 0x120c52b410980de)) (q (w 0xe842a980dd0212 0x28c18585b90b6a 0xab2037c50900de 0x1cd200dc2af0036) (w 0x155433b40a395aa 0x426094835a81bb 0x70603d81b9045d 0xca0fbc91f0d6d))))) (q (q (q (q (w 0xce32c866f0982 0x4944eb82250149 0x424005899303f3 0x81e2c081b10372) (w 0xc0a107c27f0d95 0x1b2a111c32f1036 0x282c156c19f056e 0x180c111808105c7)) (q (w 0xc462c0810900f6 0x83a193c2c9069d 0xcfe103822d065e 0x1f9a13fc27f07c9) (w 0xa6411185b5005a 0x88e50581650606 0x16e42ae852f06e5 0x102432e846d0906))) (q (q (w 0xb241a9875b0c62 0x3ec09686030e86 0x8c450580130446 0x42419f827f0d96) (w 0x15e43928311045a 0x15e43bc8581040e 0x128c16d81948447 0x35405487ff00c6)) (q (w 0x7743d1427f82ca 0x277c1ba84e90a66 0x29419a827e83bb 0xe5c32d427f824a) (w 0x9fc426836903aa 0x3540928165017a 0x8c411181dd0c86 0x282c188822f045a)))) (q (q (q (w 0x16040848579040e 0x372103c0130e22 0x1cf436487470812 0x75432d8639064e) (w 0x231a0eac84d06d2 0x232436b8451050e 0x18cc31a86a10f1a 0x1ffc241834f0c62)) (q (w 0xc2c05e81d50e86 0x35405281650d22 0x4243928081024a 0x183c0dc81dc81ab) (w 0x15e450580d50016 0x35651285810212 0x27fa084c30b11c1 0x1e8a0eac80d02de))) (q (q (w 0x90412385fb0af2 0x183c4ef83750372 0xd6453f822c83bb 0x49404080a5064a) (w 0x3540ea81dd0016 0x81c27680a58b02 0x75605286ca81ab 0x5dc07389790a79)) (q (w 0x6e440781d50e9a 0x29406a822d0362 0x67a06ac161040e 0x204c0af87d110ae) (w 0x2cd440141dd848e 0x81c06a81d503ba 0x2c13a82e281ab 0x81c05286030606)))))) (q (q (q (q (q (w 0x83a03ac07500f6 0x2941148603135a 0x16220eac07b040e 0x213c2aa878d09d6) (w 0xc9c365877b0c6a 0x1c943bc87430592 0x75411085810af2 0x81c05280750616)) (q (w 0x26b40cf407581aa 0x8940d8807b0c06 0x1e34573858880f7 0x13ac32f88c90d4a) (w 0x1dec3ad8b270aaa 0x75618587430d96 0x1de203ac07b00e9 0xbec4d0880903aa))) (q (q (w 0x20cc11581b9101e 0x2a03dc32d045a 0x49409482fb0382 0x6b44bc84ae83ab) (w 0x1a84464865f0eb6 0x1de43bd83510c66 0xa5403d82310e86 0x7540b2830b065a)) (q (w 0x83c116407b814a 0x1ec0cf81d58362 0x2940ea407b814a 0x23843ad41d5833e) (w 0x150c2a082610812 0x18e4582834c83bb 0x169442c86a709d6 0x83e3bd86cb0ef2)))) (q (q (q (w 0x162c36981710571 0x88e3bc85551382 0x7fc267863b0a09 0x18e4354834d03ba) (w 0xeac11186990d1e 0x1de42aa86cb0a42 0x7fc22781ce83bb 0x1e341a6858b0b12)) (q (w 0x232435386a50c72 0x1c94436820f03ba 0x1dec3a185210aaa 0xa1426b87790d96) (w 0x75603d80a503aa 0x7760dc81f90015 0x1d6c3b282b90cad 0x2f40b381710dde))) (q (q (w 0x7bc40689ff146e 0x22bc2c441dd83ba 0x18d4329878d0886 0x1a420fcc3530c62) (w 0x20243ad41ff9146 0x5740fc84070812 0x5940ff80bd1416 0x1d0c2aa882d0232)) (q (w 0x7bc11887790ef6 0x7540ee822f045a 0x35403a80a500f6 0x16042bc8075840e) (w 0x12342b9407b8e22 0x1de404f86ca814b 0x1f04193409f902e 0x596036801c81ab))))) (q (q (q (q (w 0x756164844b0a4d 0x776540843104a9 0x7e621f87eb0b19 0xe40ffc06d0d05) (w 0x160406b80a901c6 0x38e12a8a8081af 0x112c3f642078152 0x1de445580590eca)) (q (w 0x10ac2bd851907b6 0x2f454082510852 0xe7c4dd86ff080e 0x35e05480d7040e) (w 0x27bc22180590f25 0x11d41cf8369080e 0x11fc07d88ec840f 0xe7c1b48407040e))) (q (q (w 0xd8c2c08378840f 0x1bfc05e8206841f 0x83c20a420781ae 0x35c054802d040e) (w 0x2a406b802d0016 0x20dc1f9813a81af 0x4e413b824e840f 0x35c05480eb0276)) (q (w 0x140453b8518841f 0x21042fd83ed07e6 0x94016802b041e 0x83e06b80a901d6) (w 0x3ac1078579040d 0x21d2103c0d70152 0x83e2ce8a1f10b6 0x1c4410785330b85)))) (q (q (q (w 0xac0028405150a 0x39422c813b040e 0x3ac0168025075e 0x9441b1828101ae) (w 0x3ac09d82bf0152 0x1aea072c0d70152 0x2c6a107c6ff125a 0xb5c3bf40e581ca)) (q (w 0x8a6473843e8447 0x8be3bc87650896 0xf741038407017a 0x35c05480eb0276) (w 0xf7411740e581ca 0x2f409d80e50af2 0x35c05480eb080e 0xb405840e5840e))) (q (q (w 0xd9406b80eb004a 0x9605480e5082a 0x2baa058c87d0275 0xee419b85b30496) (w 0x27fc01585c310ea 0x5dc0b6815d01ce 0x10b41f983f502e2 0x9404081390856)) (q (w 0x27fc0de40d78152 0x35c127817101ce 0x4e401280a90102 0x35c1f9851881af) (w 0x4ec054879c81af 0x2a0206bc0d7004a 0x2a4266842b04a2 0x24641ea40e581ae))))))) (q (q (q (q (q (q (w 0x944522895f1032 0x2a407289bd0852 0x39601280d701c2 0x8b40f681b71411) (w 0x3941f98b5881d7 0x3ac3fc40d781ae 0xe7c4f740e58102 0x23431740eb882a)) (q (w 0x394075836306ca 0x20400581dd0096 0x9407080d70152 0x39606b8764811b) (w 0x92046c08d0a31 0x1fd421e415d90de 0x95c07141b7898a 0x15c0b4899c837b))) (q (q (w 0x1b542bc81b280af 0x244a0b4c3dd098a 0xda41b1843d13aa 0x5a412b83d9082a) (w 0x18c431b86530cde 0x28d20d9c077080e 0x10545148043085e 0x1dc12b88f307ae)) (q (w 0x194c539843e8087 0xc2c02181690cd2 0x22411981b306a2 0x8a2021c161080e) (w 0x101c1ee83f703ee 0x35c05480bd037a 0x940ae808d01b6 0x2cc12a8b1a8113)))) (q (q (q (w 0x2361ed8581073e 0xda41bc89d5036d 0xd8c31783dd011a 0x10c388804b01d6) (w 0x36c06b8407017a 0x940ae807701c2 0x38a021c0890152 0xda40db404b873e)) (q (w 0x12c1eb83db07ba 0x1dc02186c9089a 0x2a420380bd02ba 0x1d9401280db02c2) (w 0x11cc514404381ae 0x10fc1ee88e68097 0x2f407386d50276 0x10c06b80a9080e))) (q (q (w 0x1a6c19681508113 0x22b441c819f00ae 0x11e4542871113e2 0xebc21783a50af2) (w 0xac03e802d0162 0x22407389ff0096 0x10c06b80250152 0x26fc388404b81ca)) (q (w 0x3942bc808880af 0x1052025c04b106e 0x1a0a044c365073a 0x9540218a451122) (w 0x2241d2804f00ee 0x36440c80250152 0x10e01280a90096 0x9405487d913de))))) (q (q (q (q (w 0x58c02183da8097 0x4ac444804b004a 0x12e01280a90096 0x2c11780770f05) (w 0x9420380bd0af2 0xd8c1bc804301ae 0xb4054804b082a 0x12c03b83da8097)) (q (w 0xf6a044c0250086 0x94044893700fa 0xb72012c04b0086 0x155411140438092) (w 0x1bf2025c5890b1a 0x13cc0df4089818a 0x2360b080351306 0x33c338878911dd))) (q (q (w 0x3c430080f28153 0x4fc26640b1874e 0xd4c535815a81af 0x133206cc63907e2) (w 0xcb44ac40db8b56 0x55c3c4834e81c7 0x39e3c5815881cb 0x3ae23f847b0265)) (q (w 0x1c42099ca6702ad 0x112c25e415d94b2 0x121c242855882c7 0x6ce11f850a82d3) (w 0x19c20dbc44d0989 0xb1c42241bd8a9e 0x6f616381bc83bb 0x25b20f6c2c70ce1)))) (q (q (q (w 0x5a20fbc3270f12 0x162c26082530512 0x1e1c1bd878d0cd2 0x1fa447a8af50bea) (w 0x81e067816991fa 0x134a111c261055d 0xa0c52c422f9636 0x94615682ba8467)) (q (w 0x143a12ac1570dfd 0x2a041cf8009140a 0x6640df427f8b02 0x139c44989ee8503) (w 0x1403c85bd1376 0x215447e4283873e 0xa663928295819e 0xab64428a630e05))) (q (q (w 0x1de215fca490dfd 0x1c943a1873507f6 0x86c18c42d78ef6 0x1cd437f86e904d6) (w 0x1c6a10dc77b0e4a 0x18e430c834f055e 0x1bfa16dc4430cb6 0xa0c34142dd960e)) (q (w 0x2428782e3948a 0x4ac37f4311873e 0x101c14c43198622 0xda43c280fb110e) (w 0x1141cf831907b6 0x86a14cc31104fe 0xa0c14c8519020e 0xb8c09581310242)))))) (q (q (q (q (q (w 0x18f2083c27f0622 0x486157855704da 0x162a095c5530995 0x1c4210dc2c90a4a) (w 0x1ac384427f90ea 0xbc401f82f280d7 0xa0e5708350807f 0x130214cc05b018d)) (q (w 0x194c337843f1522 0x1092171c6310c6e 0x13141c0800f090e 0x19bc07980f10982) (w 0x2bcc01e86170bc6 0xbce060898d055e 0x1314007810f0161 0x3cc0ab87b30982))) (q (q (w 0x3042f185d10cde 0x121c29f87ca801f 0x16ec2e38271021e 0x2dc2eb85d90c1a) (w 0xe0c0088095084e 0x25614480f301e2 0x121c1bf81210135 0x1304262810f002e)) (q (w 0x1e1c33981570f66 0xa2404a85df0bca 0x185c315858d0562 0x304179800f0d2e) (w 0x122432b409588a6 0x7d414088748137 0x1ebc44082f6816f 0x1841c2826b0243)))) (q (q (q (w 0x1f6c311815900b2 0x18c41a942718f0e 0x1cec0d282710503 0xa2613583de84e3) (w 0xbce44c87b7064d 0x18a43d780bb05ed 0x77c4f940bb8c2e 0x8b411581a103c6)) (q (w 0x2ec2e8815900b2 0x9ac3a981a50e76 0x73c2c440bb8e3a 0xd0425a855c834b) (w 0x77e1938742839f 0x68e16581a30a85 0x1c42115c1c70bf9 0xb7c388422d8492))) (q (q (w 0xc460bc86e88597 0x1c940378339033d 0x233c188431982c2 0x58439280cf0eb6) (w 0x1de219bc16f0dfe 0xcdc19fc44b1636 0x131c0818310866f 0x1c9406780131652)) (q (w 0x10240b786ff02c2 0xc421a0c75b066e 0xd0439a86e10916 0x33c3ad83370812) (w 0x5bc37f81610e4a 0x112c1dd8510866f 0x1c442fe8a751026 0x7ec10c81c70b72))))) (q (q (q (q (w 0xbdc159830b0516 0xb0431285cf1132 0x23f457a85f30bea 0x1bfc06780ed0692) (w 0x1c9439a826b02de 0xc420fdc33702c2 0x5bc37f81fb0202 0xc5c11541fb8e6a)) (q (w 0x22640a682b31436 0x1e1c31285cf0cd2 0x23bc4e385f30bea 0x120c25586e90202) (w 0x33c076834903f6 0x9ac19b816f0dfe 0x5360b087250e6a 0x261a0fdc28f0b4d))) (q (q (w 0x1e4403384c506f6 0x2bd4509803d019e 0x23fc30b866f0cb2 0x54188421984d6) (w 0x1cd4135816f0dfe 0x5343bd81610e4a 0xa341458146802b 0x2bd415981c705aa)) (q (w 0x173c2f985e9019e 0x2d020a6c8fd0bea 0x172c05a814500a2 0x18840a6826d04ca) (w 0x17a407683490bb6 0x58439288fd0be6 0x5161f08b4080a3 0xc042d7812f0c85)))) (q (q (q (w 0x2d40a3830b0606 0x413082651002 0x1764028814d001a 0x19042e385c10c3e) (w 0x24f422382eb028a 0xd5c24b84490ef2 0x19a40bc86e90d66 0x23f42f987870bd2)) (q (w 0x1c9406780ed0692 0xcdc0b786ff02c2 0x600a80130ef6 0x52c37985cf0bd5) (w 0x1dbc35d80530352 0x15e40c182d50b9a 0xc2c192819f0386 0x9944008303016a))) (q (q (w 0x584392834904c2 0x1ba431085db01da 0xaca006c77902f2 0x1e1c3ed896d002e) (w 0xc840fd4051819e 0x23fc15981c705aa 0x1745a04053819e 0x173c320805280bb)) (q (w 0x25b426185f5028a 0x14434f805d0cd2 0x1ba407e8ac3001a 0x111c225844902f2) (w 0x3b40b087250692 0x4c3bd816f0dfe 0x188400080fb002a 0x102c00c85ca801b)))))))) (q (q (q (q (q (q (q (w 0x25b40338441007a 0x19cc33483f10ca6 0x1de2028c0cf0982 0x144225800d05d6) (w 0x5bc37f81610e4a 0x1554349400d8002 0x1dec16082eb0ef2 0x7c2028c0150026)) (q (w 0xc143ba89f51026 0x112c24e830b02c6 0x54009877b066e 0x146028800101f6) (w 0x10dc18185ed1005 0x119c25c883704c2 0x23442bc861b00a6 0x101c2dd85c908fa))) (q (q (w 0x25b4033805900ba 0x186432986a10e9e 0x19a433581bb07e2 0xd2425d84c10ce6) (w 0xcdc07681610e4a 0x3fc07d80130ef6 0x1de40bc86e901fa 0x5bc37f801500a2)) (q (w 0xeb42d441478002 0xc0c05a830b0296 0x186c029826104ca 0x1742dd85c90bae) (w 0x17bc30c86a112da 0x130c339866b07e2 0x51c22385c1028a 0x5e437480ff01fa)))) (q (q (q (w 0x1c941a4800d00a2 0x5bc37f80ed02c2 0x3ec00a80130ef6 0x125c18840018002) (w 0x4c3bd8001001b 0x16c418c4001802a 0x23d428c8a8507ba 0x1bfc0b08725019e)) (q (w 0x1dec241800102de 0x15ba00ac711001a 0x29d446b844b0582 0xce420b819f0ef2) (w 0x17d43c684830002 0x1cd40bc86e911de 0x33c006877b0026 0x5bc37f81610e4a))) (q (q (w 0x112c02387a680a3 0x2c6c4df8779079a 0x282407581d70466 0x1dbc28d874f020e) (w 0x9040c186bb148a 0xcdc00080510332 0x23bc3c386690906 0x4c39a81790dd2)) (q (w 0x1c94067800d0ef6 0x1460b786ff02c2 0x5e437481010029 0x343bd80130e6a) (w 0xcfc028816f0dfe 0x21f43cb400d8002 0x1d3c58d83d90ef2 0x1dba00ac36906d6))))) (q (q (q (q (w 0x19b43c68015148a 0x103420f841b00b2 0x6401e80030ca2 0x274000844112da) (w 0x11a433983f111fa 0x19a4329843f066e 0x1c94067800d0982 0xcfc0b786ff02c2)) (q (w 0xe53880018002 0x291405f80430a1d 0x146c3ba876f048e 0x41c3a780090a2e) (w 0x561238836801b 0x6614e880313b9 0x80c102890b1025 0x260c00c802703ea))) (q (q (w 0x15e400a8837006a 0x132a00cc00d02c2 0x19cc2a986190446 0x1bfa013c4c10d26) (w 0x3ec09387350512 0x28a021c47d1116 0x196c3bd88b10c32 0x19dc11d80dd0aa6)) (q (w 0x436980c5059a 0x2a9a028c1610e4a 0x3ec39a88950512 0x1bfc2ff806880a7) (w 0x4c09681230ef6 0x3ec00581b900a6 0x144203847d0086 0x314166800d0976)))) (q (q (q (w 0x643bc8a451416 0x1c9400086d30006 0xa1c334404382c2 0x120c028c4c10d26) (w 0xb340018a450086 0x1b4c06280190ef2 0x10e0b087250002 0xe440eb83291411)) (q (w 0x23a426c879a80a7 0x14ec3aa83dd0342 0x14e06280530a6e 0xa74005882510a5) (w 0x9dc0298013045e 0x145428d87750e9e 0xc021876f002a 0x1b4c00c8779001a))) (q (q (w 0xe0b087250002 0x6dc1e083c31045 0x1844044400d8376 0x29645a581a10982) (w 0x91c009806f02d6 0x201c2758330802b 0x161416680150ef6 0x1dd400686ff0eb6)) (q (w 0x436980030a2e 0x12a200ac1610e4a 0xf74281873502d6 0x2cb404f8a5d05be) (w 0x3437f80150ef2 0x145c3b78775048e 0x1d6c25d83bd0a36 0x1c9400086d30006)))))) (q (q (q (q (q (w 0x195c58d400d82c2 0xc3ad80351652 0x1c9400086d3018a 0x202a00ac77902c2) (w 0x213412e89ff009a 0x542bc88368033 0x136c0d540158ef2 0xe0400881d10ff6)) (q (w 0x3cc0448a1b0b1a 0x179430c86690d1e 0x1d9c474865b0ca6 0x81a021c2cd018a) (w 0x25430b8ad50222 0x1bfc466800f801e 0xb3402183690032 0xc3ad820d002a))) (q (q (w 0x1c9400086d3018a 0xe006874f02c2 0x12ec001800114e5 0x3a006ca890007) (w 0xb340b586ff0182 0x1de422981610e4a 0x1ba400086d3001a 0xe9c2d08498801f)) (q (w 0x1634260842306fe 0x4cc3c686690c56 0x55c06585f50f0e 0xb3447a8af30e1a) (w 0x83a00ac0c108a6 0x44058401982fa 0x3cc15884c50982 0x1e1c2f085cf0cd2)))) (q (q (q (w 0x6422982cd0bea 0xc3888015021a 0x3c374800d0ef2 0x58439286ff0182) (w 0x44a008c0010da6 0x1942f185d10126 0xabc4c68617007a 0x1cd4296826107be)) (q (w 0x1c4437f80c10022 0x58439282cd0006 0x1b4c006877908a6 0x3c3ad86e90002) (w 0x465228a84801f 0x3e374816b001d 0x76a00acad51489 0x4438840198002))) (q (q (w 0xb3402840038006 0x343bc801908a6 0x58439280010da6 0x50c44c40118006) (w 0x178c31280f10282 0xf656a86170c26 0x1dec01e80130e69 0x640018011092e)) (q (w 0x1de41668453001e 0x1c9400086d3001a 0xc2c193400182c2 0x19cc2a986390b6e) (w 0x1dea001c4c50f2a 0x362a98555123a 0xc8c04b83e31179 0x99410a81c5032e))))) (q (q (q (q (w 0xdc415782b103fa 0x1e5434c86390c32 0x1cd400687dd0b16 0x149c2c284830552) (w 0x3637480010e86 0xdc42c683dd08b9 0x19bc318868f098a 0xaa456a86170fb6)) (q (w 0x1d0c29387750b0a 0x23541b8400f8002 0x161400086310d1e 0x1bfc08483268023) (w 0x84c34c815b0c72 0x8c429d84eb0b1a 0xac43c380010e86 0x443ed82af04c2))) (q (q (w 0x136c1af40198552 0x1e342c6837f0392 0xac400c83530c6a 0xc1ee80110fb6) (w 0x124424a877b0eb6 0x1cd400688dd0916 0x1dd424182a9001e 0x3600087430a4e)) (q (w 0x70c12287fd0e21 0x72426d84f08033 0x67c4aa873513e6 0x1bc33e853b0032) (w 0xf741d3877b0c82 0x154c2aa84eb06fe 0x162c2c68557098a 0x18dc3ed878d0cde)))) (q (q (q (w 0x1dd424186310c6a 0x6600087430a4e 0x1f6c33789070021 0x1754008403d8c2e) (w 0x6c1ee855309be 0x171430280030b6e 0x9ac4f98215038a 0x1d0c2938775007a)) (q (w 0x4614282a90002 0x3e4388882108c1 0x13d41ca8a850576 0xa941ee883d0a76) (w 0x255400180310aba 0x1dd42c280110e6a 0x2f400087430a4e 0xecc23f40118462))) (q (q (w 0x1e541ee890d0a26 0x20b416b85550246 0x674008877b1652 0x3429387750906) (w 0x1d0c19381fd0616 0x1614154801906e2 0x27a45a940118002 0x1aa4486851d0346)) (q (w 0x3d434783dd0e22 0xc6c091858b0f2a 0x2ca441682d70aaa 0xc2c0cf806f0ef6) (w 0x641b8832703fa 0x149c3ba803d0b0a 0x4415480010e86 0x208406786fe8023))))))) (q (q (q (q (q (q (w 0xa6c54282bb0e22 0xaa41b882310a76 0x1dea018c0010b0a 0xf743ca85550006) (w 0x1dd424180110062 0x1d0c00c800d0a4e 0x22ac13740038002 0xaca006c4d7003e)) (q (w 0xa74388401184d6 0x25cc09b856c8033 0xf64bf875e8063 0x25fa021c3131309) (w 0x8c41a9404d8c9a 0x14e088816880a3 0x173c3f2821b087d 0x26c39c405d8f1a))) (q (q (w 0x43c0e640658e5e 0xfc42f282c711a6 0x196c38c872b0c72 0x1a6061897f167e) (w 0x178c2e886310399 0x2bcc30b87db021a 0x1cbc163826b15aa 0x30c034873d0e3e)) (q (w 0x226327809880d3 0x72a032c0650e61 0x10d403240938696 0x1f9402e803c80cb) (w 0x2563f2899b007b 0x4204bc11b01c5 0x33c59f4011819e 0x26e11f81ea8133)))) (q (q (q (w 0x27618982f30e49 0x9e01380830cd1 0x1ba452388cd0eb5 0x27e4cc896c8107) (w 0x18602c870900c1 0x1c9c3bf83131131 0x289c00140a38e8a 0x1d9439283bf0592)) (q (w 0x1cd43bc87430222 0x5ec36940b18b02 0x1c944368289067a 0x160439a81110ef2) (w 0x2c63ad8a450162 0xf4a05ac63906a1 0xe641ee87e5161e 0x1ea423884030bea))) (q (q (w 0x9c205fc4090222 0x1c4405d82310492 0x54c39686f7102e 0x5ec1aa40b18162) (w 0x13ac45383528177 0x8a40fc863507ba 0x1cdc398843500ba 0x2ec36340c1819e)) (q (w 0x111402e80690bea 0x33c06083f301ae 0x1cdc38c86750812 0x1a62c080b10e56) (w 0x112c13582c90965 0x2a8c1ec40bb8fe6 0x41418789168183 0x18e42dd85c90522))))) (q (q (q (q (w 0x1eac358867300b6 0x16406083dd07ee 0x1c8406480cd017e 0x54c05d8099167e) (w 0x26205fc4090222 0x2fc38d873f0896 0x26439240bf8ef2 0x2fc1f980d7088a)) (q (w 0x1a62c080b100d2 0x1b1c36e817b00c9 0x102437880cf0f9e 0x1cdc38c87390aaa) (w 0x1962c080690e56 0x28c31485d112e5 0x2bd2051c1110e4e 0x274394826b0592))) (q (q (w 0xc43a3409d8222 0x194051809d0e36 0x1d6c52280690b02 0x254c3c785868063) (w 0x14e429a823109d6 0x11742c340658aaa 0x1a9431c878d12a6 0x19428185a50d4e)) (q (w 0x1dd2032c5550626 0x75438f40698062 0x2763af875d0eae 0x1cdc33a85270e61) (w 0xa6447540b1886a 0x79434383f10f52 0x2bd205fc26b0b8a 0xc3c18680bf058a)))) (q (q (q (w 0x44426b82390506 0x149c39040bf84d6 0x1de457380bb0132 0x54c03480b10222) (w 0x1604018809d0b02 0x1c9c05f87368063 0x1a441e28af28133 0x167c04c86bd030a)) (q (w 0x1c9c051811104d6 0x1c9204ccae70e6e 0x1cd408880991392 0x1d6c018858100d2) (w 0x1d92018ca450e86 0x31c085406983aa 0xb0c31485c50ba2 0x26611b82350126))) (q (q (w 0x112c24e80d50e51 0x28e067805c813b 0x2c63bc858115cd 0x1c9422580cf001d) (w 0x1cd405880bb8eca 0x29143a187790b02 0x112c0138a1a8163 0xcec0184027819e)) (q (w 0xf2416d40bf8162 0xbcc0fb80cf0d5e 0x1cd4392826b0592 0x10b4459830b0ef2) (w 0x106446c8315080e 0x2c42c0803102a6 0x63c17940c1817e 0x1d243bc87350e4a)))))) (q (q (q (q (q (w 0xd3a060c5810182 0x10b418a40c78aa2 0x32620c88b311b2 0x32439a88630ef5) (w 0x1a441e280c70616 0xc4060872502f6 0x1b2c05f85810162 0x284a05fc743148a)) (q (w 0x1cd413587910bf2 0x111422b8691078a 0xfcc20c89970e4a 0x16040588031017e) (w 0x18c42f883708183 0x1dd437487db02fe 0x1de416489c715aa 0x30439a8725019e))) (q (q (w 0x30652280b10b02 0x1cd2064c5810e49 0x32e3a480e5031e 0x110c325844f06d9) (w 0x5c20389a900ce 0x194c07d86f308fa 0x18c407281f70fb6 0x1de43bd83fb0626)) (q (w 0x2c2406584a10e6a 0x135c06080c9019e 0x2fc1de80b10062 0xc615d80178e86) (w 0x2ea00ec1ff0039 0x1a0c0b287250592 0xc439a8779002e 0x188c09040b18eca)))) (q (q (q (w 0x5c41b40bb8fb6 0x7600e82ba817f 0x10fc3ad840700c5 0x30c32980fb0222) (w 0xfcc2ee892911a6 0x7c15d88ab088a 0x1a54060c4570da6 0x1cd400f83f31156)) (q (w 0x1de405880170576 0x5ec37440c38ef6 0x30c41b40cb8da6 0x15c41a740c3802e) (w 0x1961318064819b 0x128402c896b0dd1 0x75c3d8813d07b2 0xfc44a982311566))) (q (q (w 0xff446486a70c72 0xfcc38880650906 0x1cd418982bb150a 0x167c05880170ef2) (w 0x1d0c00b88370186 0x2c643e83d880cb 0x562036c06d0e21 0x199c04340c38ba2)) (q (w 0x14a06ec3f31406 0x1c9415f844b0592 0x2a040a987650eb6 0x2b02029c0650e6a) (w 0xe3434a8913074a 0x7c15d83f31156 0x1de405f801700a6 0x3ec171401f8ef6))))) (q (q (q (q (w 0x9f4203812a80a7 0xcac2a588830b16 0x89c24186e90d32 0xafc22580270152) (w 0x54c00e87250592 0x265c1f380c0804f 0x28ac0fa80270eca 0x1de401881070d06)) (q (w 0x19400f80170e6a 0x7e3bd8017106e 0x1c92013c51d0369 0x1d94244801d01aa) (w 0xc4c00b87790eb6 0x254a054c735003e 0x18c40e982f50292 0xb24167808f0c4a))) (q (q (w 0x2c2f9878705a2 0x1e403f87a9128a 0x1d6c06e811100b2 0x19401880a90ef2) (w 0x9c38883130b3e 0x54c00b8735003e 0x392013c017106e 0xb2422582bf00a6)) (q (w 0x1d9400e872507f6 0xc4c00b81530ef2 0x760138735003e 0x16454081f70e49) (w 0x743bc82bb01ba 0xc4c2cf8065002e 0x5c41b8735003e 0x6cc0cf401d8e86)))) (q (q (q (w 0x43b2401f89f6 0xc60c384dc804f 0x33c47781810dd1 0x2b52029c765053e) (w 0x14c2fa85cf0062 0x43b2829f019e 0x231a000c735148a 0x236c2fa853f0f1a)) (q (w 0xb34067896d0fda 0x62bc80008063 0x14e1fb80730fc1 0xe42032c001106d) (w 0x2acc2ad87e1044a 0xfcc0008161048e 0x40328683004e 0x637f80010576))) (q (q (w 0x1a6a032c8bf0e21 0x2039c7110102 0xff2000c02702ee 0x45429484cd09f2) (w 0x1fc388407987e6 0x2060dc871080ff 0x7ca047c1af0e21 0x7bc38840a9841a)) (q (w 0x3061108710817f 0x1c42071c1b10e21 0x83412d40eb8486 0x3c610f871081db) (w 0x1c42079c8950e21 0x26d438840f5911a 0x3fe426871081fb 0x1c42080c35b0e21))))))))) (q (q (q (q (q (q (q (q (w 0x29c3884105943a 0x4264088710814f 0x1c42085c9c50e21 0x2b64388410f9556) (w 0x44e56887108223 0x1c4201dc03b0e21 0x1ee4388412185fe 0x4ce23287108257)) (q (w 0x217209bc48f0e21 0xe443884141841a 0x51644787108287 0x1c420a3c2e10e21) (w 0x10e43884149856e 0x5363a887108297 0x1c420a9c3770e21 0x27dc3884157835a))) (q (q (w 0x5964d5871082c7 0x1c420b4c8250e21 0xf3c388416b9496 0x3be077871082f3) (w 0x1c420bec25f0e21 0x1f84388417f8b86 0x63e2a387108307 0x1c420cbc2510e21)) (q (w 0x159c388409b8136 0x6a60e087108347 0x1c4203ac0750e21 0x3643884117822e) (w 0x11e023871081b3 0x1c420d5cacf0e21 0x1ac38840b7816e 0x14e029871080d7)))) (q (q (q (w 0x1c42030c0610e21 0x2ec388401f803e 0x6b60d4800a8177 0x2ec05e80fb0211) (w 0x194c04440bb95aa 0x3543ee86310846 0x422044c2c9064e 0x18c405e86230716)) (q (w 0x6be189894f10c6 0x1641b4839907b5 0x19740ad844308d6 0x19cc33483f10ca6) (w 0x25cc3e681d28363 0x14e11680528367 0x4ee09d890f1445 0x6d61a787df11fd))) (q (q (w 0x1f0c261879f0125 0x49e0938108836f 0x1bfa0dcc0010e85 0x1ba20ddc001003a) (w 0x1dd20e0c6d303da 0x1ba20e2c77900d2 0x1b4c06281bd02da 0x5c37f81c502e2)) (q (w 0x1cd40dc88370002 0xb1c062804c802f 0x20dc2bc8016809b 0x5c5228836802f) (w 0x21a40798108802f 0x45c4e8876881e7 0x27ac0fa8009020e 0x21a400b806f0552))))) (q (q (q (q (w 0x9ac3ed80ba8013 0x2205dc8690592 0x19c411886e902ce 0xb2405d863106a6) (w 0x1cd40dc87790576 0x256c3d540098376 0x185c30c866f049a 0x1bc0ae81a113e6)) (q (w 0x6e41648735002e 0xe9c303801a822f 0x13043d581c906fe 0x19bc12687af0aae) (w 0x18dc31c87db0f1a 0x8c41a986310c6a 0x135c13582b9022e 0x1cd400487650592))) (q (q (w 0x142004c7790372 0x21a405d81830c62 0x6e16482a907e6 0x14616480010679) (w 0xc2c36980c5018d 0x12fc0cb83630aba 0x5c4028849f0832 0x1bc164801b02da)) (q (w 0x240dd8a0b002e 0x263bc81b90e6a 0x42c05883b905d9 0x16fc30580ef139e) (w 0xaa44348a091136 0xaec00b8a4500de 0x2600481bb148a 0x291400780c501a5)))) (q (q (q (w 0x2912007c77910da 0x18dc33784c10006 0x112c00786e90ce2 0x1d9439a886d0ef2) (w 0x240dc8001150a 0x31400a400f8376 0x1b4c0e086310fb6 0x2a1439a817102da)) (q (w 0x6ec00481b90592 0x23fa004c779001e 0xe9c10c400f84d6 0x185c33784c1098a) (w 0x1c42228735001e 0x243b78b1b0a36 0x2f4079400f802e 0x564f98ad50342))) (q (q (w 0xd4c1ee82310305 0x1f6c3378631098a 0x1bfc43480150c2e 0x2a140008743001e) (w 0x1c422282bb0e6a 0x243b78b1b0a36 0x14d2007c2a9002e 0x116428383e90b2a)) (q (w 0x1c400782c70da6 0x1dbc3b282bb0a36 0x2400b80010e86 0x3c2bc8008801f) (w 0x1d6c02686d2801f 0x34222811508be 0x1d0c3b787350576 0x3c00480170002)))))) (q (q (q (q (q (w 0x242bc80091636 0xd844c887ba8013 0x1bfc16481ae801b 0x243bd801d0ef2) (w 0x1cd454280010e86 0x6bc15f400f8576 0xaec54282a910c6 0x43a180090ef6)) (q (w 0x1f6c00840158e6a 0x30a008c9530c62 0x264314810d00b6 0x78c50b401b8126) (w 0x188c0ad82f100b2 0x4431882ab0f0e 0x1dbc35d801b12a6 0x461358313150a))) (q (q (w 0x11bc13f82570eb5 0x42c1cc896f09ca 0x125c0db83dd00ca 0xb1c36981670dd2) (w 0x5400886ff10d2 0x1cd400b82a900a6 0x243bd80010e86 0x463b282bb150a)) (q (w 0x3bc09d804f016d 0x1bfc0b6886900ca 0x3c03c875b0366 0x1d0c004877b0552) (w 0x1cd41358a850002 0x5c00882bb07e6 0x25c2008cb1b001f 0x22200ac87d0d02)))) (q (q (q (w 0x112c24984d909de 0x3c23480d51642 0x5c43480dd0eca 0x1bfc1fd86350f1a) (w 0x1de415d8a85003a 0x43a187350626 0x1dbc16980090ef6 0x5c43480dd0eca)) (q (w 0x1bfc1fd86370cde 0x1dec15d8a85003a 0x1cd400087430012 0x1072000c0110ef2) (w 0x21cc06683ab089e 0x1de42aa88c90086 0x1aa43508899007e 0x18c431980d10c46))) (q (q (w 0xc4c135894f10c6 0x6e4004877b1612 0x15e40008a450e6a 0x2639280018002) (w 0x641b80010191 0x41c43781270015 0x242bd81ba801f 0x5e15e860a8023)) (q (w 0x1d9200dca9f1095 0x763c38669098a 0x1b401fc0b30ec9 0x195400b86ea8087) (w 0xfcc0438695074a 0x4036800f0086 0x3e00888690012 0x400780dd0085))))) (q (q (q (q (w 0x15ec00888690012 0x2a1400485810012 0x14aa000c0090b02 0x1dc37583d9017a) (w 0x464b783d6801f 0xaea00bc2310f8d 0x600485810002 0xb9440440098026)) (q (w 0x44d683090202 0x10e13980008027 0x2026c2750001 0xc94000404f83d2) (w 0x16e197800080a3 0x2036c32d0001 0x4c400040778422 0x24e09780008113))) (q (q (w 0x204cc1230001 0x4a400040b1825a 0x2de17e80008167 0x205dc11f0001) (w 0x49400040c38232 0x32608d8000818f 0x2068c3010001 0xc1c00040d3860a)) (q (w 0x406181800081e7 0x2086c3350001 0x22a400041178612 0x2fe05f80008233) (w 0x208dc27b0001 0xbe4000411f84f2 0x49619980008247 0x2093c2fb0001)))) (q (q (q (w 0x191400041298c06 0x4be42b8000825b 0x2098c45b0001 0x69c000413b92ae) (w 0x59e4eb800082bb 0x20c1c7d30001 0x28dc00041a79006 0x4160828000835f)) (q (w 0x2074c0e90001 0x29c00041b395f2 0x6de55f8000814f 0x20dcc62d0001) (w 0x2b5c00041bb9442 0x4460888000837b 0x2089c1130001 0x269c00041c18f92))) (q (q (w 0x71e4fa8000838b 0x2095c12b0001 0x4dc00041338266 0x5060a08000826f) (w 0x20e4c87b0001 0xfac0004145828a 0x52e0a580008397 0x200cc0190001)) (q (w 0x135400041cd8c7e 0x74e286800083a3 0x20abc1570001 0x13dc000416382c6) (w 0x75e134800083ab 0x20edc4ff0001 0x2ac00041e38cc2 0x79648e80008157))))))) (q (q (q (q (q (q (w 0x20f4c54d0001 0x5f400041eb8596 0xe601c800082fb 0x20f6c9ad0001) (w 0x2bdc000418f831e 0x26e04d800083df 0x203ac0750001 0x2074000407b80f6)) (q (w 0x25e04b800083e3 0x67a000c7bd0001 0x7d60d981f38b7e 0x9640eb41f983da) (w 0x5a40fdc1ef00ee 0x4640f4819f16ae 0x3ac0b541e9817e 0x5ae05f84ae81d7))) (q (q (w 0x1d4a0b4c9e102d1 0x112c381877310c2 0x11fa0fec43b0fe6 0x67c1d189e106fa) (w 0x7fe05f805b0832 0xd9a101c22d0321 0x1fc43e889f0d02 0x93c00582bb040b)) (q (w 0x2fc41b81d704b2 0x822103c4d104ee 0x8140cf824f0402 0x2c15d820182d2) (w 0x9dc10382098126 0x134405f88370136 0x196c1f882dc840f 0x1d2c38786b6841b)))) (q (q (q (w 0x7f439086fb0ec6 0x202402c8407041a 0x28bc07581690526 0x9dc03b804f026e) (w 0x2fc10380b70246 0xf3402340eb906e 0x67c0f984810286 0x7b408b80af145e)) (q (w 0x11e04d81d50026 0x67a057c2c901cd 0x55c10440e780b6 0x4de268809b022e) (w 0x2c02482670305 0x67c577889b011e 0x4dc027811b145e 0x20dc04d80eb04ee))) (q (q (w 0x30450783d88093 0x270c210820510fa 0x23e01a860900aa 0x64a075c06d0321) (w 0x46e080829701f2 0x6fc015802101d6 0x165c1e685e702c6 0x14e429b819f12c2)) (q (w 0x86029809b1306 0x1ba43bd8a731345 0xa8407c87650e86 0xb4011811b00da) (w 0x167429983d9141a 0x30451c812f0ad2 0x84118879913c2 0xd8c1b289c30a26))))) (q (q (q (q (w 0x26c023808f002a 0x20dc02480531636 0x14c0b18190802b 0x2282010c16900fe) (w 0x1dec47e831f0f0e 0x1bfc39287430dd2 0x8411887990057 0x49c00582050aca)) (q (w 0x3ec0838049106e 0x8600a80930132 0xf74005807f07b1 0x1fa447e8369003a) (w 0x1bfc02a84450e4a 0x44c11887990056 0x3ec04c80930042 0x41c0248837002a))) (q (q (w 0x15ec01f40158576 0xe401f40218072 0x5601080148057 0x7fc1d181bb095d) (w 0xaea010c419017e 0x1341da4015802a 0x27ec0bf403f8246 0x1fc0fa404780fe)) (q (w 0x1260ae81ed0016 0x79c03f889f1615 0x20c02ac10d031e 0x5413b87250dfe) (w 0x2c0c3ad4083906e 0x7942d183dd003a 0x16442ca8991001a 0x1c42228725071a)))) (q (q (q (w 0x1d9200ec3bd0dfe 0x20dc00a801d0106 0x15542448574803b 0x1de43ad877b03d6) (w 0x1c9400a801d106e 0x8c402381328107 0x18e419383530616 0x94c46e86730dd2)) (q (w 0x1d0c22582c90eb6 0x1de43ad877b03d6 0x740be8837002a 0x2c02041c7250106) (w 0x1e644c182e9034e 0xecc4e683d2811f 0x26c42785390a26 0x185404b86e88133))) (q (q (w 0x6fc1ee85e700b2 0x11c0cf80990016 0x1d6c04d817d1306 0xe64204846a81d7) (w 0x1d6c24480c107ae 0x102449088fa81f3 0x2c6c2d485031422 0x3ca086c3dd0912)) (q (w 0x23f447f80fb04c2 0xf7407c810d0616 0x1974350866f0986 0x18cc31b87870fb6) (w 0x3ac11883530c62 0x23c3a187251636 0x1d6c3bd84890136 0x18540e286e881d7)))))) (q (q (q (q (q (w 0x15a405c8059054e 0x1341ee887d0bce 0x67c04c800b037e 0x5f404d8983008e) (w 0x4c40e640998eb6 0x10240d840b98b3a 0x12243928b1b019e 0x33c4c540f98eb6)) (q (w 0x212c1eb83690732 0x1224392817d0182 0x1a84086411b8eb6 0xd4431886330cba) (w 0x54414b8a2e821b 0x131c1d880fb01e6 0x33c20483a5133a 0x2e437484f911f6))) (q (q (w 0x46c086830b063e 0x8c407c84c307ba 0x111407582c10132 0x1c9458d805302fa) (w 0x122404d808f0e86 0x94a04cc75b0ef6 0x1d6c3bd809901f2 0x7441b80830dfe)) (q (w 0x5615d8765002a 0x44200ec2bb0056 0x72041c19f024a 0x1d9200ac0150af6) (w 0x8c436a876105c6 0x75c03b82d902ca 0x7a405e80250e86 0x134408380490212)))) (q (q (q (w 0xaec00a82770162 0x27f453d83a4803b 0x209c4348a7900ca 0x21a400d804714f2) (w 0x1e644d1874280cb 0x20dc3748a470ef6 0x19406180470462 0x6c0168109024e)) (q (w 0x5f407780ff10d2 0xaec3b28015003a 0x7401582ba803b 0x654566808c803b) (w 0x26e441b805300e6 0x15c053800b029e 0x11f44348107003a 0x540588109004a))) (q (q (w 0x284425280728057 0x43c16c83b9106e 0x11f401588b702ca 0x2c400e8109004a) (w 0x6a015c2bb002a 0x5f408480ff005a 0x5415d802d90d2 0x2cc03240578056)) (q (w 0xc7c05a4073802a 0x1e6405287430cc6 0x20dc3ad877b0dd2 0x49c0398b1b0462) (w 0xac00e80ef008e 0x31c00580c301f6 0xaec00a80570166 0xd9a00ac01d0af6))))) (q (q (q (q (w 0x11f200ec13914ca 0x72015c49b049e 0x13440fd83e700fe 0x5401581070092) (w 0x156a00ec2770576 0x7b40cf402b8286 0x15e02781bc808f 0xaec2ad84fd078d)) (q (w 0x15c0cf89e100e7 0x5441b8119003a 0x1cc429405784ee 0x37415d4073802a) (w 0x20dc02b80730182 0x15e00e80150232 0x65a024c17d0091 0x12441b809b047a))) (q (q (w 0x9dc02b81ed022e 0x24c10081ee8093 0x24ba02bc0b70232 0x115c1bc80e901b6) (w 0x1a540c58b1f026a 0x541f9800900aa 0x374060807280ab 0xfcc02b839b00aa)) (q (w 0x464093883700a6 0x5f413b8049002a 0x26f4455405589a2 0x4dc2658387015a) (w 0xac517804f0262 0x542688055106e 0xe12015c2770092 0xaea024c15911fa)))) (q (q (q (w 0xd4047402b8056 0xd601588370136 0x265a027c76d0de9 0x20dc15d8079022a) (w 0x3202ac0150056 0x3622a85950b22 0x67c20085ed0315 0x15e09d84cd03ca)) (q (w 0x13e400f8a1f0315 0x1f5c25684c90346 0x344e580570962 0x26c01a80150056) (w 0x4741fe401f906e 0x16544b7403593fa 0xfcc01a88ab1582 0xac00f8055006b))) (q (q (w 0x7e15d8837002a 0x7600f80b10039 0x49c03280dd106d 0x21a40be802d01de) (w 0xaec00e801f002a 0xd1c09782a2803b 0x42c0878389014e 0x72403187d51176)) (q (w 0x2c6c0bb80250366 0x5b4434802d0212 0xaec00e801f002a 0x19401a8836804b) (w 0x2cc00a80ef024e 0x9400e801f0162 0x1044173401d8576 0x1a2a00fc49f00c6)))))))) (q (q (q (q (q (q (w 0x16c041841113c2 0x30429c402580c6 0x7bc01280dd0416 0x4ac0f8811707ce) (w 0xfcc00e8039020e 0x30429d4025802a 0xe405f801b141a 0x541f9839b003a)) (q (w 0xd0c0db81168037 0x6c090813d0a76 0x541f9801d004a 0xae2bd801c804b) (w 0x9615d8837004a 0xaea00dc01b0575 0x9404981ef0072 0x6e41b801b003a))) (q (q (w 0xb60f180e701a1 0x4f437480170a75 0x2c04980c90eb6 0xe406e83f3008a) (w 0x1de415d87430ef6 0x4840b08025005a 0x5441b8a810036 0x28bc5764015803a)) (q (w 0x20dc00a8043023e 0xac012801d0036 0x24c044800a802b 0x1a40138742802f) (w 0x6e3ba87250ef2 0x1bfc5a780310da5 0x2d5c2f380590ef2 0x61c392819f01c6)))) (q (q (q (w 0x5408c810100a2 0x148c048401d8036 0x1dec1648555019a 0x7c39287430ef2) (w 0x4041ff830b03a2 0x40c072401f8eea 0x408086e90616 0x1f3c4d980ca8003)) (q (w 0x1024000877b0aaa 0xafc3ad87430592 0x7c39287790dfe 0x1402000c01b003a) (w 0xf64274838f0c8e 0x6e040837500fe 0x54505800103de 0x45c3658015148a))) (q (q (w 0x66c3d185fa8003 0x2041ba807f1082 0x7600a81ef0496 0x179c02c84dd11b5) (w 0x38c5ab8027030e 0xafc00e804d033e 0x413087250dfe 0x291436580150232)) (q (w 0xfc00e401f802a 0x19ea012c1190002 0x36435186870cf2 0x1dec1648555036a) (w 0x1de437f82bf0e86 0x70c07180250e4a 0x135c00e804d033e 0x408c8261002a))))) (q (q (q (q (w 0x5452286cb003e 0x7b400c819e8003 0x6600080150356 0x1d0a00ec0950be9) (w 0x16437f872503ee 0x34c0fc830b003f 0x600c80010ef2 0x40200cc1db008d)) (q (w 0x2cd40cf81a70076 0x46400080150012 0x13a407e83d8804b 0xae040837500fe) (w 0x1b7c39f866906ad 0x25b40fb87870e8e 0x1bd44338090805b 0x179c02c8779005a))) (q (q (w 0xc2c59384eb09c6 0x37c225849c805b 0xb201ac7470e7e 0x282c0bc819f012e) (w 0x125c24e40398232 0x1ca436d87f30e42 0xf2c274403b8e4e 0x14cc27083d8807f)) (q (w 0x27bc1ce820b007e 0xfe00a80c101e2 0x67c04b80390075 0xc2c08c8a0b02f2) (w 0xffc10585388073 0x9401f803907e6 0x4505802b03de 0x20c4072403f802a)))) (q (q (q (w 0x1bbc01a809d0592 0x40c14a4035819e 0xd43af86ed0812 0xab4060876906d2) (w 0x25c377803b0072 0xc2c08c8179033e 0x5cc10540399416 0xfcc2ad853909c2)) (q (w 0x1da427080108087 0xe41f980430182 0x7bc0128101007e 0x5e40cf81bd0056) (w 0x4640008a0b002a 0x67c01581ef009a 0x464000801502f2 0x27843e840119416))) (q (q (w 0xec101802c8073 0xe40cf806d0616 0x77c030402d8232 0x138c32d87ed0c72) (w 0x1c944b78067019e 0x22ec530847f088a 0x1044016893507f2 0x20240ff840702d6)) (q (w 0x2fc08c8001002a 0x94008830b0dfe 0x6f40a4819e805b 0x197c464403f8232) (w 0x18cc350875b0ef6 0x1de4022c743064e 0xc2c016806d0e4a 0xe40cf80250202)))))) (w 0x45058011007e 0x16c119002a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666024536669110318),(1,36574249231379782783402039),(4,2072769),(6,1139547611097473241),(7,12618509808949951291480),(8,614080828112098718648068104238),(9,66196289502207916655927342),(10,1884206),(11,14698111110),(12,9334872249898978459763),(13,74962256293718162045722670),(14,710652543994269555294573355030),(15,7084369466307665403964),(16,42041866001032965319858502171200741422),(18,74960522079068611748773934),(19,1835201),(21,8892371099300633042990),(22,614073272178152174626049777710),(24,36574249190826491590680590),(25,1062220261596219721606050283575),(26,343041848662228666398553370950377937494047),(27,7674737334260475486223),(28,1135039612752044078),(29,623996741465608851481675923510),(30,1042420474522404676951280640022),(32,34760380886611373018775630),(33,76171219006820388884160688),(34,623987673341253008213689204791),(36,10552465451750323904538),(37,931007081019835621766788350008),(38,12148170899),(39,9298023791149957226526),(41,1085481321864765486),(45,16980091061),(46,127243907144467898371072022),(52,1008872844568305719),(53,1085458779393286190),(55,139104395567159),(56,1139547611097399374),(58,74961924031618763497300014),(61,1040426082593824814),(64,127004801294382),(67,1085491219147604110),(68,14698111115),(73,14698111123),(74,1042420474522751468967538647062),(79,252231818252902414),(81,127243907144467898371072031),(82,12765709912188456771610),(84,94569476735023),(85,8043627186336402997391),(87,36572404367796484641603598),(88,14698143899),(89,10671579275),(91,12013887643),(93,10537361547),(95,11476754478),(99,10671579283),(100,10537361555),(105,12617859226),(106,4464548965583463874615),(107,9335092956520511045839),(108,130872344585080844925001750),(110,76171477306276167078764686),(115,139100905898152),(118,1080969475564634159),(122,103915459821614),(126,8892380109248801128494),(130,103365905563694),(131,14698537099),(137,986385086827159598),(140,11611234350),(147,12684976283),(148,10671579270),(150,932345738851147919),(156,123709286916303),(159,9335092956520846590159),(160,97866870767663),(162,98966717947950),(163,8892199941622327353390),(164,8892371099300566212654),(165,1135039612819210286),(166,1085494515199189038),(169,1040445324785672238),(170,4243161005204909056029),(174,93468824330354),(179,12617859219),(181,66196289452659524124958766),(188,8892371099300633321518),(210,62476170260689030679217743843805241388),(211,12953559208),(212,1040424983082360878),(214,8523161461411439263790),(215,120409141100703),(220,8043694750227223527580),(224,10537361542),(227,132504104665261),(229,139104060088490),(231,1139543210299138205),(233,139103322087597),(234,819748601005752435),(236,4464630029824718749721),(237,1139510772894089331),(238,11806208971389616201745),(245,8892339555955796303918),(246,12148097178),(247,94018043166766),(249,810742502336348206),(278,132503030603822),(293,819754100241612915),(298,157240766185494),(320,226503757856816),(330,369333656042594330),(342,614085966415816501887991513118),(346,995415378376646854),(348,16644833369),(403,1441218405574606903),(417,132503030833198),(418,1117024664016519257),(430,9335174029560409325768),(439,1085494517682487497),(441,8560329705973458714759),(468,1013430876934668495),(471,113813212414094),(474,76473708756653131980701811),(488,1139547611030061237),(504,3547423),(510,1135039612819579088),(511,1013430326574817395),(519,626472622171535567917967384691),(537,1135043461982658675),(561,100066162573335),(595,9335169526510873321587),(611,3394610782210705539094),(674,1666451716680081458),(676,1049465718582886446),(686,9335137989766931775669),(687,1040445326933418126),(688,1117015867520663641),(697,1558308699163549722),(711,15201202598604196814873),(743,3449143),(755,96768164479022),(765,127558852591782),(773,93469629595694),(809,3383639),(841,544999333096554552),(846,1135039612819472588),(869,1966286),(874,136354475475033),(887,1135030266030686301),(888,4464634546622512422937),(901,9298167939323516395550),(902,2066283055127776673814),(952,12765849529276074516511),(963,3383583),(966,3449209),(972,132504104607790),(991,4612208486566060326968),(1003,139103322218696),(1035,1687599),(1039,3416411),(1045,927828394523099279),(1046,138548934615101),(1047,2398328957551734079502),(1048,8265123215508995563547),(1075,9298275992726473170974),(1076,113810124955694),(1078,136352327213111),(1084,2398328961401165758495),(1090,9150449851754554531870),(1101,96768432914478),(1109,1085491220020134095),(1117,123709890977992),(1134,4612122915974116999197),(1145,114363102093451),(1150,157233854013466),(1177,1085495067505336465),(1178,1135039612752502985),(1206,157233854013454),(1263,1040445877024710791),(1285,1859699),(1293,193522167455836),(1297,932332544376094855),(1302,10671562780),(1303,132503232192558),(1312,1139544862250991788),(1314,1892466),(1327,67705675614545858762571806),(1340,981898531710288010),(1346,1884207),(1347,2039855),(1350,1139531664017686696),(1366,824246153319178382),(1370,76171219033841986648457388),(1371,8892272009660182266008),(1398,792727003308638254),(1399,96768433111086),(1402,252231819058208794),(1408,1085473625686343726),(1423,981871590655615111),(1427,1135039612819316912),(1435,1966127),(1437,1499183),(1445,119857237205085),(1447,10201538649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c9401fc82d0089 0x11e27a8372808b 0x2bd43398a1b1061 0x33c3a182c901b2) (w 0x73c39287790dfe 0x7bc04080470fae 0x67c546804d0906 0x400a81490042)) (q (w 0x440128a0b0232 0x1512010c02d04c2 0x33c16480d90d0e 0x15543a186ff0e4a) (w 0x20413080250ef6 0x1340b581ef0ef2 0x540008039033e 0x44010802d0232))) (q (q (w 0x8601a803a8023 0x219c36c848d0f7d 0x1bd444286f90e0a 0x28bc2a48b26804b) (w 0x53400c80d303da 0x600080150022 0x1d0c392803f0ef1 0x66164809e8023)) (q (w 0x600a80011489 0x1d0c05180690689 0xb639288fd0bea 0x1c94067801d11f9) (w 0x4e406b801d888a 0x1bfc0168a410ad6 0x49c08c80fb005b 0x282c00d81ef0126)))) (q (q (q (w 0xd600a80090002 0x1dec3ad881f0149 0x1bfc39288fd0be6 0x24c01a803b8dd2) (w 0x1de400d81ef0192 0x407d8a0b002a 0xd41da803a806b 0x6c0f780930192)) (q (w 0x49c08c80fb002a 0x6e3658a0b0002 0x162434c83f104a9 0x13ac3bc877b0aaa) (w 0x51c0a582c108c6 0x103c07d87991602 0x4640158149033e 0x7bc0408047024e))) (q (q (w 0x6c50580010126 0x113c0d24035802a 0xc9c2aa831d06a6 0x1e3431882c90146) (w 0x1c943bc87430ef6 0x1bfc02485f50f0e 0xa142078035007f 0x11c0358149033e)) (q (w 0x24c0f780810056 0x46407d801509ae 0x14845058001024e 0xdbc2ae40358036) (w 0x129c1f983a5027e 0x49c05f80090322 0x4640bc819f00a6 0xac0f780c9006a))))) (q (q (q (q (w 0x400a801b1416 0x6342708ab4809b 0x51c55b814b0a72 0x1582028c0150f32) (w 0x17d404a881f0ae6 0x15647e80cf0be6 0xff202bc6ef0e4a 0xa9a030c2b509c2)) (q (w 0x22ac219818b01ee 0xab2031c3f300c2 0x18c3778057009e 0x324050804d00a2) (w 0x5e4015819f03de 0x46407d801500a6 0x282c00080b7024e 0x11a015c0350036))) (q (q (w 0x3240e781ef0102 0x2d2c02a4047802a 0x3f2026c7250eca 0x61426684e9010a) (w 0x11140d083690906 0x1c3414a84c70da6 0x10240ec85f5007a 0x1d6c47e80cf0592)) (q (w 0x2fc02687250ef2 0x2c7c07d80090e86 0xac0a4819f008e 0x282c00d8119002a) (w 0x11e37f80350002 0x6043bd81eb0eb5 0x1bbc0198696809b 0x2140c486d50096)))) (q (q (q (w 0x179c0268b1f0e4a 0x52c16084eb09c6 0x2fc3cc8b01028e 0xe40cf8001024e) (w 0x1de408c80150036 0x6e0158035008e 0x33c2fa82b90079 0x297a015c72511fa)) (q (w 0x155401588850e16 0x1b4a015c7790ef6 0x5ec37f875b03b2 0x6c3a1802b008a) (w 0x3ec01a80470ef2 0xb2446e401b8002 0x1d0c3bd87650572 0x2912015c7250ef2))) (q (q (w 0x2a00dc0150036 0x224365803382a6 0x6c00080150126 0x16c00f81f2806b) (w 0xc2c3bc800903b6 0x32405d8032803f 0x7e00f803a8067 0x240ed802d0769)) (q (w 0xd4019801f0ef2 0x5400080fb0036 0x3ec00a80330076 0x1b2c01a801b0002) (w 0x540a98016803f 0xb60738104802f 0x59c29888f30015 0xb4517805b0396)))))) (q (q (q (q (q (w 0x540a9814d03b6 0x9402180208067 0x534082830b034e 0x7c3bc8033002e) (w 0x5400d81530382 0x7426640358002 0x9401083f300c2 0x182a00ec0fb0616)) (q (w 0x7405581b90abe 0xcc01a87990382 0x40a98779002e 0x5e00a801b003e) (w 0x17ec29781cb007d 0x204142860b0052 0x8b41a1800b033e 0x24c04481130f32))) (q (q (w 0x148400080fb09ae 0x5400d801f029a 0xb24140401d802e 0x12439287790f0e) (w 0x8c411687430dfe 0x3ec00481db005a 0x6c00f814d0002 0x24ca010c017002a)) (q (w 0x9644d85490116 0x943a180190dfd 0x1643bc882b0e4a 0x2bbc44d8aed0342) (w 0x7c00d8001002a 0x2bc3924017802e 0x182c3a180590ef2 0x32405d800b0102)))) (q (q (q (w 0x8c43cc86ff0022 0x7c00e8021002e 0x6c00080fb002a 0x542c08015148a) (w 0x462bc80148003 0x600a85790001 0x46400bc0751489 0xbba00cc001002a)) (q (w 0x3d4069401b82de 0x1ec365801d90d2 0x7e00a80010032 0x7c0ae81450015) (w 0x400a80190352 0x640ce80168033 0x6b200cc001002a 0x31c05980150232))) (q (q (w 0x6400b801f8002 0x542bc8001002a 0x400d81c6802f 0x5c0ce80110332) (w 0x5c40158a2c802f 0x1d6c2aa86f10da6 0x76c00987250ef6 0x1ec08c8779003a)) (q (w 0x1ec00f8011002e 0x545228001002a 0x2a14000c0150b02 0x4e43688788023) (w 0x87410b87430af2 0x5600480110002 0xac200bcb370001 0x20bc2fa82150b9e))))) (q (q (q (q (w 0x21b4067801982b6 0x542bc80090e86 0x1c9437f80110002 0x5640b80008013) (w 0x663a1886d0031 0x87410b80130e85 0x42bc80cf0032 0xc43bc40138022)) (q (w 0x22ac01b84450da6 0x1a7445d818909c2 0xfcc49a83ff030e 0x540048579004e) (w 0x5c00980010022 0x1dec3b8875a8033 0x6e4b685f3103e 0x1ab41cc81550d69))) (q (q (w 0x16402f80870312 0x6401381810036 0x2400080170026 0x2639286ff002a) (w 0x2009c05b07a1 0x2a2004c0091676 0x5040ea824b033a 0x1600380050002)) (q (w 0x41c3bd806f0151 0xc2c3ad8555035e 0xc06a80410d26 0x15e443687790896) (w 0x2a143b287250e86 0x147c28e80170012 0x459d80150002 0x2d3c02e4003804e)))) (q (q (q (w 0x3140ee87790c6a 0x1b4c35d87250af2 0x5d40008a850e86 0x2ab2003c0090006) (w 0x194c0074019825a 0x2c1f98b4f0b1e 0x2cdc3a186d30ef2 0x54003857b0032)) (q (w 0x1e00180090002 0x288c40b4005800a 0x4003800501c2 0x5c400140058012) (w 0x22002c0050012 0x16002800302ee 0xbc2cc859503c1 0xebc1d4819f0046))) (q (q (w 0x1f5c1ae836503a6 0x2cc00980ed14f2 0x540ba812902be 0x2400280b10006) (w 0x3403840078002 0x1c00a83bd0006 0x57c1d28086800f 0x2c40598003094e)) (q (w 0x5c00a8009000a 0xc0048177000e 0x65438000800f 0xfcc03e89df01b9) (w 0x1400180170252 0x400380150012 0x11148a 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h55 h59 h61 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2538691 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1103 82),Z2057,Z3495⟩,⟨Z346,(R Z1285 u81 81),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),(R Z2699 u114 114),Z3977⟩,⟨(R u80 Z819 80),(R u34 Z1812 34),(R u127 (R u123 Z3062 123) 127),(R u80 Z819 80)⟩⟩,⟨⟨(R u65 Z117 65),Z1158,(R u34 Z2126 34),Z3587⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2359,Z3874⟩,⟨Z653,Z1520,Z2859,Z4041⟩,⟨Z917,(R (R Z1899 u97 97) u117 117),Z3196,Z917⟩⟩,⟨⟨(R u1 Z212 1),Z1213,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3635⟩,⟨Z518,Z1394,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3918⟩,⟨Z678,Z1545,(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨(R Z969 u81 81),(R u55 Z1964 55),Z3320,(R Z969 u81 81)⟩⟩,⟨⟨Z309,Z1235,Z2269,Z3737⟩,⟨Z555,Z1432,(R u123 Z2628 123),Z3949⟩,⟨(R u80 Z755 80),(R u98 Z1735 98),Z2998,Z4132⟩,⟨Z1021,Z2026,Z3434,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),(R u43 Z2076 43),Z3517⟩,⟨Z353,(R u18 Z1297 18),Z2332,Z3848⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2794,Z4022⟩,⟨(R u80 Z823 80),(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),(R u80 Z823 80)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3595⟩,⟨(R u65 Z447 65),Z1341,Z2364,Z3881⟩,⟨Z658,Z1529,(R u55 Z2866 55),Z4049⟩,⟨Z937,(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),Z937⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u43 Z2228 43),Z3642⟩,⟨(R u43 Z525 43),Z1401,(R u80 Z2476 80),Z3925⟩,⟨(R Z695 u16 16),Z1606,(R u123 Z2941 123),Z4104⟩,⟨(R u18 Z974 18),(R u55 Z1977 55),Z3325,(R u18 Z974 18)⟩⟩,⟨⟨Z330,Z1247,Z2276,Z3758⟩,⟨(R Z563 u107 107),Z1438,(R Z2643 u119 119),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u80 Z805 80),Z1746,Z3007,Z4138⟩,⟨(R (R Z1046 u17 17) u53 53),Z2040,Z3452,(R (R Z1046 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u55 Z1133 55),Z2097,Z3572⟩,⟨(R u1 Z408 1),(R u18 Z1305 18),Z2342,Z3859⟩,⟨Z634,Z1503,(R (R Z2802 u114 114) u117 117),(R (R Z4029 u53 53) u117 117)⟩,⟨(R u80 Z827 80),(R u98 Z1838 98),(R u123 Z3100 123),(R u80 Z827 80)⟩⟩,⟨⟨Z159,Z1182,(R u98 Z2154 98),Z3614⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),Z2371,Z3901⟩,⟨Z664,Z1534,Z2901,Z4056⟩,⟨Z950,(R u98 Z1936 98),Z3223,Z950⟩⟩,⟨⟨Z249,Z1226,(R u43 Z2233 43),Z3703⟩,⟨(R u43 Z532 43),Z1412,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3934⟩,⟨Z722,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2963 u125 125),Z4110⟩,⟨(R u18 Z986 18),Z1997,Z3337,(R u18 Z986 18)⟩⟩,⟨⟨Z335,(R Z1260 u17 17),(R (R Z2302 u47 47) u61 61),Z3763⟩,⟨(R Z588 u16 16),(R (R Z1469 u31 31) u61 61),(R Z2670 u50 50),Z3964⟩,⟨(R u80 Z810 80),Z1779,(R Z3015 u114 114),Z4154⟩,⟨(R (R Z1071 u81 81) u117 117),Z2044,Z3460,(R (R Z1071 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u55 Z1142 55),(R (R Z2116 u97 97) u107 107),Z3579⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2354,Z3864⟩,⟨Z647,Z1510,(R u63 (R u55 Z2815 55) 63),Z4034⟩,⟨(R u82 Z906 82),Z1852,(R u123 Z3107 123),(R u82 Z906 82)⟩⟩,⟨⟨Z194,Z1202,Z2166,Z3619⟩,⟨Z495,(R u123 Z1376 123),Z2381,Z3912⟩,⟨Z668,Z1539,(R (R Z2909 u119 119) u128 128),Z4064⟩,⟨Z962,(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),Z962⟩⟩,⟨⟨Z300,Z1231,Z2265,Z3722⟩,⟨Z543,Z1423,(R u55 Z2600 55),Z3940⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u80 Z1646 80),(R Z2990 u50 50),Z4127⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3417,(R u82 Z1007 82)⟩⟩,⟨⟨Z342,Z1273,Z2320,Z3774⟩,⟨Z615,Z1478,Z2690,Z3971⟩,⟨(R u80 Z815 80),(R (R Z1796 u97 97) u107 107),(R u127 (R u123 Z3049 123) 127),(R (R Z4160 u53 53) u117 117)⟩,⟨(R u18 Z1077 18),Z2051,Z3467,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),Z2059,Z3496⟩,⟨Z347,(R Z1287 u81 81),Z2329,Z3833⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),Z2753,Z3979⟩,⟨(R u80 Z820 80),(R u34 Z1815 34),(R u123 (R Z3068 u107 107) 123),(R u80 Z820 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1161,(R u34 Z2134 34),Z3589⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2361,Z3875⟩,⟨Z654,Z1525,(R u55 Z2860 55),Z4044⟩,⟨Z922,(R (R Z1901 u97 97) u117 117),(R (R Z3198 u61 61) u64 64),Z922⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3637⟩,⟨(R u43 Z519 43),Z1395,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3919⟩,⟨Z690,Z1546,(R (R Z2934 u59 59) u61 61),(R (R Z4074 u53 53) u117 117)⟩,⟨Z970,(R u55 Z1968 55),Z3321,Z970⟩⟩,⟨⟨Z310,Z1236,(R Z2271 u107 107),Z3741⟩,⟨(R Z560 u107 107),Z1433,(R u123 Z2629 123),Z3951⟩,⟨Z761,(R u98 Z1736 98),Z3001,Z4135⟩,⟨Z1023,Z2029,Z3437,Z1023⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1120 82),(R u43 Z2080 43),Z3546⟩,⟨(R u80 Z388 80),(R u18 Z1299 18),Z2333,Z3849⟩,⟨Z630,Z1500,Z2795,Z4024⟩,⟨(R u80 Z824 80),(R u98 Z1829 98),(R (R Z3094 u59 59) u64 64),(R u80 Z824 80)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3596⟩,⟨(R u65 Z449 65),Z1349,Z2365,Z3895⟩,⟨Z659,Z1530,(R u55 Z2869 55),Z4050⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),Z3220,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),Z1222,(R u43 Z2229 43),Z3651⟩,⟨Z529,Z1403,(R u80 Z2479 80),Z3928⟩,⟨(R Z697 u16 16),Z1617,(R u123 Z2942 123),Z4105⟩,⟨(R u18 Z981 18),Z1985,Z3327,(R u18 Z981 18)⟩⟩,⟨⟨Z332,Z1248,(R (R Z2297 u47 47) u61 61),Z3759⟩,⟨(R Z564 u107 107),Z1439,Z2647,Z3957⟩,⟨(R u80 Z806 80),(R u43 Z1763 43),Z3010,Z4139⟩,⟨Z1051,Z2041,Z3454,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1135,Z2109,Z3574⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),Z2343,Z3860⟩,⟨Z643,Z1504,(R (R Z2804 u114 114) u117 117),Z4030⟩,⟨(R u80 Z828 80),(R u98 Z1839 98),(R u123 Z3101 123),(R u80 Z828 80)⟩⟩,⟨⟨(R Z188 u66 66),Z1190,(R u98 Z2157 98),Z3615⟩,⟨Z459,(R (R Z1367 u31 31) u59 59),Z2374,Z3906⟩,⟨Z665,Z1535,Z2904,Z4059⟩,⟨Z951,(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),Z951⟩⟩,⟨⟨Z261,Z1227,Z2242,Z3716⟩,⟨Z533,Z1413,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3935 u53 53) u117 117)⟩,⟨Z724,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2965,Z4112⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3339,(R u82 Z997 82)⟩⟩,⟨⟨Z336,Z1262,Z2307,Z3764⟩,⟨(R Z590 u16 16),(R (R Z1470 u31 31) u61 61),Z2678,Z3965⟩,⟨(R u80 Z811 80),Z1782,(R Z3016 u114 114),Z4156⟩,⟨(R (R Z1072 u81 81) u117 117),Z2045,Z3462,(R (R Z1072 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u55 Z1145 55),Z2117,Z3581⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2356,Z3866⟩,⟨Z650,Z1513,(R u63 (R u55 Z2823 55) 63),Z4035⟩,⟨(R u82 Z907 82),(R (R Z1875 u33 33) u53 53),Z3111,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1205,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3620⟩,⟨(R Z507 u66 66),(R u123 Z1382 123),Z2435,(R (R Z3913 u53 53) u117 117)⟩,⟨Z669,Z1540,(R (R Z2910 u119 119) u128 128),Z4067⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),Z3317,(R Z964 u81 81)⟩⟩,⟨⟨Z302,Z1232,Z2266,Z3724⟩,⟨Z544,Z1424,(R u55 Z2601 55),Z3944⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R Z2991 u50 50),(R (R Z4128 u53 53) u117 117)⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3420,(R u82 Z1008 82)⟩⟩,⟨⟨Z343,Z1280,(R (R Z2323 u111 111) u125 125),Z3794⟩,⟨Z618,Z1481,Z2691,Z3972⟩,⟨(R u80 Z816 80),(R u34 Z1800 34),(R u127 (R u123 Z3051 123) 127),(R (R Z4161 u53 53) u117 117)⟩,⟨(R u18 Z1081 18),Z2053,Z3488,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),Z2063,Z3498⟩,⟨Z348,Z1288,Z2330,Z3837⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),(R (R Z2776 u50 50) u53 53),Z3980⟩,⟨(R u80 Z821 80),(R u98 Z1826 98),Z3071,(R u80 Z821 80)⟩⟩,⟨⟨(R u65 Z125 65),Z1167,(R u34 Z2135 34),Z3591⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2362,Z3876⟩,⟨Z656,Z1527,(R u55 Z2862 55),(R (R Z4045 u53 53) u117 117)⟩,⟨Z934,(R (R Z1903 u97 97) u117 117),(R (R Z3199 u61 61) u64 64),Z934⟩⟩,⟨⟨(R u65 Z231 65),Z1215,Z2223,Z3639⟩,⟨(R u43 Z522 43),Z1399,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3923⟩,⟨(R Z693 u16 16),Z1551,(R (R Z2935 u59 59) u61 61),Z4077⟩,⟨(R u18 Z971 18),(R u55 Z1970 55),Z3323,(R u18 Z971 18)⟩⟩,⟨⟨Z317,Z1239,(R Z2272 u107 107),Z3745⟩,⟨(R Z561 u107 107),Z1436,Z2630,Z3952⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z3003,(R (R Z4136 u53 53) u117 117)⟩,⟨Z1025,Z2031,Z3439,Z1025⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R Z2089 u33 33),Z3553⟩,⟨(R u80 Z399 80),(R u18 Z1302 18),Z2339,Z3854⟩,⟨Z632,Z1501,Z2799,Z4025⟩,⟨(R u80 Z825 80),(R u98 Z1836 98),(R (R Z3096 u59 59) u64 64),(R u80 Z825 80)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3602⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),Z2367,Z3896⟩,⟨Z660,Z1532,Z2897,Z4053⟩,⟨Z948,(R u34 Z1924 34),Z3221,Z948⟩⟩,⟨⟨(R u65 Z238 65),Z1223,(R u43 Z2230 43),Z3670⟩,⟨(R u43 Z530 43),Z1404,(R (R Z2482 u111 111) u128 128),Z3930⟩,⟨(R u80 Z701 80),(R (R Z1628 u31 31) u64 64),(R u123 Z2953 123),Z4108⟩,⟨(R u18 Z982 18),Z1988,Z3328,(R u18 Z982 18)⟩⟩,⟨⟨Z333,Z1251,(R (R Z2299 u47 47) u61 61),Z3760⟩,⟨Z565,Z1440,Z2652,Z3959⟩,⟨(R u80 Z807 80),(R Z1769 u33 33),(R Z3012 u114 114),Z4140⟩,⟨Z1052,Z2042,Z3456,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1136 55),(R (R Z2112 u97 97) u107 107),Z3575⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2344,Z3861⟩,⟨Z645,Z1506,(R u63 (R u55 Z2811 55) 63),Z4031⟩,⟨(R u80 Z829 80),(R u98 Z1841 98),(R u123 Z3105 123),(R u80 Z829 80)⟩⟩,⟨⟨(R Z189 u66 66),Z1196,(R u98 Z2158 98),Z3616⟩,⟨(R Z483 u2 2),Z1369,Z2375,Z3908⟩,⟨Z666,Z1536,(R (R Z2906 u119 119) u128 128),(R (R Z4060 u53 53) u117 117)⟩,⟨Z960,(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),Z960⟩⟩,⟨⟨(R Z296 u66 66),Z1228,Z2261,Z3718⟩,⟨Z539,Z1420,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3938⟩,⟨(R (R Z746 u16 16) u47 47),Z1643,Z2966,Z4113⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),Z3341,(R u82 Z998 82)⟩⟩,⟨⟨Z340,Z1267,Z2309,Z3765⟩,⟨(R u80 Z597 80),(R (R Z1471 u31 31) u61 61),Z2679,Z3966⟩,⟨(R u80 Z812 80),Z1791,(R Z3017 u114 114),(R (R Z4158 u53 53) u117 117)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2046,Z3463,(R (R Z1074 u81 81) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u55 Z1148 55),(R u34 Z2122 34),Z3582⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),Z2357,Z3868⟩,⟨Z651,Z1515,(R u63 (R u55 Z2824 55) 63),Z4038⟩,⟨(R u82 Z910 82),Z1880,(R Z3123 u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1210,(R (R u43 Z2192 43) u47 47),Z3632⟩,⟨Z512,(R u123 Z1387 123),(R (R Z2456 u47 47) u64 64),Z3916⟩,⟨Z670,Z1541,Z2912,Z4069⟩,⟨(R Z966 u81 81),Z1958,Z3318,(R Z966 u81 81)⟩⟩,⟨⟨Z305,Z1233,Z2267,Z3733⟩,⟨Z546,Z1425,(R u55 Z2606 55),Z3945⟩,⟨(R u80 Z751 80),(R u34 Z1719 34),Z2992,Z4129⟩,⟨(R u82 Z1009 82),Z2011,Z3424,(R u82 Z1009 82)⟩⟩,⟨⟨Z344,(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨Z619,Z1490,Z2692,Z3975⟩,⟨(R u80 Z817 80),(R u34 Z1810 34),(R u127 (R u123 Z3055 123) 127),Z4163⟩,⟨(R u18 Z1087 18),Z2054,Z3489,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),Z2064,Z3506⟩,⟨Z349,(R u18 Z1296 18),Z2331,Z3841⟩,⟨Z627,(R Z1498 u125 125),Z2793,Z4017⟩,⟨(R u80 Z822 80),(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),(R u80 Z822 80)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),(R u34 Z2137 34),Z3593⟩,⟨(R u65 Z446 65),Z1337,Z2363,Z3879⟩,⟨Z657,Z1528,(R u55 Z2865 55),Z4048⟩,⟨Z935,(R u34 Z1916 34),(R (R Z3200 u61 61) u64 64),Z935⟩⟩,⟨⟨(R u65 Z232 65),Z1217,(R u43 Z2224 43),Z3641⟩,⟨Z524,Z1400,(R u80 Z2474 80),Z3924⟩,⟨(R Z694 u16 16),Z1552,(R (R Z2938 u59 59) u61 61),Z4078⟩,⟨(R u18 Z972 18),(R u55 Z1974 55),Z3324,(R u18 Z972 18)⟩⟩,⟨⟨Z320,Z1242,(R Z2274 u107 107),Z3756⟩,⟨(R Z562 u107 107),Z1437,(R u123 Z2640 123),Z3955⟩,⟨(R u80 Z804 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3004,Z4137⟩,⟨Z1037,Z2039,Z3445,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1130,Z2096,Z3560⟩,⟨Z406,(R u18 Z1303 18),Z2341,Z3858⟩,⟨Z633,Z1502,(R (R Z2800 u114 114) u117 117),Z4028⟩,⟨(R u80 Z826 80),(R u98 Z1837 98),(R u123 Z3099 123),(R u80 Z826 80)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3613⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),Z2369,Z3897⟩,⟨Z663,Z1533,Z2898,Z4055⟩,⟨Z949,(R u98 Z1932 98),Z3222,Z949⟩⟩,⟨⟨(R u65 Z239 65),Z1225,(R u43 Z2231 43),Z3697⟩,⟨(R u43 Z531 43),Z1407,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3931⟩,⟨(R u80 Z713 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u123 Z2954 123),(R (R Z4109 u53 53) u117 117)⟩,⟨(R u18 Z983 18),Z1991,Z3333,(R u18 Z983 18)⟩⟩,⟨⟨Z334,(R Z1259 u17 17),(R (R Z2300 u47 47) u61 61),Z3762⟩,⟨Z575,Z1444,Z2655,Z3960⟩,⟨(R u80 Z809 80),Z1778,(R Z3013 u114 114),(R (R Z4153 u53 53) u117 117)⟩,⟨Z1063,Z2043,Z3458,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1139 55),(R (R Z2114 u97 97) u107 107),Z3578⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2345,Z3863⟩,⟨Z646,Z1508,(R u63 (R u55 Z2814 55) 63),Z4032⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R u123 Z3106 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z190 u66 66),Z1199,(R u98 Z2160 98),Z3618⟩,⟨(R Z484 u2 2),(R u123 Z1371 123),Z2377,Z3909⟩,⟨Z667,Z1538,(R (R Z2907 u119 119) u128 128),Z4063⟩,⟨Z961,(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),Z961⟩⟩,⟨⟨(R Z298 u66 66),Z1229,Z2262,Z3719⟩,⟨Z541,Z1421,Z2594,Z3939⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1644 80),Z2968,Z4124⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3412,(R u82 Z1000 82)⟩⟩,⟨⟨Z341,Z1268,Z2311,Z3769⟩,⟨(R u80 Z610 80),(R (R Z1473 u31 31) u61 61),Z2680,Z3969⟩,⟨(R u80 Z813 80),(R (R Z1794 u97 97) u107 107),(R u127 (R u123 Z3045 123) 127),(R (R Z4159 u53 53) u117 117)⟩,⟨Z1076,Z2047,Z3465,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1156,(R u34 Z2125 34),Z3586⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),Z2358,Z3873⟩,⟨Z652,Z1516,(R u63 (R u55 Z2826 55) 63),Z4040⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,Z3177,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z211 1),Z1212,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3633⟩,⟨Z513,(R Z1388 u95 95),(R (R Z2457 u16 16) u47 47),Z3917⟩,⟨Z671,Z1542,Z2922,Z4070⟩,⟨(R Z967 u81 81),(R u55 Z1961 55),Z3319,(R Z967 u81 81)⟩⟩,⟨⟨Z308,Z1234,Z2268,Z3735⟩,⟨Z550,Z1426,(R u55 Z2607 55),Z3946⟩,⟨(R u80 Z752 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2997,Z4131⟩,⟨(R u82 Z1011 82),Z2020,Z3432,(R u82 Z1011 82)⟩⟩,⟨⟨Z345,(R Z1283 u81 81),(R (R Z2326 u111 111) u125 125),Z3813⟩,⟨Z620,(R Z1494 u95 95),(R Z2697 u114 114),(R (R Z3976 u53 53) u117 117)⟩,⟨(R u80 Z818 80),(R u34 Z1811 34),(R u127 (R u123 Z3057 123) 127),Z4167⟩,⟨(R u18 Z1089 18),Z2056,Z3493,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
