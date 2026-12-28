import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2261153 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1843405) (lf 123157516910646) (lf 9518817198302440800262)) (node (lf 1417385) (lf 9298226494919463764140) (lf 133057014022256) (lf 1417385)) (node (lf 12685090997) (lf 3326245) (lf 12685090997) (lf 12685090997)) (node (lf 14564270217) (lf 10200776728) (lf 14564270217) (lf 14564270217))) (node (node (lf 900812294652502150) (lf 8929260084949279064226) (lf 16643981370) (lf 900812294652502150)) (node (lf 11342766217) (lf 7584161873) (lf 11342766217) (lf 11342766217)) (node (lf 12416524441) (lf 3490135) (lf 12416524441) (lf 12416524441)) (node (lf 62128917192721) (lf 1335324) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 792713258540826760) (lf 15504007367) (lf 128656685744206) (lf 792713258540826760)) (node (lf 15906218155) (lf 9298276040563618513108) (lf 15906218155) (lf 15906218155)) (node (lf 1540272) (lf 3252619) (lf 1540272) (lf 1540272)) (node (lf 132506252353681) (lf 11678277678) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 972878684850667668) (lf 7315742819) (lf 131956428636256) (lf 972878684850667668)) (node (lf 132503030849709) (lf 1693419987324829752) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211393167559) (lf 9663905808) (lf 118211393167559) (lf 118211393167559)) (node (lf 66526963769431) (lf 11677491246) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 9597689991) (lf 16980386005) (lf 131953610063926) (lf 9597689991)) (node (lf 1876141) (lf 925775) (lf 138554706460786) (lf 1876141)) (node (lf 31339772796951) (lf 3522871) (lf 31339772796951) (lf 31339772796951)) (node (lf 1941709) (lf 10201022488) (lf 1941709) (lf 1941709))) (node (node (lf 43431850270727) (lf 893029) (lf 15033983072) (lf 43431850270727)) (node (lf 15637815465) (lf 132506990739664) (lf 15637815465) (lf 15637815465)) (node (lf 1414163272303001642) (lf 3490145) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 123709085573321) (lf 1597468) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 936845489248239752) (lf 1044962122311188646) (lf 138552290541646) (lf 936845489248239752)) (node (lf 12684992653) (lf 2040023) (lf 12684992653) (lf 12684992653)) (node (lf 1859779) (lf 3449251) (lf 1859779) (lf 1859779)) (node (lf 63227757748243) (lf 13825761358) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 18143888220177) (lf 129758144512170) (lf 15705350250) (lf 18143888220177)) (node (lf 11879702673) (lf 2072701) (lf 11879702673) (lf 11879702673)) (node (lf 7896134315035445444742) (lf 9664151568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709622509781) (lf 123156980039726) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 11208351879) (lf 193520556769312) (lf 1597498) (lf 11208351879)) (node (lf 100617059377319) (lf 876591) (lf 100617059377319) (lf 100617059377319)) (node (lf 1396146124410372118) (lf 3506491) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 13960339598) (lf 123155503644696) (lf 13960339598) (lf 13960339598))) (node (node (lf 13892722831) (lf 2007269) (lf 16107724912) (lf 13892722831)) (node (lf 129204361732267) (lf 132506722107568) (lf 129204361732267) (lf 129204361732267)) (node (lf 1548349) (lf 3178857) (lf 1548349) (lf 1548349)) (node (lf 123709085573265) (lf 1875996) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 10268893319) (lf 136905372803303) (lf 128657222615126) (lf 10268893319)) (node (lf 96218744414351) (lf 1990839) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679561) (lf 3219847) (lf 1679561) (lf 1679561)) (node (lf 2007253) (lf 15436374118) (lf 2007253) (lf 2007253))) (node (node (lf 811043) (lf 1941613) (lf 128658296356966) (lf 811043)) (node (lf 16174686381) (lf 208915598770236) (lf 16174686381) (lf 16174686381)) (node (lf 14027399367) (lf 123154966773776) (lf 14027399367) (lf 14027399367)) (node (lf 136904298930389) (lf 128654538260526) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 13356032135) (lf 15101264080) (lf 1876026) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 13503521123394619293742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12416639145) (lf 3195205) (lf 12416639145) (lf 12416639145)) (node (lf 53331750412365) (lf 131951596797976) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 13892968591) (lf 128108608643239) (lf 117661569302606) (lf 13892968591)) (node (lf 7315365933) (lf 1666395641519685682) (lf 7315365933) (lf 7315365933)) (node (lf 138551150149804) (lf 3244397) (lf 138551150149804) (lf 138551150149804)) (node (lf 132505178579089) (lf 16241279004) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 963870386017198214) (lf 9150666052579048063144) (lf 138552827412566) (lf 963870386017198214)) (node (lf 96218677297294) (lf 2039929) (lf 96218677297294) (lf 96218677297294)) (node (lf 1876173) (lf 3441021) (lf 1876173) (lf 1876173)) (node (lf 1540279456911474710) (lf 16644333688) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 10773348927599370633250) (lf 132507057873101) (lf 131957099724906) (lf 10773348927599370633250)) (node (lf 16174686353) (lf 3350935) (lf 16174686353) (lf 16174686353)) (node (lf 14564335817) (lf 131951059927056) (lf 14564335817) (lf 14564335817)) (node (lf 9150593986187843240136) (lf 138550143057966) (lf 9150593986187843240136) (lf 9150593986187843240136))))) (node (node (node (node (lf 1335431) (lf 2072801) (lf 15369420854) (lf 1335431)) (node (lf 1482921) (lf 9298240007367613317292) (lf 136355548954736) (lf 1482921)) (node (lf 16443187381) (lf 3359031) (lf 16443187381) (lf 16443187381)) (node (lf 1712333) (lf 10939990040) (lf 1712333) (lf 1712333))) (node (node (lf 24740957921293) (lf 8929278099347788546210) (lf 16912449594) (lf 24740957921293)) (node (lf 15637749927) (lf 132507057856721) (lf 15637749927) (lf 15637749927)) (node (lf 16711622825) (lf 3375457) (lf 16711622825) (lf 16711622825)) (node (lf 123709085573325) (lf 11677319196) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 936828446616682632) (lf 15504007335) (lf 131955220676686) (lf 936828446616682632)) (node (lf 12685025453) (lf 9150688575524852891828) (lf 12685025453) (lf 12685025453)) (node (lf 1507504) (lf 3375481) (lf 1507504) (lf 1507504)) (node (lf 8265082710607389065360) (lf 12215148598) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 972878684850667656) (lf 130307900334251) (lf 133055940280416) (lf 972878684850667656)) (node (lf 11879702697) (lf 16712114361) (lf 11879702697) (lf 11879702697)) (node (lf 127007486189767) (lf 10939924496) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332287348761) (lf 13087653934) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 11208302727) (lf 16980385997) (lf 133053121708086) (lf 11208302727)) (node (lf 1876149) (lf 925743) (lf 1876149) (lf 1876149)) (node (lf 1396146674501828646) (lf 3359035) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1695823) (lf 13087473688) (lf 1695823) (lf 1695823))) (node (node (lf 9731956871) (lf 1876195) (lf 1876163) (lf 9731956871)) (node (lf 12416524425) (lf 132506990739632) (lf 12416524425) (lf 12416524425)) (node (lf 172627352576050) (lf 3514795) (lf 172627352576050) (lf 172627352576050)) (node (lf 132505178595529) (lf 13825064988) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 14228553877) (lf 1908841) (lf 123159664394326) (lf 14228553877)) (node (lf 15906349229) (lf 2039991) (lf 15906349229) (lf 15906349229)) (node (lf 630857) (lf 3506553) (lf 630857) (lf 630857)) (node (lf 1744981) (lf 14362632278) (lf 1744981) (lf 1744981))) (node (node (lf 53328528777241) (lf 15839617194) (lf 16108003440) (lf 53328528777241)) (node (lf 16174686383) (lf 208915598835820) (lf 16174686383) (lf 16174686383)) (node (lf 8486466154191170060422) (lf 13087408144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622509769) (lf 11677769774) (lf 123709622509769) (lf 123709622509769)))) (node (node (node (lf 13355835527) (lf 193520556703776) (lf 13825065018) (lf 13355835527)) (node (lf 127005338443943) (lf 843855) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515577) (lf 3522875) (lf 1515577) (lf 1515577)) (node (lf 114363102445710) (lf 15369175064) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 11745222791) (lf 1892455) (lf 16241942642) (lf 11745222791)) (node (lf 95669055742114) (lf 1990771) (lf 95669055742114) (lf 95669055742114)) (node (lf 68723570860061) (lf 3211625) (lf 68723570860061) (lf 68723570860061)) (node (lf 132505178595473) (lf 15435874332) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 12282175639) (lf 132506789404873) (lf 131955757547606) (lf 12282175639)) (node (lf 96768768688294) (lf 1892567) (lf 96768768688294) (lf 96768768688294)) (node (lf 1745097) (lf 3375485) (lf 1745097) (lf 1745097)) (node (lf 1745045) (lf 15704809578) (lf 1745045) (lf 1745045))) (node (node (lf 1368227) (lf 68726792478797) (lf 131956831289446) (lf 1368227)) (node (lf 11879653521) (lf 16980484285) (lf 11879653521) (lf 11879653521)) (node (lf 14564270279) (lf 15369109520) (lf 14564270279) (lf 14564270279)) (node (lf 123709622493337) (lf 131953073193006) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 92919001325703) (lf 1859683) (lf 15704342586) (lf 92919001325703)) (node (lf 7046897705) (lf 1974385) (lf 7046897705) (lf 7046897705)) (node (lf 12416639129) (lf 3227973) (lf 12416639129) (lf 12416639129)) (node (lf 53331750412361) (lf 133051108442136) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 82209907429036952849072140) (lf 15638257863) (lf 123159127523406) (lf 82209907429036952849072140)) (node (lf 11879686315) (lf 16443662563) (lf 11879686315) (lf 11879686315)) (node (lf 12685090993) (lf 3342701) (lf 12685090993) (lf 12685090993)) (node (lf 132506252353737) (lf 16643981340) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1253401) (lf 9150634525732254580904) (lf 15369764960) (lf 1253401)) (node (lf 1450033) (lf 1693419988130267224) (lf 1450033) (lf 1450033)) (node (lf 1876181) (lf 3506557) (lf 1876181) (lf 1876181)) (node (lf 1540279456911376406) (lf 16912769148) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 1384611) (lf 132507057873069) (lf 133056611369066) (lf 1384611)) (node (lf 63225878470707) (lf 3514795) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638077641) (lf 133050571571216) (lf 15638077641) (lf 15638077641)) (node (lf 8265118743802991411352) (lf 13087719478) (lf 8265118743802991411352) (lf 8265118743802991411352))))) (node (node (node (node (lf 1597575) (lf 2072789) (lf 126456051843126) (lf 1597575)) (node (lf 1876137) (lf 925803) (lf 138554572243056) (lf 1876137)) (node (lf 12685058197) (lf 3408183) (lf 12685058197) (lf 12685058197)) (node (lf 15906513101) (lf 95667712540696) (lf 15906513101) (lf 15906513101))) (node (node (lf 13691617421) (lf 827491) (lf 13826023502) (lf 13691617421)) (node (lf 12416589993) (lf 132507057856689) (lf 12416589993) (lf 12416589993)) (node (lf 16711622809) (lf 3408225) (lf 16711622809) (lf 16711622809)) (node (lf 132505178595533) (lf 12214255644) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 936845489248256140) (lf 127008828350631) (lf 133054732320846) (lf 936845489248256140)) (node (lf 11879686285) (lf 2040051) (lf 11879686285) (lf 11879686285)) (node (lf 811075) (lf 3408249) (lf 811075) (lf 811075)) (node (lf 8855446076609772716176) (lf 1335354) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 972878684850651272) (lf 15839617250) (lf 136354475212896) (lf 972878684850651272)) (node (lf 97318524493969) (lf 16712016057) (lf 97318524493969) (lf 97318524493969)) (node (lf 127008023109831) (lf 95667175669776) (lf 127008023109831) (lf 127008023109831)) (node (lf 66526426882073) (lf 113261375242286) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 13355786375) (lf 1843297) (lf 136351656640566) (lf 13355786375)) (node (lf 1026919682631073954) (lf 876647) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1396146674501828630) (lf 3391803) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 5436465223) (lf 113259898847256) (lf 5436465223) (lf 5436465223))) (node (node (lf 96216999387271) (lf 1908965) (lf 15436636262) (lf 96216999387271)) (node (lf 15637881001) (lf 1085497268139327664) (lf 15637881001) (lf 15637881001)) (node (lf 172627352576042) (lf 3539297) (lf 172627352576042) (lf 172627352576042)) (node (lf 114912858284177) (lf 14362001436) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1237015) (lf 66528037642343) (lf 15369683030) (lf 1237015)) (node (lf 1433647) (lf 1990887) (lf 1433647) (lf 1433647)) (node (lf 11953940565911115726914) (lf 3539321) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 1777877) (lf 15033720928) (lf 1777877) (lf 1777877))) (node (node (lf 53328528777233) (lf 129758144512170) (lf 16242221170) (lf 53328528777233)) (node (lf 132503030849681) (lf 1711436585663037500) (lf 132503030849681) (lf 132503030849681)) (node (lf 1646665) (lf 113259361976336) (lf 1646665) (lf 1646665)) (node (lf 136904298930391) (lf 15369355310) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 11208417415) (lf 1585320401054597152) (lf 14362001466) (lf 11208417415)) (node (lf 127005875364007) (lf 843823) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524279136281) (lf 3350935) (lf 66524279136281) (lf 66524279136281)) (node (lf 13893157006) (lf 126454038577176) (lf 13893157006) (lf 13893157006))) (node (node (lf 13892706439) (lf 7047274567) (lf 16644595832) (lf 13892706439)) (node (lf 128654404575394) (lf 64329148424243) (lf 128654404575394) (lf 128654404575394)) (node (lf 16980091061) (lf 3228009) (lf 16980091061) (lf 16980091061)) (node (lf 132506252353741) (lf 15704342556) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 14429659287) (lf 132506789404841) (lf 133055269191766) (lf 14429659287)) (node (lf 96768768688270) (lf 1892535) (lf 96768768688270) (lf 96768768688270)) (node (lf 1876169) (lf 3391869) (lf 1876169) (lf 1876169)) (node (lf 1761367) (lf 16107462768) (lf 1761367) (lf 1761367))) (node (node (lf 1400995) (lf 110016382146554406048989228) (lf 133056342933606) (lf 1400995)) (node (lf 16174686377) (lf 139104597409980) (lf 16174686377) (lf 16174686377)) (node (lf 15638012103) (lf 126453501706256) (lf 15638012103) (lf 15638012103)) (node (lf 136904298930377) (lf 133052584837166) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 110512261177481) (lf 106993846205060452603936802) (lf 16107044922) (lf 110512261177481)) (node (lf 11879653543) (lf 7584194665) (lf 11879653543) (lf 11879653543)) (node (lf 12416622745) (lf 3359063) (lf 12416622745) (lf 12416622745)) (node (lf 62128917192783) (lf 136349643374616) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 97316511015049) (lf 15638257831) (lf 15369617486) (lf 97316511015049)) (node (lf 12684992683) (lf 2007157) (lf 12684992683) (lf 12684992683)) (node (lf 12617973936) (lf 3342703) (lf 12617973936) (lf 12617973936)) (node (lf 123709085524113) (lf 16912449564) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 828746454143238280) (lf 9150666052578913616040) (lf 126458870415456) (lf 828746454143238280)) (node (lf 11879702701) (lf 1693419988130267192) (lf 11879702701) (lf 11879702701)) (node (lf 1026937276964864194) (lf 3383707) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 14430036119) (lf 100067235512366) (lf 14430036119) (lf 14430036119))) (node (node (lf 1417379) (lf 139104127639725) (lf 136355146301546) (lf 1417379)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 14027399305) (lf 136349106503696) (lf 14027399305) (lf 14027399305)) (node (lf 9150562459341049888920) (lf 113261912113206) (lf 9150562459341049888920) (lf 9150562459341049888920))))) (node (node (node (node (lf 13020446854) (lf 2072781) (lf 128655075131446) (lf 13020446854)) (node (lf 1482925) (lf 925799) (lf 136355683172466) (lf 1482925)) (node (lf 1499191) (lf 3506487) (lf 1499191) (lf 1499191)) (node (lf 14027432077) (lf 100065759117336) (lf 14027432077) (lf 14027432077))) (node (node (lf 43431850270731) (lf 860261) (lf 14362894422) (lf 43431850270731)) (node (lf 11879653513) (lf 132506789224625) (lf 11879653513) (lf 11879653513)) (node (lf 9150418326558640242840) (lf 3440993) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 114912858316945) (lf 475164) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 936845489248256136) (lf 15503777959) (lf 136353267253326) (lf 936845489248256136)) (node (lf 15906250925) (lf 2040039) (lf 15906250925) (lf 15906250925)) (node (lf 1630403) (lf 3424633) (lf 1630403) (lf 1630403)) (node (lf 63227757764691) (lf 1597603) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 1228942) (lf 129758144512170) (lf 15436914790) (lf 1228942)) (node (lf 132503030849705) (lf 1121530463204868280) (lf 132503030849705) (lf 132503030849705)) (node (lf 127007486173319) (lf 100065222246416) (lf 127007486173319) (lf 127007486173319)) (node (lf 66526963769369) (lf 117659421818926) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 10134610055) (lf 193520556769360) (lf 138550679928886) (lf 10134610055)) (node (lf 1368103) (lf 876623) (lf 1368103) (lf 1368103)) (node (lf 1396146674501730326) (lf 3440955) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 13960339654) (lf 117657945423896) (lf 13960339654) (lf 13960339654))) (node (node (lf 11745239183) (lf 1941733) (lf 15705071722) (lf 11745239183)) (node (lf 1400875) (lf 132506990543024) (lf 1400875) (lf 1400875)) (node (lf 172627285393450) (lf 3162467) (lf 172627285393450) (lf 172627285393450)) (node (lf 132506252353743) (lf 15033171996) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 47832447000599) (lf 108807456308923179341512744) (lf 126458199326806) (lf 47832447000599)) (node (lf 3154468903) (lf 1990871) (lf 3154468903) (lf 3154468903)) (node (lf 1646787) (lf 3187075) (lf 1646787) (lf 1646787)) (node (lf 14564368533) (lf 1876131) (lf 14564368533) (lf 14564368533))) (node (node (lf 53328528744465) (lf 15772434602) (lf 16644874360) (lf 53328528744465)) (node (lf 11879686289) (lf 208915598835772) (lf 11879686289) (lf 11879686289)) (node (lf 7047028807) (lf 117657408552976) (lf 7047028807) (lf 7047028807)) (node (lf 119311441666201) (lf 126455514972206) (lf 119311441666201) (lf 119311441666201)))) (node (node (node (lf 13355901063) (lf 15101272273) (lf 15033172026) (lf 13355901063)) (node (lf 127005338427527) (lf 647215) (lf 127005338427527) (lf 127005338427527)) (node (lf 12416639157) (lf 3547567) (lf 12416639157) (lf 12416639157)) (node (lf 1712209) (lf 128653061865496) (lf 1712209) (lf 1712209))) (node (node (lf 113811198697607) (lf 128108608643271) (lf 16913031292) (lf 113811198697607)) (node (lf 128654538793122) (lf 1666395641519816754) (lf 128654538793122) (lf 128654538793122)) (node (lf 16980091053) (lf 3342697) (lf 16980091053) (lf 16980091053)) (node (lf 123709085556881) (lf 16107044892) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 14429642887) (lf 136905372803241) (lf 136353804124246) (lf 14429642887)) (node (lf 96768768655502) (lf 1117025763931635894) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745101) (lf 3416479) (lf 1745101) (lf 1745101)) (node (lf 1540279456911474758) (lf 16241680498) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 1859747) (lf 139104396091627) (lf 136354877866086) (lf 1859747)) (node (lf 132503030800529) (lf 3326211) (lf 132503030800529) (lf 132503030800529)) (node (lf 13490512009) (lf 128652524994576) (lf 13490512009) (lf 13490512009)) (node (lf 123709622395033) (lf 136351119769646) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 900812294115631238) (lf 133606435250403) (lf 16241279034) (lf 900812294115631238)) (node (lf 12416524455) (lf 7584194641) (lf 12416524455) (lf 12416524455)) (node (lf 16711622837) (lf 3408215) (lf 16711622837) (lf 16711622837)) (node (lf 53331750412305) (lf 138548666662936) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 114908697059465) (lf 128108608413863) (lf 126457662455886) (lf 114908697059465)) (node (lf 11611234445) (lf 68727597867123) (lf 11611234445) (lf 11611234445)) (node (lf 1540280) (lf 3359091) (lf 1540280) (lf 1540280)) (node (lf 132505178546321) (lf 11677319203) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 972861642219094152) (lf 1925227) (lf 128657893703776) (lf 972861642219094152)) (node (lf 97318524526737) (lf 1693419988130136120) (lf 97318524526737) (lf 97318524526737)) (node (lf 1630279) (lf 83572547584016) (lf 1630279) (lf 1630279)) (node (lf 1777753) (lf 11677417518) (lf 1777753) (lf 1777753))) (node (node (lf 1482915) (lf 139104396091565) (lf 138554169589866) (lf 1482915)) (node (lf 4094107701) (lf 3522833) (lf 4094107701) (lf 4094107701)) (node (lf 15638143177) (lf 138548129792016) (lf 15638143177) (lf 15638143177)) (node (lf 1843413) (lf 117659958689846) (lf 1843413) (lf 1843413))))))
set_option maxRecDepth 65536 in
private def p2261153 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122e1438289087d 0x642246c17902b9 0xfba247c19502e2 0xfca248c4730516) (w 0x12462488287052a 0xc9a249c349068d 0x8541a3c3470692 0xd741a1434985be)) (q (w 0xc2e1ae830a892b 0x125418144978646 0x12660a48264892b 0x69e0d381ad02b9) (w 0x11ca24dc05100cd 0xdd224ec285051a 0x96a1b7c36f02ca 0x820bac175047e))) (q (q (w 0x9dc154400b8016 0x128613b8264893f 0xc92251c1f70431 0x862252c35506ae) (w 0x15403344a7835e 0x109c1e580068953 0xf7401c83fc8957 0xfec1e18006895b)) (q (w 0xf6c21b80068787 0x10de195832887b7 0x862257c0f50285 0xd5c18644b18376) (w 0xf342148006861b 0x10441e28006879b 0x50c0618138878b 0x6a40ae4411827e)))) (q (q (q (w 0x12ce0b2818e8353 0x5720d4c2010351 0x1a104c20b0412 0xd74181420b879e) (w 0xbee17d83068607 0x50218ec35d0639 0x5721e7c13701ba 0xc7419144b5840e)) (q (w 0xd561ab8354896f 0x3521abc1ff02b9 0xf2c04644b98072 0x8c417a43cb889a) (w 0xbe418044bb845e 0x3ac09e407980f2 0xc0610f826685f3 0x12f609b80f10281))) (q (q (w 0x4140e9c1d30095 0x68e0d1818e897f 0x1a032c4bf00c9 0x1a1e0c3c107c6) (w 0x96a1e4c4250792 0x12fe15782ab02f6 0x1306146828708f1 0x130e0bc817f0561)) (q (w 0x131623c829107e5 0x1314145828507e1 0xf9c0f083f6898b 0xfa4148845e898f) (w 0x49c05281408993 0x49a265c10305c6 0x652266c081010e 0xaac23044cf802e))))) (q (q (q (q (w 0xcfe1ae833e89a3 0xac415581850501 0x4e21aec085015a 0x8bc14044d38202) (w 0x135e1aa834489ab 0xf2226cc1e705bd 0xd0a26dc3e50066 0x73c02544dd867e)) (q (w 0x11dc1698456839f 0xb1c164844e88ef 0xb2422a447788ee 0xb3c22b44df858a) (w 0xac226fc4df090e 0x5403344e181d6 0x43c24a82e089c7 0x139605d80b4821f))) (q (q (w 0xc4a273c1ab02b9 0x45426c42fd85fa 0x1dc11582208627 0x13a601a806689b3) (w 0x882275c27704cd 0x12d2276c2c7058a 0x30c06a44b5840a 0x27406a44ef817a)) (q (w 0x13c607d812a813b 0xaa2279c2530551 0x1d405b44f584e2 0xd401c83c0816f) (w 0x112226dc4db09ef 0x10d400344f9857e 0x13f60ff81a889f7 0x136c03344ff8432)))) (q (q (q (w 0x126e01a849a89b7 0x652280c1810091 0x8040ae450382ca 0x141e0e6815c8a0b) (w 0x63a284c0390321 0x2a412d416182c2 0x572285c2a9055e 0x5720f4c1e903d6)) (q (w 0x7fc28241f583ea 0x143e01c81948a1b 0x1a288c1af031d 0x5021c1c38b0706) (w 0x1a080c1430202 0x6ec0ae407b80f6 0x21400e815c8377 0x144e099812c803b))) (q (q (w 0x882122c24509b1 0xa02110c2cf05a6 0x3d415542818312 0x340bb80208a2b) (w 0x12dc10a400d8156 0x7cc0ae40ab83b6 0x7c40fa417783ee 0x6ee0da81ba83e3)) (q (w 0xac415480c70501 0x1140048020818f 0x27406c41f58092 0xa060188192813b) (w 0xc2217dc2fb0641 0x4c0c74309862e 0x4cc1ef43218322 0xcac1ad82f08a2f)))))) (q (q (q (q (q (w 0xc840cb820f0652 0xd6c14983e486b7 0xe8c1f484c70a2e 0x9c410281ff07f2) (w 0xf0416282cf07de 0xc840b5435b859a 0x6240ae416b831e 0xfb41f1835b0a2f)) (q (w 0xc6e18d814c86b7 0x12de0ed84b7041d 0xaf4107834705b5 0xa4c1f7451985ea) (w 0x14760e682188a37 0xcac188851307bd 0x83c1d180af0652 0x65c10283f904d6))) (q (q (w 0xfa426384910a16 0xb141ad83ed03fe 0x146c1f242c5859e 0x5741f1818302d6) (w 0xb3c1f183ed058a 0xca610f8264858b 0x1362162c35b058a 0x284005432b8292)) (q (w 0x2860a382448017 0xb0a122c2310581 0x1dc11142c18462 0x5a60a381688447) (w 0x2d2059c0750165 0x1cc04c40b580ea 0x5d611681748133 0x97212cc22d04b1)))) (q (q (q (w 0x8bc141425d845a 0x96e116825a8507 0x1392161c07709d9 0x1dc110435b80ea) (w 0x89e113824e8443 0x872114c22904e9 0xf6427d407180e2 0x617b8000843b)) (q (w 0xa620a6c3190299 0xc5c17f424f867a 0xa661a7832e84eb 0xcd20a6c3510299) (w 0xd0418d42f78682 0x618a800085ff 0x1a039c073000d 0x1dc003407f80fe))) (q (q (w 0x1d603a800680ef 0x1a03ec07d000d 0xf5c003431587a2 0xc661ea8006862f) (w 0x1a18dc3a1000d 0xd8c003432f87a6 0xe001808c800f 0x1c2046c3c70119)) (q (w 0x82a038c225028a 0x8ac11141458856 0x5d605181748417 0x882111c1490585) (w 0x52403b42218292 0x236215808c80ef 0xc5a112c42d0629 0x10c418c42c38866))))) (q (q (q (q (w 0xc5e1d4831a862b 0x1a18cc42f065d 0xfb41ab400786d6 0xc1e0431b87c6) (w 0x48408e80f1065f 0xcd61f6813f0282 0x50219ec251018d 0x9c417543418262)) (q (w 0x47c091832e869f 0x304141435187da 0xd5e132826f0507 0x1ca1b1c04f03b1) (w 0xac03343a18022 0xf460268066878f 0x4d4197c3ed065d 0xf5604d822687a7))) (q (q (w 0x8a21ebc515065d 0x8a617582ef0172 0xb6c175824b09e9 0x10ae07c814087b3) (w 0x8a2216c06b0745 0xcdc19d82270296 0x2e404d80ff00f2 0xbac17782db05be)) (q (w 0xc9419383550926 0x5ec155414b841e 0x9dc1944227855e 0xb6c1ea82de8653) (w 0x5360a683330677 0xcce09a80f3065d 0xae408482d507b9 0xf5613c82648573)))) (q (q (q (w 0x8a219ac1310669 0x53419c834506aa 0xce217fc2bf05fe 0xd0c114833b05ee) (w 0x75c18f831d06aa 0x66c0cc82ff038e 0xafc1478293031a 0xa3c14982bf0296)) (q (w 0x30c09a83d68297 0x66e15c81d88333 0xec01480270001 0x1e40cd80230392) (w 0xcec07e809b066e 0xbd415e82c105be 0xcfc24981990a32 0xc9c0368275063a))) (q (q (w 0x83c1b2832d0646 0x127c06d8197037e 0x5b412982270746 0xfe413b8205096a) (w 0xa3c0a583ef07e2 0xfac1f683e30526 0xf9c1fb83bf07c2 0x6159828907e6)) (q (w 0x8e14982cd07dd 0xfba000c00107ea 0x4013c29305a6 0xbbc25282108003) (w 0x401384c68053 0x9e14783f08003 0xee0bc817f093d 0xcc419d81df0431))))))) (q (q (q (q (q (q (w 0x3ec15b80710532 0xfcc0dd82d507ba 0x124c149828907de 0xbbc1a98359067e) (w 0xfb41f183a30266 0x41f483f7057e 0x80418d816d02a6 0xfe41fa800107d2)) (q (w 0x8c1ef802704be 0x9e032813e8047 0x1961aa849307b1 0x8a038c03b0961) (w 0x600083e90406 0x600082c70a35 0x99413781890505 0x7340c1848c8047))) (q (q (w 0x54c0ab831a81b7 0xfb41f184b481fb 0x63c0b9816a8297 0xf8c16382c901b6) (w 0x55e00083e507da 0x2ca0b5c3210781 0x9f417a416d8182 0x66e0f183628333)) (q (w 0x994137827b0165 0x71e16384908377 0x5740e8835105cd 0x6140e381ab0546) (w 0x99413780c102d6 0x88c00083e507c6 0xfc20abc15707da 0xfbc0ab81c7851a)))) (q (q (q (w 0xa741754157858e 0xc9a0e4c2bf05b6 0x63a032c32500ca 0x7e406d81d782c6) (w 0x124c0e44223839a 0x83c192832706aa 0x8a615f82ee8393 0xcca129c3470421)) (q (w 0x9d60a1813f01de 0xfe213ec13707a5 0x6641974283869e 0x9f6090811d04fa) (w 0xb4c248427584ea 0xfb411081ba8533 0xb4c1f781c70532 0xbac26b82da8377))) (q (q (w 0xafc0e4829f0542 0x10dc21682108393 0x9a110c3130696 0x52e0b5814b02fa) (w 0x124c16f82230226 0xf941f683e3064e 0xe140e483f90002 0x124416a83dd0442)) (q (w 0xfdc0dd84c707e6 0x8861f483f502ae 0x65c0c781630969 0xfb41f18221041e) (w 0xfe4248800107ca 0x6ec26383f30392 0xfa41fa815707ee 0xa6615a810c8443))))) (q (q (q (q (w 0xc2402781150336 0x66e191831d065a 0x41f2827d0295 0xf8c111819b070a) (w 0xfdc00083e507da 0x55c0dd83e707ea 0x124416a83dd07d2 0x9d41c2414b857a)) (q (w 0x83c0d08365085a 0x88415e814b0422 0xfdc1f981c907f2 0x55c0dd84c707ea) (w 0xa0c154414b87d2 0xb6c0cb824b093e 0xc8c1a18353041e 0xcac119824e8337))) (q (q (w 0x2e407f826500f2 0xfac17582ef04e2 0xd5414d825f077e 0xb7c16d809b064a) (w 0x12d203cc3270926 0xfe424f809b8356 0x124c16d824b00f2 0xf941f683e3064e)) (q (w 0x76c02684da80f3 0x65c1f2818f02be 0x66c18e8079041e 0x6ac0b540798002) (w 0xf941f683e3096a 0x1e415f83f90173 0xfd41fb80010296 0x55c0dd84c707ce)))) (q (q (q (w 0x5bc25b407987d2 0xadc0a683dd0212 0x98413981cb05aa 0xb6c16f815d07de) (w 0x6940d5828d05d6 0xcfc1aa8493032e 0xc8c192832700ca 0xf841f583ed07c6)) (q (w 0xafc14d800107ca 0x3fe19a82ee80cb 0x124c16d824b018d 0x10b41c280ff06b2) (w 0xfd41fc82bf07da 0x194108820f032e 0xf9c26283f107f2 0x405c406587ea))) (q (q (w 0xfdc03c8065098a 0xfa40ab81bb098e 0x1e60d284e680cb 0x63a01dc03b0a0d) (w 0x95428a40b982e6 0x4260d5816081ff 0x71a0a5c1ab031d 0x53616683ef058a)) (q (w 0x5340d584f70321 0xb34248800107ca 0xf400f406580ca 0x5360b38194807b) (w 0x6a410080b90635 0x41f2806501fa 0x6a410c83e307da 0x41f2806501fa)))))) (q (q (q (q (q (w 0xaa2000c3e307da 0x4fa032c15d0312 0xc403340fd8206 0x101c14783fc8207) (w 0xa2414584ac82af 0x58607480d682bf 0xa240af819307f9 0xf7407584c282bf)) (q (w 0x59e1448409052e 0xff405cc1790171 0x63c1fe416782ce 0x5be07580d282d7) (w 0x5ce203828f02d5 0xaba0c4c0030785 0x66e14b83dd01d6 0x66a0d5c23d01a5))) (q (q (w 0xb6c1a28355069e 0x66e12581df057e 0x66c15482790a0d 0x5cc25a840f0816) (w 0x10341fd840302ce 0xff41498405058e 0xa4c0b54173831e 0x5ae0b982cd080a)) (q (w 0x57e0b5815f0811 0x36a016c02d01ad 0x57c0b5c3fb0806 0x27404c80d882bf) (w 0xf740d28508813b 0x101414382950812 0x9e411b82a882e7 0xf720cdc3d5034a)))) (q (q (q (w 0x102414581a58a12 0x36c0af81730336 0xfec283840307f6 0x6920b9c1670806) (w 0xa1420481af0522 0x14120cdc173080e 0xd6c06c41a5839a 0xcf40fc41bb81ae)) (q (w 0x66c0e680db096a 0x10240b3840307f6 0xa342028165050a 0x5960af8173080e) (w 0xf7414484e10811 0x5ce0b283fd052e 0x3b4017824701ad 0x57c0b381730386))) (q (q (w 0xa242048293080a 0x5941fe829707ba 0x8ec0af40ed841a 0xff4149840501da) (w 0x8dc1ea40ed82ca 0x9e41498405055a 0xa3c20382890812 0x102414b83dd01d6)) (q (w 0x3b40af816b0512 0x992076c16507fa 0xa3c203815f0482 0x5941fe8293080a) (w 0x6407580d682d7 0x9e40f481690026 0xf74076840102d6 0xa2414b84070812))))) (q (q (q (q (w 0x57c0b283fd051e 0x4e20183fb02ce 0x50a00cc4030311 0x47409f40ed8242) (w 0x5c0ee805882bf 0x5960518098802f 0x620b3c09301a5 0x12fa0b4c11d0242)) (q (w 0x2d20b5c08101c2 0x6ec04e80990102 0x1d403980d8813b 0x6260a3850e82e7) (w 0x5b6137816d04c9 0x42a0c1c1830389 0x135c176410b81f6 0x71613d82668337))) (q (q (w 0xb0a0e3c0e906f5 0xa0e5c46d0006 0x2d20eec0e301ba 0x19a0efc0d3017a) (w 0x88602881f98066 0xc03a807301a5 0xe840694223811a 0x66c16e423381aa)) (q (w 0xac40c284d48337 0x94c16f41858556 0x29404f80d28477 0x8f60e882c0813f) (w 0xe12123c27f02d5 0xaaa127c3a300d6 0xcc1e1425384ee 0x99e27c844484c3)))) (q (q (q (w 0x9ce1bf82bf06f5 0x10402381870049 0x18c0e7805c830f 0x50a00dc0510036) (w 0x25c06b40638246 0x6dc0de815c839f 0x3c00a80d6836f 0x9d605881c4801f)) (q (w 0x27a0cec19d0425 0xaaa04fc081016a 0x9dc17a425184a2 0xa0e0df815c84fb) (w 0x97214ec0330955 0x6240b9417b82f6 0x7840f2839082e7 0xe740f18464853f))) (q (q (w 0x79c1c7429f853e 0xa7e14f84570896 0xa8e1c681e30871 0xab622f81e3072d) (w 0x78e1cd81e308c5 0xad606e81370279 0xae60a881770961 0x2a605480a301ad)) (q (w 0x6212bc2570309 0x86200cc0ef01e6 0x7ac0d241e983d2 0xaf602883c2834b) (w 0x5a2105c1490415 0x14c15e411b8236 0x5a602883c680a7 0x6a123c089048d)))))))) (q (q (q (q (q (q (q (w 0x20412b401b8106 0xb0606d819084af 0xe920b5c08902d5 0x133409e42c580d6) (w 0x45c09a813c85b7 0x34c06080b485d7 0x8b411782aa85db 0x25404884be85df)) (q (w 0x4ee09d82f485ef 0x4fa17fc02f00cd 0x7741124313826a 0xc7e05880d28637) (w 0x5d606b81750325 0xc86115800300ed 0xc9624282bf0901 0x4f609180e30279))) (q (q (w 0x532198c147031d 0x29c0134037806e 0x13c087414d8286 0x432087c11503ca) (w 0xe40ba410d81f6 0xe4c001838282eb 0x11a400183188667 0xcde0018074866b)) (q (w 0xce621e80030791 0xcee14a829108e1 0x894275828d0669 0x4dc046832100ea) (w 0x126c0fd433d826a 0xaa407c82170386 0x8b411782ef05ce 0x554118815902b6)))) (q (q (q (w 0x4dc09a82c90006 0xb1c19e415b827e 0x18a0adc15b027e 0xd420adc15b01ea) (w 0x1cc03a816f0522 0x9fc0018335011a 0x48c08f822f04ee 0x4ec15541fb82b6)) (q (w 0x56c17282e303f6 0x56e17782228277 0xf320fdc32f01d6 0x1b400342178006) (w 0x1ac1af427f862e 0x116c10b42e380da 0x119c0018224842f 0x91403c849e85cf))) (q (q (w 0xf5411b818e865f 0xcbc13b84f302ba 0x7a03cc24500f2 0x110200fc17d007e) (w 0x50201fc2970522 0x3bc0a0424581d2 0xcbe01780d681df 0x134a0d8c1b10431)) (q (w 0xcf60a0814309de 0x12aa19fc1330759 0x1621a1c4390936 0x113c1a18067006e) (w 0xa2421c8039050e 0xcf201bc0eb08a6 0x16601b82e9053a 0x592129c25504a5))))) (q (q (q (q (w 0x23c06941658022 0x60c0c8429d815e 0xa2421c4183891e 0x113c04980d70072) (w 0x92c28a8453049a 0x844193849305c2 0xe3c14f811500d6 0xbcc1e583ad01da)) (q (w 0x115c2258135026e 0x16422c83ff0282 0x16422c8203006e 0x4dc03183ca806f) (w 0x4dc1e5424d826a 0x93407183ca85e7 0x4fa126c135026e 0x4f406e83cb023e))) (q (q (w 0x116401b824d0282 0xa5423b403780b2 0x145a02cc2d907ce 0x8a209ec2af0986) (w 0x113a114c30b06a6 0xdc1f38295059a 0xabe0f884b0849b 0x13c20f8c1f10431)) (q (w 0xffc22a83278452 0x116419f845708b2 0xdc20a824d00b2 0x114c194845080b3) (w 0xdc1f3828b0522 0x4d4179424d80b2 0xbd40e8807885e7 0x10e413b80ff05e6)))) (q (q (q (w 0xa5c126845308a2 0x109c226828b0522 0x113c02c803707ce 0x1e601b83e7052a) (w 0x114c01b828b07cd 0xde02c80790276 0xa0a02cc1cd0279 0xbdc06940798372)) (q (w 0x6e60de84a2827b 0x74624e84c108e1 0x93623d828f0889 0x30e06580c304a1) (w 0x110a128c2970875 0x10fa141c28f050a 0xcda179c297052a 0xa2c22142f7811a))) (q (q (w 0x3dc1294329852e 0xa541948339087e 0x1a07bc297007e 0xc18b40078006) (w 0xce60018314866f 0xcf615580cb0309 0xbda19fc0cb0555 0x4d419040bb8176)) (q (w 0x4d40af4343826e 0xd1613b80fe82bf 0x1a19cc46b0671 0x1bc1b0400786e6) (w 0xcda037c2e30702 0x3ba171c33300d6 0x46425740ef826e 0xe3403583aa868f)))))) (q (q (q (q (q (w 0xe6403583b6869f 0xccc03583b086a3 0xcac25042e385c6 0x11140cf837a8667) (w 0xaac11c826886ab 0x8fe11f82b08473 0xe046800300e5 0x23611e81370331)) (q (w 0x5b20ccc3b1066d 0xb4416a832b019a 0x114211ec2d50676 0xa241a74269855a) (w 0xcfc0a042ad86a2 0x5f4010433781e2 0x7a010c041008a 0x119c18d401f8012))) (q (q (w 0x116043808c8083 0x532046c14f0571 0xbbc25f414d8242 0x2360aa808c8573) (w 0xbda02cc2ef00b1 0x33426241558182 0xc4e08b831285ef 0x7f610c851d03f9)) (q (w 0x7d610c850103e9 0xc6e20a81e1082d 0x122c23982930885 0x11ec1468474867f) (w 0xd6e143833886b3 0xb540e8832b0045 0x3ac080815a86bf 0x4f20adc3470002)))) (q (q (q (w 0x50400080cb017a 0xd7c0ad808901e2 0x10fa09ec2d1047a 0x8f4000415b851e) (w 0x104071835a847b 0x4f415a83130286 0xa1c1734041847a 0x45c08c83cf0672)) (q (w 0x10611e813d0082 0x24408bc0b501a5 0x784230409181c6 0x108208cc48308a6) (w 0x38c0a142b58636 0xcac250809081c7 0xbbc17582d10446 0x10411e80eb048e))) (q (q (w 0x82020c2d5027a 0x5aa048c0d5017e 0xafc01440bf84f6 0x4f60ad84708053) (w 0x11020adc4970259 0x4f609e828d0526 0x5ca0b5c2c10361 0x8bc15441738072)) (q (w 0x125408641b1845a 0x8f602b83c6845b 0x92123c1e50719 0x133426940c5818a) (w 0x502154c1430282 0x11e2160c14309a6 0xa0c22082830512 0xb4605e80b28507))))) (q (q (q (q (w 0x862071c12101c5 0x9dc11342eb837a 0xc4e0f58208844f 0x972016c0970059) (w 0x99c223425d8152 0x4ae114812a84cf 0xbbc114c0eb0001 0x4600880988637)) (q (w 0x266091811f0445 0x48e069816501a9 0xb0a0b2c0590431 0x14416143398056) (w 0xee4035839b068f 0xd7e08e81ca86b7 0xce41bd43618242 0xd6c03383b900da))) (q (q (w 0x16607a80588673 0x11120dbc1ff036d 0xc40b5435b8512 0x118c219846d06b6) (w 0xee4034837b0672 0x3240fa416b8736 0x40410c80590396 0x120407c81c10856)) (q (w 0xee4034837b02d6 0xce423184330736 0x32624d82c280b3 0x17a0b5c4a30a19) (w 0x11b400f80db03a6 0x16404080870866 0x10cc236816b00ce 0xd1c02c833908c6)))) (q (q (q (w 0xd1c02c41c180b2 0x53400f802683a7 0x2401e41f58432 0xd1e0e5810500ba) (w 0x20c053804b00b9 0x7d40fb81f3068e 0x50c09f81d300ce 0xce423181c106c2)) (q (w 0xbac104405980b2 0x12e025805e814f 0x10ba02fc4b10411 0x95415841c18932) (w 0x54c0bc804a83a7 0x35400880d28097 0x5e60eb815c8023 0x2ea0ebc11d05f1))) (q (q (w 0x2ee0a0813f014a 0x7ce166820b0491 0x92415380a902f5 0xe426740a9858e) (w 0x5ee1e1803900ce 0x3ac0fac2890811 0xf0c0bd83fd001e 0xbe2007c26100ce)) (q (w 0x13420bdc1310226 0x117c26482850356 0xa1407084608357 0x5040fbc45f0992) (w 0x6ac146845c8417 0x2f406581f708be 0xbec08641ab8416 0x76e0f2804f03b6))))))) (q (q (q (q (q (q (w 0x1220f2c50308a9 0x93c1f44049804a 0x82e198842483ef 0x7ca127c0e90285) (w 0x9540b3824904c6 0x50a0b3c0ff0126 0x6bc0d841f381d6 0xa360f0821084c3)) (q (w 0x552153c1e108f9 0x5a418c4155845e 0x31e0d880c685f7 0x12d20d8c1b10a15) (w 0x4540ed43318976 0x12e0be804a83b7 0x9aa048c0810121 0x2420bec0b104f6))) (q (q (w 0x78411d409181be 0x9ae06082b881bf 0xce606e84ef0281 0x42020c2cb0081) (w 0x5c40e142cb8162 0x70e144848282e3 0x556132815504dd 0x1920adc15b0425)) (q (w 0xda032c1cd01b6 0x2403343478082 0x74024400980a2 0x3d40e9401d81e6) (w 0xedc14383b28093 0x70e0e1844683a7 0xc74181829903b1 0x73405c815c83b3)))) (q (q (q (w 0x85415082e08173 0x6e60dc850c82bb 0x129a0e6c033039d 0x73e12c825b02fe) (w 0xeb414382d30765 0x7241d783bb03c2 0x5e20e4c3bb075e 0xeac10081ff0352)) (q (w 0x74c1d483b10512 0x48a0bcc1c90536 0x48a061c0bd0186 0xcc16141a984d6) (w 0x50c00680468393 0xfd2006c2810062 0x2342864047852e 0x804157850c83a7))) (q (q (w 0x96e01a82c284b3 0x5b41958241032a 0x11ea023c047088a 0x11e1fa80470522) (w 0x360d980f90019 0xd7a07cc1090a19 0x11c071813f079e 0x14241ad40e38262)) (q (w 0xb5c06c82630152 0xb0c00b8057002a 0x10424080470392 0x15c0e4806680af) (w 0x132c0e582f5023e 0x4fc0a083cf014a 0x38c09880470082 0x296121827480af))))) (q (q (q (q (w 0x11a054c23f0325 0x3ac02340e38a12 0x10cc23684fc8213 0x72a08fc25b0322) (w 0xbc413880ff02fa 0x11d408480470202 0x93414482930902 0xc2c1a9811f088a)) (q (w 0x4cc1dc40ff825a 0xd5410940ff81fe 0xb4161411f88c6 0x120423a8109023e) (w 0xc441448293086e 0x111407f8047025a 0x3ac1448480823f 0x47c098814102fb))) (q (q (w 0x56a08fc047088a 0x12040d083b90266 0x118c02380eb038e 0x96c27740ff81fe) (w 0xba40a081010272 0x3fe07f8047023e 0x65c10a81e103c9 0xd6412d80d70152)) (q (w 0x47e21b8047049a 0x4d40e582530665 0x47c11380450662 0x47e219813b090e) (w 0x10cc23682270411 0x6bc05480d682b7 0x56c126835904b6 0x42408f8463008e)))) (q (q (q (w 0x3fc244812d0622 0x2a407583408153 0x28c08b40a9808e 0xa1c23a40a38102) (w 0x3a412d81828213 0x12041ad80470152 0x3fc24482030152 0x2a40848480822f)) (q (w 0x78c0f384de8213 0x9ba08fc20d0736 0xe406c850f0142 0x3ac24040a1808e) (w 0x56e0be844481b3 0x11c23d828501b1 0x45c05780a101b3 0x107c023815b00b2))) (q (q (w 0x10dc249815c8143 0x121c188830f022a 0x15c163840b025a 0x122404a8481023e) (w 0x107c07f81090152 0x12e4057839b00b2 0x284023803901ae 0x2bc02c80a880af)) (q (w 0x120420f80470972 0x28402b847b050a 0x2a4057823280af 0x1640238433012b) (w 0x111414484810142 0x15e064841f00ae 0x111414480950901 0x164023843300ae)))))) (q (q (q (q (q (w 0x52a02bc41f0142 0x804231405982c6 0x2e41ad409580ae 0xd6a050c43308da) (w 0x10cc23680a109fe 0x120404a805708c6 0x38405280d2812b 0x4e412981ca8143)) (q (w 0x29604a804701d6 0x294050c0b10141 0x25402380eb0202 0x11c04a80eb0282) (w 0x11c0a081df012b 0x29404b8072814b 0x362023c0470866 0x38a023c047012a))) (q (q (w 0x12041498445035e 0x15c2318475050e 0xb6c0c24047808e 0x15e02080eb067a) (w 0x2561c5839301f1 0xe5404a82930719 0x25e1678046812b 0xe5204ac2d30129)) (q (w 0x2541cc82d3050e 0x42c14e8128812b 0x29607d830905fa 0xe44037823d0705) (w 0xe6414583848153 0x109205cc42b048a 0x11a064c1470a22 0xa9413240d3859a)))) (q (q (q (w 0x38e15d804681b3 0xaa207cc2fd09e1 0x38418f40ff8082 0x426180804681c3) (w 0xb5a023c21f008d 0xacc19541178566 0x4b61598272823f 0x11209cc2b30649)) (q (w 0xacc13340458566 0x56e0aa81d08297 0x20aec08106b9 0xa2420941638522) (w 0x80c200417d883a 0xd9c0b483c28307 0x616035806d070e 0x39604980e5065d))) (q (q (w 0x6461c382c50305 0x50c09f81350031 0x60a00cc0ef0236 0x64400c836700da) (w 0x6142004019874a 0x100c0dc411b874a 0x46a0c1c11b07f6 0x6dc0f841858402)) (q (w 0x61408d83fb0806 0x7fc0de801c8323 0x64426681270a1a 0xfec20181430202) (w 0x60e0c281830236 0x604021802b0785 0x143417581bd018a 0x61408d83fb0806))))) (q (q (q (q (w 0x14c033402b8306 0xac1b38069070e 0x100c0b54043874a 0xd9c034838707f6) (w 0x14e1d2811b0056 0x47428682bd0095 0x46c0a6801f004e 0xfec02980db0086)) (q (w 0xd9c03483870806 0x83a00fc3a50056 0x4d42154027832e 0x10e14581f68057) (w 0x4d4015824506a2 0x69c03c82ac8097 0xec402582e3003a 0x54c0a8806b0752))) (q (q (w 0x14e11e83168097 0x12d410180ef0095 0x12e03583b10752 0x19e21d828908c1) (w 0x10a400e81ad037e 0x914021846080f3 0x1e410b81350056 0x3bc10284b5040e)) (q (w 0x80c025845b0852 0x10e11e83cc8057 0x7421b829f004d 0xb8c18880f300c6) (w 0x64098813509e2 0x81410380b90082 0xe2c1c880a90712 0x6610180ef0056)))) (q (q (q (w 0xdc41c88069075d 0x66101801900de 0x88424d825107d1 0x66200ec019079a) (w 0x9fa003c00700da 0x4dc09a80070036 0x6e00e8019027e 0x9e1d3806d06d1)) (q (w 0xa441da806d06ed 0x1c1e780450002 0x6c0908125023a 0x6e1018019003a) (w 0x61c01281510015 0xb406b80910042 0x2e074802f01ca 0x200ec15508d1))) (q (q (w 0x3ac21e8021852e 0xd5c234402584c2 0x564115829b050a 0x11ac01282ee8057) (w 0x512012c2030056 0x22c171800702d2 0x9422d8089010a 0x56c14a831a8057)) (q (w 0x21404482e70456 0x116069802d8116 0xf2c14680f90659 0xb416382d308de) (w 0x104201802b008a 0x116c04480850116 0x8c417a8131004a 0x11a2012c419045e))))))))) (q (q (q (q (q (q (q (w 0x8ac23582850046 0x3ac0b1801c8047 0x21404582ef0456 0x145200ec0250046) (w 0x2b407a815d04f2 0x9617282aa8047 0x5da015c01d0969 0x7401d402d803a)) (q (w 0x11600e81dc8077 0x88a025c01d09f9 0x741894063803a 0x21600e809880f3) (w 0x17a044c01d014d 0x740f4405f803a 0x24600e80ba8117 0xa04cc01d0135))) (q (q (w 0x740324003803a 0x26e00e81d280cb 0x692053c01d04b1 0x6ac10b401d803a) (w 0x1322056c10101da 0x2b605680b981d6 0x4040a1809f00c5 0x30c05681268177)) (q (w 0x4040a08217066e 0x132404f84c90082 0x27e05c81430172 0x117c04f828508c1) (w 0x2b608981f2813f 0x24e04980e701ad 0xa2040c0810595 0x12c10c40b98266)))) (q (q (q (w 0x30e06982f28097 0x31622381150719 0xdb206dc10100c5 0x5ca073c02f0072) (w 0x16c03740f389c6 0xa4c00583b281f3 0x2e07c806b00b6 0xd3c081801502e5)) (q (w 0x2e07c800b00b6 0x1bc00ac02f02c1 0xd42005c05b0016 0xa5c02d834f001a) (w 0x1bc00580010516 0xa2418a400b80b6 0x3d4076400d8792 0x3e6144836c81db))) (q (q (w 0x4b415b84dd05b9 0x71410d804701f6 0xa3c0738338808f 0xdf4023837702c6) (w 0x2f419b824b097a 0xeaa023c0f10282 0x39e0b1828f0972 0x42c09480cf0001)) (q (w 0xd3418482fd014a 0x42407d82bf05ba 0xeec1de80e7076a 0x2f415c804700da) (w 0x92c01381310196 0x12f407883370282 0x44c08e8125000e 0x1bc0768041003e))))) (q (q (q (q (w 0x32e24d827e808f 0x39e03780cf8756 0xb1c069832706f9 0x39c036837506fe) (w 0xa540038135004e 0x40788131052e 0x11c0f98143027e 0x1bc020801f01da)) (q (w 0xa24065836c800f 0x9e003806f06f2 0x1b41db8289019d 0x1e0378007004e) (w 0x9e12482c704b9 0x3ec182830d025d 0x11c1e88110808f 0x32e07d80af011e))) (q (q (w 0x9240dd80d901ad 0x32c0a3814f004e 0xf0c069807500ee 0x75c1c54027878a) (w 0x4340cd804f0262 0x55415f8047015a 0x92c250825507b6 0x1dc1328271086a)) (q (w 0x2b601c800c808f 0xc6401c828f0791 0x92416380ad008e 0x1dc057802701a2) (w 0x41c03a83c5028e 0x11e0b680b6804f 0x11c01382d3068d 0xb541fd402780ee)))) (q (q (q (w 0x9e0698075004e 0xa3c056c0c90861 0x1dc02340af850a 0x1d40c48424808f) (w 0x9c1128293008e 0x4e40058348808f 0x120c1cc8461022a 0x6340ed40758812)) (q (w 0x16c2218075083a 0x8b416f405b85b2 0xa240a5841300eb 0x13c08a82d900b6) (w 0x1214144844880b7 0x1ac029806e816f 0xe42029c20d0152 0x10c1b84095812a))) (q (q (w 0x14c04a83af00d2 0x1e603c80888087 0x1dc148816d0631 0x12ca044c23d019a) (w 0xeac1db83b3035e 0x6bc0d1808a8153 0x1a41b6837906de 0xa2c14a80ad0152)) (q (w 0x73a045c1d5052e 0x7b403280f50966 0x6bc253816503d6 0xde403483b68153) (w 0x2240458042815b 0xea2044c053012a 0xef2045c36b00d2 0x82a065c37f00d2)))))) (q (q (q (q (q (w 0x2a60c580a9035e 0x11c074802f01a9 0x14c04a808b000a 0x3e2045c0890002) (w 0x3ac056817900d2 0x6406582c901fe 0x2540448001012e 0x22c021804b00a6)) (q (w 0x66021808b003a 0x1e426980bd01a9 0x93c12280e9005e 0x224000808b0032) (w 0x5e41db40198086 0x6c04b401d877a 0x3bc07b80008037 0x57c00d82ff0062))) (q (q (w 0x6e00c84a900aa 0x1740f780090079 0x40409f810500c2 0x47404180550952) (w 0x4cc09540098032 0xf6c18b83c501f6 0x242088125043a 0x10400f801b012e)) (q (w 0xb4c17940098032 0x7e16880908037 0x402a84e90035 0x6400484a90066) (w 0x2e00582508013 0xe5a00cc23704d9 0x1b41bb806b05f6 0x1cc0dd401b876a)))) (q (q (q (w 0xa2422080390936 0xcd2018c479085e 0xce076815f097a 0x29201ec49b0631) (w 0xcb41da81130266 0x34c10a81f301d6 0xfc09e819f0002 0x101c00d803d0882)) (q (w 0x11fc17d83770082 0xc601884c4807b 0xc601880330079 0x424d80390139) (w 0x1142019c33b027a 0xcc16982c7054e 0xc620d80410062 0x11f410682c904d1))) (q (q (w 0xce018839703ce 0xbe201ec0eb03a1 0x2d405e80c1004a 0x74409d82570022) (w 0x4602082c7007a 0x10bc02b80990561 0x11c41438479027a 0x960088031007a)) (q (w 0x10dc10a819702e9 0x9412582e10696 0x45400d803d027a 0x101c018839708fa) (w 0xb4c01980110082 0x37c0ec8322804b 0xcc00d80d30422 0x13c008847d022a))))) (q (q (q (q (w 0xc41cb802508a2 0x2d2021c041080e 0x14e09180a30352 0x23c0558235021d) (w 0xaac15882ed032e 0xa1c23c804f00a6 0x11440218471007a 0x11f4019801b004a)) (q (w 0x101c01883970022 0xb1c19d40118082 0xcea012c0110002 0x1144008800105a6) (w 0xe5c0208407009e 0x34c19d40338062 0x114201ec0110002 0xcec19181d905a6))) (q (q (w 0x4400082110476 0x11f401981e7022a 0x101c0188397004a 0x4601e801b0082) (w 0x9602080dd0101 0xc60ce828d088d 0x120a019c1f507f9 0xaa018c28d0062)) (q (w 0x91c223402b844e 0x58c00d84c8807b 0x31401e80748037 0x29c04d84470296) (w 0x117a01ec2030192 0x5ec11d40118022 0x5fc06340298052 0x12c053820303fa)))) (q (q (q (w 0x10e0d7809b0152 0x5ca025c0eb01fd 0x136c287801700a2 0x652029c18b0002) (w 0x126c2748035002e 0x14c066816d00ee 0x3cc0dd40178082 0x58c00840358072)) (q (w 0x36a029c017006a 0xe407583390126 0xa8c02883c88073 0x14c19f405189b6) (w 0x9407582c080ab 0x47c250816d00af 0x3ac042814280bb 0x17402a4025804a))) (q (q (w 0x7c04380b280ab 0xc621b8030803f 0xca400081f90019 0x4d4022800c80bb) (w 0x434089813f0286 0x462022c3290002 0x14619480510512 0x1340228031060d)) (q (w 0xb4c1a3817d00ba 0xc60298055058e 0x88400e80b9073d 0x1440e1805b001a) (w 0xb4c1a383290002 0x14c020803102fa 0x14c0338055058e 0xc8407e827c801b))))))) (q (q (q (q (q (w 0x12f41a284a10686 0xafc01480008063 0x108c21082b5052e 0x5bc00040298826) (w 0xf240138073052e 0x884025402780a6 0xeac0f080b8808b 0x414b8449088e)) (q (w 0x14c0148027008a 0xc41698347058e 0x5c2013c055001a 0x124011816701ca) (w 0x3ac0a1810100c6 0x10ec14b80010142 0x14c0068031004e 0xa5c0fd400d80aa))) (q (q (w 0x1ec03e807f0792 0x9e07581cc8047 0xa600680530505 0x8a022c0eb0175) (w 0x14c09e8163004e 0x36014800d0022 0x38c07a834304f9 0xcfa014c02b0942)) (q (w 0xae006805301a6 0x30c024c0570001 0x14c01580d30052 0x34c09e402b801a) (w 0x36029800d0056 0xff4020800f0041 0x3600680530082 0x400b82910021)))) (q (q (q (w 0x9ba010c00d0312 0x1600280470292 0xa3c008402b801a 0x3401084250056) (w 0x860748000801b 0x1c401d81b50361 0x70a015c27700be 0x5f405b8133064e)) (q (w 0x5c0698203003a 0xee0588000803b 0x2017c02f0001 0xf3c00040478442) (w 0x14605f8000809b 0x2007c00f0001 0x38400040538672 0x15e072800080ab))) (q (q (w 0x2025c04b0001 0xe40004045808a 0x6e066801a8073 0x200fc0cd003d) (w 0xd40004015802a 0x960128000806b 0xcfa000c0270001 0x45c0144027802e)) (q (w 0x2402082770382 0x26013825f001a 0xbcc11480510581 0x2600b8009004e) (w 0x2400b8025067d 0x9fa004c01705e6 0x4f2012c06f008e 0x441488009006a))))) (q (q (q (q (w 0x14c00140098012 0x8401780150202 0x4011400380ae 0x1c214801700ce) (w 0x600680090006 0x404f80030049 0x8a000c009001a 0x10ec1c6800702d2)) (q (w 0x1414b800b0652 0x6c000800d002e 0x26c000c00d0002 0xcfc00b81d08007) (w 0x1c00e8000800f 0xbdc01a82828013 0xb1c00340098012 0x5c17940078012))) (q (q (w 0x1c000802b0092 0x63c13c80188013 0x129c046802d00ca 0x1640fe400b835e) (w 0x6bc01c801f0016 0x8e2005c00105a6 0x134c02a803b04f6 0x3611481410286)) (q (w 0xe3401b804f0079 0x104c020809b05a6 0xc4005800d052e 0x4600080070012) (w 0x10a00ac0430279 0x6600080070022 0x11402680030095 0x1c0088019007e)))) (q (q (w 0xc06980088007 0x2406980148013 0x29c00380010006 0x10ba001c001000e) (w 0x400180af000a 0x101414a800e8007 0x1022002c0410006 0xca003c407050a)) (q (w 0x260208003002e 0x17c1fe82970019 0xfec00980090016 0xc02080050002) (w 0x10400180070013 0x4c2538156800f 0xc00480070082 0x282c70002)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2261153 : (runProg 5 (evenMask 217) (s2261153,get4 s2261153 0) p2261153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h79 h80 h95 h96 h101 h105 h109 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2261153 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u110 (R u109 Z2357 109) 110),Z4041,(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z906 82),Z2804,Z4162,(R u82 Z906 82)⟩,⟨(R u82 Z1325 82),Z3496,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1840 98),(R Z3918 u78 78),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R Z191 u66 66),Z2538,(R Z4063 u93 93),(R Z191 u66 66)⟩,⟨(R u82 Z999 82),(R u55 Z2865 55),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u96 Z1437 96),Z3722,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2031,(R Z3942 u78 78),Z2031,Z2031⟩⟩,⟨⟨(R Z400 u80 80),(R u123 Z2634 123),Z4109,(R Z400 u80 80)⟩,⟨(R u82 Z1109 82),Z3012,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3854,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨Z2057,Z3982,Z2057,Z2057⟩⟩,⟨⟨(R Z614 u80 80),(R u55 Z2701 55),Z4137,(R Z614 u80 80)⟩,⟨Z1212,(R (R Z3096 u59 59) u64 64),Z1212,Z1212⟩,⟨Z1777,(R Z3896 u78 78),Z1777,Z1777⟩,⟨Z2229,Z4020,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u110 Z2367 110),Z4046,(R u65 Z115 65)⟩,⟨(R u82 Z912 82),(R u63 (R u55 Z2814 55) 63),Z4166,(R u82 Z912 82)⟩,⟨Z1344,Z3579,Z1344,Z1344⟩,⟨(R u110 (R u98 Z1948 98) 110),(R Z3924 u93 93),(R u110 (R u98 Z1948 98) 110),(R u110 (R u98 Z1948 98) 110)⟩⟩,⟨⟨Z307,(R u34 (R u18 Z2560 18) 34),Z4086,Z307⟩,⟨(R u82 Z1009 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3762,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2042,(R Z3948 u78 78),Z2042,Z2042⟩⟩,⟨⟨(R Z405 u80 80),(R Z2643 u119 119),Z4113,(R Z405 u80 80)⟩,⟨(R u82 Z1119 82),(R u127 (R u123 Z3050 123) 127),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3861,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2080,Z3994,Z2080,Z2080⟩⟩,⟨⟨Z788,(R (R Z2749 u101 101) u119 119),Z4144,Z788⟩,⟨(R u96 Z1216 96),Z3177,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1794,(R Z3902 u93 93),Z1794,Z1794⟩,⟨Z2250,Z4025,Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2458 u46 46) u47 47) u64 64),(R Z4052 u93 93),(R u65 Z126 65)⟩,⟨Z948,(R u63 (R u55 Z2821 55) 63),Z948,Z948⟩,⟨(R (R Z1367 u31 31) u59 59),Z3595,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3931,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 (R u82 Z2587 82) 98),Z4096,(R u79 Z335 79)⟩,⟨Z1053,(R (R Z2910 u119 119) u128 128),Z1053,Z1053⟩,⟨Z1500,Z3793,Z1500,Z1500⟩,⟨Z2046,(R Z3954 u78 78),Z2046,Z2046⟩⟩,⟨⟨(R u79 Z543 79),Z2678,Z4119,(R u79 Z543 79)⟩,⟨Z1167,(R u127 (R u123 Z3057 123) 127),Z1167,Z1167⟩,⟨(R u98 Z1735 98),Z3868,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u110 (R u98 Z2160 98) 110),Z4006,(R u110 (R u98 Z2160 98) 110),(R u110 (R u98 Z2160 98) 110)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z2753,Z4153,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1223 96),(R (R (R Z3201 u46 46) u61 61) u64 64),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u98 Z1826 98),Z3909,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2261,Z4029,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4058 u93 93),(R u65 Z130 65)⟩,⟨Z967,(R u55 Z2829 55),Z967,Z967⟩,⟨(R u96 Z1425 96),Z3633,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2013,Z3936,Z2013,Z2013⟩⟩,⟨⟨(R u79 Z346 79),Z2624,Z4103,(R u79 Z346 79)⟩,⟨(R u18 Z1094 18),(R (R Z2935 u59 59) u61 61),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1551 u78 78) u93 93),Z3813,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2053,(R Z3958 u78 78),Z2053,Z2053⟩⟩,⟨⟨(R Z562 u73 73),Z2695,Z4123,(R Z562 u73 73)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3071,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1740 98),Z3876,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4014,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z2782,Z4158,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1228 96),Z3328,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u98 Z1836 98),Z3914,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2270,Z4033,Z2270,Z2270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u110 (R u109 Z2358 109) 110),Z4043,(R u65 Z26 65)⟩,⟨(R u82 Z907 82),Z2805,Z4163,(R u82 Z907 82)⟩,⟨(R u82 Z1329 82),Z3572,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u110 (R u98 Z1942 98) 110),Z3921,(R u110 (R u98 Z1942 98) 110),(R u110 (R u98 Z1942 98) 110)⟩⟩,⟨⟨Z261,Z2539,(R Z4064 u93 93),Z261⟩,⟨(R u82 Z1000 82),Z2897,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u96 Z1438 96),Z3758,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2039,(R Z3943 u78 78),Z2039,Z2039⟩⟩,⟨⟨(R Z401 u80 80),(R u123 Z2635 123),Z4110,(R Z401 u80 80)⟩,⟨(R u82 Z1113 82),Z3015,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3858,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨Z2059,Z3984,Z2059,Z2059⟩⟩,⟨⟨(R Z616 u80 80),Z2733,Z4138,(R Z616 u80 80)⟩,⟨(R u96 Z1213 96),(R u123 Z3101 123),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1778,Z3899,Z1778,Z1778⟩,⟨Z2230,Z4021,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u110 Z2369 110),Z4047,(R u65 Z117 65)⟩,⟨(R u82 Z914 82),(R u63 (R u55 Z2815 55) 63),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3589,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1958,Z3927,Z1958,Z1958⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R u82 Z2577 82) 98),Z4090,(R u79 Z331 79)⟩,⟨(R u82 Z1010 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z3763,(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩,⟨Z2043,(R Z3949 u78 78),Z2043,Z2043⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z2647,Z4115,(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u82 Z1120 82),(R u127 (R u123 Z3051 123) 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 Z1719 34),Z3863,(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨Z2117,Z3996,Z2117,Z2117⟩⟩,⟨⟨Z790,(R (R (R Z2750 u101 101) u119 119) u125 125),Z4146,Z790⟩,⟨(R u96 Z1217 96),(R (R (R Z3198 u46 46) u61 61) u64 64),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1796,Z3905,Z1796,Z1796⟩,⟨Z2254,Z4026,Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2459 u46 46) u47 47) u64 64),(R Z4053 u93 93),(R u65 Z127 65)⟩,⟨Z950,(R u63 (R u55 Z2823 55) 63),Z950,Z950⟩,⟨Z1394,Z3596,Z1394,Z1394⟩,⟨(R (R Z2009 u111 111) u119 119),Z3933,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z343 79),Z2594,Z4098,(R u79 Z343 79)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2912,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1510,Z3794,Z1510,Z1510⟩,⟨Z2047,(R Z3955 u78 78),Z2047,Z2047⟩⟩,⟨⟨(R u79 Z544 79),Z2679,Z4120,(R u79 Z544 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 (R u123 Z3061 123) 127),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3873,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u110 (R u98 Z2161 98) 110),Z4008,(R u110 (R u98 Z2161 98) 110),(R u110 (R u98 Z2161 98) 110)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z2761,Z4154,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1225 96),(R u110 Z3223 110),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u98 Z1827 98),Z3911,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2262,Z4030,Z2262,Z2262⟩⟩⟩,⟨⟨⟨Z175,Z2488,(R Z4060 u93 93),Z175⟩,⟨(R u18 Z985 18),Z2859,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u96 Z1426 96),Z3635,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2016,Z3937,Z2016,Z2016⟩⟩,⟨⟨Z377,(R u123 Z2628 123),Z4105,Z377⟩,⟨(R u82 Z1103 82),(R u123 Z2940 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1643 96),Z3817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2054,(R Z3959 u78 78),Z2054,Z2054⟩⟩,⟨⟨Z565,Z2697,Z4134,Z565⟩,⟨Z1182,(R (R Z3092 u59 59) u64 64),Z1182,Z1182⟩,⟨(R u98 Z1742 98),Z3878,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4016,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u82 Z901 82),Z2783,Z4159,(R u82 Z901 82)⟩,⟨Z1248,Z3337,Z1248,Z1248⟩,⟨(R u98 Z1837 98),Z3915,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨Z2271,Z4037,Z2271,Z2271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u110 (R u109 Z2361 109) 110),Z4044,(R u65 Z27 65)⟩,⟨(R u82 Z909 82),(R u63 (R u55 Z2808 55) 63),Z4164,(R u82 Z909 82)⟩,⟨(R u82 Z1331 82),Z3574,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1943 98),Z3922,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u34 (R u18 Z2551 18) 34),Z4080,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R u82 Z1007 82),Z2898,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u96 Z1439 96),Z3759,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2040,(R Z3944 u78 78),Z2040,Z2040⟩⟩,⟨⟨(R Z403 u80 80),Z2636,Z4111,(R Z403 u80 80)⟩,⟨(R u82 Z1114 82),(R u127 (R u123 Z3045 123) 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3859,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2063,(R Z3986 u93 93),Z2063,Z2063⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z2747 u101 101) u119 119) u125 125),Z4139,(R Z617 u80 80)⟩,⟨Z1214,(R u123 Z3106 123),Z1214,Z1214⟩,⟨Z1789,Z3900,Z1789,Z1789⟩,⟨Z2233,Z4022,Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2435,Z4048,(R u65 Z118 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 (R u55 Z2817 55) 63),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3591,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u55 Z1964 55),Z3928,(R u55 Z1964 55),(R u55 Z1964 55)⟩⟩,⟨⟨Z332,(R u98 (R u82 Z2583 82) 98),Z4092,Z332⟩,⟨(R u82 Z1011 82),(R Z2908 u119 119),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z3764,(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R (R Z1471 u13 13) u31 31) u61 61)⟩,⟨Z2044,(R Z3950 u78 78),Z2044,Z2044⟩⟩,⟨⟨Z512,Z2652,Z4117,Z512⟩,⟨Z1129,(R u127 (R u123 Z3055 123) 127),Z1129,Z1129⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3864,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R u110 (R u98 Z2154 98) 110),Z4000,(R u110 (R u98 Z2154 98) 110),(R u110 (R u98 Z2154 98) 110)⟩⟩,⟨⟨Z792,(R (R Z2751 u101 101) u125 125),Z4148,Z792⟩,⟨Z1218,(R (R Z3199 u61 61) u64 64),Z1218,Z1218⟩,⟨Z1799,Z3906,Z1799,Z1799⟩,⟨Z2255,Z4027,Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2460 u47 47) u64 64),(R Z4054 u93 93),(R u65 Z128 65)⟩,⟨Z961,(R u63 (R u55 Z2824 55) 63),Z961,Z961⟩,⟨Z1404,Z3613,Z1404,Z1404⟩,⟨(R (R (R Z2010 u101 101) u111 111) u119 119),Z3934,(R (R (R Z2010 u101 101) u111 111) u119 119),(R (R (R Z2010 u101 101) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z344 79),(R u55 Z2600 55),Z4100,(R u79 Z344 79)⟩,⟨(R (R Z1074 u69 69) u93 93),Z2922,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u96 Z1539 96),Z3795,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2051,(R Z3956 u78 78),Z2051,Z2051⟩⟩,⟨⟨(R u79 Z545 79),Z2680,Z4121,(R u79 Z545 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u123 Z3062 123) 127),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1737 98),Z3874,(R u98 Z1737 98),(R u98 Z1737 98)⟩,⟨Z2170,Z4010,Z2170,Z2170⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z2776,Z4155,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1226 96),(R (R Z3225 u125 125) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u98 Z1828 98),Z3912,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2266,Z4031,Z2266,Z2266⟩⟩⟩,⟨⟨⟨Z186,Z2511,(R Z4061 u93 93),Z186⟩,⟨(R u82 Z997 82),(R u55 Z2860 55),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u96 Z1432 96),Z3716,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2019,Z3938,Z2019,Z2019⟩⟩,⟨⟨Z385,(R u123 Z2629 123),Z4107,Z385⟩,⟨(R u82 Z1107 82),Z2965,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3825,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2055,(R Z3960 u78 78),Z2055,Z2055⟩⟩,⟨⟨(R Z612 u80 80),Z2699,Z4135,(R Z612 u80 80)⟩,⟨(R u96 Z1210 96),(R (R Z3093 u59 59) u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3881,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨(R u123 Z2216 123),Z4017,(R u123 Z2216 123),(R u123 Z2216 123)⟩⟩,⟨⟨(R u82 Z902 82),Z2788,Z4160,(R u82 Z902 82)⟩,⟨Z1288,Z3339,Z1288,Z1288⟩,⟨(R u98 Z1838 98),Z3916,(R u98 Z1838 98),(R u98 Z1838 98)⟩,⟨Z2273,Z4038,Z2273,Z2273⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u110 (R u109 Z2363 109) 110),Z4045,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u82 Z910 82),(R u63 (R u55 Z2811 55) 63),Z4165,(R u82 Z910 82)⟩,⟨Z1341,Z3578,Z1341,Z1341⟩,⟨(R u98 Z1944 98),Z3923,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨Z304,(R u34 (R u18 Z2557 18) 34),Z4082,Z304⟩,⟨(R u82 Z1008 82),Z2904,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1444,Z3760,Z1444,Z1444⟩,⟨Z2041,(R (R Z3945 u78 78) u93 93),Z2041,Z2041⟩⟩,⟨⟨(R Z404 u80 80),(R u123 Z2640 123),Z4112,(R Z404 u80 80)⟩,⟨(R u82 Z1115 82),(R u127 (R u123 Z3049 123) 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3860,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2067,Z3992,Z2067,Z2067⟩⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2748 u119 119) u125 125),Z4142,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1215,(R Z3123 u128 128),Z1215,Z1215⟩,⟨Z1791,Z3901,Z1791,Z1791⟩,⟨Z2242,Z4023,Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2456 u46 46) u47 47) u64 64),Z4049,(R u65 Z125 65)⟩,⟨Z917,(R u63 (R u55 Z2820 55) 63),Z917,Z917⟩,⟨(R (R Z1366 u31 31) u59 59),Z3593,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R (R Z2005 u101 101) u111 111) u119 119),Z3929,(R (R (R Z2005 u101 101) u111 111) u119 119),(R (R (R Z2005 u101 101) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 (R u82 Z2586 82) 98),Z4094,(R u79 Z334 79)⟩,⟨Z1023,(R (R Z2909 u119 119) u128 128),Z1023,Z1023⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z3765,(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R (R Z1473 u13 13) u31 31) u61 61)⟩,⟨Z2045,(R Z3952 u78 78),Z2045,Z2045⟩⟩,⟨⟨Z522,Z2670,Z4118,Z522⟩,⟨(R u55 Z1142 55),(R u127 (R u123 Z3056 123) 127),(R u55 Z1142 55),(R u55 Z1142 55)⟩,⟨(R u98 Z1730 98),Z3866,(R u98 Z1730 98),(R u98 Z1730 98)⟩,⟨(R u98 Z2158 98),Z4004,(R u98 Z2158 98),(R u98 Z2158 98)⟩⟩,⟨⟨Z795,(R (R (R Z2752 u101 101) u119 119) u125 125),Z4150,Z795⟩,⟨(R u96 Z1222 96),(R (R (R Z3200 u46 46) u61 61) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u34 Z1802 34),Z3907,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2258,Z4028,Z2258,Z2258⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u110 Z2472 110),(R Z4056 u93 93),(R u65 Z129 65)⟩,⟨Z962,(R u63 (R u55 Z2826 55) 63),Z962,Z962⟩,⟨(R u96 Z1421 96),Z3620,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2011,Z3935,Z2011,Z2011⟩⟩,⟨⟨Z345,Z2623,Z4102,Z345⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z2934 u59 59) u61 61),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u96 Z1541 96),Z3800,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2052,(R Z3957 u78 78),Z2052,Z2052⟩⟩,⟨⟨(R u79 Z556 79),Z2691,Z4122,(R u79 Z556 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z3068 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3875,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4012,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z2781,Z4156,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1227,Z3327,Z1227,Z1227⟩,⟨(R u98 Z1829 98),Z3913,(R u98 Z1829 98),(R u98 Z1829 98)⟩,⟨Z2267,Z4032,Z2267,Z2267⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z2525,(R Z4062 u93 93),(R Z190 u66 66)⟩,⟨(R u82 Z998 82),(R u55 Z2862 55),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u96 Z1433 96),Z3718,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2020,Z3939,Z2020,Z2020⟩⟩,⟨⟨Z386,Z2630,Z4108,Z386⟩,⟨(R u82 Z1108 82),Z2966,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3833,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨Z2056,Z3981,Z2056,Z2056⟩⟩,⟨⟨(R Z613 u80 80),Z2700,Z4136,(R Z613 u80 80)⟩,⟨Z1211,(R (R Z3094 u59 59) u64 64),Z1211,Z1211⟩,⟨Z1746,Z3895,Z1746,Z1746⟩,⟨Z2223,(R Z4018 u93 93),Z2223,Z2223⟩⟩,⟨⟨(R u82 Z903 82),Z2794,Z4161,(R u82 Z903 82)⟩,⟨(R u18 Z1299 18),Z3399,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1839 98),Z3917,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u110 (R u109 Z2356 109) 110),Z4039,(R u110 (R u109 Z2356 109) 110),(R u110 (R u109 Z2356 109) 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2261153 ok2261153)
